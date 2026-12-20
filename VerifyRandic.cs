// Independent exact-arithmetic verifier for the finite part of the
// maximal Randic energy proof (Conjecture 2 of Allem-Molina-Pastine).
// Written from scratch in portable C# 5 using System.Numerics.BigInteger
// (no Python, no floating-point decisions, no external libraries).
//
// Run via: powershell -ExecutionPolicy Bypass -File Verify-Randic.ps1
using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Text;
using System.Text.RegularExpressions;

namespace RandicExactVerify
{
    public struct Rat : IComparable<Rat>
    {
        public readonly BigInteger Num;
        public readonly BigInteger Den; // strictly positive, reduced

        public Rat(BigInteger num, BigInteger den)
        {
            if (den.IsZero) throw new DivideByZeroException("Zero denominator");
            if (den < 0) { num = -num; den = -den; }
            if (num.IsZero) { Num = BigInteger.Zero; Den = BigInteger.One; return; }
            BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(num), den);
            Num = num / g;
            Den = den / g;
        }

        public static implicit operator Rat(int v) { return new Rat(v, 1); }
        public static implicit operator Rat(long v) { return new Rat(v, 1); }
        public static Rat operator +(Rat a, Rat b) { return new Rat(a.Num * b.Den + b.Num * a.Den, a.Den * b.Den); }
        public static Rat operator -(Rat a, Rat b) { return new Rat(a.Num * b.Den - b.Num * a.Den, a.Den * b.Den); }
        public static Rat operator -(Rat a) { return new Rat(-a.Num, a.Den); }
        public static Rat operator *(Rat a, Rat b) { return new Rat(a.Num * b.Num, a.Den * b.Den); }
        public static Rat operator /(Rat a, Rat b) { return new Rat(a.Num * b.Den, a.Den * b.Num); }
        public int CompareTo(Rat other) { return (Num * other.Den).CompareTo(other.Num * Den); }
        public static bool operator <(Rat a, Rat b) { return a.CompareTo(b) < 0; }
        public static bool operator >(Rat a, Rat b) { return a.CompareTo(b) > 0; }
        public static bool operator <=(Rat a, Rat b) { return a.CompareTo(b) <= 0; }
        public static bool operator >=(Rat a, Rat b) { return a.CompareTo(b) >= 0; }
        public static bool operator ==(Rat a, Rat b) { return a.Num == b.Num && a.Den == b.Den; }
        public static bool operator !=(Rat a, Rat b) { return !(a == b); }
        public override bool Equals(object obj) { return (obj is Rat) && this == (Rat)obj; }
        public override int GetHashCode() { return Num.GetHashCode() ^ Den.GetHashCode(); }
        public override string ToString() { return Den.IsOne ? Num.ToString() : (Num + "/" + Den); }
    }

    public struct EdgePair
    {
        public readonly int U, V;
        public EdgePair(int u, int v) { U = u; V = v; }
    }

    public struct IntervalBox : IEquatable<IntervalBox>
    {
        public readonly int Lo;
        public readonly int Hi; // -1 denotes infinity
        public readonly int U;
        public IntervalBox(int lo, int hi, int u) { Lo = lo; Hi = hi; U = u; }
        public bool IsSingleton { get { return Hi == Lo; } }
        public bool Equals(IntervalBox o) { return Lo == o.Lo && Hi == o.Hi && U == o.U; }
        public override bool Equals(object obj) { return (obj is IntervalBox) && Equals((IntervalBox)obj); }
        public override int GetHashCode() { return (Lo * 397) ^ (Hi * 31) ^ U; }
        public override string ToString()
        {
            return "(" + Lo + ", " + (Hi < 0 ? "None" : Hi.ToString()) + ", " + U + ")";
        }
    }

    public sealed class BoxOption
    {
        public readonly int Lo, Hi, U, Cost;
        public readonly bool Light;
        public BoxOption(int lo, int hi, int u, int cost, bool light)
        {
            Lo = lo; Hi = hi; U = u; Cost = cost; Light = light;
        }
    }

    public sealed class CsvRow
    {
        public int Node;
        public string Shape;
        public string EdgesRaw;
        public string IntervalsRaw;
        public List<EdgePair> Edges;
        public List<IntervalBox> Boxes;
        public string Result;
        public BigInteger EnergyLo, EnergyHi, TargetLo, TargetHi;
        public List<BigInteger> Roots;
        public string Key { get { return EdgesRaw + "|" + IntervalsRaw; } }
    }

    public static class Program
    {
        static readonly BigInteger T = BigInteger.One << 28; // 268435456
        static readonly BigInteger Prec = BigInteger.Pow(10, 30);

        static void Require(bool ok, string msg)
        {
            if (!ok) throw new InvalidOperationException("VERIFICATION FAILED: " + msg);
        }

        // Exact integer floor(sqrt(n)) for n >= 0 using Newton's method.
        static BigInteger ISqrt(BigInteger n)
        {
            Require(n >= 0, "ISqrt negative input");
            if (n.IsZero) return BigInteger.Zero;
            if (n < 4) return BigInteger.One;
            int bitLen = 0;
            BigInteger tmp = n;
            while (tmp > 0) { tmp >>= 8; bitLen += 8; }
            BigInteger x = BigInteger.One << ((bitLen / 2) + 1);
            while (true)
            {
                BigInteger y = (x + n / x) >> 1;
                if (y >= x) break;
                x = y;
            }
            while ((x + 1) * (x + 1) <= n) x++;
            while (x * x > n) x--;
            return x;
        }

        static BigInteger FloorScaledSqrt(Rat r, BigInteger scale)
        {
            Require(r.Num >= 0, "FloorScaledSqrt negative");
            BigInteger num = r.Num * scale * scale;
            BigInteger q = num / r.Den;
            BigInteger t = ISqrt(q);
            Require(t * t * r.Den <= num, "sqrt lower invariant");
            Require((t + 1) * (t + 1) * r.Den > num, "sqrt upper invariant");
            return t;
        }

        static Rat Low(Rat r) { return new Rat(FloorScaledSqrt(r, Prec), Prec); }
        static Rat High(Rat r)
        {
            BigInteger fl = FloorScaledSqrt(r, Prec);
            if (fl * fl * r.Den == r.Num * Prec * Prec) return new Rat(fl, Prec);
            return new Rat(fl + 1, Prec);
        }

        static BigInteger Lcm(BigInteger a, BigInteger b)
        {
            a = BigInteger.Abs(a); b = BigInteger.Abs(b);
            if (a.IsZero || b.IsZero) return BigInteger.Zero;
            return (a / BigInteger.GreatestCommonDivisor(a, b)) * b;
        }

        static BigInteger Gcd(BigInteger a, BigInteger b)
        {
            return BigInteger.GreatestCommonDivisor(BigInteger.Abs(a), BigInteger.Abs(b));
        }

        static void BenchmarkBounds(int L, int? exactN, out Rat outLo, out Rat outHi)
        {
            Rat half = new Rat(1, 2);
            if (L % 2 == 1)
            {
                outLo = 2 + (L - 3) * Low(half);
                outHi = 2 + (L - 3) * High(half);
                return;
            }
            Rat lo = 2 + (L - 6) * Low(half);
            Rat hi = 2 + (L - 6) * High(half);
            if (!exactN.HasValue)
            {
                outLo = lo + 2;
                outHi = hi + 2;
                return;
            }
            int n = exactN.Value;
            int p = (n - 2) / 4;
            int q = (n - 2) / 2 - p;
            int h = p + q;
            Rat v = new Rat(1, (long)(p + 1) * (q + 1));
            Rat innerLo = 4 + 4 * Low(v) - 2 * h * v;
            Rat innerHi = 4 + 4 * High(v) - 2 * h * v;
            Require(innerLo > 0, "double sun inner radicand > 0");
            outLo = lo + Low(innerLo);
            outHi = hi + High(innerHi);
        }

        // Certify all analytic scalar inequalities from Sections 1, 3, 4, 5.
        static void VerifyConstants()
        {
            Rat deltaLo = 3 - 2 * High(2);
            Rat deltaHi = 3 - 2 * Low(2);
            Require(new Rat(1715, 10000) < deltaLo && deltaHi < new Rat(1716, 10000), "delta enclosure");
            Require(2 * deltaHi < new Rat(3432, 10000), "2*delta < 0.3432");

            // Section 3: u = 0, cubic endpoint and strict concavity checks.
            int[] ks = { 1, 1, 2 };
            int[] ms = { 1, 2, 1 };
            int[] etas = { 40, 900, 1300 };
            Rat[] rMaxs = { new Rat(1, 2), new Rat(2, 9), new Rat(4, 9) };
            for (int idx = 0; idx < 3; idx++)
            {
                int k = ks[idx], m = ms[idx];
                Rat X = 3 - new Rat(etas[idx], 10000);
                Rat rMax = rMaxs[idx];
                // g''(c) = -sqrt(k/2) - X/4 + (3/4) c < 0 on [0, c_max]
                Rat gppUpper = -Low(new Rat(k, 2)) - X / 4 + new Rat(3, 4) * High(rMax);
                Require(gppUpper < 0, string.Format("concavity failed for k={0}, m>={1}", k, m));
                Rat[] testRs = { 0, rMax };
                foreach (Rat r in testRs)
                {
                    Rat cHi = High(r);
                    Rat zLo = (X - cHi) / 2;
                    Require(zLo >= 1, string.Format("z < 1 for k={0}, r={1}", k, r));
                    Rat factorLo = (X * X - r) / 4 - 2 + Low(new Rat(k, 2) * r);
                    Require(factorLo > 0, string.Format("first factor <= 0 for k={0}, r={1}", k, r));
                    Require(factorLo * zLo > cHi, string.Format("g(c) <= 0 for k={0}, r={1}", k, r));
                }
            }

            // Section 3: k >= 3, u = 0 => gamma_i > delta.
            Rat zK3 = Low(2) - High(new Rat(2, 3)) / 2;
            Require(zK3 > 1, "z <= 1 for k >= 3");
            Rat prodK3 = (Low(new Rat(3, 2)) - High(new Rat(2, 3)) / 4) * zK3;
            Require(prodK3 > 1, "k >= 3 product <= 1");

            // Section 3: common neighbor pair bounds >= 1/16.
            Rat[] lA = { 2, 3 };
            Rat[] lB = { 2, High(2) };
            for (int i = 0; i < 2; i++)
                for (int j = 0; j < 2; j++)
                {
                    Rat gain = new Rat(2, 1) / (lB[i] * lB[j] * (lA[i] * lB[j] + lA[j] * lB[i]));
                    Require(gain >= new Rat(1, 16), "common-neighbor gain < 1/16");
                }

            // Section 4: u = 1, 3 <= d <= 8, all 27 pairs (d, k, m).
            int pairsChecked = 0;
            for (int d = 3; d <= 8; d++)
            {
                for (int k = 1; k < d; k++)
                {
                    int m = d - 1 - k;
                    Rat b = new Rat(2, d);
                    Rat valLo = 4 - 2 * High(1 + new Rat(m, d) + b + 2 * High(b))
                                - new Rat(k, 2 * d * d) / Low(b);
                    int need = (k == 1 && m == 1) ? 1100 :
                               (k == 1 && m == 2) ? 2500 :
                               (k == 2 && m == 0) ? 2200 : 3432;
                    Require(valLo > new Rat(need, 10000), string.Format("u=1 fail at d={0}, k={1}, m={2}", d, k, m));
                    pairsChecked++;
                }
            }
            Require(pairsChecked == 27, "expected 27 u=1 pairs");

            // u = 1, d >= 9; u = 2, d >= 3; u >= 3, d >= u.
            Require(4 - 2 * High(2) - (2 + new Rat(1, 2) / Low(2)) / 3 > new Rat(3432, 10000), "u=1, d>=9");
            Require(5 - 2 * High(2) - (2 * High(2) + new Rat(1, 4)) / Low(3) > new Rat(3432, 10000), "u=2, d>=3");
            Require(6 - 2 * High(2) - 2 - new Rat(1, 6) > new Rat(3432, 10000), "u>=3, d>=u");

            // Section 4: one-vertex core with u = 1, n = 2d.
            int[] sMin = { 16, 171, 277 };
            int[] bMax = { 10, 128, 191 };
            for (int d = 3; d <= 5; d++)
            {
                Rat bLo, bHi;
                BenchmarkBounds(4, 2 * d, out bLo, out bHi);
                Require(2 + High(new Rat(2, d)) < bLo, string.Format("single core d={0}", d));
                Require(4 - 2 * High(2) - 2 / Low(d) > new Rat(sMin[d - 3], 1000), string.Format("single text dec d={0}", d));
                Require(4 - Low(2) * bLo < new Rat(bMax[d - 3], 1000), string.Format("bal text dec d={0}", d));
            }
            Require(4 - 2 * High(2) - 2 / Low(6) > new Rat(3432, 10000), "single core d>=6");

            // Section 5: k >= 4 exclusion and s <= 9 bounds.
            for (int p = 0; p <= 1; p++)
            {
                Require(new Rat(9 * p, 100) + new Rat(4 - p - 1, 16) > deltaHi, string.Format("k>=4 p={0}", p));
                Require(5 + 3 * p + 16 * (deltaHi - new Rat(9 * p, 100)) < 10, string.Format("one-branch s<10 p={0}", p));
            }
            for (int p = 0; p <= 3; p++)
                Require(2 + 2 * p + 16 * (2 * deltaHi - new Rat(9 * p, 100)) < 10, string.Format("no-branch s<10 p={0}", p));

            Console.WriteLine("1) Analytic constants & inequalities certified at 10^-30 precision (27/27 u=1 pairs, concavity, gains, s<=9).");
        }

        // Exact integer Sylvester inertia: number of eigenvalues strictly > 0.
        static int PositiveInertia(BigInteger[,] mat, int n)
        {
            BigInteger[][] A = new BigInteger[n][];
            for (int i = 0; i < n; i++)
            {
                A[i] = new BigInteger[n];
                for (int j = 0; j < n; j++) A[i][j] = mat[i, j];
            }
            int pos = 0;
            int m = n;
            while (m > 0)
            {
                int piv = -1;
                for (int i = 0; i < m; i++)
                    if (!A[i][i].IsZero) { piv = i; break; }
                if (piv < 0)
                {
                    int pi = -1, pj = -1;
                    for (int i = 0; i < m && pi < 0; i++)
                        for (int j = 0; j < i; j++)
                            if (!A[i][j].IsZero) { pi = i; pj = j; break; }
                    if (pi < 0) break; // zero matrix
                    for (int k = 0; k < m; k++) A[pj][k] += A[pi][k];
                    for (int k = 0; k < m; k++) A[k][pj] += A[k][pi];
                    piv = pj;
                    Require(!A[piv][piv].IsZero, "nonzero pivot after congruence");
                }
                int last = m - 1;
                if (piv != last)
                {
                    BigInteger[] tmpRow = A[piv]; A[piv] = A[last]; A[last] = tmpRow;
                    for (int k = 0; k < m; k++)
                    {
                        BigInteger tmp = A[k][piv]; A[k][piv] = A[k][last]; A[k][last] = tmp;
                    }
                }
                BigInteger t = A[last][last];
                if (t > 0) pos++;
                BigInteger absT = BigInteger.Abs(t);
                int sgn = t > 0 ? 1 : -1;
                BigInteger[] v = A[last];
                BigInteger[][] next = new BigInteger[last][];
                BigInteger g = BigInteger.Zero;
                for (int i = 0; i < last; i++)
                {
                    BigInteger[] nr = new BigInteger[last];
                    for (int j = 0; j < last; j++)
                    {
                        BigInteger val = absT * A[i][j] - sgn * v[i] * v[j];
                        nr[j] = val;
                        if (!val.IsZero)
                            g = g.IsZero ? BigInteger.Abs(val) : Gcd(g, val);
                    }
                    next[i] = nr;
                }
                if (g > 1)
                {
                    for (int i = 0; i < last; i++)
                        for (int j = 0; j < last; j++)
                            next[i][j] /= g;
                }
                A = next;
                m = last;
            }
            return pos;
        }

        // Exact integer pencil (W, H) such that Y = H^(-1/2) (W / (mult*T)) H^(-1/2).
        static void BuildPencil(List<EdgePair> edges, List<IntervalBox> boxes,
            out BigInteger[,] W, out BigInteger[] H, out int L)
        {
            int s = boxes.Count;
            int[] deg = new int[s];
            for (int i = 0; i < edges.Count; i++) { deg[edges[i].U]++; deg[edges[i].V]++; }
            List<Rat> Hr = new List<Rat>();
            List<KeyValuePair<EdgePair, Rat>> wr = new List<KeyValuePair<EdgePair, Rat>>();
            for (int i = 0; i < s; i++)
                Hr.Add(deg[i] + boxes[i].Lo + boxes[i].U);
            for (int i = 0; i < edges.Count; i++)
                wr.Add(new KeyValuePair<EdgePair, Rat>(edges[i], 1));
            for (int i = 0; i < s; i++)
            {
                IntervalBox box = boxes[i];
                int li = deg[i] + box.Lo + box.U;
                int j = Hr.Count;
                Rat wi = (box.Hi == 0) ? (Rat)1 :
                         (box.Hi < 0) ? (Rat)li :
                         new Rat((long)li * box.Hi, deg[i] + box.U + box.Hi);
                if (box.Hi != 0) wr.Add(new KeyValuePair<EdgePair, Rat>(new EdgePair(i, j), wi));
                Hr.Add(2 * wi);
                Hr.Add(wi);
                wr.Add(new KeyValuePair<EdgePair, Rat>(new EdgePair(j, j + 1), wi));
                if (box.U == 1)
                {
                    wr.Add(new KeyValuePair<EdgePair, Rat>(new EdgePair(i, Hr.Count), 1));
                    Hr.Add(1);
                }
            }
            L = Hr.Count;
            BigInteger mult = BigInteger.One;
            for (int i = 0; i < L; i++) mult = Lcm(mult, Hr[i].Den);
            W = new BigInteger[L, L];
            H = new BigInteger[L];
            for (int i = 0; i < L; i++) H[i] = (Hr[i].Num * mult) / Hr[i].Den;
            for (int i = 0; i < wr.Count; i++)
            {
                EdgePair e = wr[i].Key;
                Rat val = wr[i].Value;
                Require((mult % val.Den).IsZero, "weight denominator divides mult");
                BigInteger entry = T * ((val.Num * mult) / val.Den);
                W[e.U, e.V] = entry;
                W[e.V, e.U] = entry;
            }
        }

        // Exact integer polynomial P(X) with roots T * lambda_j(Y) via Faddeev-LeVerrier
        // (independent of Newton power-sum traces in verify.py).
        static BigInteger[] ScaledCharPoly(List<EdgePair> edges, List<IntervalBox> boxes, out int L)
        {
            int s = boxes.Count;
            int[] deg = new int[s];
            for (int i = 0; i < edges.Count; i++) { deg[edges[i].U]++; deg[edges[i].V]++; }
            int uSum = 0;
            for (int i = 0; i < s; i++) uSum += boxes[i].U;
            L = 3 * s + uSum;
            int[] d = new int[s];
            for (int i = 0; i < s; i++) d[i] = deg[i] + boxes[i].Lo + boxes[i].U;
            Rat[,] matR = new Rat[L, L];
            for (int i = 0; i < L; i++)
                for (int j = 0; j < L; j++) matR[i, j] = 0;
            for (int i = 0; i < edges.Count; i++)
            {
                EdgePair e = edges[i];
                matR[e.U, e.V] = new Rat(1, d[e.U]);
                matR[e.V, e.U] = new Rat(1, d[e.V]);
            }
            int leaf = 3 * s;
            for (int i = 0; i < s; i++)
            {
                IntervalBox box = boxes[i];
                matR[s + i, 2 * s + i] = new Rat(1, 2);
                matR[2 * s + i, s + i] = 1;
                if (box.Hi < 0 || box.Hi > 0)
                {
                    matR[i, s + i] = box.Hi < 0 ? (Rat)1 : new Rat(box.Hi, deg[i] + box.U + box.Hi);
                    matR[s + i, i] = new Rat(1, 2);
                }
                if (box.U == 1)
                {
                    matR[i, leaf] = new Rat(1, d[i]);
                    matR[leaf, i] = 1;
                    leaf++;
                }
            }
            BigInteger Q = BigInteger.One;
            for (int i = 0; i < L; i++)
                for (int j = 0; j < L; j++) Q = Lcm(Q, matR[i, j].Den);
            BigInteger[,] A = new BigInteger[L, L];
            for (int i = 0; i < L; i++)
                for (int j = 0; j < L; j++) A[i, j] = (matR[i, j].Num * Q) / matR[i, j].Den;

            BigInteger[] coef = new BigInteger[L + 1];
            coef[0] = BigInteger.One;
            BigInteger[,] M = new BigInteger[L, L];
            for (int k = 1; k <= L; k++)
            {
                BigInteger[,] N = new BigInteger[L, L];
                for (int i = 0; i < L; i++)
                    for (int j = 0; j < L; j++)
                    {
                        BigInteger sum = (i == j) ? coef[k - 1] : BigInteger.Zero;
                        if (k > 1)
                            for (int h = 0; h < L; h++) sum += A[i, h] * M[h, j];
                        N[i, j] = sum;
                    }
                BigInteger tr = BigInteger.Zero;
                for (int i = 0; i < L; i++)
                    for (int h = 0; h < L; h++) tr += A[i, h] * N[h, i];
                Require((tr % k).IsZero, "Faddeev-LeVerrier divisibility");
                coef[k] = -tr / k;
                M = N;
            }
            BigInteger[] P = new BigInteger[L + 1];
            BigInteger powQ = BigInteger.Pow(Q, L);
            BigInteger powT = BigInteger.One;
            for (int j = 0; j <= L; j++)
            {
                P[j] = coef[j] * powQ * powT;
                if (j < L) { powQ /= Q; powT *= T; }
            }
            return P;
        }

        // Exact Descartes sign-variation count of P(X + x) for integer x.
        static int RootsStrictlyAbove(BigInteger[] P, BigInteger x)
        {
            BigInteger[] b = (BigInteger[])P.Clone();
            for (int end = b.Length; end > 1; end--)
                for (int j = 1; j < end; j++)
                    b[j] += x * b[j - 1];
            int sign = 0, count = 0;
            for (int i = 0; i < b.Length; i++)
            {
                if (b[i].IsZero) continue;
                int s = b[i].Sign;
                if (sign != 0 && s != sign) count++;
                sign = s;
            }
            return count;
        }

        static List<string> SplitCsvLine(string line)
        {
            List<string> fields = new List<string>();
            bool inQuotes = false;
            StringBuilder cur = new StringBuilder();
            for (int i = 0; i < line.Length; i++)
            {
                char ch = line[i];
                if (ch == '"') inQuotes = !inQuotes;
                else if (ch == ',' && !inQuotes) { fields.Add(cur.ToString()); cur.Clear(); }
                else cur.Append(ch);
            }
            fields.Add(cur.ToString());
            return fields;
        }

        static List<EdgePair> ParseEdges(string s)
        {
            List<EdgePair> outList = new List<EdgePair>();
            foreach (Match m in Regex.Matches(s, @"\((\d+),\s*(\d+)\)"))
                outList.Add(new EdgePair(int.Parse(m.Groups[1].Value), int.Parse(m.Groups[2].Value)));
            return outList;
        }

        static List<IntervalBox> ParseBoxes(string s)
        {
            List<IntervalBox> outList = new List<IntervalBox>();
            foreach (Match m in Regex.Matches(s, @"\((\d+),\s*(\d+|None),\s*(\d+)\)"))
            {
                int lo = int.Parse(m.Groups[1].Value);
                int hi = m.Groups[2].Value == "None" ? -1 : int.Parse(m.Groups[2].Value);
                int u = int.Parse(m.Groups[3].Value);
                outList.Add(new IntervalBox(lo, hi, u));
            }
            return outList;
        }

        static List<BigInteger> ParseBigInts(string s)
        {
            List<BigInteger> outList = new List<BigInteger>();
            foreach (Match m in Regex.Matches(s, @"-?\d+"))
                outList.Add(BigInteger.Parse(m.Value));
            return outList;
        }

        static string FormatBoxes(List<IntervalBox> bs)
        {
            string[] parts = new string[bs.Count];
            for (int i = 0; i < bs.Count; i++) parts[i] = bs[i].ToString();
            return "[" + string.Join(", ", parts) + "]";
        }

        static string FormatEdges(List<EdgePair> es)
        {
            string[] parts = new string[es.Count];
            for (int i = 0; i < es.Count; i++) parts[i] = "(" + es[i].U + ", " + es[i].V + ")";
            return "[" + string.Join(", ", parts) + "]";
        }

        static List<CsvRow> LoadAndValidateCsv(string path)
        {
            string[] lines = File.ReadAllLines(path);
            Require(lines.Length == 462, "expected 462 lines in cases.csv");
            string expectedHeader = "node,shape,edges,intervals,result,energy_lo,energy_hi,target_lo,target_hi,root_lower_endpoints";
            Require(lines[0].Trim() == expectedHeader, "unexpected CSV header");
            List<CsvRow> rows = new List<CsvRow>();
            int passCount = 0, unbPassCount = 0;
            BigInteger minGap = -1;
            List<int> tiedMin = new List<int>();
            for (int i = 1; i < lines.Length; i++)
            {
                List<string> f = SplitCsvLine(lines[i].Trim());
                Require(f.Count == 10, string.Format("row {0} field count", i));
                CsvRow r = new CsvRow();
                r.Node = int.Parse(f[0]);
                r.Shape = f[1];
                r.EdgesRaw = f[2];
                r.IntervalsRaw = f[3];
                r.Edges = ParseEdges(f[2]);
                r.Boxes = ParseBoxes(f[3]);
                r.Result = f[4];
                r.EnergyLo = BigInteger.Parse(f[5]);
                r.EnergyHi = BigInteger.Parse(f[6]);
                r.TargetLo = BigInteger.Parse(f[7]);
                r.TargetHi = BigInteger.Parse(f[8]);
                r.Roots = ParseBigInts(f[9]);

                Require(r.Node == i, string.Format("node index mismatch at {0}", i));
                int s = r.Boxes.Count;
                Require(2 <= s && s <= 9, "core size out of [2,9]");
                Require(r.EdgesRaw == FormatEdges(r.Edges), "canonical edge string");
                Require(r.IntervalsRaw == FormatBoxes(r.Boxes), "canonical interval string");
                HashSet<string> seenE = new HashSet<string>();
                int[] deg = new int[s];
                for (int ei = 0; ei < r.Edges.Count; ei++)
                {
                    int u = r.Edges[ei].U, v = r.Edges[ei].V;
                    Require(0 <= u && u < s && 0 <= v && v < s && u != v, "bad edge endpoint");
                    string ek = u < v ? (u + "," + v) : (v + "," + u);
                    Require(seenE.Add(ek), "duplicate/parallel edge");
                    deg[u]++; deg[v]++;
                }
                int branches = 0;
                for (int v = 0; v < s; v++)
                {
                    Require(deg[v] >= 1 && deg[v] <= 3, "invalid core degree");
                    if (deg[v] == 3) branches++;
                }
                Require(branches <= 1, "more than one branch vertex");
                int diff = r.Edges.Count - s;
                string expectShape = (diff == 0 && branches == 0) ? "cycle" :
                                     (diff == -1 && branches == 0) ? "path" :
                                     (diff == 0 && branches == 1) ? "cycle-tail" :
                                     (diff == -1 && branches == 1) ? "three arms" : "";
                Require(r.Shape == expectShape, string.Format("shape mismatch node {0}", r.Node));
                for (int bi = 0; bi < r.Boxes.Count; bi++)
                {
                    IntervalBox b = r.Boxes[bi];
                    Require(b.Lo >= 0 && (b.Hi < 0 || b.Hi >= b.Lo) && (b.U == 0 || b.U == 1), "interval domain");
                }
                Require(r.Result == "pass" || r.Result == "split", "bad result label");
                Require(0 <= r.EnergyLo && r.EnergyLo <= r.EnergyHi && 0 <= r.TargetLo && r.TargetLo <= r.TargetHi, "inverted bounds");
                if (r.Result == "pass")
                {
                    Require(r.EnergyHi < r.TargetLo, string.Format("pass failed node {0}", r.Node));
                    passCount++;
                    bool hasInf = false;
                    for (int bi = 0; bi < r.Boxes.Count; bi++) if (r.Boxes[bi].Hi < 0) hasInf = true;
                    if (hasInf) unbPassCount++;
                    BigInteger gap = r.TargetLo - r.EnergyHi;
                    if (minGap < 0 || gap < minGap) { minGap = gap; tiedMin.Clear(); tiedMin.Add(r.Node); }
                    else if (gap == minGap) tiedMin.Add(r.Node);
                }
                else
                {
                    Require(r.TargetHi < r.EnergyLo, string.Format("split failed node {0}", r.Node));
                }
                rows.Add(r);
            }
            Require(passCount == 278 && unbPassCount == 149, "pass/unbounded counts");
            Require(minGap == 3988, "smallest certified gap");
            Console.WriteLine(string.Format(
                "2) CSV schema validated: {0} nodes, {1} terminal ({2} unbounded), min gap {3}/{4} (tied nodes: {5}).",
                rows.Count, passCount, unbPassCount, minGap, T, string.Join(", ", tiedMin)));
            return rows;
        }

        static void WalkBoxes(
            int idx, int cost, int sumU, int s, List<EdgePair> edges, int[] deg,
            HashSet<int>[] nbr, string eStr, string shapeName,
            Dictionary<int, BoxOption[]> options, List<IntervalBox> cur, bool[] light,
            List<string> starts, Dictionary<string, int> byShape)
        {
            if (cost >= 3432) return;
            if (idx == s)
            {
                if (s == 2 && sumU == 0) return; // double suns
                if (s == 3 && edges.Count == 3 && cost == 0) return; // K3
                int bound = ((s + sumU) % 2 == 1) ? 1716 : 3432;
                if (cost >= bound) return;
                bool[] seen = new bool[s];
                int lightCnt = 0, comps = 0;
                for (int i = 0; i < s; i++)
                {
                    if (!light[i]) continue;
                    lightCnt++;
                    if (seen[i]) continue;
                    comps++;
                    Queue<int> q = new Queue<int>();
                    q.Enqueue(i); seen[i] = true;
                    while (q.Count > 0)
                    {
                        int x = q.Dequeue();
                        for (int y = 0; y < s; y++)
                        {
                            if (light[y] && !seen[y] && nbr[x].Overlaps(nbr[y]))
                            {
                                seen[y] = true; q.Enqueue(y);
                            }
                        }
                    }
                }
                if (cost + 625 * (lightCnt - comps) < bound)
                {
                    starts.Add(eStr + "|" + FormatBoxes(cur));
                    byShape[shapeName]++;
                }
                return;
            }
            BoxOption[] opts = options[deg[idx]];
            for (int i = 0; i < opts.Length; i++)
            {
                BoxOption opt = opts[i];
                cur[idx] = new IntervalBox(opt.Lo, opt.Hi, opt.U);
                light[idx] = opt.Light;
                WalkBoxes(idx + 1, cost + opt.Cost, sumU + opt.U, s, edges, deg, nbr,
                    eStr, shapeName, options, cur, light, starts, byShape);
            }
        }

        static void EnumShape(
            string shapeName, int s, List<EdgePair> edges,
            Dictionary<int, BoxOption[]> options, List<string> starts, Dictionary<string, int> byShape)
        {
            HashSet<int>[] nbr = new HashSet<int>[s];
            for (int i = 0; i < s; i++) nbr[i] = new HashSet<int>();
            for (int i = 0; i < edges.Count; i++)
            {
                nbr[edges[i].U].Add(edges[i].V);
                nbr[edges[i].V].Add(edges[i].U);
            }
            int[] deg = new int[s];
            for (int i = 0; i < s; i++) deg[i] = nbr[i].Count;
            string eStr = FormatEdges(edges);
            List<IntervalBox> cur = new List<IntervalBox>(new IntervalBox[s]);
            bool[] light = new bool[s];
            WalkBoxes(0, 0, 0, s, edges, deg, nbr, eStr, shapeName, options, cur, light, starts, byShape);
        }

        static void VisitNode(
            string key, Dictionary<string, CsvRow> nodeMap,
            Dictionary<string, List<CsvRow>> byEdges, HashSet<string> visited)
        {
            CsvRow row;
            Require(nodeMap.TryGetValue(key, out row), "missing node: " + key);
            Require(visited.Add(key), "revisited node: " + key);
            if (row.Result == "pass") return;
            List<KeyValuePair<string, string>> candidates = new List<KeyValuePair<string, string>>();
            List<CsvRow> cands = byEdges[row.EdgesRaw];
            for (int j = 0; j < row.Boxes.Count; j++)
            {
                IntervalBox pj = row.Boxes[j];
                if (pj.IsSingleton) continue;
                for (int ci = 0; ci < cands.Count; ci++)
                {
                    CsvRow cand = cands[ci];
                    bool sameOther = true;
                    for (int k = 0; k < row.Boxes.Count; k++)
                        if (k != j && !cand.Boxes[k].Equals(row.Boxes[k])) { sameOther = false; break; }
                    if (!sameOther) continue;
                    IntervalBox cj = cand.Boxes[j];
                    if (cj.Lo == pj.Lo && cj.U == pj.U && cj.Hi >= pj.Lo && (pj.Hi < 0 || cj.Hi < pj.Hi))
                    {
                        List<IntervalBox> partnerList = new List<IntervalBox>(row.Boxes);
                        partnerList[j] = new IntervalBox(cj.Hi + 1, pj.Hi, pj.U);
                        string pKey = row.EdgesRaw + "|" + FormatBoxes(partnerList);
                        if (nodeMap.ContainsKey(pKey))
                            candidates.Add(new KeyValuePair<string, string>(cand.Key, pKey));
                    }
                }
            }
            Require(candidates.Count == 1, string.Format("partition error at node {0} (count={1})", row.Node, candidates.Count));
            VisitNode(candidates[0].Key, nodeMap, byEdges, visited);
            VisitNode(candidates[0].Value, nodeMap, byEdges, visited);
        }

        static void VerifyCoverage(List<CsvRow> rows)
        {
            Dictionary<string, CsvRow> nodeMap = new Dictionary<string, CsvRow>();
            Dictionary<string, List<CsvRow>> byEdges = new Dictionary<string, List<CsvRow>>();
            for (int i = 0; i < rows.Count; i++)
            {
                CsvRow r = rows[i];
                Require(!nodeMap.ContainsKey(r.Key), "duplicate node key");
                nodeMap[r.Key] = r;
                if (!byEdges.ContainsKey(r.EdgesRaw)) byEdges[r.EdgesRaw] = new List<CsvRow>();
                byEdges[r.EdgesRaw].Add(r);
            }

            Dictionary<int, BoxOption[]> options = new Dictionary<int, BoxOption[]>();
            options[1] = new BoxOption[]
            {
                new BoxOption(1, 1, 0, 40, true),
                new BoxOption(2, -1, 0, 900, false),
                new BoxOption(1, 1, 1, 1100, false),
                new BoxOption(2, 2, 1, 2500, false),
            };
            options[2] = new BoxOption[]
            {
                new BoxOption(0, 0, 0, 0, true),
                new BoxOption(1, -1, 0, 1300, false),
                new BoxOption(0, 0, 1, 2200, false),
            };
            options[3] = new BoxOption[]
            {
                new BoxOption(0, -1, 0, 1715, false),
            };

            List<string> starts = new List<string>();
            Dictionary<string, int> byShape = new Dictionary<string, int>();
            byShape["path"] = 0;
            byShape["cycle"] = 0;
            byShape["three arms"] = 0;
            byShape["cycle-tail"] = 0;

            for (int s = 2; s <= 9; s++)
            {
                List<EdgePair> path = new List<EdgePair>();
                for (int j = 0; j < s - 1; j++) path.Add(new EdgePair(j, j + 1));
                EnumShape("path", s, path, options, starts, byShape);
                if (s >= 3)
                {
                    List<EdgePair> cyc = new List<EdgePair>(path);
                    cyc.Add(new EdgePair(s - 1, 0));
                    EnumShape("cycle", s, cyc, options, starts, byShape);
                }
                for (int a = 3; a < s; a++)
                {
                    List<EdgePair> ct = new List<EdgePair>(path);
                    ct.Add(new EdgePair(a - 1, 0));
                    EnumShape("cycle-tail", s, ct, options, starts, byShape);
                }
                for (int a = 1; a < s; a++)
                    for (int b = a; b < s; b++)
                    {
                        int c = s - 1 - a - b;
                        if (c < b) continue;
                        List<EdgePair> ed = new List<EdgePair>();
                        int j = 1;
                        int[] lens = { a, b, c };
                        for (int li = 0; li < 3; li++)
                        {
                            int len = lens[li];
                            ed.Add(new EdgePair(0, j));
                            for (int i = j; i < j + len - 1; i++) ed.Add(new EdgePair(i, i + 1));
                            j += len;
                        }
                        EnumShape("three arms", s, ed, options, starts, byShape);
                    }
            }

            HashSet<string> visited = new HashSet<string>();
            for (int i = 0; i < starts.Count; i++)
                VisitNode(starts[i], nodeMap, byEdges, visited);
            Require(visited.Count == rows.Count, "unvisited nodes remain");
            Require(starts.Count == 95, "expected 95 starting boxes");
            Console.WriteLine(string.Format(
                "3) Starting boxes & full binary partition verified: {0} starts (path {1}, cycle {2}, three arms {3}, cycle-tail {4}), {5}/461 nodes reached once.",
                starts.Count, byShape["path"], byShape["cycle"], byShape["three arms"], byShape["cycle-tail"], visited.Count));
        }

        public static void Main(string[] args)
        {
            string csvPath = args.Length > 0 ? args[0] : Path.Combine(AppDomain.CurrentDomain.BaseDirectory, "cases.csv");
            VerifyConstants();
            List<CsvRow> rows = LoadAndValidateCsv(csvPath);
            VerifyCoverage(rows);

            // Cross-check the 40 tightest nodes + every 10th node using Faddeev-LeVerrier + Descartes.
            List<CsvRow> byGap = new List<CsvRow>(rows);
            byGap.Sort(delegate (CsvRow a, CsvRow b)
            {
                return BigInteger.Abs(a.TargetLo - a.EnergyHi).CompareTo(BigInteger.Abs(b.TargetLo - b.EnergyHi));
            });
            HashSet<int> descartesNodes = new HashSet<int>();
            for (int i = 0; i < Math.Min(40, byGap.Count); i++) descartesNodes.Add(byGap[i].Node);
            for (int i = 0; i < rows.Count; i++) if (rows[i].Node % 10 == 0) descartesNodes.Add(rows[i].Node);

            int inertiaCount = 0, descartesCount = 0;
            for (int ri = 0; ri < rows.Count; ri++)
            {
                CsvRow r = rows[ri];
                BigInteger[,] W;
                BigInteger[] H;
                int L;
                BuildPencil(r.Edges, r.Boxes, out W, out H, out L);
                Require(r.Roots.Count == L, string.Format("root count node {0}", r.Node));
                HashSet<BigInteger> xs = new HashSet<BigInteger>();
                for (int j = 0; j < L; j++) { xs.Add(r.Roots[j]); xs.Add(r.Roots[j] + 1); }

                Dictionary<BigInteger, int> counts = new Dictionary<BigInteger, int>();
                BigInteger[,] A = new BigInteger[L, L];
                foreach (BigInteger x in xs)
                {
                    for (int i = 0; i < L; i++)
                        for (int j = 0; j < L; j++)
                            A[i, j] = (i == j) ? (W[i, j] - x * H[i]) : W[i, j];
                    counts[x] = PositiveInertia(A, L);
                    inertiaCount++;
                }

                if (descartesNodes.Contains(r.Node))
                {
                    int L2;
                    BigInteger[] P = ScaledCharPoly(r.Edges, r.Boxes, out L2);
                    Require(L2 == L, "charpoly order mismatch");
                    foreach (BigInteger x in xs)
                    {
                        int dc = RootsStrictlyAbove(P, x);
                        Require(dc == counts[x], string.Format("inertia vs Descartes mismatch at node {0}, x={1}", r.Node, x));
                        descartesCount++;
                    }
                }

                for (int j = 0; j < L; j++)
                {
                    BigInteger x = r.Roots[j];
                    Require(counts[x] > j && j >= counts[x + 1], string.Format("bracket failed node {0} root {1}", r.Node, j));
                }

                BigInteger elo = BigInteger.Zero;
                for (int j = 0; j < L; j++)
                {
                    BigInteger x = r.Roots[j];
                    BigInteger a = BigInteger.Abs(x), b = BigInteger.Abs(x + 1);
                    elo += a < b ? a : b;
                }
                BigInteger ehi = elo + L;
                Require(elo == r.EnergyLo && ehi == r.EnergyHi, string.Format("energy bounds node {0}", r.Node));

                bool anyVary = false;
                for (int bi = 0; bi < r.Boxes.Count; bi++) if (!r.Boxes[bi].IsSingleton) anyVary = true;
                int? exactN = null;
                if (!anyVary)
                {
                    int nv = r.Boxes.Count;
                    for (int bi = 0; bi < r.Boxes.Count; bi++) nv += 2 * r.Boxes[bi].Lo + r.Boxes[bi].U;
                    exactN = nv;
                }
                Rat tLoRat, tHiRat;
                BenchmarkBounds(L, exactN, out tLoRat, out tHiRat);
                Require(new Rat(r.TargetLo, T) <= tLoRat && tHiRat <= new Rat(r.TargetHi, T), string.Format("target enclosure node {0}", r.Node));

                if (r.Result == "pass")
                    Require(tLoRat - new Rat(ehi, T) > new Rat(1, 100000), string.Format("pass margin node {0}", r.Node));
                else
                    Require(tHiRat < new Rat(elo, T), string.Format("split justification node {0}", r.Node));
            }
            Require(inertiaCount == 10632, string.Format("expected 10632 inertia checks, got {0}", inertiaCount));
            Console.WriteLine(string.Format("4) Exact Sylvester inertia certified: {0} checks across all 461 nodes (0 failures).", inertiaCount));
            Console.WriteLine(string.Format("5) Independent Faddeev-LeVerrier + Descartes cross-check: {0} root counts across {1} nodes (0 failures).", descartesCount, descartesNodes.Count));
            Console.WriteLine("ALL CHECKS PASSED EXACTLY.");
        }
    }
}
