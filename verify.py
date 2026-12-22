"""Finite part of the Randić-energy proof. Python 3.10+, standard library only."""
from itertools import product
from math import isqrt
from collections import Counter
from fractions import Fraction as F
from math import lcm
import csv
from pathlib import Path

T = 1 << 28

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)

# Core edges; all vertex indices are zero based.
def shapes():
    for s in range(2, 10):
        path = [(j, j+1) for j in range(s-1)]
        yield "path", s, path
        if s >= 3:
            yield "cycle", s, path + [(s-1, 0)]
        for a in range(3, s):
            yield "cycle-tail", s, path + [(a-1, 0)]
        for a in range(1, s):
            for b in range(a, s):
                c = s-1-a-b
                if c >= b:
                    edges = []
                    j = 1
                    for length in (a,b,c):
                        edges.append((0,j))
                        edges.extend((i,i+1) for i in range(j,j+length-1))
                        j += length
                    yield "three arms", s, edges

# (minimum m, maximum m or None, u, lower cost in units of 1/10000, cheap)
types = {
  1: [(1,1,0,40,True), (2,None,0,900,False),
      (1,1,1,1100,False), (2,2,1,2500,False)],
  2: [(0,0,0,0,True), (1,None,0,1300,False), (0,0,1,2200,False)],
  3: [(0,None,0,1715,False)]
}

def boxes():
    for name,s,edges in shapes():
        adj = [set() for i in range(s)]
        for i,j in edges:
            adj[i].add(j)
            adj[j].add(i)
        k = list(map(len,adj))
        for B in product(*(types[d] for d in k)):
            cost = sum(t[3] for t in B)
            bound = 1716 if (s+sum(t[2] for t in B))%2 else 3432
            if cost >= bound:
                continue
            if s==2 and all(t[2]==0 for t in B):
                continue  # double suns, proved analytically
            # Each edge in a spanning forest of the cheap common-neighbor graph
            # adds at least 625/10000 to the deficit.
            comp = list(range(s))
            for hood in adj:
                ids = [i for i in hood if B[i][4]]
                for j in ids[1:]:
                    a,b = comp[ids[0]],comp[j]
                    if a != b:
                        cost += 625
                        comp = [b if x==a else x for x in comp]
            if cost < bound:
                yield name,edges,k,[t[:3] for t in B]

def split(B):
    # Split the interval with largest variation in k-independent 1/(m+1).
    def width(t):
        a,b,_=t
        return F(1,a+1) - (0 if b is None else F(1,b+1))
    # Resolve width ties by the smaller lower endpoint, then the first index.
    i=max(range(len(B)), key=lambda j:(width(B[j]),-B[j][0]))
    m,M,u = B[i]
    if m==M:
        return
    cut = 2*m+1 if M is None else (m+M)//2
    for lo,hi in ((m,cut),(cut+1,M)):
        yield B[:i]+[(lo,hi,u)]+B[i+1:]


def charpoly(edges,k,B):
    """Integer polynomial with roots T times the eigenvalues of the
    unscaled comparison matrix. Use rational diagonal similarity."""
    s = len(k)
    L = 3*s + sum(u for a,b,u in B)
    d = [k[i]+a+u for i,(a,b,u) in enumerate(B)]
    arcs = [[] for i in range(L)]
    def pair(i,j,p,q):
        arcs[i].append((j,p))
        arcs[j].append((i,q))
    for i,j in edges:
        pair(i,j,F(1,d[i]),F(1,d[j]))
    leaf = 3*s
    for i,(a,b,u) in enumerate(B):
        pair(s+i,2*s+i,F(1,2),F(1))
        if b is None or b>0:
            pair(i,s+i,F(1) if b is None else F(b,k[i]+b+u),F(1,2))
        if u:
            require(u == 1, 'more than one direct leaf')
            pair(i,leaf,F(1,d[i]),F(1))
            leaf+=1
    Q = lcm(*(x.denominator for row in arcs for _,x in row))
    A = [[(j,x.numerator*(Q//x.denominator)) for j,x in row] for row in arcs]
    # Newton identities for the matrix multiplied by Q.
    P = [[int(i==j) for j in range(L)] for i in range(L)]
    coef,tr = [1],[0]
    for r in range(1,L+1):
        P = [[sum(w*P[j][h] for j,w in row) for h in range(L)] for row in A]
        tr.append(sum(P[j][j] for j in range(L)))
        v = -sum(tr[j]*coef[r-j] for j in range(1,r+1))
        require(v % r == 0, 'Newton identity')
        coef.append(v//r)
    # T^L det((Q*x/T) I - A)
    return [c*Q**(L-j)*T**j for j,c in enumerate(coef)]

def above(P,x):
    """Descartes variations of P(X+x) in descending powers."""
    b = P.copy()
    for end in range(len(b),1,-1):
        for j in range(1,end):
            b[j] += x*b[j-1]
    sign, count = 1,0
    for v in b:
        if v*sign < 0:
            sign = -sign
            count += 1
    return count

def energy(P):
    L = len(P)-1
    cache = {}
    lows = []
    for j in range(L):           # j-th largest root, starting at j=0
        lo,hi = -L*T-1,L*T+1
        while hi-lo>1:
            x = (lo+hi)//2
            if x not in cache:
                cache[x] = above(P,x)
            if cache[x]>j:
                lo = x
            else:
                hi = x
        lows.append(lo)
    # Each scaled root is in (x,x+1]. Adjacent integers cannot straddle zero.
    return (sum(min(abs(x),abs(x+1)) for x in lows),
            sum(max(abs(x),abs(x+1)) for x in lows),lows)

def root(x):
    return isqrt((T*T*x.numerator)//x.denominator)

def target(s,B):
    """Bounds multiplied by T in ordinary (unscaled) energy units."""
    L = 3*s + sum(u for _,_,u in B)
    w = root(F(1,2))
    if L%2:
        return 2*T+(L-3)*w, 2*T+(L-3)*(w+1)
    lo,hi = 2*T+(L-6)*w, 2*T+(L-6)*(w+1)
    if any(a!=b for a,b,u in B):
        return lo+2*T,hi+2*T
    n = s + sum(2*a+u for a,b,u in B)
    p = (n-2)//4
    q = (n-2)//2-p
    v = F(1,(p+1)*(q+1))
    j = root(v)
    return (lo+root(4+4*F(j,T)-2*(p+q)*v),
            hi+root(4+4*F(j+1,T)-2*(p+q)*v)+1)

def verify():
    counts=Counter()
    rows=[]
    gaps=[]
    for name,edges,k,B in boxes():
        if name=='cycle' and len(k)==3 and all(b==0 and u==0 for a,b,u in B):
            continue  # K3, checked directly
        counts[name,'start']+=1
        stack=[B]
        while stack:
            C=stack.pop()
            a,b,roots=energy(charpoly(edges,k,C))
            l,h=target(len(k),C)
            if b<l:
                result='pass'
                gaps.append(l-b)
            else:
                require(a>h, ('increase precision',name,edges,C))
                children=list(split(C))
                require(len(children)==2, ('failed singleton',name,edges,C))
                stack.extend(children)
                result='split'
            counts[name,result]+=1
            rows.append((len(rows)+1,name,edges,C,result,a,b,l,h,roots))
    for name in ('path','cycle','three arms','cycle-tail'):
        print(name, *(counts[name,r] for r in ('start','split','pass')))
    print('Nodes:',len(rows),'  Smallest certified terminal gap:',min(gaps),'/',T)
    require(len(rows)==461 and len(gaps)==278, 'unexpected case counts')
    require(min(gaps)*100000>T,'gap <= 1/100000')
    return rows

if __name__=='__main__':
    rows=verify()
    with Path(__file__).with_name('cases.csv').open('w',newline='',encoding='utf-8') as f:
        w=csv.writer(f)
        w.writerow(['node','shape','edges','intervals','result','energy_lo','energy_hi',
                    'target_lo','target_hi','root_lower_endpoints'])
        w.writerows(rows)
