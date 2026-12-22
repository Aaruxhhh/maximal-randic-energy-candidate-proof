"""Second check of cases.csv, independent of verify.py. Python 3.10+.
Uses congruence and exact inertia, not characteristic polynomials.
Also certifies the numerical constants in the analytic reduction.
"""
from ast import literal_eval
import csv
from fractions import Fraction as Q
from math import gcd, isqrt, lcm
from pathlib import Path

T = 2**28
P = 10**15

def check(ok, detail):
    if not ok:
        raise ValueError(detail)

def low(x):
    x=Q(x)
    return Q(isqrt((x.numerator*P*P)//x.denominator),P)

def high(x):
    return low(x)+Q(1,P)

def schema(rows):
    """Validate types before using interval partitions or integer root counts."""
    keys='node shape edges intervals result energy_lo energy_hi target_lo target_hi root_lower_endpoints'.split()
    check(len(rows)==461,'node count')
    for i,r in enumerate(rows,1):
        check(list(r)==keys and str(i)==r['node'],'column or index')
        E,B,R=map(literal_eval,[r[k] for k in (keys[2],keys[3],keys[-1])])
        check(all(type(x) is list for x in (E,B,R)), 'list')
        n=len(B)
        check(2<=n<=9 and all(type(x) is int for x in R),'size or integer bracket')
        for e in E:
            check(type(e) is tuple and len(e)==2 and e[0]!=e[1] and
                  all(type(v) is int and 0<=v<n for v in e),'edge')
        check(len({tuple(sorted(e)) for e in E})==len(E),'parallel edge')
        branches=sum(sum(v in e for e in E)==3 for v in range(n))
        names={(0,0):'cycle',(-1,0):'path',(0,1):'cycle-tail',(-1,1):'three arms'}
        check(names.get((len(E)-n,branches))==r['shape'],'shape mismatch')
        for t in B:
            check(type(t) is tuple and len(t)==3,'interval type')
            a,b,u=t
            check(type(a) is int and a>=0 and (b is None or (type(b) is int and b>=a))
                  and type(u) is int and u in (0,1),'interval domain')
        check(r['result'] in ('pass','split'),'unknown result')
        el,eh,tl,th=(int(r[k]) for k in keys[5:9])
        check(0<=el<=eh and 0<=tl<=th,'inverted or negative bounds')
        check(eh<tl if r['result']=='pass' else th<el,'reported comparison')
    done=[r for r in rows if r['result']=='pass']
    check(len(done)==278 and sum('None' in r['intervals'] for r in done)==149,'box counts')
    min_gap=min(int(r['target_lo'])-int(r['energy_hi']) for r in done)
    tied=[r['node'] for r in done if int(r['target_lo'])-int(r['energy_hi'])==min_gap]
    check((min_gap,tied)==(3988,['40','81']),'tightest bound')

def check_rounding(r,L,n):
    """Check reported bounds as well as the independent enclosure in benchmark."""
    def floorroot(v):
        t=isqrt(T*T*v.numerator//v.denominator)
        check(t*t<=T*T*v<(t+1)**2,'sqrt bracket')
        return t
    m=L-(3 if L%2 else 6)
    check(m>=0,'negative radical coefficient')
    lo=2*T+m*floorroot(Q(1,2))
    hi=lo+m
    if L%2==0:
        if n is None:
            lo+=2*T
            hi+=2*T
        else:
            h=n//2-1
            v=Q(1,(h+2)**2//4)
            b=floorroot(v)
            lo+=floorroot(4-2*h*v+Q(4*b,T))
            hi+=1+floorroot(4-2*h*v+Q(4*b+4,T))
    check((lo,hi)==(int(r['target_lo']),int(r['target_hi'])),'target rounding')

def constants():
    # Bound g at each endpoint using r=c^2 and round in the adverse direction.
    for k,m,limit in [(1,1,40),(1,2,900),(2,1,1300)]:
        X=3-Q(limit,10000)
        rmax=Q(2*k,(k+m)**2)
        check(-low(Q(k,2))-X/4+Q(3,4)*high(rmax)<0,('concavity',k,m))
        for r in (Q(0), rmax):
            c=high(r)
            z=(X-c)/2
            check(z>=1 and ((X*X-r)/4-2+low(k*r/2))*z>c+Q(1,1000), (k,m,r))
    check(low(2)-high(Q(2,3))/2>1,'z at k>=3')
    check((low(Q(3,2))-high(Q(2,3))/4)*(low(2)-high(Q(2,3))/2)>1,'k>=3')
    check(Q(1715,10000)<3-2*high(2)<3-2*low(2)<Q(1716,10000),'delta')
    # u=1: d=3,...,8.  The three permitted types are keyed by (k,m).
    for d in range(3,9):
        for k in range(1,d):
            m=d-1-k
            b=Q(2,d)
            value=4-2*high(1+Q(m,d)+b+2*high(b))-k/(2*d*d*low(b))
            need={(1,1):1100,(1,2):2500,(2,0):2200}.get((k,m),3432)
            check(value>Q(need,10000), (d,k))
    check(4-2*high(2)-(2+1/(2*low(2)))/3>Q(3432,10000),'u=1 large')
    check(5-2*high(2)-(2*high(2)+Q(1,4))/low(3)>Q(3432,10000),'u=2')
    check(6-2*high(2)-2-Q(1,6)>Q(3432,10000),'u>=3')
    # Single core vertex with one direct leaf, n=2d.
    for d in range(3,6):
        check(2+high(Q(2,d))<benchmark(4,2*d)[0],('single',d))
        check(4-2*high(2)-2/low(d)>Q([16,171,277][d-3],1000),'single deficit')
        check(4-low(2)*benchmark(4,2*d)[0]<Q([10,128,191][d-3],1000),'even deficit')
    check(4-2*high(2)-2/low(6)>Q(3432,10000),'single large')

def benchmark(L,n):
    # Return a rational enclosure in ordinary energy units.
    v=Q(1,2)
    if L%2:
        return (2+(L-3)*low(v),2+(L-3)*high(v))
    lo,hi=sorted([2+(L-6)*low(v),2+(L-6)*high(v)])
    if n is None:
        return lo+2,hi+2
    p=(n-2)//4
    q=n//2-1-p
    a,b=Q(1,p+1),Q(1,q+1)
    return (lo+low(4-2*a-2*b+4*a*b+4*low(a*b)),
            hi+high(4-2*a-2*b+4*a*b+4*high(a*b)))

def inertia(A):
    """Positive eigenvalue count. Schur complements scaled by positive integers."""
    ans=0
    while A:
        n=len(A)
        j=next((i for i in range(n) if A[i][i]),None)
        if j is None:
            # Produce a nonzero diagonal by adding a basis vector to another.
            pair=next(((i,j) for i in range(n) for j in range(i) if A[i][j]),None)
            if pair is None:
                break
            i,j=pair
            A[j]=[x+y for x,y in zip(A[j],A[i])]
            for row in A:
                row[j]+=row[i]
        A[j],A[-1]=A[-1],A[j]
        for row in A:
            row[j],row[-1]=row[-1],row[j]
        v=A.pop()
        t=v.pop()
        ans+=int(t>0)
        sign=1 if t>0 else -1
        A=[[abs(t)*x-sign*y*z for x,z in zip(row,v)] for row,y in zip(A,v)]
        g=gcd(*(x for row in A for x in row))
        if g>1:
            A=[[x//g for x in row] for row in A]
    return ans

def pencil(E,B):
    # H is positive diagonal, W symmetric.  Comparison matrix = H^(-1/2) W H^(-1/2).
    s=len(B)
    H=[a+u+sum(i in e for e in E) for i,(a,b,u) in enumerate(B)]
    w=[(i,j,1) for i,j in E]
    for i,(a,b,u) in enumerate(B):
        d=H[i]
        j=len(H)
        v=1 if b==0 else d if b is None else Q(d*b,d-a+b)
        if b!=0:
            w.append((i,j,v))
        H.extend([2*v,v])
        w.append((j,j+1,v))
        if u:
            check(u==1,'leaf')
            w.append((i,len(H),1))
            H.append(1)
    mult=lcm(*(v.denominator for v in H))
    # W may have denominators divided out of 2v, but v itself also occurs in H.
    W=[[0]*len(H) for _ in H]
    for i,j,v in w:
        check(mult%v.denominator==0,'denominator')
        W[i][j]=W[j][i]=T*int(mult*v)
    return W,[int(mult*v) for v in H]

def check_row(r):
    E,B,roots=(literal_eval(r[col]) for col in ('edges','intervals','root_lower_endpoints'))
    W,H=pencil(E,B)
    L=len(H)
    check(len(roots)==L,'root count')
    counts={}
    for x in set(roots) | {v+1 for v in roots}:
        A=[r[:] for r in W]
        for i in range(L):
            A[i][i]-=x*H[i]
        counts[x]=inertia(A)
    for j,x in enumerate(roots):
        check(counts[x]>j>=counts[x+1],('bracket',r['node'],j))
    elo=sum(abs(2*x+1)-1 for x in roots)//2
    ehi=elo+L
    check((elo,ehi)==(int(r['energy_lo']),int(r['energy_hi'])),'energy')
    n=None if any(a!=b for a,b,u in B) else len(B)+sum(2*a+u for a,b,u in B)
    check_rounding(r,L,n)
    lo,hi=benchmark(L,n)
    check(int(r['target_lo'])<=lo*T and hi*T<=int(r['target_hi']),'target')
    if r['result']=='pass':
        check(lo-Q(ehi,T)>Q(1,100000),'margin')
    else:
        check(r['result']=='split' and hi*T<elo,'split')
    return len(counts)

def coverage(rows):
    # Independently list each shape and all surviving decorations.
    def skeletons(s):
        line=[(j-1,j) for j in range(1,s)]
        yield tuple(line)
        for h in range(3,s+1):
            yield tuple(line+[(h-1,0)])
        for c in range(1,s):
            for b in range(1,c+1):
                a=s-1-b-c
                if 1<=a<=b:
                    yield tuple((0 if j in (1,1+a,1+a+b) else j-1,j) for j in range(1,s))
    def starts(E,s):
        nbr=[{j for edge in E if i in edge for j in edge if j!=i} for i in range(s)]
        options={1:[(1,1,0,40),(2,None,0,900),(1,1,1,1100),(2,2,1,2500)],
                 2:[(0,0,0,0),(1,None,0,1300),(0,0,1,2200)],
                 3:[(0,None,0,1715)]}
        def walk(B,cost,cheap):
            if cost>=3432:
                return
            i=len(B)
            if i<s:
                for a,b,u,v in options[len(nbr[i])]:
                    yield from walk(B+((a,b,u),),cost+v,cheap|{i} if v<=40 else cheap)
                return
            if s==2 and sum(u for a,b,u in B)==0:
                return
            if s==3 and len(E)==3 and B==((0,0,0),)*3:
                return
            # Flood-fill the common-neighbor graph and count vertices minus components.
            gap=625*len(cheap)
            unseen=set(cheap)
            while unseen:
                gap-=625
                queue=[unseen.pop()]
                while queue:
                    j=queue.pop()
                    new={z for z in unseen if nbr[j]&nbr[z]}
                    unseen-=new
                    queue.extend(new)
            if cost+gap < (1716 if (s+sum(t[2] for t in B))%2 else 3432):
                yield B
        yield from walk((),0,set())
    nodes={(tuple(literal_eval(r['edges'])),tuple(literal_eval(r['intervals']))):r['result']
           for r in rows}
    check(len(nodes)==len(rows),'duplicate')
    def visit(E,B):
        if nodes.pop((E,B))=='pass':
            return
        # Verify that the two children cover the parent, irrespective of the split rule.
        candidates=[]
        for j,(a,b,u) in enumerate(B):
            if a==b:
                continue
            for e,C in nodes:
                if e!=E or C[:j]!=B[:j] or C[j+1:]!=B[j+1:]:
                    continue
                start,cut,t=C[j]
                if start==a and t==u and cut is not None and a<=cut and (b is None or cut<b):
                    D=C[:j]+((cut+1,b,u),)+C[j+1:]
                    if (E,D) in nodes:
                        candidates.append((C,D))
        check(len(candidates)==1,('partition',E,B))
        for C in candidates[0]:
            visit(E,C)
    total=0
    for s in range(2,10):
        for E in skeletons(s):
            for B in starts(E,s):
                total+=1
                visit(E,B)
    check(not nodes,'unvisited')
    return total

if __name__=='__main__':
    constants()
    print('Local inequalities checked.')
    with Path(__file__).with_name('cases.csv').open(encoding='utf-8') as f:
        rows=list(csv.DictReader(f))
    schema(rows)
    boxes=coverage(rows)
    check(boxes==95,'starting box count')
    print('Initial boxes independently covered:',boxes)
    steps=sum(map(check_row,rows))
    check(steps==10632,'inertia count')
    print('Exact inertia calculations:',steps)
    print('All',len(rows),'nodes checked.')
