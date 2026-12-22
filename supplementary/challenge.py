"""Alternative verification and direct counterexample tests. Python 3.10+, NumPy.
Uses no input from cases.csv, verify.py or audit.py. NumPy only proposes
witnesses. All decisions on energy use Python integers and exact square roots.
Usage: python challenge.py [broad|atlas|stress|all]."""
from math import isqrt
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import random
import sys
import numpy as np

B = 1 << 36
SQ = isqrt(2*B*B)

def require(b, msg):
    if not b:
        raise ValueError(msg)

def matrix(n, edges):
    # (i,j,p,q) represents the single edge of weight sqrt(p/q).
    a = [[0]*n for _ in range(n)]
    for i,j,p,q in edges:
        require(0<=i<n and 0<=j<n and i!=j and not a[i][j] and q>0 and p>=0,'edge')
        a[i][j]=a[j][i]=isqrt((p*B*B)//q)
    return a

def upper(a):
    """Integer upper bound on B^3 ||S||_* for floor(B*S) = a."""
    n = len(a)
    d,v = np.linalg.eigh(np.asarray(a,dtype=float))
    # The following bound is valid for arbitrary integer d,v.
    d = np.rint(d).astype(object).tolist()
    v = np.rint(B*v).astype(object).tolist()
    v = [list(map(int,row)) for row in v]
    d = list(map(int,d))
    ans = n*n*B**2  # floor rounding, entry by entry
    for i,row in enumerate(v):
        w = [x*c for x,c in zip(row,d)]
        ans += sum(abs(x*y) for x,y in zip(w,row))
        for j in range(i+1):
            err = abs(B*B*a[i][j]-sum(map(int.__mul__,w,v[j])))
            ans += (1 if i==j else 2)*err
    return ans

def graph_matrix(n,edges):
    d=Counter(x for e in edges for x in e)
    return matrix(n,[(i,j,2,d[i]*d[j]) for i,j in edges])

def center_edges(n):
    # Actual uncompressed sun or balanced double sun.
    h=1 if n%2 else 2
    return ([(0,1)] if h==2 else [])+[
        e for j in range((n-h)//2) for e in ((j%h,h+2*j),(h+2*j,h+2*j+1))]

@lru_cache(None)
def lower(n):
    """Lower bound on B^3 ||S||_* for the actual benchmark via a dual witness."""
    a = graph_matrix(n,center_edges(n))
    d,v = np.linalg.eigh(np.asarray(a,dtype=float))
    z = [list(map(int,row)) for row in np.rint(B*((v*np.sign(d))@v.T))]
    # Z Z^t row sums in absolute value bound the squared spectral norm.
    R = max(sum(abs(sum(x*y for x,y in zip(u,w))) for w in z) for u in z)
    C = isqrt(R)+1
    num = sum(x*y-abs(y) for row,w in zip(a,z) for x,y in zip(row,w))
    require(num>0,'dual witness')
    return (B**2*num)//C

def candidate_shapes():
    # Use a different labeling from the original programs.
    for s in range(2,10):
        yield s,[(i,i+1) for i in range(s-1)]
        for r in range(3,s+1):
            yield s,[(i,(i+1)%r) for i in range(r)]+[(0 if j==r else j-1,j) for j in range(r,s)]
        for u in range(1,s):
            for v in range(u,s):
                w=s-1-u-v
                if w>=v:
                    idx=iter(range(s-2,-1,-1))
                    E=[]
                    for length in (w,u,v):
                        i=s-1
                        for _ in range(length):
                            j=next(idx)
                            E.append((i,j))
                            i=j
                    yield s,E

def ranges(k):
    # Use ONLY the number of nonlight vertices outside the branch.
    # Include one-leaf types even when the cost table would discard them.
    # Each triple is (direct leaves, minimum arms, maximum arms).
    branch=[i for i,v in enumerate(k) if v==3]
    other=[i for i,v in enumerate(k) if v<=2]
    for p in range(2 if branch else 4):
        for dark in combinations(other,p):
            for bits in product((0,1),repeat=len(branch)+p):
                U=dict(zip(branch+list(dark),bits))
                out=[]
                for j,t in enumerate(k):
                    if j not in U:
                        out.append((0,2-t,2-t))
                    elif t==3:
                        out.append((U[j],0,None))
                    else:
                        out.append((U[j],3-t-U[j],None))
                yield tuple(out)

def envelope(E,k,box):
    # Keep scaled weights throughout. Omit a fictitious arm when b=0.
    d=[val+u+a for val,(u,a,b) in zip(k,box)]
    W=[(i,j,2,d[i]*d[j]) for i,j in E]
    L=len(k)
    for i,(u,a,b) in enumerate(box):
        if u:
            W.append((i,L,2,d[i]))
            L+=1
        if b!=0:
            W.append((i,L,1,1) if b is None else (i,L,b,k[i]+u+b))
            W.append((L,L+1,1,1))
            L+=2
    return matrix(L,W)

def broad():
    counts=Counter()
    for s,E in candidate_shapes():
        k=[sum(i in e for e in E) for i in range(s)]
        for box in ranges(k):
            if s==2 and all(u==0 for u,a,b in box):
                continue
            if s==3 and len(E)==3 and all(u==b==0 for u,a,b in box):
                continue
            counts['start']+=1
            stack=[box]
            while stack:
                X=stack.pop()
                counts['tested']+=1
                require(counts['tested']<300000,'safety stop')
                a=envelope(E,k,X)
                L=len(a)
                ub=upper(a)
                goal=B*B*(B*L-(3*B-2*SQ)*(1 if L%2 else 2))
                if ub<goal:
                    counts['universal']+=1
                    continue
                # Pick the smallest lower endpoint and split off one value.
                ids=[i for i,(_,lo,hi) in enumerate(X) if lo!=hi]
                if ids:
                    i=min(ids,key=lambda j:X[j][1])
                    u,l,h=X[i]
                    require(l<160,('interval too wide',E,X))
                    for part in [(u,l,l),(u,l+1,h)]:
                        stack.append(X[:i]+(part,)+X[i+1:])
                    counts['split']+=1
                else:
                    n=s+sum(2*m+u for u,m,_ in X)
                    require(ub<lower(n)+(L-n)*B**3,('possible counterexample',E,X))
                    counts['dual']+=1
    print('Broad check:',dict(counts),flush=True)

def direct(n,edges):
    import networkx as nx
    # Full graph, no compression, interval comparison or determinant integral.
    if upper(graph_matrix(n,edges))<lower(n):
        return 0
    G=nx.Graph(edges)
    if nx.is_isomorphic(G,nx.Graph(center_edges(n))):
        return 1
    if n==3 and len(edges)==3:
        return 2
    raise ArithmeticError(('possible counterexample',n,edges))

def atlas():
    import networkx as nx
    stats=Counter()
    def record(n,E):
        require(all(i!=j and 0<=i<n and 0<=j<n for i,j in E),'label')
        stats[n,direct(n,E)]+=1
    # Every connected graph with at least two vertices has a noncut vertex.
    for graph in nx.graph_atlas_g():
        n=len(graph)
        if n<2 or not nx.is_connected(graph):
            continue
        E=list(nx.convert_node_labels_to_integers(graph).edges())
        record(n,E)
        if n==7:
            for subset in range(1,128):
                record(8,E+[(i,7) for i in range(7) if subset&(1<<i)])
    for i,N in enumerate([1,2,6,21,112,853,853*127],2):
        require(sum(stats[i,j] for j in range(3))==N,'atlas size')
        print('Order',i,'strict / benchmark / triangle:',*[stats[i,j] for j in range(3)])

def stress():
    import networkx as nx
    stats=Counter()
    for n in range(9,16):
        for g in nx.nonisomorphic_trees(n):
            stats['tree',direct(n,list(g.edges()))]+=1
    # Attack long cores, cliques, pendant triangles, multiple high-degree
    # vertices and almost balanced double suns perturbed by a new edge.
    random.seed(484950)
    for k in range(2,17):
        for mode in ('path','cycle','clique','two triangles','star','random'):
            if mode=='two triangles' and k<6:
                continue
            for _ in range(12):
                if mode=='star':
                    g=nx.star_graph(k-1)
                elif mode=='clique':
                    g=nx.complete_graph(k)
                elif mode=='cycle':
                    g=nx.cycle_graph(k)
                elif mode=='random':
                    g=nx.random_labeled_tree(k,seed=random.randrange(10**9))
                    for j in range(k//2):
                        g.add_edge(*random.sample(range(k),2))
                else:
                    g=nx.path_graph(k)
                    if mode=='two triangles':
                        g.add_edges_from([(0,2),(k-3,k-1)])
                for j in range(k):
                    if random.randrange(4)==0:
                        g.add_edge(j,len(g))
                    for a in range(random.choice([0,0,0,1,1,2,4])):
                        t=len(g)
                        g.add_edges_from([(j,t),(t,t+1)])
                stats['decorated',direct(len(g),list(g.edges()))]+=1
    for n in range(6,64,2):
        G=nx.Graph(center_edges(n))
        for _ in range(12):
            H=G.copy()
            H.add_edge(*random.choice(list(nx.non_edges(G))))
            stats['extra edge',direct(n,list(H.edges()))]+=1
        if n>=10:
            H=G.copy()
            # Length-two arms transferred from the smaller or equal half.
            H.remove_edge(1,4)
            H.add_edge(0,4)
            stats['unbalanced',direct(n,list(H.edges()))]+=1
    print('Stress checks by family and outcome (0 strict, 1 benchmark, 2 K3):',dict(stats))

if __name__=='__main__':
    what=sys.argv[1] if len(sys.argv)>1 else 'all'
    require(what in ('broad','atlas','stress','all'),'unknown mode')
    for test in (broad,atlas,stress):
        if what in (test.__name__,'all'):
            test()
