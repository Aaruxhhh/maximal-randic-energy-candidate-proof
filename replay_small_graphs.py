import numpy as np, itertools
for n in range(1,7):
 i,j=np.triu_indices(n,1)
 A=np.zeros((1<<len(i),n,n))
 A[:,i,j]=A[:,j,i]=(np.arange(len(A))[:,None]>>np.arange(len(i)))&1
 A=A[(np.linalg.matrix_power(A+np.eye(n),n)>0).all(axis=(1,2))]
 d=np.maximum(A.sum(-1),1)
 E=np.abs(np.linalg.eigvalsh(A/np.sqrt(d[:,:,None]*d[:,None,:]))).sum(-1)
 edges=[] if n%2 else [(0,1)]
 k=1 if n%2 else 2
 for t in range((n-k)//2):edges.extend([(t%k,k+2*t),(k+2*t,k+2*t+1)])
 def key(es):return tuple(sorted(tuple(sorted(e)) for e in es))
 expected={key([(p[x],p[y]) for x,y in edges]) for p in itertools.permutations(range(n))}
 if n==3:expected.add(key(zip(i,j)))
 winners={key(zip(*np.where(np.triu(a)))) for a in A[E>=E.max()-1e-10]}
 assert winners==expected
 print(n,len(A),len(winners),E.max())
