"""Finite checks on the absolute row majorant. Requires numpy."""
import numpy as np
from itertools import combinations
for n in (2,3,4):
    R=2**n
    x=np.arange(1-2*R,2*R,dtype=np.int64)
    base=np.stack(np.meshgrid(x,x,x,indexing="ij"),axis=-1).reshape(-1,3)
    probes=[[R,0,0,0],[R,1,0,0],[R,R-1,1,0],[2*R-1,2*R-2,0,0]]
    data=np.zeros((len(probes),4))
    size=bad=0
    for i in x:
        L=np.column_stack((np.full(len(base),i),base))
        L=L[np.max(abs(L),axis=1)>=R]
        size+=len(L)
        bad+=np.count_nonzero(np.gcd.reduce(abs(L),axis=1)>n*n)
        ll=np.sum(L*L,axis=1)
        for j,k in enumerate(map(np.array,probes)):
            prod=ll*(k@k)
            D=prod-(L@k)**2
            assert np.array_equal(D,sum((k[a]*L[:,b]-k[b]*L[:,a])**2 for a,b in combinations(range(4),2)))
            nz=D>0
            s=np.sqrt(D[nz]/prod[nz])
            weight=np.minimum(1,(R*s)**-2)/(R**2*s)
            data[j]+=[np.sum(~nz),np.sum(D==1),np.sum(s<=1/R),weight.sum()/R]
    assert size==(4*R-1)**4-(2*R-1)**4
    print('R',R,'size',size,'removed',bad)
    for k,row in zip(probes,data):
        if np.gcd.reduce(k)<=n*n: assert row[0]<=4*n*n
        print(k,'parallel %d, Gram=1 %d, near(nonparallel) %d, row/R %.7f'%tuple(row))
