"""Breakpoints and geometric-equality data, all arithmetic rational."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def product_test(f, K):
    d=len(f)
    assert 1<=d<=K and f[-1]==1
    delta=tuple(y-x for x,y in zip([0,*f],f))
    assert min(delta)>0
    def g(u):
        return u+sum(df*max(0,1-u/x) for df,x in zip(delta,f))
    t=F(K-1,K)
    assert g(0)==1
    fx=0; gy=1
    for l,fy in enumerate(f,1):
        factors=[f[i-1]/f[i] for i in range(l,d)]
        factors.extend([F(1)]*(K-1-len(factors)))
        factors.append(sum(1-z for z in factors))
        assert len(factors)==K and min(factors)>=0 and sum(factors)==K-1
        gz=g(fy)
        assert 1-gz==prod(factors)<=t**K
        assert g((fx+fy)/2)==(gy+gz)/2
        fx,gy=fy,gz
    return d

if __name__=='__main__':
    bp=0; partitions=0
    for n in range(1,10):
        for d in range(1,n+1):
            for chain in combinations(range(1,n),d-1):
                f=[F(j,n) for j in (*chain,n)]
                for K in (d,d+2):
                    bp+=product_test(f,K);partitions+=1
    for K in range(2,32):
        t=F(K-1,K)
        f=[t**i for i in reversed(range(K))]
        bp+=product_test(f,K)
        assert f[0] * sum(1-f[j-1]/f[j] for j in range(1,K))==t**K
    print("Weighted breakpoint tests:",partitions,"partitions,",bp,"breakpoints, 30 geometric equalities")
