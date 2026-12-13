"""Exhaust all real multipliers by rational polyhedra, no structural lemmas.

An inequality is (x,y,z,c,s): x*a+y*b+z*d+c >=0, strict if s=1.
For each winner word we enumerate piecewise-linear best-response regions,
then project exactly with real Fourier--Motzkin including strict facets.
No upper bound on multipliers, even those of losing bidders.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd, lcm
from model import witness, collapse, sharp, mean, check

I=range(3)
def row(constant=0,terms=(),strict=False):
    co=[Q(0),Q(0),Q(0),Q(constant)]
    for i,c in terms:
        co[i]+=c
    den=lcm(*(t.denominator for t in co))
    z=tuple(int(t*den) for t in co)
    g=gcd(*z) or 1
    return tuple(x//g for x in z)+(int(strict),)

def possible(rows):
    """Projection over reals; a missing one-sided bound is harmless."""
    rows=set(rows)
    while rows:
        zero=[r for r in rows if not any(r[:-2])]
        if any(r[-2]<0 or (r[-2]==0 and r[-1]) for r in zero):
            return False
        rows.difference_update(zero)
        if not rows:break
        ix=min(range(len(next(iter(rows)))-2),
               key=lambda j:sum(r[j]>0 for r in rows)*sum(r[j]<0 for r in rows))
        plus,minus,free=[],[],set()
        for r in rows:
            n=r[ix]
            stripped=r[:ix]+r[ix+1:]
            if n==0:free.add(stripped)
            elif n>0:plus.append((n,stripped))
            else:minus.append((-n,stripped))
        for u,L in plus:
            for v,R in minus:
                z=tuple(v*x+u*y for x,y in zip(L[:-1],R[:-1]))
                g=gcd(*z) or 1
                free.add(tuple(x//g for x in z)+(L[-1] | R[-1],))
        rows=free
    return True

def winner_rows(V,owners):
    rows=[row(terms=[(i,1)]) for i in I]
    for j,i in enumerate(owners):
        for k in I:
            if k!=i:
                rows.append(row(terms=[(i,V[i][j]),(k,-V[k][j])],strict=k<i))
    return rows

def cells(V,w,i,owners):
    """For any nonempty subset S the maximal rival-bid/value threshold
    is max(A*x_j,B*x_k). A bidder can secure S by bidding just above that
    threshold. Its profit bound is necessary and sufficient across all S.
    All maxima with the same two rivals switch along just one ratio.
    """
    j,k=(z for z in I if z!=i)
    U=sum(w[y]*V[i][y] for y,t in enumerate(owners) if t==i)
    data=[]
    for r in range(1,len(w)+1):
        for S in combinations(range(len(w)),r):
            T=sum(w[y]*V[i][y] for y in S)
            A=max(V[j][y]/V[i][y] for y in S)
            B=max(V[k][y]/V[i][y] for y in S)
            data.append((A,B,T))
    slopes=sorted(set(B/A for A,B,_ in data))
    for t in range(len(slopes)+1):
        lo=slopes[t-1] if t>0 else Q(0)
        extra=[row(U,[(i,-U)]),row(terms=[(j,1),(k,-lo)])]
        if t<len(slopes):
            extra.append(row(terms=[(k,slopes[t]),(j,-1)]))
        for A,B,T in data:
            opp=(j,T*A) if B/A<=lo else (k,T*B)
            extra.append(row(U-T,[(i,-U),opp]))
        yield extra

def exact(w,V,expected,mu=None,reserve=None):
    survivors=0; inspected=0; exceptions=0
    for owners in product(I,repeat=len(w)):
        rows=winner_rows(V,owners)
        inspected+=1
        if not possible(rows):continue
        parts=[rows]
        for i in I:
            split=[]
            for add in cells(V,w,i,owners):
                for part in parts:
                    inspected+=1
                    if possible(part+add):
                        split.append(part+add)
            parts=split
            if not parts:break
        for part in parts:
            survivors+=1
            assert owners==expected,owners
            if mu is not None:
                for i in I:
                    for sign in (1,-1):
                        violations=row(-mu[i]*sign,[(i,sign)],True)
                        assert not possible(part+[violations]),(owners,i,sign)
                        exceptions+=1
            if reserve is not None:
                # Here there is one coarse cluster and V[0][0]=1.
                assert len(w)==1 and V[0][0]==1 and owners==(0,)
                assert not possible(part+[row(reserve,[(0,-1)],True)])
                exceptions+=1
    assert survivors>0
    return inspected, survivors, exceptions

def replay(item):
    w,V,x=item
    B,R,W=check(item)
    Z=tuple((mean(w,r),) for r in V)
    p=exact((Q(1),),Z,(0,),reserve=B)
    q=exact(w,V,(0,)+(1,)*(len(w)-1),mu=x if len(w)>=3 else None)
    return tuple(a+b for a,b in zip(p,q))

if __name__=="__main__":
    assert possible([row(terms=[(1,1)],strict=True),row(1,[(1,-1)])])
    assert not possible([row(terms=[(1,1)],strict=True),row(0,[(1,-1)])])
    cases=[witness(),collapse(4),collapse(73),sharp(2,64),sharp(3,64),sharp(4,64)]
    ans=[replay(item) for item in cases]
    print("Exact all-profile projection: cases, polyhedra tested, feasible cells, excluded failures =",
          len(cases),*(sum(z) for z in zip(*ans)))
    print("Three-user example:",ans[0])
