"""Exact calibrated MAX-CPA uniform first-price examples. No optimizer is used."""
from fractions import Fraction as F
from itertools import accumulate
from math import lcm

def mean(weights, values):
    assert len(weights) == len(values)
    return sum(a*b for a, b in zip(weights, values))

def build(Fs, a, b):
    """Input: cumulative weights, lowest price, second bidder's multiplier."""
    assert len(Fs) >= 2 and Fs[-1] == 1
    w = tuple(y-x for x,y in zip((0,*Fs), Fs))
    assert min(w) > 0 and 0 < a < 1
    p = tuple(1-(1-a)*Fs[0]/f for f in Fs)
    assert p[0] == a and p[-1] < b < 1
    assert Fs[0]*(1-a/p[-1]) > 1-p[-1]/b
    h = w[-1]*p[-1]
    mid = mean(w[1:-1],p[1:-1])
    l = b - (1-b)*h/mid if mid else b
    assert l*p[1]/b > a
    B = (a, *(price/b for price in p[1:]))
    C = (a, *(l*price/b for price in p[1:-1]), p[-1])
    return w, ((F(1),)*len(w),B,C), (a,b,F(1))

def witness():
    return build([F(1,3), F(2,3), F(1)],F(1,7),F(3,4))

def collapse(n):
    assert n >= 4
    r = F(1,n)
    return build([1-r,1-r**3,F(1)],r**3,2*r)

def sharp(k, denominator):
    t = F(k-1,k)
    e = F(1,denominator)
    return build([t**i for i in reversed(range(k))],e**2,1-e)

def outcomes(w, V, x):
    m = len(w)
    assert all(z >= 0 for z in x)
    assert all(0 < v <= 1 for row in V for v in row)
    assert all(len(row)==m for row in V)
    assert len(V)==len(x)==3 and sum(w)==1
    P = [[x[i]*V[i][j] for j in range(m)] for i in range(3)]
    winners = tuple(max(range(3), key=lambda i:P[i][j]) for j in range(m))
    rev = sum(w[j]*P[i][j] for j,i in enumerate(winners))
    wel = sum(w[j]*V[i][j] for j,i in enumerate(winners))
    # At multiplier y the bidder's surplus equals (1-y) times awarded mass.
    # Including every tie is an upper bound for y in [0,1]; right limits
    # realize its supremum. At y>1 utility is nonpositive.
    for i,row in enumerate(V):
        u = (1-x[i])*sum(w[j]*row[j] for j in range(m) if winners[j]==i)
        assert u >= 0
        th = [max(P[k][j] for k in range(3) if k!=i)/row[j] for j in range(m)]
        for y in set(th):
            upper = (1-y)*sum(w[j]*row[j] for j,t in enumerate(th) if t<=y)
            assert upper <= u, (i,y,upper,u)
    return winners, rev, wel

def check(item):
    w,V,x=item
    W=tuple((mean(w,row),) for row in V)
    mu=(W[1][0],F(1),F(1))
    outB,RB,WB=outcomes((F(1),),W,mu)
    outA,RA,WA=outcomes(w,V,x)
    assert outB==(0,) and outA==(0,)+(1,)*(len(w)-1)
    assert 0<RA<RB<=WB==1 and 0<WA<WB
    return RB,RA,WA

if __name__=='__main__':
    w,V,x=witness()
    users=lcm(*(v.denominator for v in w))
    assert users==3
    assert tuple(tuple(v*21 for v in row) for row in V)==((21,21,21),(3,16,20),(3,7,15))
    assert check(witness())==(F(13,21),F(10,21),F(19,21))
    print("Three users: Rcoarse(min), Rfine, Wfine =", *(str(y) for y in check(witness())))
    for n in (*range(4,107),10**6,10**15):
        RB,RA,WA=check(collapse(n))
        assert RA/RB < F(9,2*n)
    print("Revenue-collapse family: 105 exact cases")
    count=0
    for k in range(2,25):
        t=F(k-1,k)
        c=1-t**k
        for den in (64,1024,10**6):
            RB,RA,WA=check(sharp(k,den))
            assert c<WA<c+F(2,den)
            count+=1
    print("Sharp welfare sequence:",count,"exact cases")
