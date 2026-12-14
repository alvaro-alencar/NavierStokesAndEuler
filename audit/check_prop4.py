"""Exact finite diagnostics for the separation lemma. Not a proof."""
from itertools import product
from fractions import Fraction as Q
def w(k):
    return 1+sum(map(abs,k))
def sub(k,l):
    return tuple(x-y for x,y in zip(k,l))
def phase(v,k):
    return sum(x*y for x,y in zip(v,k))
def check():
    tests=0
    for v in [(0,0),(1,0),(1,1),(5,7),(7,5),(13,21),(1,-17)]:
        for R in range(1,5):
            pts=[k for k in product(range(-2*R,2*R+1),repeat=2) if w(k)<=2*R]
            diffs={sub(k,l) for k,l in product(pts,repeat=2) if k!=l}
            c=min(w(d)*abs(phase(v,d)) for d in diffs)
            if v in [(0,0),(1,0),(1,1)]:
                assert c==0
            for k in pts:
                if k!=(0,0):
                    assert Q(c,2*R)<=abs(phase(v,k))
                for l in pts:
                    if l==k: continue
                    d=sub(k,l)
                    assert w(d)<=w(k)+w(l)-1
                    assert phase(v,d)==phase(v,k)-phase(v,l)
                    assert Q(c,4*R)<=abs(phase(v,d))
                    tests+=1
    print(tests,'ordered pairs checked on finite balls')
if __name__=='__main__': check()

def test_modes():
    count = 0
    for d in range(2, 6):
        v = tuple(3**j for j in range(d))
        for k in product(range(-1, 2), repeat=d):
            x = abs(phase(v, k))
            if not any(k):
                continue
            assert x > 0
            W = sum(map(abs, k))
            for p, s in [(1,0), (1,d-1), (2,2*(d-1)), (3,1)]:
                best = W**s * x**p
                for factor in [Q(1,7), Q(1), Q(9,2)]:
                    L = Q(W,x) * factor
                    cost = max(W,L*x)**(p+s)/L**p
                    assert best <= cost
                    if factor == 1:
                        assert best == cost
                        assert not best+1 <= cost
                    count += 1
    print(count, 'exact scale tests in dimensions 2 through 5')

if __name__ == '__main__':
    test_modes()

def test_uniform_family():
    pts = [k for k in product(range(-4,5),repeat=2) if any(k)]
    tests = 0
    for v in [(0,0),(1,1),(5,7),(13,21),(2,-3)]:
        b,k = min((w(k)*abs(phase(v,k)),k) for k in pts)
        for p in (1,2,3):
            for L in (Q(1,8),Q(1),Q(17,3),Q(400)):
                cost = min(max(w(j),L*abs(phase(v,j)))**(2*p) for j in pts)
                assert (b*L)**p <= cost
                tests += 1
            x = abs(phase(v,k))
            L = Q(w(k),x) if x else Q(w(k)**2+1)
            assert ((b+1)*L)**p > max(w(k),L*x)**(2*p)
            tests += 1
    print(tests, 'uniform lower bounds and sharpness diagnostics')

if __name__ == '__main__':
    test_uniform_family()
