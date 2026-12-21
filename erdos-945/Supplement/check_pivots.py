"""Finite tests for isolated pivots, independent of the final constant check.

Rational polynomials implement the two-generator recursion. Separately count
the Toeplitz minors that attain the bound. These tests are not a proof of
the spectral inequality, its Witt-vector definitions, or any limit.
"""
from fractions import Fraction as Q
from math import comb
from itertools import permutations

def require(test):
    if not test:
        raise ArithmeticError("pivot identity failed")

def readings(order, exponent, x):
    # A polynomial (d,F) denotes q^d F(Y/q).
    A = (x/2, [Q(1)])
    B = (exponent-x/2, [Q(comb(exponent,i)) for i in range(exponent+1)])
    total = Q(0)
    for _ in range(order):
        if not A[1] or not A[1][0] or (B[1] and B[1][0] and B[0]<A[0]):
            A,B = B,A
        d,F = A
        f,G = B
        require(F and F[0])
        total += d
        c = G[0]/F[0] if G else Q(0)
        n = max(len(F),len(G))
        G = G + [Q(0)]*(n-len(G))
        F = F + [Q(0)]*(n-len(F))
        H = [g-c*t for g,t in zip(G,F)]
        require(H[0]==0)
        B = f-1,H[1:]
    return total

def binom(n,j):
    return comb(n,j) if 0<=j<=n else 0

def det(e,b,a):
    total=0
    for p in permutations(range(a)):
        inversions=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        v=(-1)**inversions
        for i,j in enumerate(p):
            v *= binom(e,b+i-j)
        total+=v
    return total

checked=0
for r in range(1,8):
    for e in range(11):
        for a in range(r+1):
            require(det(e,min(e,r-a),a)>0)
        for n in range(4*(r+e+1)+1):
            x=Q(n,4)
            expected=min((Q(r,2)-a)*x+a*max(0,e-r+a) for a in range(r+1))
            require(readings(r,e,x)==expected)
            if r==e:
                require(expected==r*x/2-sum(max(0,x-2*i-1) for i in range(r)))
            checked+=1
print("PASS",checked,"exact rational recursions, with attaining minors for all tested orders")
