"""Rigorous rational enclosures for the constants in the divisor-count paper.
Run with Python 3.9+. No third-party dependencies and no floating-point tests.
"""
from fractions import Fraction as Q
from math import isqrt

def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")

S = 10**10
N = 4096
M = 256
lam = Q(29,40)
def floor_scaled(q):
    return q.numerator*S//q.denominator
def ceil_scaled(q):
    return -floor_scaled(-q)
def inverse_root(q, r):
    # floor(S * q^(-1/(2r))) by exact repeated square roots.
    v = S**(2*r)*q.denominator//q.numerator
    for _ in range((2*r).bit_length()-1):
        v = isqrt(v)
    require(v**(2*r)*q <= S**(2*r) < (v+1)**(2*r)*q)
    return v
def weight(t, r, y, d, upper):
    k = inverse_root(y+t*t/y,r)
    q = 2*d*Q(k+int(upper),S)-d*d
    return ceil_scaled(q) if upper else floor_scaled(q)
def phi(t):
    return Q(281,100)-Q(121,25)*t*t+4*t**4

ps = [n for n in range(2,101) if all(n%j for j in range(2,isqrt(n)+1))]
s = Q(9902,10000)
c0 = Q(4225,100000)
require(1-sum(Q(p-1,p**7)+Q(1,p**10) for p in ps)-Q(2,5*100**5)>s)
require(sum(Q(p-1,p**5)+Q(p-1,p**10) for p in ps)+Q(2,3*100**3)<c0)
print("PASS  Small prime sums")
intervals=[]
Vsum=0
for i in range(N):
    l, h = Q(i,2*N), Q(i+1,2*N)
    U = weight(h,2,Q(3,10),Q(11,10),False)
    V = weight(h,4,Q(1,4),Q(27,25),False)
    Vsum += weight(l,4,Q(1,4),Q(27,25),True)
    P = ceil_scaled(phi(l))
    require(U>0 and V>0 and 3*29*V>=40*P and 3*U>=P)
    intervals.append((U,V,P))
avgV = Q(Vsum,N*S)
avgphi = Q(281,100)-Q(121,25*12)+Q(4,80)
D = s*avgphi-lam*c0*avgV
require(D>Q(23962,10000))
print("PASS  D >",float(Q(23962,10000)))
J = 0
for c in range(3):
    lines = [(u,40*M*p-29*M*c*v) for u,v,p in intervals]
    # Convex maximum of affine functions, bounded by its secants.
    values = [max(0,max(b-40*i*u for u,b in lines)) for i in range(3*M+1)]
    require(values[-1]==0)
    J += Q(2*sum(values)-values[0]-values[-1], 80*M*M*S)
root = Q(isqrt(105*S*S),S)
A = Q(8,5)+12*lam/root+Q(3,7)*J
require(A<Q(40506,10000))
print("PASS  A <",float(Q(40506,10000)))
require(Q(40506,23962)**4 < Q(1007,500)**3)
print("PASS  (40506/23962)^4 < (1007/500)^3")
print("Rounded upper estimates on a grid of 1/10^8")
for name,q in [('integral of V',avgV),('sum of integrals',J),('A',A),('negative D',-D)]:
    print(name, -((-q)*10**8//1), '/ 100000000')

require(D>Q(239622950,10**8))
require(A<Q(405056800,10**8))
require(J<Q(373691484,10**8))
require(avgV<Q(118708268,10**8))
require(D/Q(281,100)>Q(852,1000))
require((Q(8,5)+Q(3,7)*J)/D<Q(13361,10000))
require(12*lam/(root*D)<Q(3544,10000))
# sqrt(2) < 1.415 and 4^(3/4) > 2.828
require(Q(1415,1000)**2>2 and Q(2828,1000)**4<4**3)
require(Q(852,1000)*(1-(Q(13361,10000)*Q(1415,1000)+Q(3544,10000))/Q(2828,1000))>Q(17,100))
print("PASS  deletion bound and 17 percent example")
