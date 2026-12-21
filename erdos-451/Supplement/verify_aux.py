"""Small rational calculations for the agreement proof and its analytic tails."""
from fractions import Fraction as Q
from math import factorial

def check(ok):
    if not ok:
        raise ArithmeticError("inequality fails")

def arctan(q,n):
    return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))

def exp_lower(q,n=20):
    return sum(q**i/factorial(i) for i in range(n+1))

# Alternating sums and Machin's identity.
check(16*arctan(5,12)-4*arctan(239,5)>Q(3141592653589,10**12))
check(16*arctan(5,13)-4*arctan(239,4)<Q(3141592653590,10**12))
print("PASS pi enclosure")
check(exp_lower(Q(451*6,1000))>Q(6**6,5**5))
check(exp_lower(Q(694,1000))>2)
print("PASS entropy of (1/6,5/6) and log 2")

# Read the exact rational density parameters used by the integer checker.
from pathlib import Path
import re
source=Path(__file__).with_name("verify451.cpp").read_text()
bands=[tuple(map(int,row)) for row in re.findall(r"^    \{(\d+),(-?\d+),(\d+)\}, // (\d+)$",source,re.M)]
check([row[3] for row in bands]==list(range(2,100)))
upper=Q(1)
for i in range(20,1000):
    m,n,b,_=bands[i//10-2]
    check(0<=m<=100 and 0<b<96 and 100-m-n>0 and (100-m-n)*b+100*n>0)
    C=1+Q(49*m-n,100)+Q(abs(n),b)
    upper*=1+4*C*Q(1000+i,i)
check(upper<exp_lower(Q(47,10),25)**1000)
check(Q(98,100)*Q(5,6)-(Q(5,6)*Q(47,10)+Q(451,1000)*Q(98,100))/11>Q(4002,10000))
check(Q(98,100)-2*Q(694,1000)/4>Q(465,1000))
print("PASS all 98 densities and both unbounded parameter ranges")
