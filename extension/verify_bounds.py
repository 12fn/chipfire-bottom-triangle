#!/usr/bin/env python3
"""Sanity check of the proved bounds against the computed data in stats.out (exact integer arithmetic where the
Lean statement is an integer inequality). Not part of any proof."""
import re,math,sys
from math import isqrt,comb
bad=0
for line in open(sys.argv[1] if len(sys.argv)>1 else 'stats.out'):
    m=re.match(r'n=(\d+) N=(\d+) L=(\d+) J=(\d+) firstL=(\d+) lastL=(\d+)',line)
    n,N,L,J,f,s=map(int,m.groups())
    k=-(-n//3)
    c1 = N < 3*4**k                                   # Lean numRows_lt
    x0=max(1,round((2**n/(4*3**0.5))**(2/3)))
    c2 = all((N-2*x)**2*(3*x+1) <= 4**n for x in {1,2,x0,max(1,x0-1),x0+1,2*x0, max(1,N//2-1)} if N>=2*x)   # Lean numRows_sq
    c3 = N < 6/48**(1/3)*4**(n/3)+2                   # human corollary
    c4 = 2**n <= (N-1)*L                              # Lean chips_le
    c5 = (L-2)**2 <= 2*math.log(2)*(n-1)*(N-2)+1e-9   # human: L <= 2+sqrt(2 ln2 (n-1)(N-2))
    c6 = s+L==N+1 and J==L-1                          # Lean rectangle / conjecture_7_3
    c7 = N <= (n + comb(n,n//2) if n%2==0 else n + 1 + 2*(comb(n,n//2)//2))   # paper Prop. 6.5 (sanity)
    ok=all((c1,c2,c3,c4,c5,c6,c7)); bad+=not ok
    print(f"n={n:2d} N={N} L={L} N<3*4^ceil(n/3):{c1} sq-bound:{c2} N<1.651*4^(n/3)+2:{c3} 2^n<=(N-1)L:{c4} L-bound:{c5} s+L=N+1:{c6} | N/4^(n/3)={N/4**(n/3):.4f} best-x bound/N={(min(2*x+2**n/math.sqrt(3*x+1) for x in range(max(1,x0-2),x0+3)))/N:.4f} L/2^(n/3)={L/2**(n/3):.4f} (N-1)L/2^n={(N-1)*L/2**n:.4f} rect/N={(s-f+2)/N:.4f}")
print("violations:",bad)
