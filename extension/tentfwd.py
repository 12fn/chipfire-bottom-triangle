#!/usr/bin/env python3
"""Forward tent lemma check (independent of n): start from the tent T_m of 'frame' L, run the firing rule
row -> next row, and check that after exactly L-3 rows the row is T_{m-1}, with lengths alternating in {L-1, L}.
Tents (see REPORT.md): frame L odd: every T_m has length L. Frame L even: T_1, T_3 have length L; T_2, T_4 have L-1."""
import sys
def tent(m,L):
    if L%2==1:
        h=L//2; left=[1]+[2*m*k-m+2 for k in range(1,h)]; return left+[2*m*h-2*m+2]+left[::-1]
    h=L//2
    if m==1: left=[2*k+1 for k in range(h)]; return left+left[::-1]
    if m==3: left=[1]+[6*k-1 for k in range(1,h-1)]+[6*(h-1)-2]; return left+left[::-1]
    if m==2: left=[4*k+2 for k in range(h-1)]; return left+[4*(h-1)]+left[::-1]
    if m==4: left=[3]+[8*k+2 for k in range(1,h-1)]; return left+[8*(h-1)-2]+left[::-1]
def nxt(row):
    g=[(row[y]//2 if y<len(row) else 0)+(row[y-1]//2 if y>=1 else 0) for y in range(len(row)+1)]
    while g and g[0]==0: g=g[1:]
    while g and g[-1]==0: g=g[:-1]
    return g
bad=0; Lmax=int(sys.argv[1]) if len(sys.argv)>1 else 300
for L in range(8,Lmax+1):
    for m in (2,3,4):
        r=tent(m,L); ok=True
        for t in range(L-3):
            r=nxt(r)
            if len(r) not in (L-1,L): ok=False
        if r!=tent(m-1,L): ok=False
        if not ok: bad+=1; print("FAIL L=%d m=%d"%(L,m))
    # and T_1 = R(L-1) is followed by R(L-2), ..., R(1), then nothing (paper, Lemma 7.1)
    r=tent(1,L); cnt=0
    while r: 
        r2=nxt(r); cnt+=1
        if r2 and len(r2)!=len(r)-1: bad+=1; print("FAIL triangle L=%d"%L)
        r=r2
    if cnt!=L-1: bad+=1; print("FAIL triangle count L=%d"%L)
print("forward tent lemma, frames L=8..%d, m=2,3,4: %d failures"%(Lmax,bad))
