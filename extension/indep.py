#!/usr/bin/env python3
"""Independent check (2-D recurrence on F directly, Python bignums; no row-process reformulation).
F(0,0)=2^n, F(x,y)=floor(F(x-1,y)/2)+floor(F(x,y-1)/2).  Usage: indep.py n [show]"""
import sys
def rows(n):
    row=[1<<n]; out=[]           # row i as list indexed by y=0..i  (x=i-y)
    while any(row):
        out.append(row)
        i=len(row)
        row=[(row[y]//2 if y<i else 0)+(row[y-1]//2 if y>=1 else 0) for y in range(i+1)]
    return out
def nz(r): return [v for v in r if v]
def stats(n):
    R=rows(n); N=len(R); ln=[len(nz(r)) for r in R]; L=max(ln)
    firstL=ln.index(L); lastL=N-1-ln[::-1].index(L)
    J=1
    while J<N and ln[N-1-J]==ln[N-J]+1: J+=1
    alt=sum(1 for r in range(0,lastL-1) if ln[r+2]<ln[r])
    rs=lastL
    while rs>0 and ln[rs-1]>=L-1: rs-=1
    e2=sum(1 for r in range(rs,lastL+1) if ln[r]==L-1 and nz(R[r])[0]==2)
    e3=sum(1 for r in range(rs,lastL+1) if ln[r]==L-1 and nz(R[r])[0]==3)
    T=sum(v//2 for r in R for v in r)
    odd=sum(v&1 for r in R for v in r)
    mu2=sum((2*y-i)**2 for i,r in enumerate(R) for y,v in enumerate(r) if v&1)
    cen=[R[2*x][x] for x in range((N+1)//2)]
    cendrop=all(cen[k+1]<=cen[k]-2 for k in range(len(cen)-1) if cen[k]>0)
    major=all(v*2**i<=2**n*__import__('math').comb(i,y) for i,r in enumerate(R) for y,v in enumerate(r))
    return dict(n=n,N=N,L=L,J=J,firstL=firstL,lastL=lastL,altViol=alt,rectStart=rs,rectRows=lastL-rs+1,rectEdge2=e2,rectEdge3=e3,T=T,odd=odd,mu2ok=(mu2==2*T),centralDrop=cendrop,binomMajorant=major)
if __name__=="__main__":
    n=int(sys.argv[1])
    if len(sys.argv)>2:
        R=rows(n)
        for i,r in enumerate(R): print(i,len(nz(r)),nz(r)[:(len(nz(r))+1)//2])
    else: print(stats(n))
