import sys
sys.path.insert(0,'.')
from indep import rows,nz
n=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3]); step=int(sys.argv[4]) if len(sys.argv)>4 else 1
R=rows(n)
for i in range(lo,min(hi,len(R)),step):
    r=nz(R[i]); h=r[:(len(r)+1)//2]
    d=[h[0]]+[h[k]-h[k-1] for k in range(1,len(h))]
    print(i,len(r),'d:',' '.join(map(str,d)))
