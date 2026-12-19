# Independent check: compute F_n row by row directly from F(x,y)=floor(F(x-1,y)/2)+floor(F(x,y-1)/2),
# record N, L, J (bottom triangle per the paper's definition) and whether lengths ever go down-down-up.
import sys
for n in range(1,int(sys.argv[1])+1):
    row={0:2**n}; lens=[]
    while row:
        lens.append(len(row))
        new={}
        for x,v in row.items():   # entry (x, r-x)
            h=v>>1
            if h:
                new[x+1]=new.get(x+1,0)+h   # to (x+1, r-x)
                new[x]=new.get(x,0)+h       # to (x, r-x+1)
        row=new
    N=len(lens); L=max(lens); J=1
    while J<N and lens[N-J-1]==lens[N-J]+1: J+=1
    ddu=sum(1 for i in range(N-3) if lens[i+1]==lens[i]-1 and lens[i+2]==lens[i]-2 and lens[i+3]==lens[i]-1)
    print(n,N,L,J,"holds" if J==L-1 else "FAILS","ddu=%d"%ddu,flush=True)
