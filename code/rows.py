import sys
def rows(n):
    a=[1<<n]
    while a:
        yield a
        b=[0]*(len(a)+1)
        for k,v in enumerate(a):
            b[k]+=v>>1; b[k+1]+=v>>1
        while b and b[0]==0: b=b[1:]
        while b and b[-1]==0: b=b[:-1]
        a=b
if __name__=="__main__":
    n=int(sys.argv[1])
    for i,a in enumerate(rows(n)):
        m=len(a); R=[min(2*k+1,2*(m-1-k)+1) for k in range(m)]
        if m%2==1: R[m//2]=m-1
        h=(m+1)//2
        print(i,m,a[:h] if len(sys.argv)<3 else [x-y for x,y in zip(a[:h],R[:h])])
