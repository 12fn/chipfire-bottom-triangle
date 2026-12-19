# Brute-force/random tests of the three lemmas used in the proof (not needed for the proof; sanity only).
import itertools, random
def d2(v,i):  # v is a dict-like list with zero padding
    g=lambda j: v[j] if 0<=j<len(v) else 0
    return g(i+1)-2*g(i)+g(i-1)
def bell(v):
    st=0
    for i in range(-2,len(v)+2):
        x=d2(v,i)
        if x<0:
            if st==0: st=1
            elif st==2: return False
        elif x>0 and st==1: st=2
    return True
def step(v):
    p=[0]+list(v)+[0]
    return [(p[i]+p[i+1])//2 for i in range(len(p)-1)]   # w[j] = floor((v[j-1]+v[j])/2), j=0..len(v)
# Lemma 1 (local): all (a,b,c,d) in a box
R=range(-12,13); bad=0
for a,b,c,d in itertools.product(R,repeat=4):
    lhs=(a+b)//2+(c+d)//2-2*((b+c)//2)
    if a+c>=2*b and b+d>=2*c and lhs<0: bad+=1
    if a+c<=2*b and b+d<=2*c and lhs>0: bad+=1
print("Lemma 1 violations in [-12,12]^4:",bad)
# Lemma 2 (bell preserved): exhaustive small + random
bad=cnt=0
for l in range(1,7):
    for v in itertools.product(range(0,8),repeat=l):
        if bell(v):
            cnt+=1
            if not bell(step(v)): bad+=1
print("Lemma 2 exhaustive (len<=6, values<=7): bell seqs",cnt,"violations",bad)
random.seed(7); bad=cnt=0
def randbell():
    L=random.randint(1,12); mx=random.choice([1,2,3,5,9,40])
    k=random.randint(0,L)
    up=sorted(random.randint(0,mx) for _ in range(k))
    dn=sorted((random.randint(-mx,mx) for _ in range(L-k)),reverse=True)
    v=[];x=0
    for dd in up+dn:
        x+=dd; v.append(x)
    if min(v)<0: return None
    return v if bell(v) else None
def isB(w):  # returns k>=2 if trimmed w is 1,2,..,k,>=k+2
    w=list(w)
    while w and w[0]==0: w=w[1:]
    k=0
    while k<len(w) and w[k]==k+1: k+=1
    return k if (k>=2 and k<len(w) and w[k]>=k+2) else 0
cB=0
for t in range(4000000):
    v=randbell()
    if v is None: continue
    cnt+=1
    w=step(v)
    if not bell(w): bad+=1
    k=isB(w)
    if k:
        cB+=1
        if isB(v)!=k+1: bad+=1; print("Lemma 4 fails",v,w)
print("random bell seqs",cnt,"violations (Lemma 2 or 4)",bad,"cases with step(v) of type B_k:",cB)
