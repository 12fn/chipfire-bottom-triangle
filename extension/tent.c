// tent.c n : second, independent implementation (2-D recurrence on F rows directly, unsigned __int128).
// Row i of F_n: g[y] = floor(prev[y]/2) + floor(prev[y-1]/2).  Only the nonzero window is stored.
// Reports N, L, s (last longest row) and where the "tent" rows T_1..T_4 occur (see REPORT.md, Conjecture T).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static int tent(const u128*f,long len){   // returns m in 1..4 if the row is the tent T_m of its length, else 0
  if(len<7) return 0;
  if(len&1){ long h=len/2;
    for(int m=1;m<=4;m++){ if(f[0]!=1) break; int ok=1;
      for(long k=1;k<h&&ok;k++) if(f[k]!=(u128)(2*m*k-m+2)) ok=0;
      if(ok && f[h]==(u128)(2*m*h-2*m+2)) return m; }
    { int ok=1; for(long k=0;k<h&&ok;k++) if(f[k]!=(u128)(4*k+2)) ok=0; if(ok&&f[h]==(u128)(4*h)) return 2; }
    { int ok=(f[0]==3); for(long k=1;k<h&&ok;k++) if(f[k]!=(u128)(8*k+2)) ok=0; if(ok&&f[h]==(u128)(8*h-2)) return 4; }
  } else { long h=len/2;
    { int ok=1; for(long k=0;k<h&&ok;k++) if(f[k]!=(u128)(2*k+1)) ok=0; if(ok) return 1; }
    { int ok=(f[0]==1); for(long k=1;k<h-1&&ok;k++) if(f[k]!=(u128)(6*k-1)) ok=0; if(ok&&f[h-1]==(u128)(6*(h-1)-2)) return 3; }
  }
  return 0;
}
int main(int argc,char**argv){
  int n=atoi(argv[1]); long W=1<<16;
  u128 *p=calloc(W+4,sizeof(u128)), *g=calloc(W+4,sizeof(u128));
  long len=1; p[1]=((u128)1)<<n;            // nonzero entries at p[1..len], zeros around
  long N=0,L=0,s=0; long trow[5]={-1,-1,-1,-1,-1}, tlen[5]={0,0,0,0,0}, tcount[5]={0,0,0,0,0};
  while(len>0){
    if(len>=L){ L=len; s=N; }
    for(long k=1;k<=len;k++) if(p[k]!=p[len+1-k]){ printf("asymmetric\n"); return 1; }
    int m=tent(p+1,len);
    if(m){ if(len>tlen[m]){ tlen[m]=len; trow[m]=N; tcount[m]=1; } else if(len==tlen[m]){ trow[m]=N; tcount[m]++; } }
    N++;
    if(len+4>W){ printf("W too small\n"); return 1; }
    p[0]=0; p[len+1]=0;
    for(long y=1;y<=len+1;y++) g[y]=(p[y]>>1)+(p[y-1]>>1);
    long a=1; while(a<=len+1&&g[a]==0) a++;
    long b=len+1; while(b>=a&&g[b]==0) b--;
    long nl=b>=a?b-a+1:0;
    for(long k=0;k<nl;k++) p[1+k]=g[a+k];
    p[nl+1]=0; len=nl;
  }
  printf("n=%d N=%ld L=%ld s=%ld",n,N,L,s);
  int all=1;
  for(int m=1;m<=4;m++){ long exp=s-(long)(m-1)*(L-3);
    printf(" T%d:row=%ld,len=%ld,count=%ld,expected=%ld%s",m,trow[m],tlen[m],tcount[m],exp,(trow[m]==exp&&tcount[m]==1)?"":"(*)");
    if(!(trow[m]==exp&&tcount[m]==1)) all=0; }
  printf(" tentConj=%s\n",all?"holds":"FAILS");
  return 0;
}
