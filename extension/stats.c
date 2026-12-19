// stats.c  n [heavy]
// Row process for 2^n chips at the origin of N^2 (Inagaki-Khovanova-Luo, arXiv:2601.09125).
// u_0 = (2^(n-1)); u_{r+1}[j] = floor((u_r[j-1]+u_r[j])/2).  F-row r+1 = (u_r[k-1]+u_r[k])_k, length s_r+1.
// Exact uint64 arithmetic (requires n <= 62). Prints one line of statistics. heavy=1 adds per-entry checks.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static void p128(u128 v){ char b[64]; int i=63; b[i]=0; if(!v){b[--i]='0';} while(v){ b[--i]='0'+(int)(v%10); v/=10;} printf("%s",b+i); }
int main(int argc,char**argv){
  int n=atoi(argv[1]); int heavy=argc>2?atoi(argv[2]):0;
  if(n<1||n>62){printf("n out of range\n");return 1;}
  long W=1L<<20; u64 *a=calloc(W+8,8), *b=calloc(W+8,8);
  long cap=1L<<24; int *len=malloc(4*cap); unsigned char *edge=malloc(cap);
  long nrows=0; len[0]=1; edge[0]=255; nrows=1;
  long s=1; a[2]=1ULL<<(n-1);
  u128 T=0, mu2=0, odd_total=0;
  long nD=1L<<16; u64 *D=calloc(2*nD+1,8);   // distance distribution, offset index nD+(y-x)
  long bad_unimod_u=0, bad_strict=0, bad_thm94=0, maxruns=0, bad_slope=0; u64 prevmaxd=~0ULL;
  // per F-row: nonincreasing central element / maxima
  while(s>0){
    if(nrows>=cap){ cap*=2; len=realloc(len,4*cap); edge=realloc(edge,cap); }
    len[nrows]=(int)(s+1); edge[nrows]= a[2]>255?255:(unsigned char)a[2]; nrows++;
    // sums
    u64 rs=0; for(long j=2;j<s+2;j++) rs+=a[j]; T+=rs;
    // odd entries of F-row: f_k=a[k+1]+a[k+2], k=0..s (a[1]=a[s+2]=0)
    long oc=0; for(long k=0;k<=s;k++) oc+= (a[k+1]^a[k+2])&1; odd_total+=oc;
    if(heavy){
      for(long k=0;k<=s;k++) if((a[k+1]^a[k+2])&1){ long off=2*k-s; if(off<-nD||off>nD){printf("D overflow\n");return 1;} D[nD+off]++; mu2+=(u128)((long long)off*off); }
      // strict increase of u on left half (u-version of Thm 6.1): u[j]<u[j+1] for j+1 <= (s-1)/2
      for(long j=0;j+1<=(s-1)/2;j++) if(!(a[2+j]<a[3+j])) bad_strict++;
      // Thm 9.4: d_k=f_k-f_{k-1}, k=1..s ; left half = k with d_k>=0 region: k<= s/2 ; weakly up then weakly down
      // F' row r+1 has entries d_0..d_{s+1}, d_k=f_k-f_{k-1}=a[k+2]-a[k] (a[0]=a[1]=0); antisymmetric; left half k<=(s+1)/2
      long h=(s+1)/2; int st=0; long runs=0, run=1; long long pd=0; u64 maxd=0;
      for(long k=0;k<=h;k++){
        long long d=(long long)(a[k+2])-(long long)(a[k]);
        if(d<0) bad_slope++;
        if((u64)d>maxd) maxd=(u64)d;
        if(k>0){ if(d<pd) st=1; else if(d>pd && st==1) { bad_thm94++; st=2; }
                 if(d==pd){ run++; } else { if(run>=2) runs++; run=1; } }
        pd=d; }
      if(run>=2) runs++; if(runs>maxruns) maxruns=runs;
      if(maxd>prevmaxd) bad_unimod_u++; prevmaxd=maxd;   // Prop 9.2 check
    }
    if(s+8>W){ printf("W too small\n"); return 1; }
    // step
    b[0]=b[1]=0; for(long j=2;j<=s+2;j++) b[j]=(a[j-1]+a[j])>>1; b[s+3]=b[s+4]=0;
    long f=2; while(f<=s+2 && b[f]==0) f++;
    long l=s+2; while(l>=f && b[l]==0) l--;
    long ns=(l>=f)?l-f+1:0;
    if(f==2){ u64*t=a;a=b;b=t; a[ns+2]=0; a[ns+3]=0; }
    else { memmove(b+2,b+f,ns*8); b[ns+2]=b[ns+3]=0; b[1]=b[0]=0; u64*t=a;a=b;b=t; }
    s=ns;
  }
  long N=nrows; int L=0; long firstL=-1,lastL=-1;
  for(long r=0;r<N;r++){ if(len[r]>L){L=len[r];firstL=r;} } for(long r=0;r<N;r++) if(len[r]==L) lastL=r;
  long bad_pm=0, ddu=0, badalt=0, dd_before=0, uu_after_n=0, lastUU=-1;
  for(long r=0;r+1<N;r++){ int d=len[r+1]-len[r]; if(d!=1&&d!=-1) bad_pm++; }
  for(long r=0;r+3<N;r++) if(len[r+1]==len[r]-1 && len[r+2]==len[r]-2 && len[r+3]==len[r]-1) ddu++;
  for(long r=0;r+2<=lastL;r++) if(len[r+2]<len[r]) badalt++;
  for(long r=n;r+2<N;r++) if(len[r+2]==len[r]+2){ uu_after_n++; lastUU=r+2; }
  long J=1; while(J<N && len[N-1-J]==len[N-J]+1) J++;
  // rectangle: maximal stretch of rows ending at lastL with lengths in {L-1,L}
  long rs_=lastL; while(rs_>0 && len[rs_-1]>=L-1) rs_--;
  long rect=lastL-rs_+1, e2=0,e3=0,eoth=0, eLnot1=0;
  for(long r=rs_;r<=lastL;r++){ if(len[r]==L){ if(edge[r]!=1) eLnot1++; } else { if(edge[r]==2) e2++; else if(edge[r]==3) e3++; else eoth++; } }
  // edge-3 rows in the last half of the rectangle
  long e3late=0; for(long r=(rs_+lastL)/2;r<=lastL;r++) if(len[r]==L-1 && edge[r]==3) e3late++;
  long last_e3=-1; for(long r=rs_;r<=lastL;r++) if(len[r]==L-1 && edge[r]==3) last_e3=r;
  // new upper bound: min over even r=2m of 2m + 2^(n-2m) C(2m,m) (real) ; computed in long double
  long double best=1e300L; long bestm=0; { long double lc=0; /* log2 C(2m,m) */
    for(long m=0;m<200000000L;m++){ if(m>0) lc+=log2l((long double)(2*m)*(2*m-1)/((long double)m*m));
      long double v=2*m+powl(2.0L,(long double)n-2*m+lc); if(v<best){best=v;bestm=m;} if(2*m>best) break; } }
  printf("n=%d N=%ld L=%d J=%ld firstL=%ld lastL=%ld rectStart=%ld rectRows=%ld rectEdge2=%ld rectEdge3=%ld rectEdgeOther=%ld rectLrowEdgeNot1=%ld e3lateHalf=%ld lastE3=%ld UUafterTop=%ld lastUU=%ld | badstep=%ld DDU=%ld altViol=%ld conj73=%s Neven=%s | T=",
    n,N,L,J,firstL,lastL,rs_,rect,e2,e3,eoth,eLnot1,e3late,last_e3,uu_after_n,lastUU,bad_pm,ddu,badalt,J==L-1?"ok":"FAIL",N%2==0?"ok":"FAIL");
  p128(T); printf(" odd="); p128(odd_total); printf(" oddOK=%s", odd_total==((u128)1<<n)?"ok":"FAIL");
  printf(" N/4^(n/3)=%.5f L/2^(n/3)=%.5f N*L/2^n=%.5f N/L^2=%.5f ubound=%.1Lf(m=%ld)", N/pow(4,n/3.0), L/pow(2,n/3.0), (double)N*L/pow(2,n), (double)N/((double)L*L), best,bestm);
  if(heavy){ printf(" | mu2=2T:%s strictViol=%ld thm94Viol=%ld slopeNeg=%ld prop92Viol=%ld maxEqualRunsLeftHalf=%ld D0=%llu", mu2==2*T?"ok":"FAIL", bad_strict,bad_thm94,bad_slope,bad_unimod_u,maxruns,(unsigned long long)D[nD]);
    // D_n unimodality on i>0
    long mx=0; for(long i=1;i<=nD;i++) if(D[nD+i]>D[nD+mx]) mx=i; long ch=0; for(long i=1;i<nD;i++){ if(D[nD+i]==0&&D[nD+i+1]==0) continue; if((i<mx && D[nD+i]>D[nD+i+1])||(i>=mx && D[nD+i]<D[nD+i+1])) ch++; }
    printf(" DargMax=%ld Dmax=%llu DnonUnimodalSteps=%ld", mx,(unsigned long long)D[nD+mx],ch); }
  printf("\n");
  if(argc>3){ FILE*fo=fopen(argv[3],"w"); for(long r=0;r<N;r++) fprintf(fo,"%d %d\n",len[r],edge[r]); fclose(fo);} 
  return 0;
}
