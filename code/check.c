// For 2^n chips: u-rows (firing counts) u_0 = (2^(n-1)), u_{r+1}[j] = floor((u_r[j-1]+u_r[j])/2).
// Checks for every row: (1) bell shape: second differences of the zero-padded row contain no (-,+,-) subsequence;
// (2) not of the form B_k (1,2,...,k, >=k+2), k>=2; (3) support is an interval; (4) symmetric.
// Checks for the length sequence l_r of F-rows (l_0=1, l_r = |supp u_{r-1}|+1): (5) |l_{r+1}-l_r|=1,
// (6) no D,D,U pattern; (7) Conjecture 7.3: bottom-triangle rows J == L-1.
#include <stdio.h>
#include <stdlib.h>
typedef __int128 i128;
int main(int argc,char**argv){
  int n=atoi(argv[1]); int W=400000;
  i128 *a=calloc(W+4,sizeof(i128)), *b=calloc(W+4,sizeof(i128));
  long cap=400000000; int *len=malloc(sizeof(int)*cap);
  long nrows=0; int L=1; len[nrows++]=1; // F row 0
  // a holds u_r on indices 2..2+s-1 with zeros around
  int s=1; a[2]=((i128)1)<<(n-1);
  long bad_bell=0,bad_B=0,bad_int=0,bad_sym=0;
  while(s>0){
    // checks on u row a[2..s+1]
    for(int i=0;i<s;i++){ if(a[2+i]<=0) bad_int++; if(a[2+i]!=a[1+s-i]) bad_sym++; }
    int st=0; // 0: nothing seen neg yet; 1: seen neg; 2: seen neg then pos
    for(int i=1;i<=s+2;i++){ // second difference centred at i, i from 1..s+2 (a[0],a[s+3] zero)
      i128 d2=a[i+1]-2*a[i]+a[i-1];
      if(d2<0){ if(st==0) st=1; else if(st==2){ bad_bell++; break; } }
      else if(d2>0){ if(st==1) st=2; }
    }
    if(s>=3 && a[2]==1){ int k=1; while(k<s && a[2+k]==k+1) k++; if(k>=2 && k<s && a[2+k]>=k+2) bad_B++; }
    int c=s+1; if(nrows>=cap){printf("cap\n");return 1;}
    len[nrows++]=c; if(c>L) L=c;
    if(s+6>W){ printf("W too small\n"); return 1; }
    // next: b[j]=floor((a[j-1]+a[j])/2), j=2..s+2 ; then trim
    for(int j=0;j<=s+5;j++) b[j]=0;
    for(int j=2;j<=s+2;j++) b[j]=(a[j-1]+a[j])>>1;
    int f=2; while(f<=s+2 && b[f]==0) f++;
    int l=s+2; while(l>=f && b[l]==0) l--;
    int ns=(l>=f)?l-f+1:0;
    for(int j=0;j<=s+5;j++) a[j]=0;
    for(int j=0;j<ns;j++) a[2+j]=b[f+j];
    s=ns;
  }
  long bad_pm=0,ddu=0;
  for(long r=0;r+1<nrows;r++){ int d=len[r+1]-len[r]; if(d!=1&&d!=-1) bad_pm++; }
  for(long r=0;r+3<nrows;r++) if(len[r+1]==len[r]-1 && len[r+2]==len[r]-2 && len[r+3]==len[r]-1) ddu++;
  long J=1; while(J<nrows && len[nrows-1-J]==len[nrows-J]+1) J++;
  printf("n=%d rows=%ld L=%d J=%ld conj7.3=%s notbell=%ld Bk=%ld nonint=%ld nonsym=%ld badstep=%ld DDU=%ld\n",
    n,nrows,L,J,J==L-1?"holds":"FAILS",bad_bell,bad_B,bad_int,bad_sym,bad_pm,ddu);
  return 0;
}
