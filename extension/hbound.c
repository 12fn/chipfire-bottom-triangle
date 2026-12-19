// hbound.c B : companion paper arXiv:2611.25137 (Inagaki-Khovanova-Luo, "Labeled chip-firing on ordered directed graphs").
// C_m(a,0)=m, C_m(-1,b)=0, C_m(a,b)=floor((C_m(a,b-1)+C_m(a-1,b))/2)  (their Lemma 19);  mu(a,b)=min{m: C_m(a,b)>0} (Thm 21).
// g(b)=min{a: mu(a,b)=b+1}=min{a: C_{b+1}(a,b)>0};  h(a)=max{b: g(b)<=a}.  Paper: a+2 <= h(a) <= 2a+1 (Prop. 29).
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int B=atoi(argv[1]); long *c=malloc(sizeof(long)*(B+2)); int *g=malloc(sizeof(int)*(B+1));
  for(int b=0;b<=B;b++){ long m=b+1; int A=b; for(int a=0;a<=A;a++) c[a]=m;
    for(int bb=1;bb<=b;bb++){ long prev=0; for(int a=0;a<=A;a++){ c[a]=(c[a]+prev)>>1; prev=c[a]; } }
    int a=0; while(a<=A && c[a]==0) a++; g[b]=a<=A?a:-1; }
  // h(a)
  for(int a=0; ;a++){ int h=-1; for(int b=0;b<=B;b++) if(g[b]>=0&&g[b]<=a) h=b; if(h>=B-1) break; printf("%d %d\n",a,h); }
  return 0;
}
