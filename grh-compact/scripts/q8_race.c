// Prime race in Serre's quaternion field L = Q(theta), theta^2 = ((5+sqrt5)/2)((41+sqrt205)/2).
// Frobenius classes of Q8: 0 = {1}, 1 = {-1}, 2 = {+-i} (D=5), 3 = {+-j} (D=41), 4 = {+-k} (D=205).
// Order-4 classes are labelled by the quadratic subfield Q(sqrt D) in which p splits.
// Writes, at log-spaced checkpoints x, theta-type sums psi(x;C) = sum_{p^k<=x, Frob^k in C} log p
// and prime counts pi(x;C). Ramified primes 5 and 41 are omitted.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static u64 sqrtm(u64 a,u64 p){ // Tonelli-Shanks, a a QR mod odd p
  a%=p; if(p%4==3) return powm(a,(p+1)/4,p);
  u64 q=p-1; int s=0; while(!(q&1)){q>>=1;s++;}
  u64 z=2; while(powm(z,(p-1)/2,p)!=p-1) z++;
  u64 c=powm(z,q,p), r=powm(a,(q+1)/2,p), t=powm(a,q,p); int m=s;
  while(t!=1){int i=0; u64 tt=t; while(tt!=1){tt=mulm(tt,tt,p);i++;}
    u64 b=c; for(int j=0;j<m-i-1;j++) b=mulm(b,b,p);
    r=mulm(r,b,p); c=mulm(b,b,p); t=mulm(t,c,p); m=i;}
  return r;}
static int qr5[5], qr41[41];
static int frob(u64 p){ // class of Frob_p, p unramified
  if(p==2){ // (5/2) = -1 (5 = 5 mod 8), (41/2) = +1: splits in Q(sqrt41) only
    return 3; }
  int l5 = qr5[p%5] ? 1 : -1, l41 = qr41[p%41] ? 1 : -1;  // quadratic reciprocity (5,41 = 1 mod 4)
  if(l5==1 && l41==1){
    u64 s5=sqrtm(5,p), s41=sqrtm(41,p);
    u64 a = mulm((5+s5)%p, (41+mulm(s5,s41,p))%p, p);
    if(a==0){ s5=p-s5; a = mulm((5+s5)%p, (41+mulm(s5,s41,p))%p, p); }
    return powm(a,(p-1)/2,p)==1 ? 0 : 1;
  }
  if(l5==1) return 2; if(l41==1) return 3; return 4;
}
static int powclass(int c,int k){ // class of g^k for g in class c
  if(c==0) return 0; if(c==1) return (k%2==0)?0:1;
  if(k%4==0) return 0; if(k%2==0) return 1; return c; }
typedef struct {double x; int c; double lg;} PP;
static int cmpPP(const void*a,const void*b){double d=((PP*)a)->x-((PP*)b)->x; return d<0?-1:d>0;}
int main(int argc,char**argv){
  u64 X = strtoull(argv[1],0,10); int NCHK = 2000; double x0=1e3;
  for(int r=0;r<5;r++) qr5[r*r%5]=1; for(int r=0;r<41;r++) qr41[r*r%41]=1;
  // checkpoints
  double *chk = malloc(sizeof(double)*NCHK);
  for(int i=0;i<NCHK;i++) chk[i] = x0*pow((double)X/x0,(double)i/(NCHK-1));
  // small primes for sieving and prime powers
  u64 R = (u64)sqrt((double)X)+2; char *sm = calloc(R+1,1); u64 *sp = malloc(sizeof(u64)*R); size_t ns=0;
  for(u64 i=2;i<=R;i++){ if(!sm[i]){ sp[ns++]=i; for(u64 j=i*i;j<=R;j+=i) sm[j]=1; } }
  PP *pp = malloc(sizeof(PP)*4000000); size_t npp=0;
  for(size_t t=0;t<ns;t++){ u64 p=sp[t]; if(p==5||p==41) continue; int c=frob(p);
    double q=(double)p*p; int k=2; while(q<=(double)X){ pp[npp].x=q; pp[npp].c=powclass(c,k); pp[npp].lg=log((double)p); npp++; q*=p; k++; } }
  qsort(pp,npp,sizeof(PP),cmpPP);
  double psi[5]={0}; long long pi[5]={0}; size_t ip=0; int ic=0;
  FILE *f=fopen(argv[2],"w"); fprintf(f,"x,psi0,psi1,psi2,psi3,psi4,pi0,pi1,pi2,pi3,pi4\n");
  const u64 SEG=1<<24; char *seg=malloc(SEG);
  for(u64 lo=2; lo<=X; lo+=SEG){
    u64 hi = lo+SEG-1; if(hi>X) hi=X; memset(seg,0,hi-lo+1);
    for(size_t t=0;t<ns;t++){ u64 p=sp[t]; if(p*p>hi) break; u64 st = (lo+p-1)/p*p; if(st<p*p) st=p*p;
      for(u64 j=st;j<=hi;j+=p) seg[j-lo]=1; }
    for(u64 n=lo;n<=hi;n++){ if(seg[n-lo]) continue;
      double xn=(double)n;
      while(ic<NCHK && chk[ic] < xn){ // flush prime powers below checkpoint, then record
        while(ip<npp && pp[ip].x<=chk[ic]){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
        fprintf(f,"%.6e,%.10e,%.10e,%.10e,%.10e,%.10e,%lld,%lld,%lld,%lld,%lld\n",chk[ic],psi[0],psi[1],psi[2],psi[3],psi[4],pi[0],pi[1],pi[2],pi[3],pi[4]); ic++; }
      while(ip<npp && pp[ip].x<=xn){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
      if(n==5||n==41) continue;
      int c=frob(n); psi[c]+=log(xn); pi[c]++; }
  }
  while(ic<NCHK){ while(ip<npp && pp[ip].x<=chk[ic]){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
    fprintf(f,"%.6e,%.10e,%.10e,%.10e,%.10e,%.10e,%lld,%lld,%lld,%lld,%lld\n",chk[ic],psi[0],psi[1],psi[2],psi[3],psi[4],pi[0],pi[1],pi[2],pi[3],pi[4]); ic++; }
  fclose(f); return 0; }
