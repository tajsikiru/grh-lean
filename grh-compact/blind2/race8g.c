// Frobenius classes in a quaternion field L = B(sqrt theta), B = Q(sqrt d1, sqrt d2), theta = N(t)/den, t = sqrt d2 + k sqrt d1.
// Classes: 0 {1}, 1 {-1}, 2 split in Q(sqrt p) only, 3 in Q(sqrt q) only, 4 in Q(sqrt pq) only.
// Primes below 1000 are classified from a table computed by PARI (class -1 = ramified, skipped).
// usage: race8 p q r X table out.csv          (log-spaced checkpoints of psi(x;C), pi(x;C))
//        race8 p q r N table dump             (print class of every prime 1000 < l <= N)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static u64 sqrtm(u64 a,u64 p){a%=p; if(p%4==3) return powm(a,(p+1)/4,p);
  u64 q=p-1; int s=0; while(!(q&1)){q>>=1;s++;} u64 z=2; while(powm(z,(p-1)/2,p)!=p-1) z++;
  u64 c=powm(z,q,p), r=powm(a,(q+1)/2,p), t=powm(a,q,p); int m=s;
  while(t!=1){int i=0; u64 tt=t; while(tt!=1){tt=mulm(tt,tt,p);i++;} u64 b=c; for(int j=0;j<m-i-1;j++) b=mulm(b,b,p);
    r=mulm(r,b,p); c=mulm(b,b,p); t=mulm(t,c,p); m=i;} return r;}
static i64 D1,D2,KK,DEN,TH[4]; static int tab[1000]; static u64 sp_big[64]; static int sp_cls[64]; static int nbig=0;
static u64 md(i64 a,u64 l){i64 x=a%(i64)l; return x<0? x+l : x;}
static int frob(u64 l){
  if(l<1000) return tab[l];
  for(int i=0;i<nbig;i++) if(sp_big[i]==l) return sp_cls[i];
  int l1 = powm(md(D1,l),(l-1)/2,l)==1, l2 = powm(md(D2,l),(l-1)/2,l)==1;
  if(l1 && l2){
    u64 s1=sqrtm(md(D1,l),l), s2=sqrtm(md(D2,l),l);
    for(int t=0;t<4;t++){
      u64 a=(t&1)? l-s1: s1, b=(t&2)? l-s2: s2;
      u64 x=(b + mulm(md(KK,l),a,l))%l, v=0;            /* t = sqrt d2 + k sqrt d1 */
      for(int i=3;i>=0;i--) v=(mulm(v,x,l)+md(TH[i],l))%l;
      v=mulm(v,md(DEN,l),l);
      if(v) return powm(v,(l-1)/2,l)==1 ? 0 : 1;
    }
    return -2;
  }
  if(l1) return 2; if(l2) return 3; return 4;
}
static int powclass(int c,int k){ if(c==0) return 0; if(c==1) return (k%2==0)?0:1;
  if(k%4==0) return 0; if(k%2==0) return 1; return c; }
typedef struct {double x; int c; double lg;} PP;
static int cmpPP(const void*a,const void*b){double d=((PP*)a)->x-((PP*)b)->x; return d<0?-1:d>0;}
int main(int argc,char**argv){
  D1=atoll(argv[1]); D2=atoll(argv[2]); KK=atoll(argv[3]); DEN=atoll(argv[4]);
  for(int i=0;i<4;i++) TH[i]=atoll(argv[5+i]);
  u64 X=strtoull(argv[9],0,10);
  FILE *tf=fopen(argv[10],"r"); for(int i=0;i<1000;i++) tab[i]=-1;
  { long long a,b2; while(fscanf(tf,"%lld %lld",&a,&b2)==2){ if(a<1000) tab[a]=(int)b2; else { sp_big[nbig]=a; sp_cls[nbig]=(int)b2; nbig++; } } } fclose(tf);
  int dump = strcmp(argv[11],"dump")==0;
  u64 R = (u64)sqrt((double)X)+2; char *sm=calloc(R+1,1); u64 *sp=malloc(sizeof(u64)*R); size_t ns=0;
  for(u64 i=2;i<=R;i++) if(!sm[i]){ sp[ns++]=i; for(u64 j=i*i;j<=R;j+=i) sm[j]=1; }
  int NCHK=2000; double x0=1e3; double *chk=malloc(sizeof(double)*NCHK);
  for(int i=0;i<NCHK;i++) chk[i]=x0*pow((double)X/x0,(double)i/(NCHK-1));
  PP *pp=malloc(sizeof(PP)*4000000); size_t npp=0;
  if(!dump) for(size_t t=0;t<ns;t++){ u64 p=sp[t]; int c=frob(p); if(c<0) continue;
    double q=(double)p*p; int k=2; while(q<=(double)X){ pp[npp].x=q; pp[npp].c=powclass(c,k); pp[npp].lg=log((double)p); npp++; q*=p; k++; } }
  qsort(pp,npp,sizeof(PP),cmpPP);
  double psi[5]={0}; long long pi[5]={0}; size_t ip=0; int ic=0; long long bad=0;
  FILE *f = dump? stdout : fopen(argv[11],"w"); if(!dump) fprintf(f,"x,psi0,psi1,psi2,psi3,psi4,pi0,pi1,pi2,pi3,pi4\n");
  const u64 SEG=1<<24; char *seg=malloc(SEG);
  for(u64 lo=2; lo<=X; lo+=SEG){ u64 hi=lo+SEG-1; if(hi>X) hi=X; memset(seg,0,hi-lo+1);
    for(size_t t=0;t<ns;t++){ u64 p=sp[t]; if(p*p>hi) break; u64 st=(lo+p-1)/p*p; if(st<p*p) st=p*p; for(u64 j=st;j<=hi;j+=p) seg[j-lo]=1; }
    for(u64 n=lo;n<=hi;n++){ if(seg[n-lo]) continue; double xn=(double)n;
      if(dump){ if(n>1000) printf("%llu %d\n",(unsigned long long)n,frob(n)); continue; }
      while(ic<NCHK && chk[ic]<xn){ while(ip<npp && pp[ip].x<=chk[ic]){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
        fprintf(f,"%.6e,%.10e,%.10e,%.10e,%.10e,%.10e,%lld,%lld,%lld,%lld,%lld\n",chk[ic],psi[0],psi[1],psi[2],psi[3],psi[4],pi[0],pi[1],pi[2],pi[3],pi[4]); ic++; }
      while(ip<npp && pp[ip].x<=xn){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
      int c=frob(n); if(c==-1) continue; if(c<0){bad++; continue;} psi[c]+=log(xn); pi[c]++; } }
  if(!dump){ while(ic<NCHK){ while(ip<npp && pp[ip].x<=chk[ic]){ psi[pp[ip].c]+=pp[ip].lg; ip++; }
      fprintf(f,"%.6e,%.10e,%.10e,%.10e,%.10e,%.10e,%lld,%lld,%lld,%lld,%lld\n",chk[ic],psi[0],psi[1],psi[2],psi[3],psi[4],pi[0],pi[1],pi[2],pi[3],pi[4]); ic++; }
    fclose(f); if(bad) fprintf(stderr,"unclassified primes: %lld\n",bad); }
  return 0; }
