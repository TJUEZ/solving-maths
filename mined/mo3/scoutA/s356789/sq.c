// Search primes p in [lo,hi) for which p^2 is NOT of the form x^2+2y^2+3*2^z (x,y,z>=0).
// m = p^2 - 3*2^z is of the form x^2+2y^2 iff every prime q = 5,7 mod 8 divides m to an even power.
// Phase 1 (fast, one-sided): certify p as fine if some z gives m = (small good primes) * (1 or prime) .
// Uncertified p are written out for a rigorous phase 2.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <gmp.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
#define B 1024
#define ZM 128
static int sp[200], nsp=0; static int bad[200];
static u128 *T[200]; // T[i][s] = mask of z (0..ZM-1) with 3*2^z == s mod sp[i]
static u64 LO,HI; static int NT; static unsigned *bp; static int nbp;
typedef struct {int id;} targ;
static void *work(void *a){
  int id=((targ*)a)->id; char fn[64]; sprintf(fn,"flag_%d.txt",id); FILE *f=fopen(fn,"w");
  const u64 SEG=1<<22; unsigned char *s=malloc(SEG); u64 nseg=(HI-LO+SEG-1)/SEG;
  mpz_t M,C,E,R,two; mpz_inits(M,C,E,R,two,NULL); mpz_set_ui(two,2);
  u64 cnt=0, tests=0, flagged=0;
  for(u64 si=id; si<nseg; si+=NT){
    u64 lo=LO+si*SEG, hi=lo+SEG; if(hi>HI) hi=HI; memset(s,1,hi-lo);
    for(int i=0;i<nbp;i++){ u64 p=bp[i]; if(p*p>=hi) break; u64 st=(lo+p-1)/p*p; if(st<p*p) st=p*p; for(u64 x=st;x<hi;x+=p) s[x-lo]=0; }
    for(u64 p=lo;p<hi;p++){ if(!s[p-lo]||p<B) continue; cnt++;
      u128 p2=(u128)p*p; u128 kill=0, divm=0;
      // small prime masks
      u128 dm[200]; 
      for(int i=0;i<nsp;i++){ u64 q=sp[i]; u64 r=(u64)(p%q); r=r*r%q; u128 mk=T[i][r]; dm[i]=mk; if(bad[i]) kill|=mk; }
      int zmax=0; while(((u128)3<<(zmax+1)) < p2) zmax++;
      int ok=0; int und[ZM]; int nund=0;
      int pm8=(int)(p%8);
      for(int z=0; z<=zmax && !ok; z++){
        if(z==2) continue; if(z==0 && !(pm8==3||pm8==5)) continue;
        if((kill>>z)&1) continue;
        u128 m=p2-((u128)3<<z); if(z==0) m>>=1; // m odd now
        for(int i=0;i<nsp;i++) if((dm[i]>>z)&1){ u64 q=sp[i]; while(m%q==0) m/=q; }
        if(m==1){ ok=1; break; }
        if(m < (u128)B*B){ int r8=(int)(m%8); if(r8==1||r8==3){ok=1;break;} else continue; }
        // PRP test base 2 (strong) via GMP
        u64 lo64=(u64)m, hi64=(u64)(m>>64);
        mpz_set_ui(C,hi64); mpz_mul_2exp(C,C,64); mpz_add_ui(C,C,lo64);
        tests++;
        if(mpz_probab_prime_p(C,1)){ ok=1; break; }  // one MR round incl. trial div; prime cofactor = 1,3 mod 8 automatically
        und[nund++]=z;
      }
      if(!ok){ flagged++; fprintf(f,"%llu",(unsigned long long)p); for(int j=0;j<nund;j++) fprintf(f," %d",und[j]); fprintf(f,"\n"); fflush(f); }
    }
  }
  fprintf(f,"#done primes=%llu tests=%llu flagged=%llu\n",(unsigned long long)cnt,(unsigned long long)tests,(unsigned long long)flagged); fclose(f); return 0;
}
int main(int argc,char**argv){
  LO=strtoull(argv[1],0,10); HI=strtoull(argv[2],0,10); NT=atoi(argv[3]);
  for(int q=3;q<B;q+=2){ int pr=1; for(int d=3;d*d<=q;d+=2) if(q%d==0){pr=0;break;} if(!pr) continue;
    sp[nsp]=q; bad[nsp]=(q%8==5||q%8==7); T[nsp]=calloc(q,sizeof(u128));
    u64 v=3%q; for(int z=0;z<ZM;z++){ T[nsp][v]|=((u128)1)<<z; v=v*2%q; } nsp++; }
  u64 L=(u64)sqrt((double)HI)+2; unsigned char *sv=calloc(L+1,1); bp=malloc(sizeof(unsigned)*L); nbp=0;
  for(u64 i=2;i<=L;i++){ if(!sv[i]){ bp[nbp++]=i; for(u64 j=i*i;j<=L;j+=i) sv[j]=1; } }
  pthread_t th[64]; targ ta[64];
  for(int i=0;i<NT;i++){ ta[i].id=i; pthread_create(&th[i],0,work,&ta[i]); }
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  return 0;
}
