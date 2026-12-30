// Scan primes q in [lo,hi) for periodic divisibility q | 10^(2^r)+k, k in {3,7,9}.
// For r >= e = v2(q-1), delta_r = 10^(2^r) mod q has odd order; the sequence is periodic with period P = ord_u(2).
// We only keep q whose period P divides LMAX = lcm(1..40), and P <= PCAP; output hits (k, r mod P).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
static inline u64 mulmod(u64 a, u64 b, u64 m){ return (u128)a*b % m; }
static u64 powmod(u64 b, u64 e, u64 m){ u64 r=1%m; b%=m; while(e){ if(e&1) r=mulmod(r,b,m); b=mulmod(b,b,m); e>>=1;} return r; }
static const u64 LMAX = 5342931457063200ULL; // lcm(1..40)
static const int LPR[] = {2,3,5,7,11,13,17,19,23,29,31,37};
#define PCAP 200000
static u64 LO, HI; static int NT;
static unsigned *bp; static int nbp;
typedef struct { int id; } targ;
static void *work(void *a){
  int id = ((targ*)a)->id;
  char fn[64]; sprintf(fn, "out_%d.txt", id); FILE *f = fopen(fn, "w");
  const u64 SEG = 1<<22; unsigned char *s = malloc(SEG);
  u64 nseg = (HI-LO+SEG-1)/SEG; u64 cnt=0, passL=0;
  for(u64 si=id; si<nseg; si+=NT){
    u64 a = LO + si*SEG, b = a+SEG; if(b>HI) b=HI;
    memset(s,1,b-a);
    for(int i=0;i<nbp;i++){ u64 p=bp[i]; if(p*p>=b) break; u64 st=(a+p-1)/p*p; if(st<p*p) st=p*p; for(u64 x=st;x<b;x+=p) s[x-a]=0; }
    for(u64 q=a; q<b; q++){ if(!s[q-a]||q<11) continue; cnt++;
      u64 qm=q-1; int e=__builtin_ctzll(qm); u64 m=qm>>e;
      u64 d=10%q; for(int i=0;i<e;i++) d=mulmod(d,d,q);
      if(m==1) continue;
      u64 E=powmod(2%m,LMAX,m); if(powmod(d,E,q)!=d) continue;
      passL++;
      u64 P=LMAX;
      for(int li=0; li<12; li++){ u64 l=LPR[li]; while(P%l==0){ u64 P2=P/l; if(powmod(d,powmod(2%m,P2,m),q)==d) P=P2; else break; } }
      if(P>PCAP){ fprintf(f,"%llu %d %llu BIG\n",(unsigned long long)q,e,(unsigned long long)P); continue; }
      u64 x=d; int nh=0; char buf[4096]; int bl=0;
      for(u64 j=0;j<P;j++){ int k=0; if(x==q-3)k=3; else if(x==q-7)k=7; else if(x==q-9)k=9;
        if(k){ nh++; if(bl<4000) bl+=sprintf(buf+bl," %d:%llu",k,(unsigned long long)((e+j)%P)); }
        x=mulmod(x,x,q); }
      if(x!=d) fprintf(f,"%llu ERR\n",(unsigned long long)q);
      if(nh) fprintf(f,"%llu %d %llu H%s\n",(unsigned long long)q,e,(unsigned long long)P,buf);
    }
  }
  fprintf(f,"#done primes=%llu passL=%llu\n",(unsigned long long)cnt,(unsigned long long)passL);
  fclose(f); return 0;
}
int main(int argc,char**argv){
  LO=strtoull(argv[1],0,10); HI=strtoull(argv[2],0,10); NT=atoi(argv[3]);
  u64 L=(u64)sqrt((double)HI)+2; unsigned char *sv=calloc(L+1,1); bp=malloc(sizeof(unsigned)*L); nbp=0;
  for(u64 i=2;i<=L;i++){ if(!sv[i]){ bp[nbp++]=i; for(u64 j=i*i;j<=L;j+=i) sv[j]=1; } }
  pthread_t th[64]; targ ta[64];
  for(int i=0;i<NT;i++){ ta[i].id=i; pthread_create(&th[i],0,work,&ta[i]); }
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  return 0;
}
