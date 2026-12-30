// MO 418058: every N = 12n+5 equals 2x^2 + 5y^2 + 9z^2 + xyz with x,y,z >= 0 ?
// Pair order: (y,z) by d = y+z ascending, then z ascending; rank(y,z) = d(d+1)/2 + z (0-based).
// "trials(N)" = 1 + rank of the first pair (y,z) for which some x >= 0 works, i.e. what a per-N search
// in this order would need.  Chunk of CH consecutive n: pairs are processed in rank order and every
// represented N in the chunk is marked (x enumerated exactly); when <= U values remain uncovered, they are
// finished by a direct per-N search continuing in the same order (D = (yz)^2 - 8(5y^2+9z^2-N) square,
// sqrt(D) - yz >= 0 and divisible by 4).  An N with no representation at all => COUNTEREXAMPLE.
// Output: max trials and the N attaining it, plus sum of trials (checksum vs t4_direct).
// Usage: t4_sieve NLO NHI threads   (n in [NLO, NHI))
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef int64_t i64;
#define CH (1u<<23)
#define U 16

static inline u64 V(u64 x,u64 b,u64 c){ return 2*x*x+b*x+c; }
// smallest x >= 0 with V(x) >= N
static inline u64 xfirst(u64 N,u64 b,u64 c){
  if(c>=N) return 0;
  double D=(double)b*b+8.0*(double)(N-c); i64 x=(i64)((-(double)b+sqrt(D))/4.0); if(x<0) x=0;
  while(x>0 && V(x-1,b,c)>=N) x--;
  while(V(x,b,c)<N) x++;
  return (u64)x;
}
static inline int rep_pair(u64 N,u64 y,u64 z){ // exists x>=0 with V=N ?
  u64 c=5*y*y+9*z*z; if(c>N) return 0;
  u64 b=y*z; u64 D=b*b+8*(N-c); u64 s=(u64)sqrt((double)D);
  while(s*s>D) s--; while((s+1)*(s+1)<=D) s++;
  if(s*s!=D) return 0; if(s<b) return 0; return ((s-b)&3)==0;
}

typedef struct { u64 maxtr, argN, sumtr, cnt, bad, direct; } St;

static void do_chunk(u64 a,u64 e,St *st,uint64_t *bm){
  u64 len=e-a, Nlo=12*a+5, Nhi=12*e+5; // N in [Nlo, Nhi)
  memset(bm,0,((len+63)/64)*8);
  u64 unc=len, rank=0, maxtr=0, argN=0, sumtr=0;
  u64 d=0, z=0; int stop=0;
  for(d=0; !stop; d++){
    int anyc=0;
    for(z=0; z<=d; z++, rank++){
      u64 y=d-z, c=5*y*y+9*z*z; if(c>=Nhi) continue; anyc=1;
      u64 b=y*z;
      u64 x0=xfirst(Nlo,b,c), x1=xfirst(Nhi,b,c); if(x0>=x1) continue;
      int bm12=0; for(int r=0;r<12;r++){ u64 v=(2*r*r+(b%12)*r+c)%12; if(v==5) bm12|=1<<r; }
      if(!bm12) continue;
      for(int r=0;r<12;r++) if(bm12>>r&1){
        u64 x=x0+(u64)((r-(i64)(x0%12)+12)%12);
        for(; x<x1; x+=12){
          u64 n=(V(x,b,c)-5)/12-a;
          u64 w=n>>6, m=1ULL<<(n&63);
          if(!(bm[w]&m)){ bm[w]|=m; unc--; sumtr+=rank+1; if(rank+1>maxtr){maxtr=rank+1; argN=12*(a+n)+5;} }
        }
      }
      if(unc<=U){ stop=1; z++; rank++; break; }
    }
    if(!stop && !anyc){ stop=2; break; } // no pair can represent anything in the chunk any more
  }
  // continue position: (d,z) is the next pair after the last processed one
  if(stop==1){ d--; } // loop incremented d after break? (for-loop increments d at end of body) -> undo
  for(u64 n=0;n<len && unc>0;n++){
    if(bm[n>>6]>>(n&63)&1) continue;
    u64 N=12*(a+n)+5; st->direct++;
    // continue from pair (d,z) with rank 'rank'
    u64 dd=d, zz=z, rr=rank; int found=0;
    if(stop==1){
      for(;;){
        if(zz>dd){ dd++; zz=0; }
        // termination: all pairs on diagonal dd have c > N
        if(zz==0){ u64 cmin=(u64)-1; for(u64 t=0;t<=dd;t++){ u64 yy=dd-t, cc=5*yy*yy+9*t*t; if(cc<cmin) cmin=cc; } if(cmin>N) break; }
        if(rep_pair(N,dd-zz,zz)){ found=1; break; }
        zz++; rr++;
      }
    }
    unc--;
    if(found){ sumtr+=rr+1; if(rr+1>maxtr){maxtr=rr+1; argN=N;} }
    else {
      st->bad++;
      #pragma omp critical
      { printf("COUNTEREXAMPLE? N=%llu (n=%llu) has no representation\n",(unsigned long long)N,(unsigned long long)(a+n)); fflush(stdout); }
    }
  }
  st->sumtr+=sumtr; st->cnt+=len;
  if(maxtr>st->maxtr || (maxtr==st->maxtr && argN<st->argN)){ st->maxtr=maxtr; st->argN=argN; }
}

int main(int argc,char**argv){
  u64 NLO=strtoull(argv[1],0,10), NHI=strtoull(argv[2],0,10); int th=atoi(argv[3]);
  u64 nch=(NHI-NLO+CH-1)/CH;
  St tot; memset(&tot,0,sizeof tot);
  double t0=omp_get_wtime();
  #pragma omp parallel num_threads(th)
  {
    uint64_t *bm=malloc(CH/8+64);
    #pragma omp for schedule(dynamic,1)
    for(u64 k=0;k<nch;k++){
      u64 a=NLO+k*CH, e=a+CH; if(e>NHI) e=NHI;
      St st; memset(&st,0,sizeof st);
      do_chunk(a,e,&st,bm);
      #pragma omp critical
      {
        if(st.maxtr>tot.maxtr || (st.maxtr==tot.maxtr && st.argN<tot.argN)){ tot.maxtr=st.maxtr; tot.argN=st.argN; }
        tot.sumtr+=st.sumtr; tot.cnt+=st.cnt; tot.bad+=st.bad; tot.direct+=st.direct;
        fprintf(stderr,"chunk n in [%llu,%llu): maxtrials=%llu at N=%llu direct=%llu bad=%llu t=%.1f\n",(unsigned long long)a,(unsigned long long)e,
          (unsigned long long)st.maxtr,(unsigned long long)st.argN,(unsigned long long)st.direct,(unsigned long long)st.bad,omp_get_wtime()-t0);
      }
    }
    free(bm);
  }
  printf("DONE n in [%llu,%llu) (N=12n+5 up to %llu): checked=%llu counterexamples=%llu max trials=%llu at N=%llu sum trials=%llu direct-finished=%llu time=%.1fs threads=%d\n",
    (unsigned long long)NLO,(unsigned long long)NHI,(unsigned long long)(12*(NHI-1)+5),(unsigned long long)tot.cnt,(unsigned long long)tot.bad,
    (unsigned long long)tot.maxtr,(unsigned long long)tot.argN,(unsigned long long)tot.sumtr,(unsigned long long)tot.direct,omp_get_wtime()-t0,th);
  return 0;
}
