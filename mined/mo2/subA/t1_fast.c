// MO 418213 fast checker.
// Eberhard's form: x_0 = 2n-1, x_m = x_{m-1} + gcd(x_{m-1}, n-m) - 1 (1 <= m <= n-1); stop at first prime.
// Since x is odd, gcd(x, n-m) = gcd(x, t) with t = x - 2(n-m) (odd).  Between jumps t increases by 2 per step,
// so the next jump is at the smallest odd t' >= t sharing a prime factor with x, i.e.
//   t' = min over primes p | x of (smallest odd multiple of p that is >= t).
// After a jump with g = gcd(x,t'):  x += g-1, t = t' + g + 1.  The jump step index is m = (t'+1-D)/2,
// D = x - (2n-1) before the jump.  The process ends (counterexample) if t' > x-2 (i.e. m > n-1) while x is composite.
// Prime factors of x come from a segmented factor sieve over the window of odd x in [L, H).
// Values outside the window are factored by trial division (slow path), primality there by deterministic MR.
//
// Usage: t1_fast NSTART NEND [threads] [logfile]   checks all n in [NSTART, NEND)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
#include <time.h>

typedef unsigned __int128 u128;
typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;

#define PLIM (1u<<18)          /* trial/sieve primes up to 2^18: factoring valid for x < 2^36 */
#define MAXF 10                /* max distinct sieving primes stored per entry */
#define BN (1u<<21)            /* n per block */
#define MARGIN (1u<<22)        /* extra x-range beyond 2*(N0+BN) */
#define SUB (1u<<15)           /* sieve sub-block (entries) */

static u32 *primes; static int np;     // odd primes < PLIM
static u64 *pinv, *plim;

static inline u64 mulmod(u64 a, u64 b, u64 m){ return (u64)((u128)a*b % m); }
static u64 powmod(u64 a, u64 e, u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static int is_prime_mr(u64 n){   // deterministic for all 64-bit n (first 12 prime bases)
  static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){
    u64 x=powmod(B[i],d,n);
    if(x==1||x==n-1) continue;
    int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} }
    if(!ok) return 0;
  }
  return 1;
}
static inline u64 gcd64(u64 a, u64 b){
  if(!a) return b; if(!b) return a;
  int sh=__builtin_ctzll(a|b); a>>=__builtin_ctzll(a);
  do{ b>>=__builtin_ctzll(b); if(a>b){u64 t=a;a=b;b=t;} b-=a; }while(b);
  return a<<sh;
}
static inline u64 next_odd_mult(u64 t, u64 p){ // smallest odd multiple of odd p that is >= t (t>=1)
  if(p>=t) return p;
  u64 q=(t+p-1)/p; q|=1; return q*p;
}

typedef struct {
  u64 L, H, W;    // window: odd x in [L,H), W entries, x = L + 2i
  u64 *r; u8 *cnt; u16 *pl; u64 *nxt; int npw;
} Win;

static void win_alloc(Win *w, u64 W){
  w->W=W; w->r=malloc(W*8); w->cnt=malloc(W); w->pl=malloc(W*MAXF*2); w->nxt=malloc((size_t)np*8);
  if(!w->r||!w->cnt||!w->pl||!w->nxt){ fprintf(stderr,"alloc fail\n"); exit(1); }
}
static void win_sieve(Win *w, u64 L, u64 H){
  w->L=L; w->H=H; u64 W=(H-L)/2; if(W>w->W){fprintf(stderr,"window too big\n"); exit(1);}
  int npw=0; while(npw<np && (u64)primes[npw]*primes[npw] < H) npw++;
  if(npw==np && (u64)PLIM*PLIM < H){ fprintf(stderr,"PLIM too small\n"); exit(1); }
  w->npw=npw;
  for(int k=0;k<npw;k++){
    u64 p=primes[k]; u64 q=((L+p-1)/p)*p; if(!(q&1)) q+=p; if(q==p) q+=2*p; // skip x=p itself
    w->nxt[k]=(q-L)/2;
  }
  for(u64 s=0;s<W;s+=SUB){
    u64 e=s+SUB; if(e>W) e=W;
    for(u64 i=s;i<e;i++){ w->r[i]=L+2*i; w->cnt[i]=0; }
    for(int k=0;k<npw;k++){
      u64 i=w->nxt[k]; if(i>=e) continue;
      u64 p=primes[k], iv=pinv[k], lm=plim[k];
      for(;i<e;i+=p){
        u8 c=w->cnt[i]; if(c<MAXF) w->pl[i*MAXF+c]=(u16)k; w->cnt[i]=c+1;
        u64 rr=w->r[i]*iv; while(rr*iv<=lm) rr*=iv; w->r[i]=rr;
      }
      w->nxt[k]=i;
    }
  }
}

// slow path: factor x by trial division (x < 2^36), return next hit
static u64 slow_hit(u64 x, u64 t){
  if(x>=(u64)PLIM*PLIM){ fprintf(stderr,"x too large for slow path\n"); exit(2); }
  u64 best=UINT64_MAX, r=x;
  for(int k=0;k<np;k++){
    u64 p=primes[k]; if(p*p>r) break;
    if(r%p==0){ while(r%p==0) r/=p; u64 c=next_odd_mult(t,p); if(c<best) best=c; }
  }
  if(r>1){ u64 c=next_odd_mult(t,r); if(c<best) best=c; }
  return best;
}

typedef struct { u64 maxsteps, argsteps, maxjumps, argjumps, maxdrift, argdrift, slow, bad, sumx, sumsteps, sumjumps, cnt; u64 hist[64]; } Stats;

static void process_block(Win *w, u64 N0, u64 N1, Stats *st, FILE *lg){
  u64 L=2*N0-1, H=2*N1-1+MARGIN; if(L<3) L=3;  // x >= 3
  win_sieve(w,L,H);
  const u64 *R=w->r; const u8 *C=w->cnt; const u16 *PL=w->pl;
  for(u64 n=N0;n<N1;n++){
    u64 x=2*n-1, steps=0, jumps=0, D=0;
    u64 i=(x-L)>>1;
    if(R[i]!=x){
      u64 t=1;
      for(;;){
        u64 tp;
        if(x<H && C[(x-L)>>1]<=MAXF){
          i=(x-L)>>1; int c=C[i]; const u16 *lst=PL+i*MAXF; tp=UINT64_MAX; int done=0;
          for(int j=0;j<c;j++){
            u64 p=primes[lst[j]];
            if(p>=t){ if(p<tp) tp=p; done=1; break; }
            u64 q=(t+p-1)/p; q|=1; u64 cand=q*p; if(cand<tp) tp=cand;
          }
          if(!done){ u64 rr=R[i]; if(rr>1){ u64 cand=next_odd_mult(t,rr); if(cand<tp) tp=cand; } }
        } else { tp=slow_hit(x,t); st->slow++; }
        if(tp>x-2){ // no further jump: x_{n-1} = x composite
          st->bad++;
          fprintf(lg,"COUNTEREXAMPLE n=%llu x=%llu\n",(unsigned long long)n,(unsigned long long)x); fflush(lg);
          printf("COUNTEREXAMPLE n=%llu x=%llu\n",(unsigned long long)n,(unsigned long long)x); fflush(stdout);
          steps=n-1; break;
        }
        u64 g=gcd64(x,tp);
        u64 mj=(tp+1-D)/2;
        x+=g-1; D+=g-1; t=tp+g+1; jumps++;
        int pr = (x<H) ? (R[(x-L)>>1]==x) : is_prime_mr(x);
        if(pr){ steps=mj; break; }
      }
    }
    if(steps>st->maxsteps){st->maxsteps=steps; st->argsteps=n;}
    if(jumps>st->maxjumps){st->maxjumps=jumps; st->argjumps=n;}
    if(D>st->maxdrift){st->maxdrift=D; st->argdrift=n;}
    st->sumx+=x; st->sumsteps+=steps; st->sumjumps+=jumps; st->cnt++;
    st->hist[steps?64-__builtin_clzll(steps):0]++;
  }
}

static void merge(Stats *a, const Stats *b){
  if(b->maxsteps>a->maxsteps || (b->maxsteps==a->maxsteps && b->argsteps<a->argsteps && b->maxsteps)){a->maxsteps=b->maxsteps;a->argsteps=b->argsteps;}
  if(b->maxjumps>a->maxjumps || (b->maxjumps==a->maxjumps && b->argjumps<a->argjumps && b->maxjumps)){a->maxjumps=b->maxjumps;a->argjumps=b->argjumps;}
  if(b->maxdrift>a->maxdrift || (b->maxdrift==a->maxdrift && b->argdrift<a->argdrift && b->maxdrift)){a->maxdrift=b->maxdrift;a->argdrift=b->argdrift;}
  a->slow+=b->slow; a->bad+=b->bad; a->sumx+=b->sumx; a->sumsteps+=b->sumsteps; a->sumjumps+=b->sumjumps; a->cnt+=b->cnt;
  for(int i=0;i<64;i++) a->hist[i]+=b->hist[i];
}

int main(int argc,char**argv){
  u64 NS=strtoull(argv[1],0,10), NE=strtoull(argv[2],0,10);
  int th = argc>3 ? atoi(argv[3]) : 1;
  FILE *lg = argc>4 ? fopen(argv[4],"a") : stdout;
  if(NS<2) NS=2;
  // primes
  u8 *comp=calloc(PLIM,1); primes=malloc(PLIM*4); np=0;
  for(u32 i=3;i<PLIM;i+=2){ if(!comp[i]){ primes[np++]=i; for(u64 j=(u64)i*i;j<PLIM;j+=2*i) comp[j]=1; } }
  pinv=malloc(np*8); plim=malloc(np*8);
  for(int k=0;k<np;k++){ u64 p=primes[k], v=p; for(int it=0;it<6;it++) v*=2-p*v; pinv[k]=v; plim[k]=UINT64_MAX/p; }
  u64 nb=(NE-NS+BN-1)/BN;
  Stats tot; memset(&tot,0,sizeof tot);
  double t0=omp_get_wtime();
  fprintf(lg,"START range [%llu,%llu) threads=%d blocks=%llu\n",(unsigned long long)NS,(unsigned long long)NE,th,(unsigned long long)nb); fflush(lg);
  #pragma omp parallel num_threads(th)
  {
    Win w; win_alloc(&w, BN+MARGIN/2+4);
    #pragma omp for schedule(dynamic,1)
    for(u64 b=0;b<nb;b++){
      u64 N0=NS+b*BN, N1=N0+BN; if(N1>NE) N1=NE;
      Stats st; memset(&st,0,sizeof st);
      process_block(&w,N0,N1,&st,lg);
      #pragma omp critical
      {
        merge(&tot,&st);
        fprintf(lg,"BLOCK [%llu,%llu) bad=%llu maxsteps=%llu@%llu maxjumps=%llu@%llu maxdrift=%llu@%llu slow=%llu sumx=%llu sumsteps=%llu sumjumps=%llu t=%.1f\n",
          (unsigned long long)N0,(unsigned long long)N1,(unsigned long long)st.bad,(unsigned long long)st.maxsteps,(unsigned long long)st.argsteps,
          (unsigned long long)st.maxjumps,(unsigned long long)st.argjumps,(unsigned long long)st.maxdrift,(unsigned long long)st.argdrift,
          (unsigned long long)st.slow,(unsigned long long)st.sumx,(unsigned long long)st.sumsteps,(unsigned long long)st.sumjumps,omp_get_wtime()-t0);
        fflush(lg);
      }
    }
    free(w.r); free(w.cnt); free(w.pl); free(w.nxt);
  }
  fprintf(lg,"DONE range [%llu,%llu): n checked=%llu counterexamples=%llu maxsteps=%llu at n=%llu maxjumps=%llu at n=%llu maxdrift=%llu at n=%llu slowpath=%llu time=%.1fs threads=%d\n",
    (unsigned long long)NS,(unsigned long long)NE,(unsigned long long)tot.cnt,(unsigned long long)tot.bad,(unsigned long long)tot.maxsteps,(unsigned long long)tot.argsteps,
    (unsigned long long)tot.maxjumps,(unsigned long long)tot.argjumps,(unsigned long long)tot.maxdrift,(unsigned long long)tot.argdrift,(unsigned long long)tot.slow,omp_get_wtime()-t0,th);
  fprintf(lg,"CHECKSUM sumx=%llu sumsteps=%llu sumjumps=%llu\n",(unsigned long long)tot.sumx,(unsigned long long)tot.sumsteps,(unsigned long long)tot.sumjumps);
  fprintf(lg,"HIST steps (bucket b: 2^(b-1) <= steps < 2^b; b=0: steps=0):");
  for(int i=0;i<64;i++) if(tot.hist[i]) fprintf(lg," %d:%llu",i,(unsigned long long)tot.hist[i]);
  fprintf(lg,"\n"); fflush(lg);
  return 0;
}
