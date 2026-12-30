// MO 418058 simple per-N search (validation of t4_sieve): for N = 12n+5, n in [NLO,NHI),
// try pairs (y,z) by d = y+z ascending, then z ascending; x from the quadratic 2x^2 + (yz)x + 5y^2+9z^2 - N = 0.
// Also verifies the found (x,y,z) by direct evaluation.  Prints max trials, argmax, sum of trials.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64;
int main(int argc,char**argv){
  u64 NLO=strtoull(argv[1],0,10), NHI=strtoull(argv[2],0,10);
  u64 maxtr=0,argN=0,sumtr=0,bad=0;
  for(u64 n=NLO;n<NHI;n++){
    u64 N=12*n+5, tr=0; int found=0;
    for(u64 d=0;!found;d++){
      int any=0;
      for(u64 z=0;z<=d;z++){
        u64 y=d-z, c=5*y*y+9*z*z; tr++;
        if(c>N) continue; any=1;
        u64 b=y*z, D=b*b+8*(N-c), s=(u64)sqrt((double)D);
        while(s*s>D) s--; while((s+1)*(s+1)<=D) s++;
        if(s*s==D && s>=b && ((s-b)&3)==0){
          u64 x=(s-b)/4;
          if(2*x*x+5*y*y+9*z*z+x*y*z!=N){ printf("VERIFY FAIL N=%llu\n",(unsigned long long)N); return 1; }
          found=1; if(NHI-NLO==1) printf("N=%llu = 2*%llu^2 + 5*%llu^2 + 9*%llu^2 + %llu*%llu*%llu (trials=%llu)\n",(unsigned long long)N,(unsigned long long)x,(unsigned long long)y,(unsigned long long)z,(unsigned long long)x,(unsigned long long)y,(unsigned long long)z,(unsigned long long)tr); break;
        }
      }
      if(!any) break;
    }
    if(!found){ bad++; printf("NO REPRESENTATION N=%llu\n",(unsigned long long)N); continue; }
    sumtr+=tr; if(tr>maxtr){maxtr=tr; argN=N;}
  }
  printf("DIRECT n in [%llu,%llu): counterexamples=%llu max trials=%llu at N=%llu sum trials=%llu\n",
    (unsigned long long)NLO,(unsigned long long)NHI,(unsigned long long)bad,(unsigned long long)maxtr,(unsigned long long)argN,(unsigned long long)sumtr);
  return 0;
}
