#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
static void reverse(u32*p,u32 top){u32 lo=0,hi=top;while(lo<hi){u32 t=p[lo];p[lo]=p[hi];p[hi]=t;lo++;hi--;}}
static void rotate(u32*p,u32 r){u32 f=p[0];for(u32 i=0;i<r;i++)p[i]=p[i+1];p[r]=f;}
static u32 flips(u32*p){u32 n=0,f=p[0];while(f!=0&&n<1000){reverse(p,f);f=p[0];n++;}return n;}
static void next(u32*p,u32*c,u32 n){for(u32 r=1;r<n;r++){rotate(p,r);if(c[r]<r){c[r]++;return;}c[r]=0;}}
int main(int a,char**v){u32 n=atoi(v[1]),p[12],c[12]={0},q[12],max=0;u64 total=1,even=0,odd=0;
for(u32 i=0;i<12;i++)p[i]=i;for(u32 i=2;i<=n;i++)total*=i;
for(u64 k=0;k<total;k++){memcpy(q,p,sizeof p);u32 f=flips(q);if(f>max)max=f;if(k%2==0)even+=f;else odd+=f;next(p,c,n);}
printf("%lld max %u\n",(long long)(even-odd),max);}
