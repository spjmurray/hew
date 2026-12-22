#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
static double now_s(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec/1e9;}
#define AN (1u<<22)
volatile uint32_t sink,flag;
int main(void){
    uint32_t *a=malloc((size_t)AN*4),*b=malloc((size_t)AN*4),*o=malloc((size_t)AN*4);
    for(uint32_t i=0;i<AN;i++){a[i]=i*2654435761u;b[i]=i*40503u;}
    double t0; uint32_t carry=0;
    for(int w=0;w<3;w++) for(uint32_t i=0;i<AN;i++) o[i]=a[i]+b[i];  /* warm */
    printf("%-46s %10s %8s\n","element-wise add (independent lanes)","ns/elem","vs 1");

    t0=now_s();
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++) o[i]=a[i]+b[i];
    sink=o[7]; double p=(now_s()-t0)/(8.0*AN)*1e9;

    t0=now_s(); carry=0;
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++){
        uint32_t x=a[i]+b[i]; carry|=(x<a[i]); o[i]=x; }
    sink=o[7]; flag=carry; double bl=(now_s()-t0)/(8.0*AN)*1e9;

    t0=now_s(); carry=0;
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++){
        uint32_t x; if(__builtin_add_overflow(a[i],b[i],&x)){carry++;x=0;} o[i]=x; }
    sink=o[7]; flag=carry; double br=(now_s()-t0)/(8.0*AN)*1e9;

    printf("%-46s %10.3f %7.2fx\n","  unchecked",p,1.0);
    printf("%-46s %10.3f %7.2fx\n","  branchless, carry as data",bl,bl/p);
    printf("%-46s %10.3f %7.2fx\n","  trapping (branch per element)",br,br/p);
    free(a);free(b);free(o); return 0;
}
