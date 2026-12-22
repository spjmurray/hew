#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
static double now_s(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec/1e9;}
#define AN (1u<<22)
volatile uint32_t sink; volatile uint32_t flag;
int main(void){
    uint32_t *buf=malloc((size_t)AN*4);
    for(uint32_t i=0;i<AN;i++) buf[i]=i*2654435761u;
    double t0; uint32_t acc,carry;
    printf("%-46s %10s %8s\n","16 MiB checksum, per-operation overflow","ns/elem","vs 1");

    t0=now_s(); acc=0;
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++) acc+=buf[i];
    sink=acc; double p=(now_s()-t0)/(8.0*AN)*1e9;

    t0=now_s(); acc=0; carry=0;
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++){
        uint32_t x; if(__builtin_add_overflow(acc,buf[i],&x)){carry++;x=0;} acc=x; }
    sink=acc; flag=carry; double b=(now_s()-t0)/(8.0*AN)*1e9;

    // branchless: the classic unsigned test, carry accumulated as data
    t0=now_s(); acc=0; carry=0;
    for(int r=0;r<8;r++) for(uint32_t i=0;i<AN;i++){
        uint32_t x=acc+buf[i]; carry|=(x<acc); acc=x; }
    sink=acc; flag=carry; double bl=(now_s()-t0)/(8.0*AN)*1e9;

    printf("%-46s %10.3f %7.2fx\n","  unchecked",p,1.0);
    printf("%-46s %10.3f %7.2fx\n","  trapping (branch per op)",b,b/p);
    printf("%-46s %10.3f %7.2fx\n","  branchless, carry as data",bl,bl/p);
    free(buf); return 0;
}
