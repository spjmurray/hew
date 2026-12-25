#include <map>
#include <cstdio>
#include <cstdint>
#include <unistd.h>
static uint32_t key(uint32_t i){uint32_t x=i*2654435761u;x=(x^x>>15)*2246822507u;x=(x^x>>13)*3266489909u;return x^x>>16;}
static uint32_t other(uint32_t i,uint32_t n){return (uint64_t)i*7919%n;}
int main(){unsigned n,p;if(scanf("%u %u",&n,&p)!=2)return 1;auto&m=*new std::map<uint32_t,uint32_t>;for(uint32_t i=0;i<n;i++)m[key(i)]=i;
if(p>=1){uint32_t h=0;for(uint32_t i=0;i<n;i++)h+=m.count(key(other(i,n)));printf("%u",h);}
if(p>=2)for(uint32_t i=0;i<n;i++)m.erase(key(other(i,n)));
printf("%02zu",m.size());}
