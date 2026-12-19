// Rows a b c d e / f g h i j k l, lower half rotated by 180 degrees.
// Coordinates (y,z) of these cells, with x fixed to 0 and then 1:
// 13 23 22 32 31 / 03 13 12 22 21 31 30. Lower: complement all coordinates in 3.
// Put 1 in the top half; use y <-> z to order the top pairs {a,b} and {d,e}.
// This retains 3 of the 12 orientations in each D6 orbit.
// Always run all half-pairs. Use 1 0 SECONDS to override the 30-second limit.
#include <algorithm>
#include <atomic>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
#include <thread>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using U=unsigned;
using Count=unsigned long long;
constexpr U all=0xffffff;
int sum(U v){int n=0;for(;v;v&=v-1)n+=1+__builtin_ctz(v);return n;}
U rows[820];
struct Pair{int a,b;U mask;};
struct Wing{U bits;int residual,val,offset;};
struct Block{int next;int16_t xy[24];};
struct Stats{Count halves=0,stored=0,probes=0,hits=0,matches=0;};
struct Worker{
 int head[65536]; vector<Block> blocks;
 Stats st;
 template<bool save> void half(U m){
   int index[25]={};int n=0;
   for(U t=m;t;t&=t-1)index[1+__builtin_ctz(t)]=n++;
   n=0;for(U t=all^m;t;t&=t-1)index[1+__builtin_ctz(t)]=n++;
   for(U row:rows)if((row&m)==row){
     U in=m^row;
     int v[5],u[7];int r=0;
     for(U t=row;t;t&=t-1)v[r++]=1+__builtin_ctz(t);
     r=0;for(U t=in;t;t&=t-1)u[r++]=1+__builtin_ctz(t);
     Pair p[10];int cnt[10]={};Wing wings[10][42];
     int np=0;
     for(int a=0;a<5;++a)for(int b=a+1;b<5;++b,++np){
       p[np]={v[a],v[b],(1u<<a)|(1u<<b)};
       int residual=75-v[a]-v[b];
       for(int i=0;i<7;++i)for(int j=i+1;j<7;++j){
         int F=residual-u[i]-u[j];
         if(F<1||F>24||(m&(1u<<(F-1))))continue;
         U bits=(1u<<(u[i]-1))|(1u<<(u[j]-1));
         for(int f:{u[i],u[j]}){
           wings[np][cnt[np]++]={bits,F,f,u[i]+u[j]-f};
         }
       }
     }
     for(int a=0;a<10;++a)for(int b=save?a+1:0;b<10;++b){
       if(p[a].mask&p[b].mask)continue;
       for(int i=0;i<cnt[a];++i){
         Wing w=wings[a][i];
         for(int j=0;j<cnt[b];++j){
           Wing z=wings[b][j];if(w.bits&z.bits)continue;
           // y3 has the right wing, z3 the left. They force the opposite f,l.
           if(w.residual==z.residual)continue;
           int own=16*index[w.val]+index[z.val];
           int opposite=16*index[z.residual]+index[w.residual];
           int key=save?256*own+opposite:256*opposite+own;
           if(!save){++st.probes;if(head[key]<0)continue;}
           U rem=in^w.bits^z.bits;
           int vals[3];for(int k=0;k<3;++k,rem&=rem-1)vals[k]=1+__builtin_ctz(rem);
           // Top uses transformed coordinates y1+f-opposite_f, z1+l-opposite_l.
           int y=w.offset,zz=z.offset;
           if(save){
             y+=w.val-z.residual;
             zz+=z.val-w.residual;
           }
           int16_t xy[24];int q=0;
           for(int h=0;h<3;++h)for(int j1=0;j1<3;++j1)if(h!=j1){
             int base=(y+vals[h])*128+zz+vals[j1];
             for(int s:{p[a].a,p[a].b})for(int t:{p[b].a,p[b].b})xy[q++]=base+128*s+t;
           }
           if(save){
             Block rec;rec.next=head[key];copy(xy,xy+24,rec.xy);head[key]=(int)blocks.size();blocks.push_back(rec);
           }else for(int l=head[key];l>=0;l=blocks[l].next){
             ++st.hits;
             const int16_t* src=blocks[l].xy;
             unsigned ct=0;
             for(int k=0;k<24;++k){
               for(int t=0;t<24;++t)ct+=(src[t]==xy[k]);
             }
             st.matches+=ct;
           }
         }
       }
     }
   }
 }
 void run(U m){
   fill(head,head+65536,-1); blocks.clear();
   half<true>(m);st.stored+=blocks.size();half<false>(m^all);++st.halves;
 }
};
int main(int argc,char**argv){
 auto start=Clock::now();
 int budget=30;
 if(argc!=1){
   if(argc!=4||string_view(argv[1])!="1"||string_view(argv[2])!="0")return 2;
   string_view seconds=argv[3];
   auto end=seconds.data()+seconds.size();
   auto parsed=from_chars(seconds.data(),end,budget);
   if(parsed.ec!=errc{}||parsed.ptr!=end||budget<=0)return 2;
 }
 vector<U> masks;int nr=0;
 for(U m=1;m<=all;++m){
   int k=__builtin_popcount(m);
   if(k==5&&sum(m)==75){if(nr>=820)abort();rows[nr++]=m;}
   if(k==12&&(m&1)&&sum(m)==150)masks.push_back(m);
 }
 if(nr!=820||masks.size()!=30554)abort();
 atomic<size_t> idx{0};Stats result[2];
 auto fn=[&](int i){
   Worker worker;worker.blocks.reserve(100000);
   while(Clock::now()-start<chrono::seconds(budget)){
     size_t k=idx++;if(k>=masks.size())break;
     worker.run(masks[k]);
   }
   result[i]=worker.st;
 };
 thread bg(fn,1);fn(0);bg.join();
 Stats s;
 for(auto t:result){s.halves+=t.halves;s.stored+=t.stored;s.probes+=t.probes;s.hits+=t.hits;s.matches+=t.matches;}
 double time=chrono::duration<double>(Clock::now()-start).count();
 printf("pairs=%llu stored=%llu probes=%llu hits=%llu matches=%llu time=%.4f\n",s.halves,s.stored,s.probes,s.hits,s.matches,time);
 if(s.halves!=masks.size())return 1;
 if(s.matches%3!=0)return 3;
 printf("labelled=%llu D6=%llu remainder=%llu\n",4*s.matches,s.matches/3,s.matches%3);
 return 0;
}
