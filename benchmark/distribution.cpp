// Independent D6 canonical counter. Upper and lower rows written in local order
// a b c d e / f g h i j k l. Lower half is turned 180 degrees.
// Fix f as the least of the 12 cells incident to vertices of the hexagon.
#include <algorithm>
#include <charconv>
#include <string_view>
#include <atomic>
#include <thread>
#include <chrono>
#include <vector>
#include <cstdio>
#include <cstdlib>
using namespace std;
using Clock=chrono::steady_clock;
using Mask=unsigned;
int first(Mask m){return 1+__builtin_ctz(m);}
int total(Mask m){int s=0;for(;m;m&=m-1)s+=first(m);return s;}
constexpr Mask ALL=(1u<<24)-1;
bool has(Mask m,int k){return unsigned(k-1)<24&&(m&(1u<<(k-1)));}
vector<Mask> rows,sets;
struct Item{int next;unsigned short sig[24];};
struct Local{
 vector<int> head=vector<int>(25*25*25*25,-1);
 vector<int> used;
 vector<Item> data;
 long long count=0;int done=0;long long by_min[25]{};
 template<bool top>void generate(Mask m){
   for(Mask r:rows)if((r&m)==r){
     Mask inner=m^r;
     for(Mask cc=r;cc;cc&=cc-1){
       int c=first(cc);Mask ends=r^(cc&-cc);
       int low=first(ends);
       for(Mask aa=ends;aa;aa&=aa-1){
         Mask bb=aa&(aa-1);
         for(;bb;bb&=bb-1){
           int a=first(aa),b=first(bb);
           Mask rest=ends^(aa&-aa)^(bb&-bb);
           int d=first(rest),e=first(rest&(rest-1));
           for(Mask ff=inner;ff;ff&=ff-1){
             int f=first(ff);if(top&&f>=low)break;
             Mask more=inner^(ff&-ff);
             for(Mask gg=more;gg;gg&=gg-1){
               int g=first(gg),Z=75-(a+b+f+g);
               if(!has(ALL^m,Z)||(top&&Z<=f))continue;
               Mask tail=more^(gg&-gg);
               for(Mask ll=tail;ll;ll&=ll-1){
                 int l=first(ll);if(top&&l<=f)continue;
                 Mask last=tail^(ll&-ll);
                 for(Mask kk=last;kk;kk&=kk-1){
                   int k=first(kk),Y=75-(d+e+k+l);
                   if(!has(ALL^m,Y)||Y==Z)continue;
                   if(top?(Y<=f):(Y>=min({low,f,l,Z})))continue;
                   int id=top?((f*25+l)*25+Y)*25+Z:((Y*25+Z)*25+f)*25+l;
                   if(!top&&head[id]<0)continue;
                   Mask mid=last^(kk&-kk);
                   Item item;int n=0;
                   for(Mask hh=mid;hh;hh&=hh-1){
                     int h=first(hh);Mask ij=mid^(hh&-hh);
                     for(Mask jj=ij;jj;jj&=jj-1){
                       int j=first(jj),i=first(ij^(jj&-jj));
                       for(int x:{a,b})for(int w:{d,e}){
                         // Direct y1,z1 versus missing y2,z2.
                         int y=top?x+g+h:75-(a+b-x+c+i+j);
                         int z=top?w+k+j:75-(d+e-w+c+h+i);
                         item.sig[n++]=(y+64)*256+z+64;
                       }
                     }
                   }
                   if(top){
                     item.next=head[id]; if(item.next<0)used.push_back(id);
                     head[id]=data.size();data.push_back(item);
                   }else for(int t=head[id];t>=0;t=data[t].next){
                     unsigned matches=0;
                     for(auto v:item.sig)for(auto u:data[t].sig)matches+=u==v;
                     count+=matches; by_min[Y]+=matches;
                   }
                 }
               }
             }
           }
         }
       }
     }
   }
 }
 void run(Mask m){
   generate<true>(m);if(!used.empty())generate<false>(ALL^m);
   for(int id:used)head[id]=-1;
   used.clear();data.clear();++done;
 }
};
int main(int argc,char**argv){
 auto start=Clock::now();int seconds=35;
 if(argc!=1){
   if(argc!=2)return 2;
   string_view arg=argv[1];
   auto end=arg.data()+arg.size();
   auto parsed=from_chars(arg.data(),end,seconds);
   if(parsed.ec!=errc{}||parsed.ptr!=end||seconds<=0)return 2;
 }
 for(Mask m=1;m<=ALL;++m){
   switch(__builtin_popcount(m)){
     case 5:if(total(m)==75)rows.push_back(m);break;
     case 12:if(total(m)==150)sets.push_back(m);break;
   }
 }
 atomic<int> next{0};Local worker[2];
 auto run=[&](int id){
   while(Clock::now()-start<chrono::seconds(seconds)){
     unsigned i=next++;if(i>=sets.size())break;worker[id].run(sets[i]);
   }
 };
 thread other(run,0);run(1);other.join();
 int done=worker[0].done+worker[1].done;
 printf("rows=%zu halves=%d/%zu canonical=%lld seconds=%.3f\n",rows.size(),done,sets.size(),worker[0].count+worker[1].count,chrono::duration<double>(Clock::now()-start).count());
 if(done!=int(sets.size()))return 1;
 for(int i=1;i<=24;++i)printf("%d,%lld\n",i,worker[0].by_min[i]+worker[1].by_min[i]);
 return 0;
}
