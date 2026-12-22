#include <algorithm>

#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
constexpr int R=2,C=4,S=R*C,K=256;

using ll=long long;
using wide=__int128;
constexpr ll U=100000000000000LL;
// Units of width and height are 1/3^a and 1/5^b.
// Weights have units 10^-6 and prices have units 10^-13.
ll up(wide a,wide b){return ll((a+b-1)/b);}
ll power(ll x,int j){ll y=1;while(j-->0)y*=x;return y;}
constexpr ll scale=1000000LL,rate=10000000000000LL;
// An upper bound for u/k + v(1-1/k), when u <= v.
// For k=1 use the exact value. Otherwise round 1/k down in units of 2^-63.
struct Blend{
    int k;
    ll r;
    explicit Blend(int m):k(m),r(k>1 ? ll((wide(1)<<63)/k) : 0){}
    inline ll operator()(ll u,ll v)const{
        if(k==1)return u;
        return v-ll((wide(v-u)*r)>>63);
    }
};
using T=ll;
int cap3=99,cap5=99;
ll nx=0,ny=0;
struct Edge{
 int a,b,d;
 T f[S][5][8]; // base and after mixed increment
 void init(int i,int j,const T*X,const T*Y,const T*W,const T*L){
  a=min(i,cap3);b=min(j,cap5);d=a*b+a+b;
  ll px=power(3,i+1),py=power(5,j+1);
  for(int t=0;t<S;t++){
    T x=X[t],y=Y[t];
    ll xx=0,yy=0;
    {
       xx=min(x,nx/px)-(a==cap3 ? 0:min(x,nx/(px*3)));
       yy=min(y,ny/py)-(b==cap5 ? 0:min(y,ny/(py*5)));
    }
    for(int n=1;n<=4;n++)for(int mask=0;mask<8;mask++){
       int z=n+(mask&1?a:0)+(mask&2?b:0)+(mask&4?d:0);
       {
         f[t][n][mask]=up((wide)xx*yy*W[t]*L[z]*(U/rate),(wide)nx*ny*scale);
       }
    }
  }
 }
 // Increment table if forcing the row of pair (2,0), column of (0,2) and cell of (2,1).
 void solve(const int*n,T accum[S][S]){
  int aa=a?R:1,bb=b?C:1;
  T X[S][S],X0[S],rbase[R]={},cbase[C]={};
  T st=0;
  for(int i=0;i<S;i++){
    auto p=f[i][n[i]];
    st+=p[0];rbase[i/C]+=p[1]-p[0];cbase[i%C]+=p[2]-p[0];
  }
  T maxr[R][S]={},maxc[C][S]={},maxall[S]={};
  T maxr0[R]={},maxc0[C]={},maxall0=0;
  for(int r=0;r<aa;r++)for(int c=0;c<bb;c++){
   int i=r*C+c;
   auto v=f[i][n[i]];
   T bas=st+rbase[r]+cbase[c]+v[3]+v[0]-v[1]-v[2];

   T mx=0;
   for(int t=0;t<S;t++){
      auto q=f[t][n[t]];
      int m=(t/C==r)+2*(t%C==c);
      T z=bas+(q[m+4]-q[m]);X[i][t]=z;
      maxr[r][t]=max(maxr[r][t],z);
      maxc[c][t]=max(maxc[c][t],z);
      maxall[t]=max(maxall[t],z);
      mx=max(mx,z);
   }
   X0[i]=mx;maxr0[r]=max(maxr0[r],mx);maxc0[c]=max(maxc0[c],mx);maxall0=max(maxall0,mx);
  }
  Blend row(a),col(b),cell(d);
  for(int r=0;r<R;r++)for(int c=0;c<C;c++){
    int i=r*C+c;int ii=(a?r*C:0)+(b?c:0);
    auto comb=[&](T x,T xr,T xc,T xm)->T{
      T gg=a?row(x,xc):xc;
      T hh=a?row(xr,xm):xm;
      return b?col(gg,hh):hh;
    };
    T m=comb(X0[ii],maxr0[r],maxc0[c],maxall0);
    if(!a){for(T&t:accum[i])t+=m;continue;}
    for(int t=0;t<S;t++){
       T v=comb(X[ii][t],maxr[r][t],maxc[c][t],maxall[t]);
       accum[i][t]+=cell(v,m);
    }
  }
 }
};
T eval(int an,int bn,const T*X,const T*Y,const T*W,const T*L){
 vector<Edge> edges((an+1)*(bn+1));int b=0;
 for(int i=0;i<=an;i++)for(int j=0;j<=bn;j++)edges[b++].init(i,j,X,Y,W,L);
 T best=0;
 // Each of the 2*4*8 first targets has 2*4*8 secondary choices.
 for(int ic=0;ic<S*S;ic++){
    int n[S];
    for(int i=0;i<S;i++)n[i]=1+(i/C==ic/S/C)+(i%C==ic/S%C)+(i==ic%S);
    T a[S][S]={};
    for(auto &k:edges) k.solve(n,a);
    for(int i=0;i<S;i++)for(int j=0;j<S;j++)best=max(best,a[i][j]);
 }
 return best;
}
#include <cassert>
int main(){

  int a,b,jobs,nr;
  while(cin>>a>>b>>jobs>>nr){
   assert(a>=3&&a<=12&&b>=2&&b<=8&&(a+1)*(b+1)<K&&jobs>0&&nr>0);
   nx=power(3,a);ny=power(5,b);cap3=a-1;cap5=b-1;
   assert(nx*ny<1000000000);
   vector<array<ll,K>> L(nr);
   for(auto &v:L){
     for(int i=0;i<=(a+1)*(b+1);i++){
       cin>>v[i];assert(v[i]>=0&&v[i]<=100*rate);
     }
     assert(is_sorted(v.begin(),v.begin()+1+(a+1)*(b+1)));
   }
   vector<array<ll,S>> X(jobs),Y(jobs),W(jobs);
   for(int i=0;i<jobs;i++){
      for(auto&x:X[i]){cin>>x;assert(x>=0&&x<=nx/3);}
      for(auto&y:Y[i]){cin>>y;assert(y>=0&&y<=ny/5);}
      for(auto&w:W[i]){cin>>w;assert(w>=0&&w<=scale);}
   }
   if(!cin)return 3;
   vector<wide> totals(jobs);
   #pragma omp parallel for schedule(dynamic)
   for(int i=0;i<jobs;i++){
      wide s=0;
      for(int j=0;j<nr;j++)
        s+=eval(cap3,cap5,X[i].data(),Y[i].data(),W[i].data(),L[j].data());
      totals[i]=s;
   }
   for(auto v:totals){assert(v>=0&&v<1000*U);cout<<ll(v)<<" ";}
   cout<<endl;
  }
  return cin.eof()?0:2;
}
