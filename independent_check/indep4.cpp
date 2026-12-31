// Independent seed-free rigorous count, N=3, all arithmetic in Arb balls.
// u=z1-z3, v=z3-z2, w=z2-z1, u+v+w=0 : equilibrium <=> Z(u)=Z(v)=Z(w).
// Z(z)=pi cot pi z + sum_{m>=1} pi[cot pi(z+m tau)+cot pi(z-m tau)] + 2 pi i y,  z=x+tau y.
#include <flint/acb.h>
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <vector>
#include <map>
#include <array>
#include <tuple>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
using namespace std;
static slong P=70;
struct A{arb_t v;A(){arb_init(v);}A(double d){arb_init(v);arb_set_d(v,d);}A(const A&o){arb_init(v);arb_set(v,o.v);}A&operator=(const A&o){arb_set(v,o.v);return*this;}~A(){arb_clear(v);}};
struct K{acb_t v;K(){acb_init(v);}K(double d){acb_init(v);acb_set_d(v,d);}K(const K&o){acb_init(v);acb_set(v,o.v);}K(const A&a,const A&b){acb_init(v);acb_set_arb_arb(v,a.v,b.v);}K(const A&a){acb_init(v);acb_set_arb(v,a.v);}K&operator=(const K&o){acb_set(v,o.v);return*this;}~K(){acb_clear(v);}};
#define OP(o,f) A operator o(const A&a,const A&b){A r;arb_##f(r.v,a.v,b.v,P);return r;} K operator o(const K&a,const K&b){K r;acb_##f(r.v,a.v,b.v,P);return r;}
OP(+,add) OP(-,sub) OP(*,mul) OP(/,div)
A re(const K&k){A r;arb_set(r.v,acb_realref(k.v));return r;} A im(const K&k){A r;arb_set(r.v,acb_imagref(k.v));return r;}
A ab(const K&k){A r;acb_abs(r.v,k.v,P);return r;} A ab(const A&k){A r;arb_abs(r.v,k.v);return r;}
K cj(const K&k){K r;acb_conj(r.v,k.v);return r;}
bool lt(const A&a,const A&b){return arb_lt(a.v,b.v);} bool gt(const A&a,const A&b){return arb_gt(a.v,b.v);}
A pm(const A&r){A o;arb_t t;arb_init(t);arb_get_abs_ubound_arf(arb_midref(t),r.v,P);arb_add_error(o.v,t);arb_clear(t);return o;} // [-|r|,|r|]
A up(const A&r){A o;arb_get_abs_ubound_arf(arb_midref(o.v),r.v,P);return o;}
A mx(const A&a,const A&b){A r;arb_max(r.v,a.v,b.v,P);return r;}
bool fin(const K&k){return acb_is_finite(k.v);}
K tau,Q,I(A(0),A(1)),TPI;A pi,b,r0,at; A tailZ,tailp,taild; const int M=11;
void setup(){arb_const_pi(pi.v,P);b=im(tau);at=ab(tau);TPI=I*K(A(2)*pi);K e=TPI*tau;acb_exp(Q.v,e.v,P);r0=A(0)-pi/b;
 // |y|<=1 : |X|<=qq^(m-1), qq=e^{-2 pi b}
 A qq=ab(Q),t;arb_pow_ui(t.v,qq.v,M,P);A d=A(1)-t,g=A(1)-qq;
 tailZ=pm(A(4)*pi*t/(d*g));tailp=pm(A(8)*pi*pi*t/(d*d*g));taild=pm(A(16)*pi*pi*pi*A(2)*t/(d*d*d*g));}
// values at z=x+tau y (balls allowed), |y|<=1
void eval(const A&x,const A&y,K*Z,K*p,K*dp){
 K z=K(x)+tau*K(y),E,e=TPI*z;acb_exp(E.v,e.v,P);K S(0),S1(0),S2(0),one(1);
 K X=E;K Ei=one/E; // use X=E q^m (m>=0) and Y=E^{-1} q^m (m>=1): csc^2 symmetric, cot odd
 K Y=Ei*Q;
 for(int m=0;m<=M;m++){
  if(m)X=X*Q; K d=X-one,i=one/d; // pi cot = pi i (X+1)/(X-1)
  // pair (z+m tau) and (z-m tau): cot = -i -2i X/(1-X) ; cot(z-m tau)= +i +2i Y/(1-Y)
  if(m==0){if(Z)S=S+I*(X+one)*i;} else if(Z)S=S+K(2)*I*X*i;
  if(p)S1=S1+X*i*i; if(dp)S2=S2-X*(X+one)*i*i*i;
  if(m){if(m>1)Y=Y*Q;K dy=Y-one,j=one/dy;if(Z)S=S-K(2)*I*Y*j;if(p)S1=S1+Y*j*j;if(dp)S2=S2+Y*(Y+one)*j*j*j;}}
 if(Z){*Z=K(pi)*S+TPI*K(y)+K(tailZ,tailZ);}
 if(p){*p=K(A(4)*pi*pi)*S1+K(pi/b)+K(tailp,tailp);}
 if(dp){*dp=TPI*K(A(4)*pi*pi)*S2+K(taild,taild);}
}
struct Pr{K z,p;A zu,zl,m;bool sing,nr;double x,y,h;};
A Lc,rho; // |Z-1/z|<=Lc|z| for |z|<=rho
void Lcomp(){ // R_z=p+1/z^2 holomorphic on |z|<=rho: bound on circle by arcs
 rho=A(0.3);A best(0);int n=512;for(int k=0;k<n;k++){A th=A(2*k+1)/A(n)*pi+pm(pi/A(n)*A(1.0001)),s,c;arb_sin_cos(s.v,c.v,th.v,P);K z=K(rho)*K(c,s);A y=im(z)/b,x=re(z)-re(tau)*y;K p;eval(x,y,0,&p,0);best=mx(best,up(ab(p+K(1)/(z*z))));}
 Lc=up(best+ab(r0));}
double cen(double x){return x-floor(x+.5);}
Pr pair0(double x,double y,double h){Pr q;q.x=x=cen(x);q.y=y=cen(y);q.h=h;q.sing=false;
 h+=1e-15;A bx=A(x)+pm(A(h)),by=A(y)+pm(A(h));A X=ab(bx),Y=ab(by);A m2=up(X)+up(Y)*at; // crude
 A mm(0);for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2)mm=mx(mm,ab(K(A(x+s*h))+tau*K(A(y+t*h))));q.m=up(mm);
 q.nr=fabs(x)+h<=.25&&fabs(y)+h<=.25;
 bool cz=fabs(x)<=h&&fabs(y)<=h;q.zl=A(0);
 if(lt(q.m,rho)){A l=A(1)/q.m-Lc*q.m;if(arb_is_positive(l.v)){arb_get_lbound_arf(arb_midref(q.zl.v),l.v,P);mag_zero(arb_radref(q.zl.v));}}
 if(cz){q.sing=true;return q;}
 K zc,pc,pb,dp;eval(A(x)+pm(A(1e-15)),A(y)+pm(A(1e-15)),&zc,&pc,0);eval(bx,by,0,&pb,&dp);K dl=K(pm(A(h)))+tau*K(pm(A(h)));K p1=pc+dp*dl;
 if(!fin(p1)&&!fin(pb)){q.sing=true;return q;}
 q.p=p1;if(!fin(p1))q.p=pb;
 if(fin(p1)&&fin(pb)){double a=mag_get_d(arb_radref(acb_realref(p1.v))),c=mag_get_d(arb_radref(acb_realref(pb.v)));if(c<a)q.p=pb;}
 q.z=zc;K zb=zc+q.p*dl+K(r0)*cj(dl);A az=ab(zb);q.zu=up(az);A l;arb_get_abs_lbound_arf(arb_midref(l.v),az.v,P);q.zl=mx(q.zl,l);return q;}
map<tuple<double,double,double>,Pr> cache;
const Pr&pairc(double x,double y,double h){x=cen(x);y=cen(y);auto k=make_tuple(h,x,y);auto it=cache.find(k);if(it!=cache.end())return it->second;return cache.emplace(k,pair0(x,y,h)).first->second;}
Pr pair_(double x,double y,double h){return pair0(x,y,h);}
void blk(const K&p,A m[4]){ // d(Re,Im)/d(x,y)
 K zx=p+K(r0),zy=p*tau+K(r0)*cj(tau);m[0]=re(zx);m[1]=re(zy);m[2]=im(zx);m[3]=im(zy);}

#include <cfenv>
#include <algorithm>
#include <unordered_map>
#include <cstdint>
const int D=6;typedef array<double,D> V;
struct Iv{double n,h;}; // [-n,h], rounding upward
inline Iv add(Iv a,Iv b){return{a.n+b.n,a.h+b.h};} inline Iv neg(Iv a){return{a.h,a.n};}
inline Iv scl(double s,Iv a){return s>=0?Iv{s*a.n,s*a.h}:Iv{(-s)*a.h,(-s)*a.n};}
inline double mag(Iv a){return max(a.n,a.h);} inline double mig(Iv a){return max(0.,max(-a.h,-a.n));}
double lod(const A&a){arf_t t;arf_init(t);arb_get_lbound_arf(t,a.v,60);double d=arf_get_d(t,ARF_RND_FLOOR);arf_clear(t);return d;}
double hid(const A&a){arf_t t;arf_init(t);arb_get_ubound_arf(t,a.v,60);double d=arf_get_d(t,ARF_RND_CEIL);arf_clear(t);return d;}
Iv toI(const A&a){return{-lod(a),hid(a)};}
struct Tb{Iv z[2],d[4];double zu,m;bool sing,nr;};
double LcU;
Tb mk(double x,double y,double h){int rm=fegetround();fesetround(FE_TONEAREST);Pr q=pair0(x,y,h);Tb t;t.sing=q.sing;t.nr=q.nr;t.m=hid(q.m);if(!(t.m<.2999))t.nr=false;t.zu=INFINITY;if(!q.sing){A b[4];blk(q.p,b);for(int i=0;i<4;i++)t.d[i]=toI(b[i]);t.z[0]=toI(re(q.z));t.z[1]=toI(im(q.z));t.zu=hid(q.zu);if(!isfinite(t.zu)||!isfinite(mag(t.d[0])))t.sing=true;}fesetround(rm);return t;}
const int TL=8;vector<Tb> W[TL+1],G[TL+1];unordered_map<uint64_t,Tb> H;
const Tb&get(int k,int i,int j,bool wide){int m=1<<k;i&=m-1;j&=m-1;if(k<=TL)return(wide?W:G)[k][j*m+i];uint64_t key=(((uint64_t)k*2+wide)<<44)|((uint64_t)i<<22)|j;auto it=H.find(key);if(it!=H.end())return it->second;double c=wide?0:.5;return H.emplace(key,mk(ldexp(i+c,-k),ldexp(j+c,-k),ldexp(wide?1:.5,-k))).first->second;}
double md(const A&a){return arf_get_d(arb_midref(a.v),ARF_RND_NEAR);} double ubd(const A&a){arf_t t;arf_init(t);arb_get_abs_ubound_arf(t,a.v,53);double d=arf_get_d(t,ARF_RND_UP);arf_clear(t);return d;}
bool inv(double J[D][D],double B[D][D]){double M_[D][2*D];for(int i=0;i<D;i++)for(int j=0;j<D;j++){M_[i][j]=J[i][j];M_[i][D+j]=i==j;}
 for(int c=0;c<D;c++){int p=c;for(int i=c;i<D;i++)if(fabs(M_[i][c])>fabs(M_[p][c]))p=i;if(!(fabs(M_[p][c])>1e-8))return false;if(p!=c)for(int j=0;j<2*D;j++)swap(M_[p][j],M_[c][j]);double q=1/M_[c][c];for(int j=c;j<2*D;j++)M_[c][j]*=q;for(int i=0;i<D;i++)if(i!=c){double f=M_[i][c];for(int j=c;j<2*D;j++)M_[i][j]-=f*M_[c][j];}}
 for(int i=0;i<D;i++)for(int j=0;j<D;j++){B[i][j]=M_[i][D+j];if(!isfinite(B[i][j]))return false;}return true;}
// full Arb Krawczyk on box (c,rh)
int kra(const V&c,double rh,A*out,int*sg=0){A F[D],J[D][D];
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){bool t=b<3;Pr q=pair0(c[2*a]-(t?c[2*b]:0),c[2*a+1]-(t?c[2*b+1]:0),t?2*rh:rh);if(q.sing)return 0;A m[4];blk(q.p,m);A z[2]={re(q.z),im(q.z)};
  for(int x=0;x<2;x++){F[2*a+x]=F[2*a+x]+z[x];if(t)F[2*b+x]=F[2*b+x]-z[x];for(int y=0;y<2;y++){const A&e=m[2*x+y];J[2*a+x][2*a+y]=J[2*a+x][2*a+y]+e;if(t){J[2*b+x][2*b+y]=J[2*b+x][2*b+y]+e;J[2*a+x][2*b+y]=J[2*a+x][2*b+y]-e;J[2*b+x][2*a+y]=J[2*b+x][2*a+y]-e;}}}}
 double Jm[D][D],B[D][D];for(int i=0;i<D;i++)for(int j=0;j<D;j++)Jm[i][j]=md(J[i][j]);if(!inv(Jm,B))return 0;bool in=true;
 for(int i=0;i<D;i++){A k(0);for(int j=0;j<D;j++){k=k-A(B[i][j])*F[j];A e(i==j?1.:0.);for(int l=0;l<D;l++)e=e-A(B[i][l])*J[l][j];k=k+e*pm(A(rh));}if(gt(ab(k),A(rh)))return 2;if(!lt(ab(k),A(rh)))in=false;if(out)out[i]=k;}
 if(in&&sg){arb_mat_t m;arb_mat_init(m,D,D);for(int i=0;i<D;i++)for(int j=0;j<D;j++)arb_set(arb_mat_entry(m,i,j),J[i][j].v);A dt;arb_mat_det(dt.v,m,P);arb_mat_clear(m);*sg=arb_is_positive(dt.v)?1:arb_is_negative(dt.v)?-1:0;}
 return in?1:0;}
struct Sol{V c;double e;V uc;double ur;int sg;};vector<Sol> S;long nb[40],left_=0,amb=0;int KM=17;
void addsol(const V&c,double rh){V x=c;double e=rh;A o[D];int sg=0;
 for(int it=0;it<400;it++){int k=kra(x,e,o,&sg);if(k!=1)break;double ne=0;V y;for(int i=0;i<D;i++)y[i]=x[i]+md(o[i]);for(int i=0;i<D;i++){A d=o[i]+A(x[i])-A(y[i]);ne=max(ne,ubd(d));}ne=ne*(1+1e-10)+1e-15;if(ne>=e*.97)break;x=y;e=ne;}
 for(auto&s:S){bool in=true,dis=false;for(int i=0;i<D;i++){double d=fabs(cen(x[i]-s.uc[i]));if(d+e>s.ur*(1-1e-10)-1e-15)in=false;if(fabs(cen(x[i]-s.c[i]))>(e+s.e)*(1+1e-10)+1e-15)dis=true;}if(in)return;if(!dis){amb++;return;}}
 double be=rh;for(double t=rh*1.2;t<.1;t*=1.2)if(kra(c,t,0)==1)be=t;else break;S.push_back({x,e,c,be,sg});}
bool coll(const Tb*q[4][4]){for(int s=3;s<16;s++){int c=__builtin_popcount(s);if(c<2)continue;double q2=0,E[4]={0,0,0,0};bool ok=true; // upward: all upper bounds
  for(int i=0;i<4&&ok;i++)if(s>>i&1)for(int j=0;j<4;j++)if(j!=i){if(s>>j&1){if(j>i){if(!q[i][j]->nr){ok=false;break;}q2+=q[i][j]->m*q[i][j]->m;}}else E[i]+=q[i][j]->zu;}
  if(!ok)continue;double rhs=LcU*q2;for(int o=0;o<4;o++)if(s>>o&1){double t=rhs;for(int i=0;i<4;i++)if(i!=o&&(s>>i&1))t+=q[i][o]->m*E[i];if(t<c*(c-1)/2)return true;}}return false;}
void rec(const array<int,D>&c,int k){nb[k]++;double h=ldexp(.5,-k);V x;for(int i=0;i<D;i++)x[i]=ldexp(c[i]+.5,-k);
 for(auto&s:S){bool in=true;for(int i=0;i<D;i++)if(fabs(cen(x[i]-s.uc[i]))+h>s.ur*(1-1e-10)-1e-15){in=false;break;}if(in)return;}
 const Tb*q[4][4];bool sing=false;for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){q[a][b]=q[b][a]=b<3?&get(k,c[2*a]-c[2*b],c[2*a+1]-c[2*b+1],true):&get(k,c[2*a],c[2*a+1],false);sing|=q[a][b]->sing;}
 if(coll(q))return;
 if(!sing){Iv F[D],J[D][D];for(int i=0;i<D;i++){F[i]={0,0};for(int j=0;j<D;j++)J[i][j]={0,0};}
  // midpoint of a pair of index (i,j) wide = (i,j)/2^k = z_a-z_b mod lattice exactly
  for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){const Tb&t=*q[a][b];bool w=b<3;for(int u=0;u<2;u++){F[2*a+u]=add(F[2*a+u],t.z[u]);if(w)F[2*b+u]=add(F[2*b+u],neg(t.z[u]));for(int v=0;v<2;v++){Iv e=t.d[2*u+v];J[2*a+u][2*a+v]=add(J[2*a+u][2*a+v],e);if(w){J[2*b+u][2*b+v]=add(J[2*b+u][2*b+v],e);Iv f=neg(e);J[2*a+u][2*b+v]=add(J[2*a+u][2*b+v],f);J[2*b+u][2*a+v]=add(J[2*b+u][2*a+v],f);}}}}
  for(int i=0;i<D;i++){double t=0;for(int j=0;j<D;j++)t+=mag(J[i][j]);if(mig(F[i])>t*h)return;}
  double Jm[D][D],B[D][D];for(int i=0;i<D;i++)for(int j=0;j<D;j++)Jm[i][j]=.5*(J[i][j].h-J[i][j].n);
  if(inv(Jm,B)){bool near_=true;for(int i=0;i<D;i++){Iv s={0,0};double t=0;for(int j=0;j<D;j++){s=add(s,scl(B[i][j],F[j]));Iv e={0,0};for(int l=0;l<D;l++)e=add(e,scl(B[i][l],J[l][j]));t+=mag(e);}if(mig(s)>t*h)return;if(mig(s)>1.3*h)near_=false;}
   if(near_&&k>=5){int rm=fegetround();fesetround(FE_TONEAREST);int r=kra(x,h*1.5,0);if(r==1)addsol(x,h*1.5);fesetround(rm);if(r)return;}}
 }
 if(k>=KM){left_++;return;}
 for(int m=0;m<64;m++){array<int,D>e;for(int i=0;i<D;i++)e[i]=2*c[i]+(m>>i&1);rec(e,k+1);}}
int main(int ac,char**av){int xn=atoi(av[1]),yn=atoi(av[2]);int part=atoi(av[4]),np=atoi(av[5]);
 if(string(av[3])=="hex"){A s;arb_sqrt_ui(s.v,3,P);tau=K(A(.5),s/A(2));}else{A d(atoi(av[3]));tau=K(A(xn)/d,A(yn)/d);}
 setup();Lcomp();LcU=hid(Lc);
 // Lc valid only for |z|<=rho=.3 : enforce through nr
 for(int k=2;k<=TL;k++){int m=1<<k;W[k].resize(m*m);G[k].resize(m*m);for(int j=0;j<m;j++)for(int i=0;i<m;i++){W[k][j*m+i]=mk(ldexp(i,-k),ldexp(j,-k),ldexp(1,-k));G[k][j*m+i]=mk(ldexp(i+.5,-k),ldexp(j+.5,-k),ldexp(.5,-k));}}
 double rl=lod(rho);auto fx=[&](Tb&t){if(!(t.m<rl))t.nr=false;};for(int k=2;k<=TL;k++){for(auto&t:W[k])fx(t);for(auto&t:G[k])fx(t);} // deeper levels: m checked likewise
 fprintf(stderr,"tables ok L=%g\n",LcU);fesetround(FE_UPWARD);long cn=0;
 for(int i=0;i<4096;i++){array<int,D>c={i&3,i>>2&3,i>>4&3,i>>6&3,i>>8&3,i>>10&3};int a=c[0]+4*c[1],b=c[2]+4*c[3],e=c[4]+4*c[5];if(a>b||b>e)continue;if(cn++%np!=part)continue;rec(c,2);}
 fesetround(FE_TONEAREST);
 printf("# part %d sol=%zu restants=%ld ambigus=%ld boites",part,S.size(),left_,amb);for(int k=2;k<=KM;k++)printf(" %ld",nb[k]);puts("");
 for(auto&s:S){for(double v:s.c)printf("%.17g ",v);printf("%.3g ",s.e);for(double v:s.uc)printf("%.17g ",v);printf("%.6g %d\n",s.ur,s.sg);}
}
