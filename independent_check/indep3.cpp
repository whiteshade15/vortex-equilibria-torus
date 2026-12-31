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
typedef array<double,4> V;
void sysm(const Pr&u,const Pr&v,const Pr&w,A*F,A J[4][4]){K g=u.z-w.z,h=v.z-w.z;F[0]=re(g);F[1]=im(g);F[2]=re(h);F[3]=im(h);A a[4],c[4],d[4];blk(u.p,a);blk(v.p,c);blk(w.p,d);
 for(int i=0;i<2;i++)for(int j=0;j<2;j++){J[i][j]=a[2*i+j]+d[2*i+j];J[i][2+j]=d[2*i+j];J[2+i][j]=d[2*i+j];J[2+i][2+j]=c[2*i+j]+d[2*i+j];}}
double md(const A&a){return arf_get_d(arb_midref(a.v),ARF_RND_NEAR);} double ubd(const A&a){arf_t t;arf_init(t);arb_get_abs_ubound_arf(t,a.v,53);double d=arf_get_d(t,ARF_RND_UP);arf_clear(t);return d;}
bool inv(A J[4][4],double B[4][4]){double M_[4][8];for(int i=0;i<4;i++)for(int j=0;j<4;j++){M_[i][j]=md(J[i][j]);M_[i][4+j]=i==j;if(!isfinite(M_[i][j]))return false;}
 for(int c=0;c<4;c++){int p=c;for(int i=c;i<4;i++)if(fabs(M_[i][c])>fabs(M_[p][c]))p=i;if(fabs(M_[p][c])<1e-8)return false;for(int j=0;j<8;j++)swap(M_[p][j],M_[c][j]);double q=M_[c][c];for(int j=0;j<8;j++)M_[c][j]/=q;for(int i=0;i<4;i++)if(i!=c){double f=M_[i][c];for(int j=0;j<8;j++)M_[i][j]-=f*M_[c][j];}}
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=M_[i][4+j];return true;}
// Krawczyk on (c,rh): returns 1 unique zero inside, 2 none in it, 0 unknown. out: image enclosure
int kra3(const Pr&u,const Pr&v,const Pr&w,double rh,A*out,int*sg);
int kra(const V&c,double rh,A*out,int*sg=0){return kra3(pair_(c[0],c[1],rh),pair_(c[2],c[3],rh),pair_(-(c[0]+c[2]),-(c[1]+c[3]),2*rh),rh,out,sg);}
int kra3(const Pr&u,const Pr&v,const Pr&w,double rh,A*out,int*sg){
 if(u.sing||v.sing||w.sing)return 0;A F[4],J[4][4];double B[4][4];sysm(u,v,w,F,J);
 for(int i=0;i<4;i++){A t(0);for(int j=0;j<4;j++)t=t+up(J[i][j])*A(rh);if(gt(ab(F[i]),t))return 2;}
 if(!inv(J,B))return 0;bool in=true;for(int i=0;i<4;i++){A k(0);for(int j=0;j<4;j++){k=k-A(B[i][j])*F[j];A e(i==j?1.:0.);for(int l=0;l<4;l++)e=e-A(B[i][l])*J[l][j];k=k+e*pm(A(rh));}
  if(gt(ab(k),A(rh)))return 2;if(!lt(ab(k),A(rh)))in=false;if(out)out[i]=k;}
 if(in&&sg){ // sign of det J (interval LU via B: det(BJ)>0 since |I-BJ|<1)
  arb_mat_t m;arb_mat_init(m,4,4);for(int i=0;i<4;i++)for(int j=0;j<4;j++)arb_set(arb_mat_entry(m,i,j),J[i][j].v);A dt;arb_mat_det(dt.v,m,P);arb_mat_clear(m);*sg=arb_is_positive(dt.v)?1:arb_is_negative(dt.v)?-1:0;}
 return in?1:0;}
struct Sol{V c;double e;V uc;double ur;int sg;};vector<Sol> S;long nb[40],left_=0,amb=0;int KM=14;
void add(const V&c,double rh){V x=c;double e=rh;A o[4];int sg=0; // refine
 for(int it=0;it<300;it++){int k=kra(x,e,o,&sg);if(k!=1)break;double ne=0;V y;for(int i=0;i<4;i++){double m=md(o[i]);y[i]=x[i]+m;}for(int i=0;i<4;i++){A d=o[i]+A(x[i])-A(y[i]);ne=max(ne,ubd(d));}ne=ne*(1+1e-10)+1e-15;if(ne>=e*.97){break;}x=y;e=ne;}
 // the zero is in (x,e) at every stage (image contains it)
 for(auto&s:S){bool in=true,dis=false;for(int i=0;i<4;i++){double d=fabs(cen(x[i]-s.uc[i]));if(d+e>s.ur*(1-1e-10))in=false;if(fabs(cen(x[i]-s.c[i]))>(e+s.e)*(1+1e-10))dis=true;}
  if(in)return;if(!dis){amb++;return;}}
 double be=rh;for(double t=rh*1.3;t<.2;t*=1.3)if(kra(c,t,0)==1)be=t;else break; // enlarge uniqueness
 S.push_back({x,e,c,be,sg});}
void rec(const array<int,4>&c,int k){nb[k]++;double h=ldexp(.5,-k);V x;for(int i=0;i<4;i++)x[i]=ldexp(c[i]+.5,-k);
 for(auto&s:S){bool in=true;for(int i=0;i<4;i++)if(fabs(cen(x[i]-s.uc[i]))+h>s.ur*(1-1e-10)){in=false;break;}if(in)return;}
 const Pr&u=pairc(x[0],x[1],h),&v=pairc(x[2],x[3],h),&w=pairc(-(x[0]+x[2]),-(x[1]+x[3]),2*h);const Pr*q[3]={&u,&v,&w};
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j&&!q[j]->sing&&gt(q[i]->zl,q[j]->zu))return;
 if(u.nr&&v.nr&&w.nr&&lt(u.m,rho)&&lt(v.m,rho)&&lt(w.m,rho)&&lt(Lc*(u.m*u.m+v.m*v.m+w.m*w.m),A(3)))return; // reps sum to 0
 if(k>=3){int s=kra3(u,v,w,h,0,0);if(s==2)return;if(k>=5){double ri=h*1.6;int t=kra(x,ri,0);if(t==1){add(x,ri);return;}}}
 if(k>=KM){left_++;return;}
 for(int m=0;m<16;m++){array<int,4>e;for(int i=0;i<4;i++)e[i]=2*c[i]+(m>>i&1);rec(e,k+1);}}
A bal(double c,double e){return A(c)+pm(A(e));}
int main(int ac,char**av){ // xn yn den|hex  [taurad]
 int xn=atoi(av[1]),yn=atoi(av[2]);double tr=ac>4?atof(av[4]):0;
 if(string(av[3])=="hex"){A s;arb_sqrt_ui(s.v,3,P);tau=K(A(.5),s/A(2));}else{A d(atoi(av[3]));tau=K(A(xn)/d,A(yn)/d);} 
 if(tr>0)tau=tau+K(pm(A(tr)),pm(A(tr)));
 setup();Lcomp();printf("tau=");acb_printn(tau.v,15,0);printf(" L=");arb_printn(Lc.v,10,0);puts("");
 for(int i=0;i<4096;i++)rec({i&7,i>>3&7,i>>6&7,i>>9&7},3);
 // rebuild pairwise distinctness
 int bad=0;for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++){bool dis=false;for(int l=0;l<4;l++)if(fabs(cen(S[i].c[l]-S[j].c[l]))>(S[i].e+S[j].e)*(1+1e-10))dis=true;if(!dis)bad++;}
 int sum=0,asym=0,as_sg=0,z=0;double me=0;
 for(auto&s:S){sum+=s.sg;if(!s.sg)z++;me=max(me,s.e);double q[3][2]={{s.c[0],s.c[1]},{s.c[2],s.c[3]},{-s.c[0]-s.c[2],-s.c[1]-s.c[3]}};double e=2*s.e+1e-13;
  auto ne=[&](int i,int j,int sg){return fabs(cen(q[i][0]-sg*q[j][0]))>2*e||fabs(cen(q[i][1]-sg*q[j][1]))>2*e;};
  bool a=ne(0,1,1)&&ne(1,2,1)&&ne(0,2,1);for(int t=0;t<3;t++){bool all=false;for(int i=0;i<3;i++)if(ne(i,(i+t)%3,-1))all=true;a=a&&all;}
  if(a){asym++;as_sg+=s.sg;}}
 printf("solutions=%zu restants=%ld ambigus=%ld non_distinctes=%d somme_signes=%d signes_nuls=%d sans_inversion=%d (somme signes %d) rayon_max=%.2g\nboites",S.size(),left_,amb,bad,sum,z,asym,as_sg,me);for(int k=3;k<=KM;k++)printf(" %ld",nb[k]);puts("");
 if(ac>5)for(auto&s:S)printf("%.15f %.15f %.15f %.15f %+d %.2g\n",s.c[0],s.c[1],s.c[2],s.c[3],s.sg,s.e);
}
