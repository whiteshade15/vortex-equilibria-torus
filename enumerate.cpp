// Certified enumeration of equilibria of N identical vortices on C/(Z+tau Z).
// usage: bb table N seeds.txt k0 part nparts
// Unknown: lattice coords of z_1..z_{N-1} (z_N=0) ; F_i=sum_{j!=i} Z(z_i-z_j), i<N.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <complex>
#include <algorithm>
#include <cstring>
using namespace std; typedef complex<double> C;
static const double BIG=1e200, SL=1e-9;
// SL, rounding margin. Midpoint data (Z, p) used by a successful test are < 1e5, so rounding in F, J*hw is < 1e-10.
// Table error bounds e can be huge near the pole; they enter the tests only on the side that PREVENTS elimination
// (t contains |B|E), with relative rounding 1e-14, so such boxes are kept, never wrongly discarded.
int L,n; double tr,ti,r,LC; vector<double> T;
struct R4{double pr,pi,er,ei;}; // p in pr+-er , pi+-ei ; er=BIG: singular
vector<vector<R4>> P1,P2; // per level k: 1-cell hull [i,i+1]/2^k ; 2-cell hull [i-1,i+1]
vector<vector<double>> A1,A2; // sup|Z|
inline int md(int i,int m){return i&(m-1);}
R4 hull(const R4&a,const R4&b){ if(a.er>=BIG||b.er>=BIG) return {0,0,BIG,BIG};
  double l=min(a.pr-a.er,b.pr-b.er),h=max(a.pr+a.er,b.pr+b.er),l2=min(a.pi-a.ei,b.pi-b.ei),h2=max(a.pi+a.ei,b.pi+b.ei);
  return {(l+h)/2,(l2+h2)/2,(h-l)/2*(1+1e-14)+1e-12,(h2-l2)/2*(1+1e-14)+1e-12};}
C node(int i,int j){double*t=&T[9*((size_t)md(j,n)*n+md(i,n))];return C(t[0],t[1]);}
bool sing(int i,int j){return md(i,n)==0&&md(j,n)==0;}
void load(const char*f){FILE*F=fopen(f,"rb");double h[4];if(!F||fread(&L,4,1,F)!=1||fread(h,8,4,F)!=4)exit(9);tr=h[0];ti=h[1];r=h[2];LC=h[3];n=1<<L;T.resize(9ull*n*n);if(fread(T.data(),8,T.size(),F)!=T.size())exit(9);fclose(F);
  P1.resize(L+1);P2.resize(L+1);A1.resize(L+1);A2.resize(L+1);
  double at=hypot(tr,ti);
  for(int k=L;k>=0;k--){int m=1<<k;P1[k].resize(m*m);P2[k].resize(m*m);A1[k].resize(m*m);A2[k].resize(m*m);
    for(int j=0;j<m;j++)for(int i=0;i<m;i++){
      if(k==L){double*t=&T[9*((size_t)j*n+i)];double e=t[5];P1[k][j*m+i]=e>=BIG?R4{0,0,BIG,BIG}:R4{t[3],t[4],e,e};
        // |Z|<= |Z(corner)|+ (|p|+|r|)*diam
        double a=BIG;if(e<BIG){a=BIG;for(int u=0;u<2;u++)for(int v=0;v<2;v++)if(!sing(i+u,j+v))a=min(a,abs(node(i+u,j+v))+(hypot(t[3],t[4])+e+fabs(r))*(1+at)/n+SL);}A1[k][j*m+i]=a;}
      else{auto&Q=P1[k+1];auto&B=A1[k+1];int M=2*m;P1[k][j*m+i]=hull(hull(Q[2*j*M+2*i],Q[2*j*M+2*i+1]),hull(Q[(2*j+1)*M+2*i],Q[(2*j+1)*M+2*i+1]));
        A1[k][j*m+i]=max(max(B[2*j*M+2*i],B[2*j*M+2*i+1]),max(B[(2*j+1)*M+2*i],B[(2*j+1)*M+2*i+1]));}}
    for(int j=0;j<m;j++)for(int i=0;i<m;i++){int a=md(i-1,m),b=md(j-1,m);P2[k][j*m+i]=hull(hull(P1[k][j*m+i],P1[k][j*m+a]),hull(P1[k][b*m+i],P1[k][b*m+a]));
      A2[k][j*m+i]=max(max(A1[k][j*m+i],A1[k][j*m+a]),max(A1[k][b*m+i],A1[k][b*m+a]));}}
}
const int DM=6;
// pair info: node index (level L) of the midpoint, half width hw (lattice units), P hull, sup|Z|
struct Pr{int ci,cj;double x,y;C z;double ez;bool deep;double hw;R4 p;double a;double dmax;bool nearD;};
inline double cenf(double x){return x-floor(x+.5);}
void geom(Pr&q){ // representative of midpoint near 0
  double x=cenf(q.x),y=cenf(q.y);
  q.nearD=fabs(x)+q.hw<=.25&&fabs(y)+q.hw<=.25;
  double m=0;for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2){double X=x+s*q.hw,Y=y+t*q.hw;m=max(m,hypot(X+tr*Y,ti*Y));}q.dmax=m*(1+1e-12)+1e-12;}
// entries that are never filled (lower triangle) must not help an elimination: sup|Z|=BIG, dmax=BIG
void blank(Pr q[4][4]){for(int i=0;i<4;i++)for(int j=0;j<4;j++){q[i][j]=Pr();q[i][j].a=BIG;q[i][j].dmax=BIG;q[i][j].nearD=false;q[i][j].p={0,0,BIG,BIG};}}
bool inv(double*A,double*B,int d){double M[DM][2*DM];for(int i=0;i<d;i++)for(int j=0;j<d;j++){M[i][j]=A[i*d+j];M[i][d+j]=i==j;}
  for(int c=0;c<d;c++){int p=c;for(int i=c+1;i<d;i++)if(fabs(M[i][c])>fabs(M[p][c]))p=i;if(fabs(M[p][c])<1e-9)return false;if(p!=c)for(int j=0;j<2*d;j++)swap(M[p][j],M[c][j]);double v=1/M[c][c];for(int j=0;j<2*d;j++)M[c][j]*=v;for(int i=0;i<d;i++)if(i!=c){double f=M[i][c];if(f!=0)for(int j=0;j<2*d;j++)M[i][j]-=f*M[c][j];}}
  for(int i=0;i<d;i++)for(int j=0;j<d;j++)B[i*d+j]=M[i][d+j];return true;}
int N,d;
// certified Taylor evaluation at (x,y) lattice coords, half width hw<=1/n
void deep(Pr&q){q.deep=true;double X=q.x-floor(q.x),Y=q.y-floor(q.y);int i=min(n-1,(int)(X*n)),j=min(n-1,(int)(Y*n));
  double*t=&T[9*((size_t)j*n+i)];if(t[8]>=BIG||t[5]>=BIG){q.p={0,0,BIG,BIG};q.a=BIG;q.z=0;q.ez=BIG;return;}
  int I=(X*n-i>.5),Jn=(Y*n-j>.5);if(sing(i+I,j+Jn)){I^=1;}
  double u=X-(i+.5)/n,v=Y-(j+.5)/n;C w(u+tr*v,ti*v);double u0=(I-.5)/n,v0=(Jn-.5)/n;C w0(u0+tr*v0,ti*v0);C pm(t[3],t[4]),dp(t[6],t[7]);double P=t[8];
  C de=w-w0;double R=max(abs(w),abs(w0));q.z=node(i+I,j+Jn)+pm*de+dp*(w*w-w0*w0)*.5+r*conj(de);q.ez=.5*P*R*R*abs(de)*(1+1e-12)+1e-11;
  C pc=pm+dp*w;double rz=q.hw*(1+hypot(tr,ti)),D=abs(w)+rz;double e=(abs(dp)*rz+.5*P*D*D)*(1+1e-12)+1e-12*(1+abs(pc)+abs(dp));
  q.p={pc.real(),pc.imag(),e,e};q.a=abs(q.z)+q.ez+(abs(pc)+e+fabs(r))*rz+SL;}
// builds F(mid), Jmid, Jrad from pairs ; false if singular
bool sys(Pr q[4][4],double*F,double*J,double*E,double*eF){ for(int i=0;i<d;i++)eF[i]=0;
  for(int i=0;i<d;i++)F[i]=0;for(int i=0;i<d*d;i++)J[i]=E[i]=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Pr&a=q[i][j];if(a.p.er>=BIG||(!a.deep&&sing(a.ci,a.cj)))return false;
    C z=a.deep?a.z:node(a.ci,a.cj);double ez=a.deep?a.ez:0;double p=a.p.pr,s=a.p.pi,e=a.p.er,f=a.p.ei;
    // Zx=p+r ; Zy=p tau+r conj(tau)
    double m[4]={p+r,p*tr-s*ti+r*tr, s, p*ti+s*tr-r*ti}; double g[4]={e,e*fabs(tr)+f*ti, f, e*ti+f*fabs(tr)};
    for(int w=0;w<2;w++){int v=w?j:i;double sg=w?-1:1;if(v>=N-1)continue;eF[2*v]+=ez;eF[2*v+1]+=ez;F[2*v]+=sg*z.real();F[2*v+1]+=sg*z.imag();
      for(int u=0;u<2;u++){int vv=u?j:i;if(vv>=N-1)continue;double s2=sg*(u?-1:1);
        for(int x=0;x<2;x++)for(int y=0;y<2;y++){J[(2*v+x)*d+2*vv+y]+=s2*m[2*x+y];E[(2*v+x)*d+2*vv+y]+=g[2*x+y];}}}}
  return true;}
// returns true if no solution in box
bool cluster(Pr q[4][4]){
  for(int S=1;S<(1<<N);S++){int c=__builtin_popcount(S);if(c<2)continue;bool ok=true;double sum=0;double lhs=c*(c-1)/2;
    for(int i=0;i<N&&ok;i++)if(S>>i&1)for(int j=i+1;j<N;j++)if(S>>j&1){if(!q[i][j].nearD){ok=false;break;}lhs-=LC*q[i][j].dmax*q[i][j].dmax;}
    if(!ok||lhs<=0)continue;double best=BIG;
    double E[4];for(int i=0;i<N;i++)if(S>>i&1){E[i]=0;for(int k=0;k<N;k++)if(!(S>>k&1))E[i]+=q[min(i,k)][max(i,k)].a;}  // only the upper triangle of q is filled
    for(int o=0;o<N;o++)if(S>>o&1){double t=0;for(int i=0;i<N;i++)if(i!=o&&(S>>i&1))t+=q[min(i,o)][max(i,o)].dmax*E[i];best=min(best,t);}
    (void)sum;if(lhs-best>SL)return true;}
  return false;}
// NB for clusters >=3 the lifts must be consistent: guaranteed since |coords|<=1/4 each (sum of 3 <1)
struct Sol{double x[6];double rho,loc;int sg;}; /* unique within rho, located within loc */ vector<Sol> sols;
int detsign(const double*A){double M[DM][DM];for(int i=0;i<d;i++)for(int j=0;j<d;j++)M[i][j]=A[i*d+j];int s=1;for(int c=0;c<d;c++){int p=c;for(int i=c+1;i<d;i++)if(fabs(M[i][c])>fabs(M[p][c]))p=i;if(p!=c){s=-s;for(int j=0;j<d;j++)swap(M[p][j],M[c][j]);}if(M[c][c]<0)s=-s;for(int i=c+1;i<d;i++){double f=M[i][c]/M[c][c];for(int j=c;j<d;j++)M[i][j]-=f*M[c][j];}}return s;}
bool kraw(const double*c,double rho,int*sg=0){ // existence+uniqueness in the box centre c, half width rho<=1/(2n)
  Pr q[4][4];blank(q);for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Pr&a=q[i][j];bool two=j<N-1;a.x=c[2*i]-(two?c[2*j]:0);a.y=c[2*i+1]-(two?c[2*j+1]:0);a.hw=two?2*rho:rho;deep(a);}
  double F[DM],J[DM*DM],E[DM*DM],B[DM*DM],eF[DM];if(!sys(q,F,J,E,eF)||!inv(J,B,d))return false;
  for(int i=0;i<d;i++){double s=0,t=0;for(int j=0;j<d;j++){s+=B[i*d+j]*F[j];double u=(i==j),v=0;for(int k=0;k<d;k++){u-=B[i*d+k]*J[k*d+j];v+=fabs(B[i*d+k])*E[k*d+j];}t+=fabs(u)+v;}
    s=fabs(s);for(int j=0;j<d;j++)s+=fabs(B[i*d+j])*(eF[j]+1e-12);
    if(!(t<1-SL)||!(s+t*rho<rho-SL*rho-1e-13))return false;}
  if(sg)*sg=detsign(J); // |I-BJ|<1 on the whole box: det J never vanishes there
  return true;}
long cnt[32],left_=0;int kmax;
void rec(const int*c,int k){ // c: cell indices at level k
  cnt[k]++;int m=1<<k;double hw=.5/m;
  double xm[6];for(int i=0;i<d;i++)xm[i]=(c[i]+.5)/m;
  for(auto&s:sols){bool in=true;for(int i=0;i<d&&in;i++)if(fabs(cenf(xm[i]-s.x[i]))+hw>s.rho-1e-13)in=false;if(in)return;}
  Pr q[4][4];blank(q);
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Pr&a=q[i][j];bool two=j<N-1;a.x=xm[2*i]-(two?xm[2*j]:0);a.y=xm[2*i+1]-(two?xm[2*j+1]:0);a.hw=two?2*hw:hw;
    if(k>=L)deep(a);else{int f=1<<(L-k);a.deep=false;
      if(two){int u=c[2*i]-c[2*j],v=c[2*i+1]-c[2*j+1];a.ci=u*f;a.cj=v*f;int id=md(v,m)*m+md(u,m);a.p=P2[k][id];a.a=A2[k][id];}
      else{a.ci=c[2*i]*f+f/2;a.cj=c[2*i+1]*f+f/2;int id=c[2*i+1]*m+c[2*i];a.p=P1[k][id];a.a=A1[k][id];}}
    geom(a);}
  if(cluster(q))return;
  double F[DM],J[DM*DM],E[DM*DM],B[DM*DM],eF[DM];
  if(sys(q,F,J,E,eF)){
    for(int i=0;i<d;i++){double t=0;for(int j=0;j<d;j++)t+=fabs(J[i*d+j])+E[i*d+j];if(fabs(F[i])>t*hw+eF[i]+SL)return;}
    if(inv(J,B,d))for(int i=0;i<d;i++){double s=0,t=0;for(int j=0;j<d;j++){s+=B[i*d+j]*F[j];double u=0,v=0;for(int l=0;l<d;l++){u+=B[i*d+l]*J[l*d+j];v+=fabs(B[i*d+l])*E[l*d+j];}t+=fabs(u)+v;}
      double g=0;for(int j=0;j<d;j++){g+=fabs(B[i*d+j]);t+=0;}double ge=0;for(int j=0;j<d;j++)ge+=fabs(B[i*d+j])*eF[j];if(fabs(s)>t*hw+ge+SL*(1+g))return;}
  }
  if(k>=kmax){left_++;if(left_<=2){printf("LEFT");for(int i=0;i<d;i++)printf(" %.4f",(c[i]+.5)/m);puts("");}return;}
  int e[6];for(int b=0;b<(1<<d);b++){for(int i=0;i<d;i++)e[i]=2*c[i]+(b>>i&1);rec(e,k+1);}
}
int main(int ac,char**av){load(av[1]);N=atoi(av[2]);d=2*N-2;kmax=18;int k0=atoi(av[4]);long part=atoi(av[5]),np=atoi(av[6]);
  FILE*S=fopen(av[3],"r");double x[6];int bad=0,tot=0;
  while(true){bool ok=true;for(int i=0;i<d;i++)if(fscanf(S,"%lf",&x[i])!=1)ok=false;if(!ok)break;tot++;
    Sol s;for(int i=0;i<d;i++)s.x[i]=x[i];s.rho=0;s.loc=1;s.sg=0;for(double h=1e-6;h<=.5/n;h*=1.25)if(kraw(x,h,&s.sg)){if(s.rho==0)s.loc=h;s.rho=h;}
    if(s.rho==0){bad++;if(part==0&&bad<3){printf("KRAW FAIL");for(int i=0;i<d;i++)printf(" %.5f",x[i]);puts("");}}else sols.push_back(s);}
  int dup=0;for(size_t a=0;a<sols.size();a++)for(size_t b=0;b<a;b++){bool sep=false;for(int i=0;i<d;i++)if(fabs(cenf(sols[a].x[i]-sols[b].x[i]))>sols[a].rho+sols[b].rho+1e-12)sep=true;if(!sep)dup++;}
  double mn=1,mx=0;for(auto&s:sols){mn=min(mn,s.rho);mx=max(mx,s.rho);}
  if(part==0)printf("solutions certifiees %zu / %d, non separees %d, rayons %.2g..%.2g\n",sols.size(),tot,dup,mn,mx);
  // N=4: the search only visits sorted cells, so the list must be closed under S_3 (generated by two transpositions)
  int open_=0,sum=0;for(auto&s:sols)sum+=s.sg;
  if(N==4)for(auto&s:sols)for(int w=0;w<2;w++){double y[6];for(int i=0;i<6;i++)y[i]=s.x[i];swap(y[2*w],y[2*w+2]);swap(y[2*w+1],y[2*w+3]);bool f=false;
    for(auto&t:sols){double m=0;for(int i=0;i<d;i++)m=max(m,fabs(cenf(y[i]-t.x[i])));if(m+s.loc<t.rho-1e-13){f=true;break;}}if(!f)open_++;}
  if(part==0)printf("defauts de fermeture S3 %d, somme des signes de det %d\n",open_,sum);
  long M=1;for(int i=0;i<d;i++)M<<=k0;int c[6];
  for(long b=part;b<M;b+=np){long t=b*2654435761L%M;for(int i=0;i<d;i++){c[i]=t&((1<<k0)-1);t>>=k0;}
    if(N==4){ // symmetry S_3 on z1..z3 : cells sorted
      long a=c[0]+((long)c[1]<<k0),bb=c[2]+((long)c[3]<<k0),cc=c[4]+((long)c[5]<<k0);if(a>bb||bb>cc)continue;}
    rec(c,k0);}
  printf("part %ld fini: restants %ld | boites",part,left_);for(int k=0;k<=kmax;k++)printf(" %ld",cnt[k]);puts("");
  bool good=left_==0&&bad==0&&dup==0&&open_==0&&tot>0;printf("VERDICT part %ld/%ld : %s\n",part,np,good?"COMPLET":"NON CONCLUANT");return good?0:1;
}
