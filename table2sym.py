# usage: table.py xnum ynum den kind L out ; tau = (xn+ i yn)/den, or kind=hex
# nodes (i,j)/n : Z ; cells: ball for p=dZ/dz on [i,i+1]x[j,j+1]/n. arb arithmetic, output outward-rounded doubles
import sys,struct,numpy as np
from multiprocessing import Pool
from flint import acb,arb,ctx
ctx.prec=80
xn,yn,den,kind,L,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),sys.argv[6]
n=1<<L
def gettau():
    if kind=="hex": return acb(arb(1)/2,arb(3).sqrt()/2)
    return acb(arb(xn)/den,arb(yn)/den)
tau=gettau();b=tau.imag;PI=arb.pi()
eta2=2*acb(arb(1)/2).elliptic_zeta(tau)      # 2 eta_1 : zeta(z+1)=zeta(z)+eta2
g2,g3=tau.elliptic_invariants()
r=-PI/b                                         # dZ/dzbar
sh=PI/b-eta2                                    # p = -wp(z)+sh
def cen(i): return i if i<=n//2 else i-n
def zpt(i,j): return acb(arb(i)/n)+tau*(arb(j)/n)
def Znode(i,j):
    i,j=cen(i),cen(j);z=zpt(i,j)
    if i==0 and j==0: return None
    y=arb(j)/n
    return z.elliptic_zeta(tau)-eta2*z+acb(0,1)*2*PI*y
def ub(x): # upper double of arb >=0
    return np.nextafter(float((x.abs_upper()).mid())*(1+1e-15),np.inf)
def row(j):
    R=[]
    jj=cen(j) if j<n//2 else j-n    # cell [jj,jj+1]
    for i in range(n):
        ii=i if i<n//2 else i-n
        zz=Znode(i,j)
        if zz is None: a=(0.,0.,1e300)
        else:
            zr,zi=float(zz.real.mid()),float(zz.imag.mid())
            e=ub((zz-acb(zr,zi)).__abs__()); a=(zr,zi,e); assert e<1e-11
        if ii in(-1,0) and jj in(-1,0): R.append(a+(0.,0.,1e300,0.,0.,1e300));continue
        m=acb(arb(2*ii+1)/(2*n))+tau*(arb(2*jj+1)/(2*n))
        rad=(1+abs(tau))/(2*n)       # |z-m|<=rad on the cell
        h=arb(0,1)/(2*n)             # +-1/(2n)
        B=m+acb(h)+tau*h
        w=B.elliptic_p(tau)
        dw=(abs(4*w*w*w-g2*w-g3)).sqrt()
        dwu=arb(dw.abs_upper())
        pm=-m.elliptic_p(tau)+sh
        if not (dwu.is_finite()): R.append(a+(0.,0.,1e300,0.,0.,1e300));continue
        pr,pi=float(pm.real.mid()),float(pm.imag.mid())
        e=ub(dwu*rad+(pm-acb(pr,pi)).__abs__())
        dp=(2*m).elliptic_sigma(tau)/m.elliptic_sigma(tau)**4   # p'(m)=-wp'(m)
        d1,d2=float(dp.real.mid()),float(dp.imag.mid())
        assert ub((dp-acb(d1,d2)).__abs__())<1e-6*max(1,abs(d1)+abs(d2))*1e-3
        B3=m+3*acb(h)+3*tau*h; w3=B3.elliptic_p(tau); p2=abs(6*w3*w3-g2/2)   # |p''| on the cell enlarged x3
        P2=ub(p2) if p2.is_finite() else 1e300
        R.append(a+(pr,pi,e,d1,d2,P2))
    return np.array(R)
def Lconst(): # sup |R_z|+|R_zbar| on |x|,|y|<=1/4 , R=Z-1/z ; R_z holomorphic: max on boundary
    M=256;best=arb(0)
    for k in range(M):
        t=arb(2*k+1-M)/(4*M)+arb(0,1)/(4*M)
        for z in (acb(t)+tau/4,acb(t)-tau/4,acb(arb(1)/4)+tau*t,acb(-arb(1)/4)+tau*t):
            v=abs(-z.elliptic_p(tau)+1/(z*z)+sh)
            u=arb(v.abs_upper()); best=best.max(u) if hasattr(best,'max') else (u if u>best else best)
    return ub(best+abs(r))
if __name__=="__main__":
    H=np.stack([row(j) for j in range(n//2+1)])
    T=np.zeros((n,n,9));T[:n//2+1]=H
    I=np.arange(n)
    for j in range(n//2,n):
        if j>n//2: T[j,:,0:2]=-H[n-j][(-I)%n,0:2];T[j,:,2]=H[n-j][(-I)%n,2]
        S=H[n-1-j][n-1-I];T[j,:,3:6]=S[:,3:6];T[j,:,6:8]=-S[:,6:8];T[j,:,8]=S[:,8]   # T[j,i,9]
    LC=Lconst()
    f=lambda x:float(x.mid())
    with open(out,"wb") as F:
        F.write(struct.pack("<i",L)+struct.pack("<4d",f(tau.real),f(tau.imag),f(r),LC));F.write(T.astype("<f8").tobytes())
    print(out,"L",LC,"eZ",np.sort(T[...,2].ravel())[-2],"r",f(r))
    # cross-check with independent numpy series
    from scan3 import ZJ
    I,J=np.meshgrid(np.arange(n),np.arange(n));z=I/n+complex(f(tau.real),f(tau.imag))*J/n;ok=(I+J)>0
    Zs=ZJ(z[ok],np.full(ok.sum(),complex(f(tau.real),f(tau.imag))))[0]
    print("ecart max serie/arb",np.max(np.abs(Zs-(T[...,0]+1j*T[...,1])[ok])/np.maximum(1,abs(Zs))))
