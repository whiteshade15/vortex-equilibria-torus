import numpy as np, sys
def ZJ(z,tau,K=14):
    b=tau.imag;k=np.floor(z.imag/b+.5);z=z-k*tau;z=z-np.round(z.real)
    q=np.exp(1j*np.pi*tau);n=np.arange(1,K);c=4*np.pi*q[...,None]**(2*n)/(1-q[...,None]**(2*n))
    s=np.pi/np.tan(np.pi*z)+(c*np.sin(2*np.pi*z[...,None]*n)).sum(-1)
    p=-(np.pi/np.sin(np.pi*z))**2+(c*2*np.pi*n*np.cos(2*np.pi*z[...,None]*n)).sum(-1)
    return s+2j*np.pi*z.imag/b, p+np.pi/b, -np.pi/b   # Z, dz, dzbar
def solve(tau,M,rng,it=60):
    t=np.full(M,tau);a=rng.random(M)+tau*rng.random(M);b=rng.random(M)+tau*rng.random(M)
    err=np.full(M,9.)
    for _ in range(it):
        c=-a-b
        Za,pa,r=ZJ(a,t);Zb,pb,_r=ZJ(b,t);Zc,pc,_r=ZJ(c,t);r=r[0] if np.ndim(r) else r
        F=np.stack([Za-Zc,Zb-Zc],1)
        # dF1 = (pa+pc)da+pc db + conj parts r
        J=np.zeros((M,4,4))
        def put(i,j,p,rr):
            J[:,2*i,2*j]=(p+rr).real;J[:,2*i,2*j+1]=(-p.imag);J[:,2*i+1,2*j]=p.imag;J[:,2*i+1,2*j+1]=(p-rr).real
        put(0,0,pa+pc,2*r);put(0,1,pc,r);put(1,0,pc,r);put(1,1,pb+pc,2*r)
        f=np.stack([F[:,0].real,F[:,0].imag,F[:,1].real,F[:,1].imag],1)
        err=np.abs(f).max(1)
        try:d=np.linalg.solve(J+1e-14*np.eye(4),f[...,None])[...,0]
        except Exception:break
        nn=np.abs(d).max(1);d*=np.minimum(1,.1/np.maximum(nn,1e-300))[:,None]
        a=a-(d[:,0]+1j*d[:,1]);b=b-(d[:,2]+1j*d[:,3])
    ok=err<1e-9
    det=np.linalg.det(J)
    return a[ok],b[ok],det[ok]
def dist(z,tau):
    b=tau.imag;y=z.imag/b;y=y-np.round(y);x=(z.real-(z.imag/b)*tau.real);x=x-np.round(x)
    return np.maximum(abs(x),abs(y))
def classify(a,b,tau):
    c=-a-b
    h=np.maximum(np.maximum(dist(2*a,tau),dist(2*b,tau)),dist(2*c,tau))<1e-5
    eq=np.minimum(np.minimum(dist(a-b,tau),dist(b-c,tau)),dist(c-a,tau))
    tors=(dist(a-b,tau)<1e-5)&(dist(b-c,tau)<1e-5)
    return h,tors,eq
if __name__=="__main__":
    seed=int(sys.argv[1]);nt=int(sys.argv[2]);rng=np.random.default_rng(seed)
    worst=0;cnt={}
    for i in range(nt):
        while 1:
            x=rng.random()*.5;y=.86+rng.exponential(.5) 
            if x*x+y*y>=1:break
        tau=x+1j*y;a,b,det=solve(tau,1500,rng)
        h,t,eq=classify(a,b,tau);o=~h&~t
        bad=o&(eq>1e-5)
        # isosceles distinct classes: a mod lattice and sign
        s=set()
        A=np.where(dist(a-b,tau)<1e-5,a,np.where(dist(b+a+b,tau)<1e-5,b,a))
        for z in A[o&~bad]:
            Y=(z.imag/tau.imag)%1;X=(z.real-z.imag/tau.imag*tau.real)%1
            p=(round(X,4)%1,round(Y,4)%1);m=(round(1-p[0],4)%1,round(1-p[1],4)%1);s.add(min(p,m))
        k=len(s);cnt[k]=cnt.get(k,0)+1
        if bad.any(): print("SCALENE?",tau,a[bad][:3],b[bad][:3],eq[bad][:3],det[bad][:3])
        if nt<=40: print("%.4f %.4f iso %d ntors %d"%(x,y,k,len(set(np.round(det[t],5)))),flush=True)
    print(seed,"nb classes iso:",cnt)
