# numeric search: identical vortices on flat torus C/(Z+tau Z). Z=-2 d_z G*... up to const: Z(z)=theta'/theta(z)+2 pi i Im z/Im tau
import numpy as np, sys
from scipy.optimize import root
def mk(tau,K=8):
    q=np.exp(1j*np.pi*tau)
    n=np.arange(1,K)
    b=tau.imag
    c=4*np.pi*q**(2*n)/(1-q**(2*n))
    def Z(z):
        k=np.floor(z.imag/b+.5); z=z-k*tau; z=z-np.round(z.real)
        s=np.pi/np.tan(np.pi*z)
        s=s+(c*np.sin(2*np.pi*np.multiply.outer(z,n))).sum(-1)
        return s+2j*np.pi*z.imag/b
    return Z
def run(tau,N,trials,seed=0):
    Z=mk(tau);rng=np.random.default_rng(seed);b=tau.imag
    I=~np.eye(N,dtype=bool)
    def f(x):
        z=np.append(x[:N-1]+tau*x[N-1:],0)
        d=z[:,None]-z[None,:]+np.eye(N)*.3
        s=(Z(d)*I).sum(1)[:-1]
        return np.r_[s.real,s.imag]
    sols=[]
    for t in range(trials):
        x=rng.random(2*N-2)
        r=root(f,x,method='hybr',tol=1e-13)
        if np.abs(r.fun).max()>1e-9: continue
        x=r.x%1
        z=np.append(x[:N-1]+tau*x[N-1:],0); d=z[:,None]-z[None,:]
        # translation/permutation/inversion invariant: energy + sorted |Z|-like
        sols.append(x)
    return sols,Z,f
def energy(x,tau,N):
    q=np.exp(1j*np.pi*tau);z=np.append(x[:N-1]+tau*x[N-1:],0);E=0
    for i in range(N):
        for j in range(i):
            w=z[i]-z[j];w-=np.floor(w.imag/tau.imag+.5)*tau
            v=np.abs(np.sin(np.pi*w))
            for n in range(1,12): v*=abs((1-q**(2*n)*np.exp(2j*np.pi*w))*(1-q**(2*n)*np.exp(-2j*np.pi*w)))
            E+=-np.log(2*v*abs(q)**.25)+np.pi*w.imag**2/tau.imag
    return E
if __name__=="__main__":
    N=int(sys.argv[1]);T=int(sys.argv[2])
    for name,tau in [t for t in [("carre",1j),("hexa",np.exp(1j*np.pi/3)),("gen",.2+1.3j)] if t[0]==sys.argv[3]]:
        s,Z,f=run(tau,N,T)
        D={}
        for x in s:
            e=round(energy(x,tau,N),7)
            D.setdefault(e,[]).append(x)
        print("==",name,len(s),"energies",len(D))
        for e in sorted(D):
            x=D[e][0]
            h=1e-6;J=np.array([(f(x+h*u)-f(x-h*u))/(2*h) for u in np.eye(2*N-2)]).T
            # number of labelled distinct
            L={tuple(np.round(y,4)%1) for y in D[e]}
            print(e,len(D[e]),"lab",len(L),"sgn",np.sign(np.linalg.det(J)),"smin %.3g"%np.linalg.svd(J)[1][-1],np.round(x,4))
