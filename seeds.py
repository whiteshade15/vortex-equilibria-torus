# numeric seeds: all labelled equilibria (orbit closure by S_N, +-, optional lattice rotation)
import sys,numpy as np,itertools
from num import mk,energy
from scipy.optimize import root
xn,yn,den,kind,N,T,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5]),int(sys.argv[6]),sys.argv[7]
tau=np.exp(1j*np.pi/3) if kind=="hex" else complex(xn/den,yn/den)
Z=mk(tau,14);rng=np.random.default_rng(7);I=~np.eye(N,dtype=bool)
def f(x):
    z=np.append(x[:N-1]+tau*x[N-1:],0);d=z[:,None]-z[None,:]+np.eye(N)*.3
    s=(Z(d)*I).sum(1)[:-1];return np.r_[s.real,s.imag]
S={};orb=[]
def key(X): return tuple(np.round(np.mod(X.ravel()+1e-7,1),4)%1)
def add(X,g):
    if key(X) in S: return
    st=[X];S[key(X)]=(X,g)
    while st:
        A=st.pop();full=np.vstack([A,[0,0]])
        im=[-full]
        if kind=="hex": im.append(np.stack([-full[:,1],full[:,0]+full[:,1]],1))
        if kind=="sq": im.append(np.stack([-full[:,1],full[:,0]],1)); 
        if kind=="hex": im.append(np.stack([full[:,0]+full[:,1],-full[:,1]],1))
        if kind=="sq" : im.append(np.stack([full[:,0],-full[:,1]],1))
        for i in range(N-1):
            q=full.copy();q[[i,N-1]]=q[[N-1,i]];im.append(q-q[-1])
        for i in range(N-2):
            q=full.copy();q[[i,i+1]]=q[[i+1,i]];im.append(q)
        for q in im:
            q=np.mod(q[:-1],1);k=key(q)
            if k not in S: S[k]=(q,g);st.append(q)
hist=[]
for t in range(T):
    o=root(f,rng.random(2*N-2),tol=1e-14)
    if np.abs(o.fun).max()>1e-9: continue
    X=np.mod(np.stack([o.x[:N-1],o.x[N-1:]],1),1)
    if key(X) not in S:
        h=1e-6;J=np.array([(f(o.x+h*u)-f(o.x-h*u))/(2*h) for u in np.eye(2*N-2)]).T
        s0=len(S);g=len(orb);add(X,g);orb.append((energy(o.x,tau,N),len(S)-s0,int(np.sign(np.linalg.det(J))),np.linalg.svd(J)[1][-1],np.round(X,4).tolist()))
        hist.append(t)
with open(out,"w") as F:
    for X,g in S.values(): F.write(" ".join("%.12f"%v for v in X.ravel())+"\n")
print("tau",tau,"N",N,"orbites",len(orb),"etiquetees",len(S),"somme signes",sum(o[1]*o[2] for o in orb),"dernier nouveau au tir",hist[-1] if hist else None)
for o in sorted(orb): print("  E=%.7f taille %d signe %+d smin %.3g %s"%o)
