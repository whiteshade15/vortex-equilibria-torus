# certified census N=3 on grid tau=(i+ i*j)/D ; usage sweep.py part D ymax L out
import sys,os,subprocess,numpy as np,tempfile
from scan3 import solve,dist
part,D,ymax,L,out=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),sys.argv[4],sys.argv[5]
pts=[(i,j) for j in range(int(.8*D),int(ymax*D)+1) for i in range(0,D//2+1) if i*i+j*j>=D*D]
done=set()
if len(sys.argv)>6: pts=[tuple(map(int,l.split()[:2])) for l in open(sys.argv[6])]
if os.path.exists(out): done={tuple(map(int,l.split()[:2])) for l in open(out)}
tmp=tempfile.mkdtemp();rng=np.random.default_rng(part)
for idx,(i,j) in enumerate(pts):
    if idx%4!=part or (i,j) in done: continue
    tau=complex(i/D,j/D)
    a,b,det=solve(tau,900,rng,50)
    # all labelled: z1=a', with a=z1-z2,b=z2-z3 -> z3=0: z2=b, z1=a+b ; close under S3 and +-
    S={}
    def lat(z): y=z.imag/tau.imag; return np.array([z.real-y*tau.real,y])
    for A,B in zip(a,b):
        C=-A-B
        k0=None
        for s in (1,-1):
            for p in ((A,B),(B,C),(C,A),(B,A),(C,B),(A,C)):
                # differences (d1,d2) cyc; swapping order corresponds to reversed sign, keep as differences set closed
                z2=s*p[1];z1=s*(p[0]+p[1]);v=np.concatenate([lat(z1),lat(z2)])%1
                key=tuple(np.round((v+3e-6)%1,4)%1)
                if k0 is None and key in S: break
                S.setdefault(key,v);k0=1
            else: continue
            break
    # merge near-duplicates from rounding
    V=[]
    for v in S.values():
        if all(np.max(np.abs((v-u+.5)%1-.5))>1e-5 for u in V): V.append(v)
    sf=tmp+"/s";tf=tmp+"/t"
    open(sf,"w").write("\n".join(" ".join("%.13f"%t for t in v) for v in V)+"\n")
    subprocess.run([sys.executable,"table2sym.py",str(i),str(j),str(D),"rat",L,tf],check=True,capture_output=True)
    r=subprocess.run(["./enum",tf,"3",sf,"4","0","1"],capture_output=True,text=True).stdout
    l=[x for x in r.splitlines() if x.startswith("solutions")][0].split();ok=int(l[2]);tot=int(l[4].rstrip(","));dup=int(l[7].rstrip(","));left=int(r.split("restants")[1].split()[0])
    ty=dict(half=0,tors=0,iso=0,scal=0)
    for v in V:
        z1,z2=v[0]+tau*v[1],v[2]+tau*v[3];A,B,C=[np.array([q]) for q in (z1-z2,z2,-z1)]
        d=lambda z:dist(z,tau)[0]<1e-6
        e=[d(A-B),d(B-C),d(C-A)]
        ty["half" if d(2*A) and d(2*B) else "tors" if all(e) else "iso" if any(e) else "scal"]+=1
    cert=(ok==tot and dup==0 and left==0)
    with open(out,"a") as F: F.write("%d %d %d cert=%d ok=%d/%d dup=%d left=%d half=%d tors=%d iso=%d scal=%d\n"%(i,j,D,cert,ok,tot,dup,left,ty["half"],ty["tors"],ty["iso"],ty["scal"]))
