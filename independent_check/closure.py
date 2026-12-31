import itertools,sys
def load(f): return [[float(x) for x in l.split()] for l in open(f)]
cen=lambda x:x-round(x)
def ptsof(r): return [(r[i],r[i+1]) for i in range(0,len(r),2)]+[(0.,0.)]
def norm(P): o=P[-1];return [(p[0]-o[0],p[1]-o[1]) for p in P[:-1]]
def same(A,B,t=1e-9): return all(abs(cen(a[0]-b[0]))<t and abs(cen(a[1]-b[1]))<t for a,b in zip(A,B))
def idx(L,A,t=1e-9):
    return [i for i,B in enumerate(L) if same(A,B,t)]
def autos(kind):
    I=(1,0,0,1);m=(-1,0,0,-1)
    if kind=="sq": g=[(0,-1,1,0),(1,0,0,-1)]
    elif kind=="hex": g=[(0,-1,1,1),(1,1,0,-1)]
    else: g=[m]
    G={I}
    while True:
        N=G|{(a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]) for a in G for b in g}
        if N==G:return sorted(G)
        G=N
def analyse(L,kind,sg=None):
    n=len(L);P=[ptsof(r) for r in L];Q=[p[:-1] for p in P];N=len(P[0]);bad=0;par=list(range(n))
    def find(i):
        while par[i]!=i:i=par[i]
        return i
    asym=set()
    Sn=list(itertools.permutations(range(N)));inv={}
    for i,p in enumerate(P):
        orb=set()
        for s in Sn:
            k=idx(Q,norm([p[j] for j in s]))
            if len(k)!=1: bad+=1;continue
            orb.add(k[0]);par[find(k[0])]=find(i)
        k=idx(Q,norm([(-a,-b) for a,b in p]))
        if len(k)!=1: bad+=1
        elif k[0] not in orb: asym.add(i)
        for g in autos(kind):
            k=idx(Q,norm([(g[0]*a+g[1]*b,g[2]*a+g[3]*b) for a,b in p]))
            if len(k)!=1: bad+=1
            else: par[find(k[0])]=find(i)
    ty={}
    for i in range(n): ty.setdefault(find(i),[]).append(i)
    print(kind,"N",N,"liste",n,"defauts de fermeture",bad,"|Aut|",len(autos(kind)),"types",len(ty),"sans inversion",len(asym))
    for t in sorted(ty.values(),key=len): print("   taille",len(t),"asym" if t[0] in asym else "inv",("signe %+d"%sg[t[0]] if sg else ""),[tuple(round(x%1,6) for x in q) for q in P[t[0]]])
    if sg: print("   somme des signes",sum(sg))
if __name__=="__main__":
    for N,a in ((3,"sq"),(3,"hex"),(3,"as"),(4,"sq"),(4,"hex")): analyse(load(f"../seeds_N{N}_{a}.txt"),a)
