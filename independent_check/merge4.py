import sys,itertools
from closure import analyse,load,idx,norm,same
a=sys.argv[1];cen=lambda x:x-round(x);R=[]
for p in (0,1):
    for l in open(f"i4_{a}_{p}.txt"):
        if l[0]=="#":print(l[:60]);continue
        w=[float(x) for x in l.split()];R.append((w[:6],w[6],w[7:13],w[13],int(w[14])))
print("bruts",len(R),"rayon max",max(r[1] for r in R),"signes nuls",sum(r[4]==0 for r in R))
# S_3 closure with balls; identify by inclusion in a uniqueness box, else must be disjoint
out=[];amb=0
for c,e,uc,ur,sg in R:
    for s in itertools.permutations(range(3)):
        f=lambda v:[v[2*s[i//2]+i%2] for i in range(6)]
        C,U=f(c),f(uc);st=None
        for o in out:
            if all(abs(cen(x-y))+e<o[3]*(1-1e-9) for x,y in zip(C,o[2])): st="same";break
            if not any(abs(cen(x-y))>(e+o[1])*1.001+1e-14 for x,y in zip(C,o[0])): st="amb";amb+=1;break
        if st is None: out.append((C,e,U,ur,sg))
print("apres action de S_3:",len(out),"ambigus",amb)
analyse([o[0] for o in out],a,[o[4] for o in out])
L=load(f"../seeds_N4_{a}.txt");M=[[(r[i],r[i+1]) for i in (0,2,4)] for r in L]
print("absentes de la liste de l'auteur:",sum(len(idx(M,[(o[0][i],o[0][i+1]) for i in (0,2,4)],1e-7))==0 for o in out))
