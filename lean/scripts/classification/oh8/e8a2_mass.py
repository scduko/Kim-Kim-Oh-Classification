import itertools, sympy as sp
G = [[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
     [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]]
def ip(x,y): return sum(x[i]*G[i][j]*y[j] for i in range(8) for j in range(8))
E=[tuple(1 if j==i else 0 for j in range(8)) for i in range(8)]
roots=set(E); frontier=list(E)
while frontier:
    nf=[]
    for x in frontier:
        for i in range(8):
            c=ip(x,E[i]); y=tuple(x[j]-c*E[i][j] for j in range(8))
            if y not in roots: roots.add(y); nf.append(y)
    frontier=nf
roots=sorted(roots,key=lambda r:(sum(abs(t) for t in r), sum(1 for t in r if t!=0), r))
print(len(roots))
def search_frame(k, chosen, cands):
    if k==0: return chosen
    for i,r in enumerate(cands):
        new=[s for s in cands[i+1:] if ip(r,s)==0]
        res=search_frame(k-1, chosen+[r], new)
        if res: return res
    return None
pos=[r for r in roots if next(t for t in r if t!=0)>0]
frame=search_frame(8,[],pos)
print("frame",frame, sp.Matrix(frame).T.det())
def search_a2(k, chosen, cands):
    if k==0: return chosen
    for i,r in enumerate(cands):
        for s in cands:
            if ip(r,s)==1:
                new=[t for t in cands if ip(r,t)==0 and ip(s,t)==0]
                res=search_a2(k-1, chosen+[(r,s)], new)
                if res: return res
    return None
a2=search_a2(4,[],roots)
print("a2",a2)

g = sp.zeros(10,10)
for i in range(8):
    for j in range(8): g[i,j]=G[i][j]
g[8,8]=2; g[9,9]=2; g[8,9]=-1; g[9,8]=-1
def lift(v): return list(v)+[0,0]
cols2=[]
for (r,s) in a2: cols2+= [lift(r), lift(s)]
cols2 += [[0]*8+[1,0],[0]*8+[0,-1]]
T2=sp.Matrix(cols2).T
print("T2 det", T2.det()); print(T2.T*g*T2)
cols3=[lift(r) for r in frame]+[[0]*8+[1,0],[0]*8+[1,2]]
T3=sp.Matrix(cols3).T
print("T3 det", T3.det()); print(T3.T*g*T3)
def lean(M):
    return "!![" + "; ".join(", ".join(str(M[i,j]) for j in range(M.cols)) for i in range(M.rows)) + "]"
print("T2 :=", lean(T2)); print("T3 :=", lean(T3))
print("g det", g.det())
