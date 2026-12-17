"""Look for counterexamples in the integer gap and guard arguments of pp. 4–6 and 10–12."""
import z3 as z
N,T,X,Y,V,U,Z,x,y=z.Ints('N T L_i L_j v w center x y')
count=0
def prove(name,conditions,claim):
    global count
    s=z.SolverFor('QF_LIA')
    s.add(*conditions)
    assert s.check()==z.sat, ('vacuous',name)
    s.add(z.Not(claim))
    res=s.check()
    if res!=z.unsat:
        raise ValueError((name,res,s.model() if res==z.sat else None))
    count+=1
for overlap in (False,True):
    if overlap:
        W,S,D,lo,base=12*T,10*T,4*T+N,3*T,6*T
        P,Q,G,H=9*T-1,5*T-N-1,6*T,6*T
    else:
        W,S,D,lo,base=4*T+1,4*T+1,2*T+N,T,2*T
        P,Q,G,H=3*T,T-N,2*T-N,2*T+N
    hi=lo+T-2*N
    a=[N>=1,T>=2*N,lo<=X,X<=hi,lo<=Y,Y<=hi,V>=0,V<N,U>=0,U<N]
    def link(d,p,q):
        return z.And(p>=0,p<W,q>=0,q<W,W-p<=d,q<d,d+p<=S+q)
    prove('separation',a,z.And(S-D>0,2*(S-D)<W,S+D>W,
        link(S-D,X+D,X),link(S+D,X,X+D)))
    prove('converse separation',a+[0<=x,x<y,y<W,link(S-D,y,x),link(S+D,x,y)],y-x==D)
    prove('single close shift',a,z.Not(link(S-D,x,x)))
    for left,right,p,q,label in [(base,base+N-1,P,Q,'value'),(lo,X,P,Q,'low'),
                                (lo+D,X+D,P,Q,'high'),(X+2*N,X+D,G,H,'wide')]:
        extra=[X+2*N<=hi] if label=='wide' else []
        prove(label,a+extra+[left<=Z,Z<=right],
              z.And(link(right+1,p,Z),link(W-left,Z,q)))
    prove('wide hole',a+[X+2*N<=hi,lo<=x,x<=hi],
          z.Or(z.And(X+2*N<=x,x<=X+D),z.And(X+2*N<=x+D,x+D<=X+D))==
          z.Or(x<=X,x>=X+2*N))
    f=W-(X+N-V)
    r=(4*T if overlap else 1+2*T)+X-V
    b=base+U
    forward=z.Or(link(f,Y,b),link(f,Y+D,b))
    reverse=z.Or(link(r,b,Y),link(r,b,Y+D))
    for case in [Y<=X-2*N,Y==X,Y>=X+2*N]:
        prove('row implication',a+[case],z.And(forward,reverse)==z.Or(X!=Y,U==V))
    if overlap:
        for shift in [P,Q,G,H,b,X,X+D]:
            prove('frame advance',a,z.And(0<W+T-shift,W+T-shift<=S,
                                         0<W+shift-11*T,W+shift-11*T<=S))
    print('overlap',overlap,'cumulative checks',count)
print('Z3',z.get_version_string(),'all negations unsatisfiable, premises satisfiable')

