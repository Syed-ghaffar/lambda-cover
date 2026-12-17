"""Run python -B supplement/independent.py with python-sat==1.9.dev27."""
from pathlib import Path
import itertools as it, sys, random
from collections import Counter
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'artifact')]
from pysat.solvers import Cadical195
from pysat.card import CardEnc
from reduction import Problem, Relation, construct

def solve(raw,k,b):
    # One literal per distinct factor. A clause at i lists every word that can reach i.
    names={}
    word=[names.setdefault(raw[j:j+k],len(names)+1) for j in range(len(raw)-k+1)]
    cnf=CardEnc.atmost(lits=list(names.values()),bound=b)
    with Cadical195(bootstrap_with=cnf.clauses) as s:
        def require(i):
            s.add_clause(list(set(word[max(0,i+1-k):i+1])))
        # Start with a subset of necessary rows, then separate uncovered positions.
        for i in range(0,len(raw),max(1,k//8)):require(i)
        require(len(raw)-1)
        while s.solve():
            model=set(s.get_model())
            chosen=[v for v in names.values() if v in model]
            assert len(chosen)<=b
            starts=[i for i,v in enumerate(word) if v in model]
            assert starts[0]==0 and starts[-1]==len(raw)-k
            gaps=[(i+k,j-1) for i,j in zip(starts,starts[1:]) if j-i>k]
            if not gaps:return True
            for i,j in gaps:
                require(i);require(j)
        return False

def binary(raw):
    a=max(1,max(raw).bit_length())
    def code(x):
        p=''.join(ch+'0' for ch in bin(x)[2:].zfill(a))
        return '1110'+p+'0000'+p
    return ''.join(map(code,raw)),len(code(0))

stats=Counter()
def check(p,mode):
    if len(sys.argv)>1 and mode not in sys.argv[1:]:return
    print(mode,p.size,len(p.relations),flush=True)
    truth=any(all((x[e.u],x[e.v]) in e.rows for e in p.relations)
              for x in it.product(range(p.size),repeat=p.variables))
    case=construct(p,shortest=mode=='locks')
    raw=bytes(case.expand())
    k=8*p.size*max((len(e.rows) for e in p.relations),default=1)+1
    b=6+p.variables+2*len(p.relations)
    if mode=='locks':
        b=2*b+1
        for d in range(1,k):
            assert not solve(raw,d,b),(p,d)
            stats['shorter rejected']+=1
    if mode=='binary':
        raw,L=binary(raw)
        k*=L
    assert solve(raw,k,b)==truth,(p,mode)
    stats[mode+' '+str(truth)]+=1
    if truth:
        assert not solve(raw,k,b-1)
        stats['one below rejected']+=1

rng=random.Random(191216)
equal=((0,0),(1,1))
different=((0,1),(1,0))
for rows in [equal,different]:
    case=Problem(2,2,(Relation(0,1,equal),Relation(0,1,rows)))
    check(case,'base')
    check(case,'locks')
print('width locks',dict(stats),flush=True)
for m in [1,2]:
    for rows in [equal,different]:
        check(Problem(2,2,(Relation(0,1,equal[:m]),Relation(0,1,rows[:m]))),'binary')
        print('binary',dict(stats),flush=True)
for q in [4,6]:
    edges=[(i,j) for i,j in it.combinations(range(q),2) if q==4 or (i<3<=j)]
    assert all(sum(i in e for e in edges)==3 for i in range(q))
    for flip in range(2):
        check(Problem(2,q,tuple(Relation(i,j,different if flip and h==1 else equal)
                                for h,(i,j) in enumerate(edges))),'cubic')
print('cubic',dict(stats),flush=True)
for h in range(40):
    n=1+h%3
    table=list(it.product(range(n),repeat=2))
    edges=[(0,1),(1,2),(2,0)]
    if h%2:edges.append((1,0))
    rel=tuple(Relation(i,j,tuple(rng.sample(table,rng.randint(1,min(4,len(table)))))) for i,j in edges)
    check(Problem(n,3,rel),'mixed')
print('passed',dict(stats),flush=True)

