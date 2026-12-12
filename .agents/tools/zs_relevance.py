"""Learn the memory of a measured process instead of selecting a lookback.
A vertex is the uniform law on the last k complete observations. Their convex
hull is exactly all nonincreasing weights in age. Optimize a proper kernel
score on earlier dates, score next-date forecasts before fitting their rows.

No price, quote, venue grade, outcome from the forecast slate, or private
record is an input. Historical provider data were retrieved later; calendar
validation is retrospective and the forward trial is separate.
"""
from collections import defaultdict
from pathlib import Path
import json
import math
import statistics
import sys
from zs_game_scenarios import canonical,digest,historical


def similarity(a,b):
    # Inner products of presence indicators and histograms of every achieved
    # positive count threshold (not just strikes currently offered). A zero
    # stat on a played game remains different from a missing participant.
    x,y=a['players'],b['players'];common=x.keys()&y.keys()
    active=len(common)/math.sqrt(len(x)*len(y))
    sx,sy=(sum(sum(z.values()) for z in team.values()) for team in (x,y))
    intersection=sum(min(x[i][k],y[i][k]) for i in common for k in x[i])
    thresholds=intersection/math.sqrt(sx*sy)
    # Degree two retains co-appearance and joint threshold coordinates.
    return ((active+thresholds)*.5)**2


def loss_form(matrix,n):
    # For actual observation n, each basis forecast k = last k observations.
    # G_ij is the inner product of errors of basis forecasts i and j.
    cross=[0.];prefix=[[0.]*(n+1) for _ in range(n+1)]
    for i in range(1,n+1):
        cross.append(cross[-1]+matrix[n][n-i]);row=0.
        for j in range(1,n+1):
            row+=matrix[n-i][n-j];prefix[i][j]=prefix[i-1][j]+row
    return [[prefix[i][j]/(i*j)-cross[i]/i-cross[j]/j+matrix[n][n] for j in range(1,n+1)] for i in range(1,n+1)]


def score(G,w):
    last=len(G)-1
    def idx(i):return last if i==len(w)-1 else min(i,last)
    return math.fsum(x*y*G[idx(i)][idx(j)] for i,x in enumerate(w) for j,y in enumerate(w) if x*y)


def fit(forms):
    # The final vertex is always the complete available past. A suffix
    # longer than an earlier prefix was indistinguishable from that vertex.
    if not forms:return [1.],0.
    n=max(len(f) for f in forms);v=len(forms)
    G=[[0.]*n for _ in range(n)]
    for g in forms:
        last=len(g)-1
        for i,row in enumerate(G):
            origin=g[min(i,last)]
            for j in range(n):row[j]+=origin[min(j,last)]/v
    # Pairwise exchanges with exact line search on a convex quadratic. The
    # reported Frank-Wolfe gap bounds numerical suboptimality, not sampling error.
    w=[0.]*n;w[-1]=1.
    for _ in range(100000):
        grad=[math.fsum(a*b for a,b in zip(row,w)) for row in G]
        a=min(range(n),key=grad.__getitem__);b=max((i for i in range(n) if w[i]>0),key=grad.__getitem__)
        gap=2*math.fsum(w[i]*(grad[i]-grad[a]) for i in range(n))
        if gap<=1e-10:
            assert min(w)>=0 and abs(sum(w)-1)<1e-11
            return w,gap
        curvature=G[a][a]+G[b][b]-2*G[a][b]
        if curvature < -1e-11:raise ValueError('indefinite kernel')
        q=min(w[b],(grad[b]-grad[a])/curvature) if curvature>0 else w[b]
        w[a]+=q;w[b]-=q
    raise ArithmeticError('no certified numerical convergence')


def weights(n,w):
    p=[0.]*n
    for k,z in enumerate(w,1):
        # The last fitted atom is all history, including a future longer panel.
        length=n if k==len(w) else min(n,k)
        for i in range(n-length,n):p[i]+=z/length
    assert abs(sum(p)-1)<1e-10 and p==sorted(p)
    return p


def main(history,prior,out):
    teams,schedule,_,meta=historical(history);table=meta['games'];ev=json.loads((prior/'evidence.json').read_bytes())
    assert ev['history']==digest((history/'manifest.json').read_bytes())
    all_forms=defaultdict(list);chronology={}
    for team,rows in sorted(teams.items()):
        rows.sort(key=lambda a:table[a['game']]['start']); chronology[team]=[x['game'] for x in rows]
        dates=[table[r['game']]['day'] for r in rows];assert dates==sorted(set(dates))
        k=[[similarity(a,b) for b in rows] for a in rows]
        for i in range(1,len(rows)):
            all_forms[dates[i]].append(loss_form(k,i))
    validation=[];past=[]
    for day,fs in sorted(all_forms.items()):
        w,gap=fit(past)
        validation.append(dict(day=day,training=len(past),test=len(fs),gap=gap,weights=w,
                learned=statistics.mean(score(g,w) for g in fs),uniform=statistics.mean(g[-1][-1] for g in fs)))
        past.extend(fs)
    w,gap=fit(past);assert gap<=1e-10
    print('past',len(past),'dates',len(validation),'weights',w,'gap',gap,flush=True)
    print('equal-date mean validation',statistics.mean(x['learned'] for x in validation),statistics.mean(x['uniform'] for x in validation),flush=True)
    empirical={t:dict(zip(ids,weights(len(ids),w),strict=True)) for t,ids in chronology.items()}
    study=json.loads((prior/'study.json').read_bytes())
    for gid,panel in study['groups'].items():
        g=ev['graph'][gid];assert schedule[g['start'],g['home'],g['away']]==gid
        a,b=empirical[g['home']],empirical[g['away']]
        panel['weights']=[a[i]*b[j] for i,j in ev['assignments'][gid]]
        assert math.fsum(panel['weights'])>0
    ev['relevance']=dict(parent=digest((prior/'study.json').read_bytes()),program=digest(Path(__file__).read_bytes()),
            weights=w,nu=gap,fit_count=len(past),validation=validation,ordering=chronology)
    out.mkdir();(out/'evidence.json').write_bytes(canonical(ev))
    study['evidence_sha256']=list(bytes.fromhex(digest((out/'evidence.json').read_bytes())))
    (out/'study.json').write_bytes(canonical(study));print('study',digest((out/'study.json').read_bytes()))


if __name__=='__main__':main(*map(Path,sys.argv[1:]))
