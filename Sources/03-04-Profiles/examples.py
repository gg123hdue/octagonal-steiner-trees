"""Replay examples, constructing networks and recovering all types below Q."""
from evaluate import *
def test():
    from deficit import F40,F43
    assert readnum('3/5')==readnum('0.6')==readnum('3:0:5')
    assert readnum('5:-2:6')==(5-2*r)/6
    L,Q,_,a=formula(Y)
    assert L==(1754+995*r)/14 and Q==(306+103*r)/2 and a==(40,)
    peak=(87558-61904*r)/78319
    assert Q/L-1==peak
    m=(L+Q)/2
    assert losses(Y,m)[0]==(Q-m)*(3+r)
    examples=[
    ((207,503,567,742,840,841,870),(4223+2553*r)/2,3,True),
    ((54,135,163,199,226,226,257),(1205+682*r)/2,4,False),
    ((165,360,386,396,517,548,695),(2954+1659*r)/2,2,False)]
    for x,s,num,relative in examples:
        x=tuple(map(R,x))
        E,D=losses(x,s)
        y=mul(1-D,x) if relative else tuple(max(z,t-E)for t in x)
        assert len(records(x,y))==num
    for a,y0 in [(F40[:6]+(5152,),(1,2,3,4,5,434+2892*r,(-46063+54965*r)/7)),
                 (F43,(1,2,3,4,19321-4410*r,19321-4408*r,20130-4408*r))]:
        x=tuple(map(R,a));y=tuple(R(v)if type(v)is int else v for v in y0)
        assert len(records(x,y))==4
    trials=[Y,(z,)*7,(z,)*3+(o,)*4,(o,)*7]
    for trial in json.loads((ROOT/'strict.json').read_text())['8']:
        trials.append(tuple(map(R,trial)))
    for k,trial in enumerate(json.loads((ROOT/'folds.json').read_text())['j']):
        x=tuple(map(R,trial));y=fold_witness(KEYS[k],x)
        assert len(records(x,y))>=1
        trials.append(x)
    for x in trials:
        L,Q,T,_=formula(x,x)
        assert L<=Q==T and (L==0 or Q/L-1<=peak)
        assert formula(x,(z,)*7)[2]==L
        plan(x)
        if L<Q:
            for t in (z,o/3,2*o/3,o):
                s=L+t*(Q-L)
                E,D=losses(x,s)
                if s==Q:continue
                assert len(records(x,tuple(max(z,v-E)for v in x)))<=4
                assert len(records(x,mul(1-D,x)))<=3
    print('PASS evaluator. Checked',len(trials),'lists including ties, folds, zeros and the sharp gap.')
if __name__=='__main__':test()
