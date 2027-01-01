"""Negative controls. Every change below is made to a copy in memory."""
from pathlib import Path
from copy import deepcopy
import json
import four, strips
from quadratic import R,q
if not __debug__:raise RuntimeError('Keep assertions enabled')

def reject(label,fn):
    try:fn()
    except AssertionError:
        print('rejected',label)
        return
    raise AssertionError(label+' was accepted')

rows=list(four.weights())
table=json.loads(Path(__file__).with_name('four.json').read_text(encoding='ascii'))
def verify(g,index):
    assert 0<=index<len(rows)
    assert four.accepts(rows[index][1],g)
g=(0,0,0,0,0,0)
verify(g,table[0])
bad=next(i for i,(_,w) in enumerate(rows) if not four.accepts(w,g))
reject('incompatible weight assignment',lambda:verify(g,bad))
reject('out-of-range weight index',lambda:verify(g,-1))
reject('spurious equality word',lambda:four.sharp(g))

data=json.loads(Path(__file__).with_name('strips.json').read_text(encoding='ascii'))
mask=tuple(map(int,'100011'))
states,E=strips.graph(2,mask,R(),q/4)
n=len(states)
def audit(t):return strips.check(2,n,E,1,t)
record=data['2-100011'][1]
audit(record)
for j,v,description in [(0,[1,0,1],'nonzero start'),(-1,[-1,0,1],'negative sink'),
                        (5,None,'missing potential'),(5,[500,0,1],'invalid inequality'),
                        (5,[0,0,0],'zero denominator')]:
    d=deepcopy(record);d[j]=v
    reject(description,lambda:audit(d))
print('PASS: eight additional negative controls')
