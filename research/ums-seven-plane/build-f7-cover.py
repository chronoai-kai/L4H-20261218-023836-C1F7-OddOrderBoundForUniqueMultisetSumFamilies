from itertools import combinations

def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail

points = list(range(49))
allowed = [p for p in points if p not in (0,1,7)]
triples = list(combinations(allowed,3))
weights = [k for k in compositions(6,6) if k != (1,)*6]

def captures(k,p,q,r):
    _, x, y, a, b, c = k
    return ((x+a*(p//7)+b*(q//7)+c*(r//7))%7 == (1+p//7+q//7+r//7)%7 and
            (y+a*(p%7)+b*(q%7)+c*(r%7))%7 == (1+p%7+q%7+r%7)%7)

covers = []
for k in weights:
    mask = sum(1<<i for i,(p,q,r) in enumerate(triples) if captures(k,p,q,r))
    if mask:
        covers.append((k,mask))
rest = (1<<len(triples))-1
certificate = []
while rest:
    k, mask = max(covers, key=lambda pair: bin(pair[1] & rest).count("1"))
    assert mask & rest
    certificate.append(k)
    rest &= ~mask
assert all(any(captures(k,*triple) for k in certificate) for triple in triples)
print(len(triples), 'triples,',len(certificate),'multiplicity patterns')
with open('f7-patterns.txt','w') as out:
    for row in certificate:
        print(' '.join(map(str,row)),file=out)
