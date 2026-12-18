"""Exact finite checks. Run Python 3.10+ without optimization.
These calculations do not test any infinite convergence assertion."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod
from pathlib import Path
import json
import sys


def compare_cocycles(orders, m):
    """Use no presentation to enumerate normalized symmetric cocycles.
    Independently enumerate the carry formulas and every primitive."""
    K = list(product(*(range(d) for d in orders)))
    at = {x: i for i, x in enumerate(K)}
    n = len(K)
    pairs = list(combinations_with_replacement(range(1, n), 2))
    pos = {pair: i for i, pair in enumerate(pairs)}
    def ij(i, j):
        return pos.get(tuple(sorted((i,j))), len(pairs))
    def add(i, j):
        return at[tuple((a+b) % d for a,b,d in zip(K[i],K[j],orders))]
    tab = [[add(i, j) for j in range(n)] for i in range(n)]
    E = set()
    for i,j,k in product(range(1,n), repeat=3):
        a,b,c,d = ij(i,j),ij(tab[i][j],k),ij(i,tab[j][k]),ij(j,k)
        if sorted([a,b]) != sorted([c,d]):
            E.add((a,b,c,d))
    all_z = set()
    for v in product(range(m), repeat=len(pairs)):
        w = v + (0,)
        if all((w[a]+w[b]-w[c]-w[d]) % m == 0 for a,b,c,d in E):
            all_z.add(v)
    # A basis for the character group, realized by residue coordinates.
    rows = [tuple((K[i][k]+K[j][k])//d for i,j in pairs)
            for k,d in enumerate(orders)]
    defects = Counter()
    for h in product(range(m),repeat=n-1):
        f = (0,) + h
        defects[tuple((f[i]+f[j]-f[tab[i][j]]) % m for i,j in pairs)] += 1
    def carry(x):
        return tuple(sum(r[l]*z for r,z in zip(rows,x)) % m for l in range(len(pairs)))
    carries = {x:carry(x) for x in product(range(m),repeat=len(orders))}
    images = Counter()
    for x,v in carries.items():
        for u,ct in defects.items():
            images[tuple((a+b) % m for a,b in zip(u,v))] += ct
    rank = prod(gcd(m,d) for d in orders)
    assert set(images) == all_z
    assert set(images.values()) == {m**len(orders)}
    assert len(all_z) == rank * len(defects)
    assert set(defects.values()) == {rank}
    for x,y in product(carries,repeat=2):
        equiv = tuple((a-b) % m for a,b in zip(carries[x],carries[y])) in defects
        assert equiv == all((a-b) % gcd(m,d) == 0 for a,b,d in zip(x,y,orders))
    # Compare the actual kernel of the presentation map with (d,-b).
    rel = set()
    for y in product(range(m),repeat=len(orders)):
        x = tuple((d*t) % m for d,t in zip(orders,y))
        h = tuple(-sum(a*b for a,b in zip(k,y)) % m for k in K)
        assert all((v+h[i]+h[j]-h[tab[i][j]]) % m == 0
                   for v,(i,j) in zip(carries[x],pairs))
        rel.add((x,h))
    assert len(rel) == images[(0,)*len(pairs)]
    return dict(base=orders, modulus=m, symmetric_arrays=m**len(pairs),
                cocycles=len(all_z), coboundaries=len(defects), classes=rank)


def localization():
    # Exact fractions and stabilization at two consecutive cyclic quotients.
    fractions = 0
    for p in (2,3,5):
        depth = 3
        for x in product(range(-2,3),repeat=depth):
            W = sum(Fraction(a,p**(j+1)) for j,a in enumerate(x))
            for m in (depth,depth+1):
                N = p**m
                def b(t):
                    return (t % N)**2 + 3*(t % N) - 1
                total = 0
                for t in range(N):
                    c = sum(a for j,a in enumerate(x) if (t+1) % p**(j+1) == 0)
                    total += c+b(t)+b(1)-b(t+1)
                assert Fraction(total,N) == W+b(1)
                fractions += 1
            if W.denominator == 1:
                y = int(W)
                for a in x:
                    y = p*y-a
                assert y == 0
    tails = 0
    for p,m in product((2,3,5), (2,3,4,5,6,8,9,10,12)):
        q,e = m,0
        while q%p == 0:
            q //= p
            e += 1
        for x in product(range(m),repeat=3):
            loc = sum(a*pow(p,-j-1,q) for j,a in enumerate(x)) % q
            for g in range(m):
                y = g
                for a in x:
                    y = (p*y-a) % m
                # There can be p-primary torsion left just after the final carry.
                killed = (y*pow(p,e,m)) % m == 0
                assert killed == (loc == g%q)
                tails += 1
    return dict(integer_sums=fractions, finite_tails=tails)

def cyclic_orders():
    profiles = gaps = maps = jumps = 0
    for p,top in [(2,5),(3,4),(5,3)]:
        for dim in range(1,4):
            for exps in combinations_with_replacement(range(1,top+1),dim):
                orders = tuple(p**r for r in exps)
                if prod(orders) > 550:
                    continue
                profiles += 1
                group = set(product(*(range(m) for m in orders)))
                def times(x,j):
                    return tuple((a*p**j) % m for a,m in zip(x,orders))
                def plus(x,y):
                    return tuple((u+v) % m for u,v,m in zip(x,y,orders))
                zero = (0,)*dim
                kills = [{x for x in group if times(x,r)==zero} for r in range(top+3)]
                images = [{times(x,r) for x in group} for r in range(top+3)]
                for r in range(1,top+2):
                    witness = any(times(x,r-1) not in images[r] for x in kills[r])
                    assert witness == (r in exps)
                    # Image under the quotient C_(p^(r+1)) + C_(p^(r-1)) -> C_(p^r).
                    high = {times(y,1) for y in kills[r+1]}
                    liftable = {plus(u,v) for u in high for v in kills[r-1]}
                    assert liftable <= kills[r]
                    assert (liftable == kills[r]) == (r not in exps)
                    maps += 1
                for a,b in combinations(range(top+2),2):
                    if any(a<s<b for s in exps):
                        continue
                    for r in range(a+1,b):
                        hi = {times(y,b-r) for y in kills[b]}
                        assert {plus(u,v) for u in hi for v in kills[a]} == kills[r]
                        gaps += 1
                for e in range(1,top+1):
                    for j in range(top+2):
                        first = images[min(j*e,top)]
                        second = images[min((j+1)*e,top)]
                        assert (first == second) == (max(exps) <= j*e)
                        jumps += 1
    return dict(finite_groups=profiles, gap_equalities=gaps, summand_tests=maps,
                stationary_transitions=jumps)


def restricted():
    result = {}
    for p in (2,3,5,7,11,13):
        # Inside C_(p^2) represent elements by residues modulo p^2.
        near = {p*i for i in range(p)}
        outside = {a for a in range(p*p) if p*a % (p*p)==p}
        assert len(outside)==p and outside.isdisjoint(near)
        for q in (2,3,5,7,11,13):
            if q != p:
                assert {q*a % (p*p) for a in near} == near
        result[str(p)]=len(outside)
    return result


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    cases = [
        ((2,),[2,3,4,6,8]),
        ((3,),[2,3,4,5,6]),
        ((4,),[2,3,4,5]),
        ((5,),[2,3]),
        ((2,2),[2,3,4]),
        ((2,3),[2]),
    ]
    allcases = [compare_cocycles(orders,m) for orders,mods in cases for m in mods]
    data = dict(cases=allcases, arrays=sum(x['symmetric_arrays'] for x in allcases),
                cocycles=sum(x['cocycles'] for x in allcases),
                localization=localization(), cyclic_orders=cyclic_orders(),
                restricted_roots=restricted())
    payload = json.dumps(data,sort_keys=True,indent=2)+'\n'
    expected = Path(__file__).with_name('expected.json')
    if sys.argv[1:] == ['--show']:
        print(payload,end='')
        return
    assert expected.read_text(encoding='utf8') == payload, "Result differs from expected.json."
    print(len(allcases),'cases,',data['arrays'],'symmetric arrays,',data['cocycles'],'cocycles')
    print(data['localization'])
    print(data['cyclic_orders'])
    print('All checks passed.')


if __name__ == '__main__':
    main()
