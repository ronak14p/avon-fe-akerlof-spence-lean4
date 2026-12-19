"""Finite exact checks and deterministic vector figures. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement as ordered, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions are required")


def market(reserves, values, weights):
    n = len(weights)
    assert len(reserves) == len(values) == n
    assert list(reserves) == sorted(reserves) and list(values) == sorted(values)
    assert all(z > 0 for z in weights)
    r, v, m = ([Q(0), *map(Q, xs)] for xs in (reserves, values, weights))
    ids = range(1, n+1)
    mass, revenue, cost, prices, step = [Q(0)], [Q(0)], [Q(0)], [Q(0)], [0]
    for i in ids:
        mass.append(mass[-1]+m[i])
        revenue.append(revenue[-1]+m[i]*v[i])
        cost.append(cost[-1]+m[i]*r[i])
        prices.append(revenue[i]/mass[i])
        step.append(sum(r[j] <= prices[i] for j in ids))
    assert sorted(step) == step
    fixed = [0]+[i for i in ids if step[i] == i]
    g = max([0]+[i for i in ids if r[i] <= prices[i]])
    assert g == max(fixed)
    assert (g == 0) == all(prices[i] < r[i] for i in ids)
    assert (g == n) == (not n or r[n] <= prices[n])
    assert (0 < g < n) == (any(r[i] <= prices[i] for i in ids) and prices[n] < r[n])
    for i in ids:
        assert (i in fixed) == (r[i] <= prices[i] and (i == n or prices[i] < r[i+1]))
    orbit = [n]
    while orbit[-1] != step[orbit[-1]]:
        assert step[orbit[-1]] < orbit[-1]
        orbit.append(step[orbit[-1]])
    assert orbit[-1] == g
    # Longest chain from raw price comparisons, without using the orbit.
    lengths = {}
    for i in range(g+1, n+1):
        lengths[i] = 1 + max((z for j,z in lengths.items() if r[j] <= prices[i]), default=0)
    assert len(orbit)-1 == max(lengths.values(), default=0) <= n-g
    fb = sum(m[i]*max(0, v[i]-r[i]) for i in ids)
    neg = sum(m[i]*max(0, r[i]-v[i]) for i in ids)
    loss = fb - revenue[g]+cost[g]
    assert loss == sum(m[i]*(max(0, r[i]-v[i]) if i <= g else max(0, v[i]-r[i])) for i in ids)
    spread = lambda i: mass[i]*r[i]-cost[i]
    buffer = lambda i: revenue[i]-mass[i]*r[i]
    cap = neg+spread(n)-spread(g)
    assert 0 <= loss <= fb and (g or loss == fb)
    assert loss-buffer(n)+buffer(g) == cap and (g == n or loss < cap)
    return g, orbit, loss, cap, step, fixed, prices


def lemons():
    counts = Counter()
    assert market([], [], [])[0] == 0
    for n in range(1,5):
        for r,v,m in product(ordered(range(1,4),n),ordered(range(5),n),product([1,2],repeat=n)):
            g, path, *_ = market(r,v,m)
            counts['none' if not g else 'full' if g == n else 'partial'] += 1
    for n in range(1,33):
        result = market(range(1,n+1),[2*i-Q(3,2) for i in range(1,n+1)],[1]*n)
        assert result[1] == list(range(n,-1,-1))
        d = Q(1,2**n)
        assert market([1,3],[1,5-d],[1,1])[:4] == (1,[2,1],2-d,2)
    print(f"Markets {sum(counts.values())} | collapse {counts['none']} | partial {counts['partial']} | full {counts['full']}")
    print("Boundary tests | empty market | staircase sizes 1..32 | welfare slack 2^(-1)..2^(-32)")
    result = market(range(1,9),[2,3,4,5,6,7,10,13],[1]*8)
    g, path, loss, cap, step, fixed, _ = result
    assert (path, loss, fixed) == ([8,6,4,3],11,[0,2,3])
    print(f"Example | orbit {path} | fixed {fixed} | loss {loss} | cap {cap}")
    # Two aligned panels with exact integer coordinates.
    lines = [r'\begin{tikzpicture}[x=0.63cm,y=0.38cm,font=\footnotesize]']
    for offset, title, data in [(0,'Supply after repricing',list(enumerate(step))),
                                (12,'Active prefix by round',list(enumerate(path+[g])))]:
        scale = 1 if offset == 0 else 2
        lines += [rf'\begin{{scope}}[shift={{({offset},0)}}]',
                  rf'\node[anchor=west,font=\small\bfseries] at (-.6,9.45) {{{title}}};']
        for k in range(0,9,2):
            lines += [rf'\draw[gridline] (0,{k}) node[left,ink] {{{k}}} -- (8,{k});']
        if not offset:
            lines.append(r'\draw[muted,dashed] (0,0)--(8,8);')
        else:
            lines.append(r'\draw[muted,dashed] (0,3)--(8,3);')
        lines.append(r'\draw[teal,very thick] '+' -- '.join(f'({scale*x},{y})' for x,y in data)+';')
        for x,y in data:
            color = 'rust' if (x == y if not offset else y == g) else 'teal'
            lines += [rf'\fill[{color}] ({scale*x},{y}) circle (2.4pt);',
                      rf'\node[below] at ({scale*x},-.15) {{{x}}};']
        lines += [r'\end{scope}']
    lines += [r'\end{tikzpicture}']
    (ROOT/'cascade.tex').write_text('\n'.join(lines)+'\n')


def signal():
    count = Counter()
    for D,b,da,p in product(map(Q,[1,3,6,9]),map(Q,[1,2,3]),map(Q,[1,2,4]),[Q(i,5) for i in range(1,5)]):
        a = b+da
        R, P = D/a, p*D
        cross = p*b*R/((1-p)*a+p*b)
        assert 0 < cross < P/a
        # Cheapest off-path signal is zero under the pessimistic schedule.
        signals = {Q(0),cross,P/a,R,D/b,2*D/b}
        signals.update(i*D/(12*b) for i in range(13))
        for x,y in product(sorted(signals),repeat=2):
            same = x == y
            w = lambda e: P if same and e == x else D if not same and e == y else Q(0)
            u,v = w(x)-a*x,w(y)-b*y
            ic = all(w(e)-a*e <= u and w(e)-b*e <= v for e in (0,x,y))
            assert ic == (x <= P/a if same else x == 0 and R <= y <= D/b)
            count['profiles'] += 1
            if not ic:
                continue
            c = (2*D-u-v)/(a+b)
            z = (a*(D-v)-b*(D-u))/(a+b)
            assert u-D+a*c == D-b*c-v == z
            assert (z <= 0) == (x == 0 and y == R)
            if z > 0:
                assert c >= 0 and c not in (x,y) and D-a*c < u and D-b*c > v
            for e in (0,c/2,c,c+D):
                assert min(u-D+a*e,D-b*e-v) <= z
            W = (1-p)*u+p*v
            assert P-W == (1-p)*a*x+p*b*y
            if same:
                assert z == (a-b)*(D-P)/(a+b)
                assert (P-p*b*R <= W) == (x <= cross)
                count['pool'] += 1
            else:
                assert a*(P-W-p*b*R) == p*(a+b)*z
                assert W < P
                count['sep'] += 1
                count['selected'] += z <= 0
    assert count['selected'] == 144
    print(f"Signals | 144 markets | {count['profiles']} profiles | {count['pool']} pooling | {count['sep']} separating | {count['selected']} selected")
    D,a,b,p,y = Q(6),Q(3),Q(1),Q(1,2),Q(4)
    R = D/a
    c = (D+b*y)/(a+b)
    z = b*(y-c)
    assert (c,z) == (Q(5,2),Q(3,2))
    # Coordinates in half units keep all TeX endpoints integral.
    xx = range(3,10)
    left = [(i,2*(a*Q(i,2)-D)) for i in xx]
    right = [(i,2*b*(y-Q(i,2))) for i in xx]
    lines = [r'\begin{tikzpicture}[x=1.32cm,y=.38cm,font=\footnotesize]',
             rf'\fill[teal!8] ({2*R},-4) rectangle ({2*y},6);']
    for k in range(-4,7,2):
        lines.append(rf'\draw[gridline] (3,{k}) node[left,ink] {{$ {k//2} $}} -- (9,{k});')
    lines.append(r'\draw[ink] (3,0)--(9,0);')
    for i in xx:
        lines.append(rf'\node[below] at ({i},-4) {{{i//2}'+('.5' if i%2 else '')+'};')
    for color,data in [('rust',left),('teal',right)]:
        lines += [rf'\draw[{color},very thick] '+' -- '.join(f'({i},{j})' for i,j in data if j <= 6)+';']
    lines += [rf'\draw[densely dashed] ({2*c},-4)--({2*c},{2*z});',
              rf'\fill[ink] ({2*c},{2*z}) circle (2.7pt);',
              r'\node[anchor=west] at (5.25,3.7) {$(5/2,3/2)$};',
              r'\node[teal,anchor=west] at (6.45,2.1) {high gain};',
              r'\node[rust,anchor=west] at (6.08,5.55) {low disincentive};',
              r'\end{tikzpicture}']
    (ROOT/'margin.tex').write_text('\n'.join(lines)+'\n')
    print(f"Example | separating y={y} | center {c} | margin {z} | excess waste {p*b*(y-R)}")


if __name__ == '__main__':
    lemons()
    signal()
    print("PASS | exact rational checks and two vector figures")
