"""Exact examples for the camera disagreements in Table 3."""
from collections import Counter
from fractions import Fraction
from math import lcm

from line_errors import camera, graph_world, normalized, rank, raw, vectors


def second_camera(lines, C, images, shared):
    """Move along the projective kernel of the five fixed observations."""
    rows = [[Fraction(x*y) for x in images[i] for y in point]
            for i in sorted(shared) for point in lines[i]]
    pivots = []
    for col in range(12):
        r = len(pivots)
        p = next((i for i in range(r, 10) if rows[i][col]), None)
        if p is None:
            continue
        rows[p], rows[r] = rows[r], rows[p]
        v = rows[r][col]
        rows[r] = [x/v for x in rows[r]]
        for i in range(10):
            if i != r:
                v = rows[i][col]
                rows[i] = [x-v*y for x,y in zip(rows[i], rows[r])]
        pivots.append(col)
    assert len(pivots) == 10
    f, g = sorted(set(range(12))-set(pivots))
    base = [x for row in C for x in row]
    assert base[f] or base[g]
    if not base[g]:
        f, g = g, f
    delta = [Fraction(0)]*12
    delta[f] = Fraction(1)
    for i, col in enumerate(pivots):
        delta[col] = -rows[i][f]
    scale = lcm(*(x.denominator for x in delta))
    moved = [int(scale*(x+y)) for x,y in zip(base, delta)]
    assert moved[f]*base[g] != moved[g]*base[f]
    return [moved[i:i+4] for i in (0,4,8)]


def image(lines, C):
    assert rank(C) == 3
    out = [normalized(raw(C,L)) for L in lines]
    assert len(set(out)) == len(lines)
    return out


def verify(n,b,c,expected):
    m = (n+1)*b+2
    k = n-5
    h = min(m, 2*n*b//k) if 2*c >= k else 0
    assert h == expected
    stream = vectors(185000+n*100+b)
    lines = graph_world(stream,n)
    labels = set(range(n))
    charges = [Counter(), Counter()]
    for j in range(m):
        C = camera(stream)
        A = image(lines,C)
        if j < h:
            start = (j*k+1)//2
            mid = ((j+1)*k+1)//2
            S = {i%n for i in range(start,mid)}
            T = {i%n for i in range(mid,start+k)}
            assert S.isdisjoint(T) and len(S|T) == k
            P = second_camera(lines,C,A,labels-S-T)
            B = image(lines,P)
            assert set(A)&set(B) == {A[i] for i in labels-S-T}
            assert len(set(A)&set(B)) == 5
        else:
            S,T = set(),set()
            B = A
        received = [B[i] if i in S else A[i] for i in range(n)]
        assert len(set(received)) == n
        for side, (clean, planned) in enumerate(((A,S),(B,T))):
            errors = {i for i in labels if received[i] != clean[i]}
            assert errors == planned and len(errors) <= c
            charges[side].update(errors)
    assert sum(sum(cnt.values()) for cnt in charges) == h*k
    assert all(max(cnt.values(),default=0) <= b for cnt in charges)
    if n == 9 and b == 2 and c == 2:
        assert charges[0] == charges[1] == Counter({i:2 for i in labels})
    print(f"n={n} b={b} c={c} views={m} changed={h} unchanged={m-h}",
          "total charges", [sum(cnt.values()) for cnt in charges])


if __name__ == "__main__":
    for n,b,counts in [(9,1,(0,4,4)), (9,2,(0,9,9)), (9,3,(0,13,13)),
                       (10,2,(0,0,8)), (20,3,(0,0,8))]:
        for c,h in zip((1,2,n),counts):
            verify(n,b,c,h)
    print("PASS")
