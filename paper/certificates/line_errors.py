"""Integer illustrations of the line and mixed error boundaries in Section 9."""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt
from functools import reduce

if not __debug__:
    raise RuntimeError("Run without optimization")

P = 1000003
assert all(P % i for i in range(2, isqrt(P)+1))


def rank(matrix):
    a = [[x % P for x in row] for row in matrix]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        t = pow(a[k][j], -1, P)
        pivot = [(x*t) % P for x in a[k][j:]]
        for row in a[k+1:]:
            if row[j]:
                r = row[j]
                row[j:] = [(x-r*y) % P for x, y in zip(row[j:], pivot)]
        k += 1
    return k


def vectors(seed):
    while True:
        seed = (1664525*seed + 1013904223) % (1 << 32)
        yield (seed >> 8) % 41 - 20


def graph_world(g, n):
    return [((1, 0, next(g), next(g)), (0, 1, next(g), next(g))) for _ in range(n)]


def camera(g):
    return [tuple(next(g) for _ in range(4)) for _ in range(3)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def raw(C, line):
    x, y = ([dot(row, u) for row in C] for u in line)
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


def normalized(h):
    d = reduce(gcd, h)
    assert d
    if next(x for x in h if x) < 0:
        d = -d
    return tuple(x//d for x in h)


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j, x in enumerate(a[0]))


def invariants(W):
    g = {(i, j): det(W[i]+W[j]) for i, j in permutations(range(len(W)), 2)}
    assert all(g.values())
    return Counter(Fraction(g[i,j]*g[k,l], g[i,k]*g[j,l])
                   for i, j, k, l in permutations(range(len(W)), 4))


def example(n, b, t):
    g = vectors(11158)
    A = graph_world(g, n)
    u, v = A[-1]
    X = (u, v[:3]+(v[3]+1,))
    B = A[:-1]+[X]
    # The ordered four-label ratios form a multiset invariant under renaming.
    left, right = invariants(A), invariants(B)
    assert left != right
    prefix = (n+1)*b+1
    cameras = [[(1,0,0,0),(0,1,0,0),(0,0,1,0)]]
    cameras += [camera(g) for _ in range(prefix-1+2*t)]
    planes = []
    charges = [Counter(), Counter()]
    blocks = [set(), set()]
    for j, C in enumerate(cameras):
        assert rank(C) == 3
        h, k = ([normalized(raw(C, L)) for L in W] for W in (A, B))
        assert len(set(h)) == len(set(k)) == n
        assert h[:-1] == k[:-1] and (h[-1] == k[-1]) == (j == 0)
        a, d = h[:], k[:]
        if j >= prefix:
            replaced = int(j < prefix+t)
            blocks[replaced].add(j)
            if replaced:
                d = a[:]
            else:
                a = d[:]
        elif j == 0:
            pass
        elif j <= b:
            a[-1] = k[-1]
        elif j <= 2*b:
            d[-1] = h[-1]
        else:
            i = (j-2*b-1)//b
            assert 0 <= i < n-1
            a[i], d[i] = k[-1], h[-1]
        assert Counter(a) == Counter(d)
        for side, (clean, assigned) in enumerate(((h,a),(k,d))):
            if j in blocks[side]:
                continue
            errors = [i for i in range(n) if clean[i] != assigned[i]]
            assert len(errors) <= 1
            charges[side].update(errors)
        if j < prefix and a != h:
            extra, = (Counter(a)-Counter(h)).elements()
            planes.append([dot(extra, col) for col in zip(*C)])
    assert charges[0] == charges[1] == Counter({i:b for i in range(n)})
    assert len(blocks[0]) == len(blocks[1]) == t
    assert blocks[0].isdisjoint(blocks[1])
    assert len(planes) == n*b and all(dot(p,w) == 0 for p in planes for w in X)
    assert rank(planes) == 2
    print(f"n={n} b={b} t={t} views={len(cameras)} charges per side={n*b} blocks per side={t}")


if __name__ == "__main__":
    for case in [(9,1,0), (9,1,1), (9,2,0), (10,1,0), (12,2,2)]:
        example(*case)
    print("PASS")
