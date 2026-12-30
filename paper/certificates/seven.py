"""Exact rank certificates for seven lines, four and five views. Python >=3.8."""
from math import isqrt

p = 1000003
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
assert all(p % d for d in range(2, isqrt(p)+1))


def tr(A):
    return [list(c) for c in zip(*A)]


def dot(a,b):
    assert len(a) == len(b)
    return sum(x*y for x,y in zip(a,b)) % p


def add(a,b):
    assert len(a) == len(b)
    return [(x+y) % p for x,y in zip(a,b)]


def mv(A,x):
    return [dot(r,x) for r in A]


def mm(A,B):
    return tr([mv(A,c) for c in tr(B)])


def cross(a,b):
    return [(a[i]*b[j]-a[j]*b[i]) % p for i,j in [(1,2),(2,0),(0,1)]]


def unit(n,i):
    return [int(i==j) for j in range(n)]


def reduce_rows(A):
    """RREF and product of pivots, signed for row swaps."""
    B = [[x % p for x in row] for row in A]
    cols, prod = [], 1
    for j in range(len(B[0])):
        k = len(cols)
        t = next((i for i in range(k,len(B)) if B[i][j]),None)
        if t is None:
            continue
        if t != k:
            B[t],B[k] = B[k],B[t]
            prod = -prod
        prod = prod * B[k][j] % p
        inv = pow(B[k][j],-1,p)
        B[k] = [(x*inv)%p for x in B[k]]
        for i,r in enumerate(B):
            if i != k and r[j]:
                B[i] = [(x-r[j]*y)%p for x,y in zip(r,B[k])]
        cols.append(j)
        if len(cols)==len(B):
            break
    return B, cols, prod


def rank(A):
    return len(reduce_rows(A)[1])


def ker(A):
    B, cols, _ = reduce_rows(A)
    result = []
    for j in range(len(A[0])):
        if j not in cols:
            v = unit(len(A[0]),j)
            for k,c in enumerate(cols):
                v[c] = -B[k][j] % p
            assert not any(mv(A,v))
            result.append(v)
    return result


def inverse(A):
    n = len(A)
    assert n == len(A[0])
    B, cols, det = reduce_rows([r+unit(n,i) for i,r in enumerate(A)])
    assert cols == list(range(n))
    return [r[n:] for r in B], det


def lines(w):
    # First three lines, two diagonal entries, three free entries, two full graphs.
    a,b,c,d,e = w[:5]
    return [[[1,0,0,0],[0,1,0,0]], [[0,0,1,0],[0,0,0,1]],
            [[1,0,1,0],[0,1,0,1]], [[1,0,a,0],[0,1,0,b]],
            [[1,0,c,d],[0,1,1,e]]] + [
            [[1,0,f,g],[0,1,h,i]] for f,g,h,i in [w[5:9],w[9:13]]]


def cam(z,last=1):
    return [z[:4],z[4:8],z[8:]+[last]]


def dl(w):
    return [[[(a-b)%p for a,b in zip(x,y)] for x,y in zip(X,Y)]
            for X,Y in zip(lines(w),lines([0]*13))]


W = [2,5,7,3,11,4,-2,8,9,6,3,-7,2]
Z = [[2,3,5,7,11,13,17,19,23,29,31],
     [2,7,4,1,8,3,6,5,9,2,6],
     [1,5,6,4,2,-3,2,8,-2,6,7],
     [1,-3,3,7,1,2,-1,6,9,7,3],
     [4,5,1,2,-2,1,3,9,1,4,6]]
L = lines(W)
DW = [dl(unit(13,j)) for j in range(13)]
DC = [cam(unit(11,j),0) for j in range(11)]


def block(i,dw=None,dz=None):
    """Incidence rows [world | camera], derivative, and image chart matrices."""
    C = cam(Z[i])
    assert rank(C)==3
    dC = cam(dz or [0]*11,0)
    J, dJ, U, dU = [], [], [], []
    for k,(X,dX) in enumerate(zip(L,dl(dw or [0]*13))):
        a,b = [mv(C,x) for x in X]
        da,db = [add(mv(dC,x),mv(C,y)) for x,y in zip(X,dX)]
        h = cross(a,b)
        dh = add(cross(da,b),cross(a,db))
        assert h[2]
        if dw is not None:
            assert not any(cross(h,dh))
            dh = [0]*3  # the image representative is fixed on this fiber
        for s,(x,y) in enumerate(zip(X,dX)):
            t = [mv(C,D[k][s]) for D in DW]+[mv(E,x) for E in DC]
            dt = [mv(dC,D[k][s]) for D in DW]+[mv(E,y) for E in DC]
            J.append(mv(t,h))
            dJ.append(add(mv(t,dh),mv(dt,h)))
            # Local representative with h[2] fixed at its base value.
            U.append([0]*(2*k)+mv(C,x)[:2]+[0]*(12-2*k))
            dU.append([0]*(2*k)+add(mv(dC,x),mv(C,y))[:2]+[0]*(12-2*k))
    return J,dJ,U,dU


def stack(blocks):
    return [r[:13]+[0]*(11*i)+r[13:]+[0]*(11*(len(blocks)-i-1))
            for i,B in enumerate(blocks) for r in B]


def cameras(B):
    return [r[13:] for r in B]


def main():
    print("prime",p)
    print("world",W)
    print("cameras",Z)
    for i,X in enumerate(L):
        for Y in L[:i]:
            assert rank(X+Y)==4
    for z in Z:
        imgs = [cross(mv(cam(z),a),mv(cam(z),b)) for a,b in L]
        assert all(any(cross(x,y)) for i,x in enumerate(imgs) for y in imgs[:i])
    bs = [block(i)[0] for i in range(5)]
    assert all(rank(cameras(b))==11 for b in bs)
    A = stack(bs[:4])
    J = stack(bs)
    v, = ker(A)
    assert rank(A)==56 and rank(J)==68
    print("camera ranks 11 x 5, ranks J4, J5",rank(A),rank(J))
    print("kernel J4",v)
    B,dB,U,dU = block(0,v[:13],v[13:24])
    T,dT = cameras(B),cameras(dB)
    N = ker(tr(T))
    # Differential of n U (n T = 0), tested on U^{-1}T.
    M = mm(dU,mm(inverse(U)[0],T))
    test = mm(N,[[(a-b)%p for a,b in zip(r,s)] for r,s in zip(M,dT)])
    print("four-view variation of first conormal",test)
    assert test[0][0]==747319

    # Fixed normalization Zeta * E = identity for a left kernel frame.
    H = ker(tr(J))
    assert len(H)==2
    R = [r[:14] for r in H]
    assert rank(R)==2
    free = [j for j in range(70) if j not in reduce_rows(tr(J))[1]]
    assert [[r[j] for j in free] for r in H]==[[1,0],[0,1]]
    inv,det = inverse(tr(tr(J)+[unit(70,j) for j in free]))
    print("border columns",free,"bordered determinant",det)
    # First-view image factors U are constant, so work in incidence coordinates.
    K = tr(ker(R))
    variations = []
    for t in range(11):
        dJ5 = block(4,dz=unit(11,t))[1]
        D = stack([[[0]*24 for _ in range(14)]]*4+[dJ5])
        dH = mm([[(-x)%p for x in r]+[0,0] for r in mm(H,D)],inv)
        assert all(not any(add(r,s)) for r,s in zip(mm(dH,J),mm(H,D)))
        variations.append(sum(mm([r[:14] for r in dH],K),[]))
    print("rank of restricted conormal variation",rank(variations))
    assert rank(variations)==2
    _,idx,d = reduce_rows(variations[:5:4])
    assert len(idx)==2
    print("directions 0,4; minor columns",idx,"determinant",d)
    print("minor",[[r[j] for j in idx] for r in variations[:5:4]])
    print("PASS")


if __name__=="__main__":
    main()
