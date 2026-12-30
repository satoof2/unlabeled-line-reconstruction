"""Two regular real lifts of one ordered nine-view input."""
from itertools import permutations, combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O")
P = 1000003
assert all(P % j for j in range(2,isqrt(P)+1))

def eliminate(A):
    # Rows keep their original order. The pivot product is the minor
    # in the listed column order if all rows are independent.
    piv={}
    product=1
    for row in A:
        row=[x%P for x in row]
        for j,r in piv.items():
            if row[j]:
                v=row[j]
                row=[(x-v*y)%P for x,y in zip(row,r)]
        j=next((i for i,x in enumerate(row) if x),None)
        if j is not None:
            product=product*row[j]%P
            inv=pow(row[j],-1,P)
            piv[j]=[(x*inv)%P for x in row]
    return list(piv),product


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(x,y):
    return [x[i]*y[(i+1)%3]-x[(i+1)%3]*y[i] for i in (1,2,0)]

def mv(C,x):
    return [dot(row,x) for row in C]

def image(L,C):
    return [cross(mv(C,x),mv(C,y)) for x,y in L]

def jac(L,C,h):
    # Incidence differential with h held fixed: 12 camera and 48 world columns.
    A=[]
    for i,B in enumerate(L):
        for s,x in enumerate(B):
            r=[a*b for a in h[i] for b in x]
            w=[0]*48
            for j in range(4):
                w[i*8+s*4+j]=sum(C[k][j]*h[i][k] for k in range(3))
            A.append(r+w)
    return A

def stack(blocks):
    return [[0]*(12*i)+r[:12]+[0]*(12*(len(blocks)-1-i))+r[12:]
            for i,B in enumerate(blocks) for r in B]

LINES=[
    [[1,0,0,0],[0,1,0,0]],
    [[0,0,1,0],[0,0,0,1]],
    [[1,0,1,0],[0,1,0,1]],
    [[1,0,1,4],[0,1,-1,4]],
    [[1,0,-1,4],[0,1,-4,-2]],
    [[1,0,3,-4],[0,1,-2,2]],
]
DUAL = [[(0, 0, 1, 0), (0, 0, 0, 1)], [(1, 0, 0, 0), (0, 1, 0, 0)], [(1, 0, -1, 0), (0, 1, 0, -1)], [(1, -1, -1, 0), (4, 4, 0, -1)], [(1, 4, 1, 0), (4, -2, 0, -1)], [(3, -2, -1, 0), (4, -2, 0, 1)]]
A = [
    [(1, -3, 0, 0), (14, 0, -3, 0), (-20, 0, 0, -3)],
    [(2, -1, 0, 0), (4, 0, -1, 0), (0, 0, 0, -1)],
    [(22, 22, 0, 0), (-19, 0, 22, 0), (20, 0, 0, 22)],
    [(1, -2, 0, 0), (1, 0, -2, 0), (0, 0, 0, -2)],
    [(2, 1, 0, 0), (0, 0, 1, 0), (1, 0, 0, 1)],
    [(4, -5, 0, 0), (6, 0, -5, 0), (-4, 0, 0, -5)],
    [(14, -5, 0, 0), (8, 0, -5, 0), (15, 0, 0, -5)],
    [(0, 1, 0, 0), (-2, 0, 1, 0), (2, 0, 0, 1)],
    [(2, 0, 0, 0), (0, 1, 2, 0), (0, -10, 0, 2)],
]
B = [
    [(0, 0, 407, 0), (33, 360, 154, -1092), (-396, -1212, -220, 1560)],
    [(0, 0, 56, -80), (-5, 12, 7, -132), (-48, -16, 0, 0)],
    [(0, 0, 418, 1364), (-7, 12, -1102, -3534), (12, -8, 1160, 3720)],
    [(0, 0, 1, 2), (-28, 48, -77, 78), (48, -32, 0, 0)],
    [(0, 0, 8, -64), (-6, 11, 0, 0), (26, 5, 28, -48)],
    [(0, 0, 220, -220), (117, -127, 105, -180), (-386, -84, -70, 120)],
    [(0, 0, 5920, -11840), (211, -1317, 640, -7680), (-4863, -439, 1200, -14400)],
    [(0, 0, 48, 16), (13, -3, 8, -96), (-66, -106, -8, 96)],
    [(0, 0, 20, -60), (-23, 54, -15, -10), (54, 68, 150, 100)],
]

def rank(A):
    return len(eliminate(A)[0])

def verify():
    assert len(A)==len(B)==9
    for U,V in zip(LINES,DUAL):
        assert rank(U)==rank(V)==2 and all(dot(x,y)==0 for x in U for y in V)
    for C,D in zip(A,B):
        assert rank(C)==rank(D)==3
        for L,M in [(LINES,C),(DUAL,D)]:
            h=image(L,M)
            assert all(any(cross(x,y)) for x,y in combinations(h,2))
        assert all(not any(cross(x,y)) for x,y in zip(image(LINES,C),image(DUAL,D)))
    for L,cams in [(LINES,A),(DUAL,B)]:
        J=stack([jac(L,C,image(L,C)) for C in cams])
        assert len(J)==108 and len(J[0])==156
        piv,minor=eliminate(J)
        assert len(piv)==108 and minor
        print('rank',len(piv),'minor mod',P,minor)
    C=[[2,3,4,5],[-1,7,9,-5],[8,7,3,4]]
    h=image(LINES,C)
    assert rank(C)==3 and all(any(cross(x,y)) for x,y in combinations(h,2))
    for perm in permutations(h):
        R=[row[:12] for row in jac(DUAL,C,perm)]
        assert rank(R)==12
    print('720 nonsingular extension matrices')
    print('PASS')

if __name__=='__main__':
    verify()
