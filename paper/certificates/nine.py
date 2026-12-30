"""Integer checks for the nine-line problem. Python >=3.8, no external dependencies."""
from itertools import combinations
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")

def det(A):
    """Bareiss with row pivoting, over Z."""
    A = [list(row) for row in A]
    n = len(A)
    assert all(len(row)==n for row in A)
    sign = prev = 1
    for k in range(n-1):
        i = next((i for i in range(k,n) if A[i][k]),None)
        if i is None:
            return 0
        if i!=k:
            A[i],A[k] = A[k],A[i]
            sign = -sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                num = A[k][k]*A[i][j]-A[i][k]*A[k][j]
                assert num%prev==0
                A[i][j] = num//prev
        prev = A[k][k]
    return sign*A[-1][-1]

def cross(a,b):
    return [a[i]*b[j]-a[j]*b[i] for i,j in [(1,2),(2,0),(0,1)]]

def degree():
    # Segre series (1+x+y)^3 / ((1+x)^9 (1+y)^9).
    def coeff(k):
        return sum(comb(3,i)*comb(3-i,j)*(-1)**(i+j)*
                   comb(8+k-i,k-i)*comb(8+k-j,k-j)
                   for i in range(k+1) for j in range(k+1))
    counts=[coeff(2-i) for i in range(3)]
    exact=[counts[0]-9*counts[1]+36*counts[2],9*counts[1]-72*counts[2],36*counts[2]]
    print("fixed subsets (sizes 0,1,2):",counts,"exact base counts (0,1,2):",exact)
    assert exact==[36,225,36] and sum(exact)==counts[0]
    n=factorial(9)**2
    print("matchings",n,"complex worlds",36*n,"real lower bound",2*n)

def witness():
    # (x,y,z,a,b) with P x = a Q y + b R z.
    tracks=[]
    for j in (0,-2):
        for k in (0,1):
            y=[j,k,1]
            tracks.append(([0,0,1],y,y,1+j,-1-j))
    for i in range(1,6):
        y=[i,i*i-i**3,1]
        z=[1-i**3,i-i*i*y[1],-i*i]
        tracks.append(([1,i,i*i*(i+1)],y,z,i*i,1))
    frame=[y for x,y,z,a,b in tracks[:4]]
    assert all(det(A) for A in combinations(frame,3))
    for m in range(3):
        print("view",m+1,[t[m] for t in tracks])
        assert sum(not any(cross(t[m],s[m])) for t,s in combinations(tracks,2))==(6 if m==0 else 0)
    L,B,W,J=[],[],[],[]
    # Columns L (except L00), u, B (except B00), v, then 9 pairs a,b.
    for i,(x,y,z,a,b) in enumerate(tracks):
        P=x[:2]+[0,x[2]]
        Q=y+[y[0]+y[2]]
        R=z+[0]
        assert P==[a*q+b*r for q,r in zip(Q,R)]
        assert a*b and P[3] and Q[3] and Q[2] and P[3]!=P[0]+P[2]
        if i<4:
            for k in (0,1):
                w=[int(l==k)*z[2]-int(l==2)*z[k] for l in range(3)]
                B.append([e*f for e in w for f in y][1:])
        else:
            L.append([e*f for e in cross(y,z) for f in x[:2]][1:])
            W.append(x[:2]+[-a*e for e in y])
        for k in range(4):
            row=[int(k==l)*e for l in range(3) for e in x[:2]][1:]
            row+=[int(k==3)*e for e in x[:2]]
            row+=[-a*int(k==l)*e for l in range(4) for e in y][1:]
            row+=[-int(i==l)*e for l in range(9) for e in (Q[k],R[k])]
            J.append(row)
    for name,M in zip(("B","L","u,v","full"),(B,L,W,J)):
        d=det(M)
        print(name,len(M),"det",d)
        assert d
    print("PASS")

degree()
witness()
