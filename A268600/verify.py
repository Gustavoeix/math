import sympy as s
x,n,y=s.symbols("x n y")
def apply(P,V,D):
    R=0
    for j,p in enumerate(P):
        h=s.Poly(p.subs(n,n+j),n)
        f=V
        for k in range(h.degree()+1):
            R+=x**j*h.nth(k)*f
            if k<h.degree():f=s.cancel(x*s.diff(f,x)+x*f*s.diff(D,x)/(2*D))
    return s.cancel(R)
def coeffs(F,N):
    a,b=map(lambda t:s.Poly(t,x),s.fraction(s.cancel(F)))
    m=min(i for (i,),c in b.terms())
    assert m<=10
    z={}
    for i in range(-m,N+1):
        z[i]=(a.nth(i+m)-sum(b.nth(j)*z.get(i+m-j,0) for j in range(m+1,b.degree()+1)))/b.nth(m)
    return z

U=-1/(4*x - 3)
terms=[(-1/(8*x - 6), 4*x + 1), (-1/(8*x - 2), 1 - 4*x)]
P=[-3*n*(n - 1), (5*n - 12)*(8*n - 8), 292 - 112*n, (800 - 320*n)*(2*n - 7), (2*n - 7)*(384*n - 960)]
R=48*x**3 + 12*x**2
pre=[1, 2, 4, 12, 36, 132, 456, 1752, 6340]
start=4
U=s.sympify(U)
P=list(map(s.sympify,P))
assert s.cancel(apply(P,U,s.Integer(1))-R)==0
assert s.degree(R,x)<start
N=100
A=coeffs(U,N)
for V,D in terms:
    V,D=map(s.sympify,(V,D))
    assert apply(P,V,D)==0
    d=coeffs(D,N+10)
    w=[s.Integer(1)]
    for j in range(1,N+11):
        w.append((d[j]-sum(w[i]*w[j-i] for i in range(1,j)))/2)
    v=coeffs(V,N)
    for i in range(-10,N+1):
        A[i]=A.get(i,0)+sum(v.get(i-j,0)*w[j] for j in range(i+11))
assert [A[i] for i in range(len(pre))]==pre
for i in range(start,N+1):
    assert sum(p.subs(n,i)*A[i-j] for j,p in enumerate(P))==0
print("Exact identities and coefficients through 100 verified")
