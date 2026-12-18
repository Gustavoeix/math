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

U=(-3*x**5 + 15*x**4 - 14*x**3 + 2*x**2 + 3*x - 1)/(2*x**6 - 10*x**5 + 16*x**4 - 10*x**3 + 2*x**2)
terms=[((1 - x**2)/(2*x**4 - 6*x**3 + 2*x**2), (1 - x)*(-4*x**2 - x + 1))]
P=[n + 2, -6*n - 8, 8*n + 12, 13*n - 40, 90 - 35*n, 12*n - 6, 22*n - 154, 134 - 19*n, 4*n - 30]
R=3*x**7 - 30*x**6 + 16*x**5 - 32*x**4 + 8*x**3 + 16*x**2 - 11*x + 2
pre=[1, 1, 2, 5, 13, 33, 81, 196, 470]
start=8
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
