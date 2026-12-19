from math import comb, factorial

def bounds(m):
    k=1
    while factorial(k)%m: k+=1
    M=m if m%2 else m*2**(k-1)
    f={}; x=M; p=2
    while p*p<=x:
        while x%p==0: f[p]=f.get(p,0)+1; x//=p
        p+=1
    if x>1: f[x]=1
    T=M
    for p in f: T=T//p*(p-1)
    return k,M,max(f.values()),T

def value(n,m,k):
    total=0
    for j in range(k):
        mod=m if m%2 else m*2**j
        v=sum((-1)**i*comb(j,i)*pow(j-2*i,n,mod) for i in range(j+1))%mod
        if m%2: total+=v*pow(2**j,-1,m)
        else:
            assert v%2**j==0
            total+=v//2**j
    return total%m

def derivative(u,v,m):
    a=[0]*m; b=[0]*m
    for j in range(m):
        if j:
            b[j-1]=(b[j-1]+j*u[j])%m
            a[j-1]=(a[j-1]+j*v[j])%m
        if j+1<m: a[j+1]=(a[j+1]+(j+1)*v[j])%m
    return a,b

def verify():
    exact=[1]
    for n in range(1,121): exact.append(sum(comb(n,j)*exact[n-j] for j in range(1,n+1,2)))
    assert exact[:7]==[1,1,2,7,32,181,1232]
    tests=shifts=0
    for m in range(2,51):
        k,M,N,T=bounds(m); u=[1]*m; v=[0]*m
        for n,a in enumerate(exact):
            assert (u[0]+v[0])%m==a%m==value(n,m,k)
            tests+=1; u,v=derivative(u,v,m)
        for n in range(N,N+40):
            assert value(n,m,k)==value(n+T,m,k); shifts+=1
    assert [x%10 for x in exact[1:]]==[1,2,7,2]*30
    print(dict(moduli=49,three_way_checks=tests,period_shift_checks=shifts))
if __name__=='__main__': verify()
