from math import gcd
def verify():
    assert 1011%3==0 and 1213%3==1 and 1110%3==0 and 1312%3==1
    checks=0
    for r in (1,2,3):
        B=10**r; L=10**(r-1)
        for k in range(1,min(12,(B-L)//2)+1):
            S=sum(B**i for i in range(k))
            for x in range(L,min(L+7,B-2*k+1)):
                for rev in (False,True):
                    def concat(y):
                        vals=list(range(y,y+k))
                        if rev: vals.reverse()
                        return int(''.join(map(str,vals)))
                    A=sum(i*B**(i if rev else k-1-i) for i in range(k))
                    f,nxt=concat(x),concat(x+k)
                    assert f==S*x+A and nxt-f==k*S
                    for n in range(1,81):
                        g=gcd(n,S); period=n//g
                        assert (f%n==0)==((A%g==0) and ((S*x+A)//g)%period==0)
                        if f%n==0: assert (nxt%n==0)==(k%period==0)==(k*S%n==0)
                        checks+=1
    print(dict(counterexamples=2,exact_diagnostic_cases=checks))
if __name__=='__main__': verify()
