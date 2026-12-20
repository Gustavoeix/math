from fractions import Fraction as F
from math import factorial
from gap_certificate import ps,verify
from pathlib import Path
import json
# Exact check for log(10)<7/3; log(10)>2 follows e<3.
assert sum((F(7,3)**i/factorial(i) for i in range(9)),F(0))>10
rows=[]
for m in range(17,74):
    cap=(7*(m+1))**2//9
    rows.append(verify(10**m,10**(m+1),cap))
# For p>=10^74, W<=2^b*p^(1/8), b=number of odd primes <256.
b=sum(q<256 for q in ps);assert b==53
# At p=10^74, prove p^(3/8)>2^(b+1)*(log p)^4 by raising to 8.
assert F(10**(74*3))>(2**(b+1)*F(7*74,3)**4)**8
# H>=p/(2c) when p>=2(c+1); c<=log(p)^4 for log p>=2.
assert F(10**74)>2*(F(7*74,3)**4+1)
# p^(3/8)/(log p)^4 and p/(log p)^4 increase for log p>=148.
assert F(3,8)*148>4
res={'first_exponent':17,'last_bin_exponent':73,'exact_bins':len(rows),'odd_primes_below_256':b,'tail_from':10**74,'rows':rows}
Path('final_analytic_certificate.json').write_text(json.dumps(res,indent=2));print({k:v for k,v in res.items() if k!='rows'})
