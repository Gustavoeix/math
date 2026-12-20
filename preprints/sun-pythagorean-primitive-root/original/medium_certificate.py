"""Generate exact rational worst-case sieve coefficients for the segmented finite certificate."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
R=Path(__file__).parent
ps=[3,5,7,11,13,17,19,23,29,31,37,41,43]
rows=[]
for k in range(13):
 opts=[]
 for j in range(k+1):
  delta=1-sum((F(1,q) for q in ps[j:k]),F(0));s=k-j;W=2**j
  if delta<=0:continue
  coeff=F(W-1) if s==0 else W*(F(s-1)/delta+2)-1
  opts.append((coeff,j,delta))
 co,j,delta=min(opts)
 lower=max(2000001,2*prod(ps[:k])+1)
 assert lower>62 and F((lower-62)**2)>61**2*co**2*lower
 rows.append(dict(k=k,min_p=2*prod(ps[:k])+1,n=co.numerator,d=co.denominator,core=j))
# Stronger residual restriction: for p>10^9 and c<=685 (least nonresidue <=37), check k<=11.
for v in rows[:12]:
 lo=max(1000000001,v['min_p']);co=F(v['n'],v['d'])
 assert lo>686 and F((lo-686)**2)>685**2*co**2*lo
assert 2*prod(ps[:12])>(2*685*2**12)**2
# k>=10: induction on next odd primes q>4, H>=p/(2c), c<=61.
assert 2*prod(ps[:10])>(2*61*2**10)**2
# C++ only covers p<=1e9, k<=8.
assert rows[9]['min_p']>10**9
with (R/'medium_coeffs.h').open('w') as f:
 f.write('// Generated from exact rational arithmetic.\n')
 f.write('struct Coeff { unsigned long long min_p,n,d; };\n')
 f.write('constexpr Coeff coeffs[] = {\n')
 for v in rows[:9]:f.write('{%dULL,%dULL,%dULL},\n'%(v['min_p'],v['n'],v['d']))
 f.write('};\n')
(R/'medium_coeffs.json').write_text(json.dumps(rows,indent=2));print(rows[:9])
