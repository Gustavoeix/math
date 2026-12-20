from fractions import Fraction as F
from math import isqrt,prod
from pathlib import Path
import json
R=Path(__file__).parent
ps=[q for q in range(3,500,2) if all(q%d for d in range(3,isqrt(q)+1,2))]
def coeff(k):
    opts=[]
    for j in range(k+1):
        s=k-j; w=2**j; delta=1-sum((F(1,q) for q in ps[j:k]),F(0))
        if delta>0:opts.append(F(w-1) if s==0 else w*(F(s-1)/delta+2)-1)
    return min(opts)
def verify(lo,hi,r):
    c=max(17,(r*r+1)//2); rows=[]
    for k in range(len(ps)):
        p0=2*prod(ps[:k])+1
        if p0>=hi:break
        p=max(lo,p0); C=coeff(k)
        assert p>c+1 and F((p-c-1)**2)>c*c*C*C*p,(lo,hi,r,k)
        rows.append(k)
    return dict(lo=lo,hi=hi,r=r,c=c,kmax=max(rows))
# Computation covers the exceptional nonresidue cases in the first three bins.
finite=[verify(10**m,10**(m+1),r) for m,r in [(9,37),(10,61),(11,109)]]
# Published bounds on least positive/negative pseudosquares L_q and N_q.
# Source: Lukes Patterson Williams 1996 Table 4.2 (negative); Sorenson 2010 Table 1 (positive).
rows=[(10**12,10**13,157,112434732901969,47375970146951),
      (10**13,10**14,179,178936222537081,493092541684679),
      (10**14,10**15,193,2854909648103881,1088144332169831),
      (10**15,3*10**18,263,10198100582046287689,3546374752298322551),
      (3*10**18,10**25,379,10**25,None)]
published=[]
for lo,hi,q,L,N in rows:
    assert L>=hi and (N is None or N>=hi)
    row=verify(lo,hi,q);row.update(L=L,N=N,classes='1,7 mod 8' if N else '1 mod 8')
    published.append(row)
# A separate conditional upper bound r <= (ln p)^2 is enough from p>=10^12.
# For m>=12, p<10^(m+1) gives r<= (7*(m+1)/3)^2, hence c <= (r^2+1)/2.
conditional=[]
for m in range(12,74):
    lo=10**m;hi=10**(m+1);r=(7*(m+1))**2//9
    try:conditional.append(verify(lo,hi,r))
    except AssertionError:pass
res=dict(finite=finite,published=published,conditional_bins=conditional)
(R/'gap_certificate.json').write_text(json.dumps(res,indent=2));print('finite',finite,'published',published,'conditional starts',conditional[0], 'continuous', len(conditional))
