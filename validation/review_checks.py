"""Supplementary tests of the analytical remainder estimate and dimensionless spectrum.
Not Lean verification. No original validation files are modified."""
import json
from pathlib import Path
import numpy as np
rng=np.random.default_rng(61206)
max_ratio=0.0; max_diff=0.0; num=0
for N in range(2,31):
    w=np.exp(2j*np.pi/N); a=1-w**np.arange(1,N); b=np.min(np.abs(a))
    for _ in range(12):
        eta=rng.normal(size=N)+1j*rng.normal(size=N)
        eta *= b*rng.uniform(0.001,0.249)/np.max(np.abs(eta))
        e=np.max(np.abs(eta))
        delta=eta[0]-w**np.arange(1,N)*eta[1:]
        rem=np.sum(delta**2/(a*a*(a+delta)))
        bound=8*(N-1)*e*e/b**3
        max_ratio=max(max_ratio,abs(rem)/bound);num+=1
        assert abs(rem)<=bound*(1+1e-12)
        max_diff=max(max_diff,abs(np.sum(1/(a+delta))-np.sum(1/a-delta/a**2)-rem))
res={"seed":61206,"remainder_cases":num,"max_observed_to_bound_ratio":max_ratio,"max_split_absolute_error":max_diff,"passed":bool(max_diff<1e-10 and max_ratio<=1)}
assert res['passed']
Path(__file__).with_name('review_checks.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=2))
