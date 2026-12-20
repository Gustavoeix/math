from math import gcd
assert [v%125 for v in (197,975,753,531,319)]==[72,100,3,31,69]
for M in range(1,2000,2):
    if M%125==0: continue
    u=M
    while u%5==0: u//=5
    assert gcd(u,10)==1
    r=0
    for q in range(1,u+1):
        r=(100000*r+1)%u
        if r==0: break
    assert r==0 and q<=u
    c=0
    for _ in range(q): c=(100000*c+31975)%M
    assert c==0
print("Finite constructive checks passed for odd M below 2000.")
