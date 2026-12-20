def lucas(M):
    u=[0,1]
    while len(u)<8: u.append(3*u[-1]+M*u[-2])
    return u
u=lucas(1000)
assert u[5:]==[1027081,9108243,1054405729]
assert u[6]**5<u[5]**6 and u[6]**7<u[7]**6
u=lucas(26)
assert u[5:]==[1459,9135,65339]
assert u[6]**70<u[5]**42*u[7]**30
assert 1000**2>15**5 and 1000**4>15**7
print("Exact Lucas counterexample checks passed.")
