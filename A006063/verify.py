def solution(n):
    cubes=[r**3 for r in range(2,10) if r**3<=2*n]
    g=[[]]+[[c-u for c in cubes if 1<=c-u<=n] for u in range(1,n+1)]
    partner=[0]*(n+1)
    def augment(u,seen):
        for v in g[u]:
            if seen[v]: continue
            seen[v]=True
            if not partner[v] or augment(partner[v],seen):
                partner[v]=u
                return True
        return False
    if not all(augment(u,[False]*(n+1)) for u in range(1,n+1)):
        return False
    assert sorted(partner[1:])==list(range(1,n+1))
    assert all(v+partner[v] in cubes for v in range(1,n+1))
    return True
res=[n for n in range(1,173) if solution(n)]
assert len(res)==48 and res[-1]==171
assert all(solution(n) for n in range(173,365))
print('A006063: todos os 192 casos-base e 48 anteriores conferidos.')
