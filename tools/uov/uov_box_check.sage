# Checks the Sigma-UOV box exactly as written after the definitions pass:
#   Upper keeps the quadratic form, sk = (O, (P1_i, S_i)_i) alone suffices to sign, Verify uses vk only.
# Usage: sage uov_box_check.sage   (seed fixed below)
set_random_seed(20261125)
print("Sage", version())

def upper(M):
    k = M.nrows(); U = matrix(M.base_ring(), k, k)
    for i in range(k):
        U[i, i] = M[i, i]
        for j in range(i + 1, k):
            U[i, j] = M[i, j] + M[j, i]
    return U

def rand_upper(F, k):
    M = random_matrix(F, k, k)
    for i in range(k):
        for j in range(i):
            M[i, j] = 0
    return M

def keygen(F, n, m):
    v = n - m
    O = random_matrix(F, v, m)
    P1 = [rand_upper(F, v) for _ in range(m)]
    P2 = [random_matrix(F, v, m) for _ in range(m)]
    P3 = [upper(-O.transpose() * P1[i] * O - O.transpose() * P2[i]) for i in range(m)]
    vk = [block_matrix([[P1[i], P2[i]], [zero_matrix(F, m, v), P3[i]]]) for i in range(m)]
    S = [(P1[i] + P1[i].transpose()) * O + P2[i] for i in range(m)]
    sk = (O, [(P1[i], S[i]) for i in range(m)])          # the signing key of the box
    return vk, sk

def blind_issue(F, n, m, sk, t):                          # uses sk only
    O, blocks = sk
    v = n - m
    Obar = block_matrix([[O], [identity_matrix(F, m)]])
    for _ in range(256):
        vin = random_vector(F, v)
        y = vector([vin * P1i * vin for (P1i, _) in blocks])
        L = matrix(F, [vin * Si for (_, Si) in blocks])
        if L.is_singular():
            continue
        w = L.solve_right(t - y)
        return vector(list(vin) + [F(0)] * m) + Obar * w
    return None

def verify(vk, s, t):                                     # uses vk only
    return all(s * vk[i] * s == t[i] for i in range(len(vk)))

ok = True
for (q, n, m, keys, sigs) in [(2, 8, 3, 20, 20), (4, 9, 3, 20, 20), (7, 10, 4, 20, 20), (16, 12, 5, 10, 20), (256, 15, 6, 10, 20), (256, 119, 45, 1, 3)]:
    F = GF(q); good = 0; total = 0; bot = 0
    for _ in range(50):                                   # x^T Upper(M) x = x^T M x
        k = randint(1, 6); M = random_matrix(F, k, k); x = random_vector(F, k)
        U = upper(M)
        assert x * U * x == x * M * x and all(U[i, j] == 0 for i in range(k) for j in range(i))
    for _ in range(keys):
        vk, sk = keygen(F, n, m)
        for _ in range(sigs):
            t = random_vector(F, m); s = blind_issue(F, n, m, sk, t); total += 1
            if s is None: bot += 1
            elif verify(vk, s, t): good += 1
            else: ok = False
    print("q=%d n=%d m=%d: Upper identity ok, %d/%d responses verify, %d returned bot" % (q, n, m, good, total, bot))
print("ALL OK" if ok else "FAILURE")
