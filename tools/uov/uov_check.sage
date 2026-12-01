# Checks the algebra of the Sigma-UOV box: KeyGen, BlindIssue, Verify, and the two identities
#   (1) P vanishes on the oil space,  (2) p_i(vbar + Obar w) = y_i + v^T S_i w.
# Usage: sage uov_check.sage   (seed fixed below)
import sys
set_random_seed(20261124)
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
    P = [block_matrix([[P1[i], P2[i]], [zero_matrix(F, m, v), P3[i]]]) for i in range(m)]
    return P, P1, P2, O

def pmap(P, x):
    return vector([x * Pi * x for Pi in P])

def sign(F, n, m, P1, P2, O, t):
    v = n - m
    S = [(P1[i] + P1[i].transpose()) * O + P2[i] for i in range(m)]
    Obar = block_matrix([[O], [identity_matrix(F, m)]])
    for attempt in range(256):
        vin = random_vector(F, v)
        y = vector([vin * P1[i] * vin for i in range(m)])
        L = matrix(F, [vin * S[i] for i in range(m)])
        if L.is_singular():
            continue
        w = L.solve_right(t - y)
        return vector(list(vin) + [F(0)] * m) + Obar * w, attempt
    return None, 256

ok = True
for (q, n, m, keys, sigs) in [(2, 8, 3, 30, 20), (4, 9, 3, 30, 20), (7, 10, 4, 30, 20), (16, 12, 5, 20, 20), (256, 15, 6, 10, 20), (256, 119, 45, 1, 3)]:
    F = GF(q)
    fails = 0; retries = 0; total = 0; sing = 0; sing_n = 0
    for _ in range(keys):
        P, P1, P2, O = keygen(F, n, m)
        v = n - m
        assert all(Pi[i, j] == 0 for Pi in P for i in range(n) for j in range(i))            # upper triangular
        Obar = block_matrix([[O], [identity_matrix(F, m)]])
        for Pi in P:                                                                          # (1) alternating on the oil space
            A = Obar.transpose() * Pi * Obar
            assert all(A[i, i] == 0 for i in range(m)) and A + A.transpose() == 0
        for _ in range(5):
            w = random_vector(F, m)
            assert pmap(P, Obar * w) == 0
        S = [(P1[i] + P1[i].transpose()) * O + P2[i] for i in range(m)]
        for _ in range(5):                                                                    # (2) linear in the oil coordinates
            vin = random_vector(F, v); w = random_vector(F, m)
            s = vector(list(vin) + [F(0)] * m) + Obar * w
            y = vector([vin * P1[i] * vin for i in range(m)])
            L = matrix(F, [vin * S[i] for i in range(m)])
            assert pmap(P, s) == y + L * w
            sing += int(L.is_singular()); sing_n += 1
        for _ in range(sigs):
            t = random_vector(F, m)
            s, a = sign(F, n, m, P1, P2, O, t)
            total += 1
            if s is None:
                fails += 1
            else:
                retries += a
                if pmap(P, s) != t:
                    ok = False; print("VERIFY FAILED", q, n, m)
    print("q=%d n=%d m=%d keys=%d: identities ok, signatures %d/%d verified, %d retries, singular L in %d/%d samples (1/q=%.4f)" % (q, n, m, keys, total - fails, total, retries, sing, sing_n, 1.0 / q))
print("ALL OK" if ok else "FAILURE")
