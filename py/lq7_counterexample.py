#!/usr/bin/env python3
"""Track T1 / LQ7 — exact-arithmetic check of a counterexample to the candidate conjecture

    [CONJECTURE, AGENTS.md LQ7]   K >= K*  (Loewner order)   ==>   A + B L+(K) is Schur stable.

Data (all rational):  A = [[0,1],[0,0]],  B = [[0],[1]],  Q = I,  R = [[1]].
Claims verified below with fractions.Fraction (no floating point):
  1. K* = diag(1,2) solves the Riccati equation K = F(K), and A + B L+(K*) is nilpotent.
  2. For t >= 0,  K_t = K* + t * v v^T  with v = (2,1)  satisfies  K_t - K* >= 0.
  3. A + B L+(K_t) = [[0,1],[0,-2t/(3+t)]]  (upper triangular), eigenvalues 0 and -2t/(3+t).
  4. Hence for t >= 3 the one-step lookahead policy from K_t is NOT Schur stable (t = 4: -8/7).
  5. F(K_t) <= K_t fails for these t (consistent with the sufficient condition F(K) <= K).
Truth label of the conclusion: [PROOF-DRAFT] (exact computation; not yet formalized in Lean).
"""
from fractions import Fraction as Fr


def mat(rows):
    return [[Fr(x) for x in r] for r in rows]


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def tr(X):
    return [list(r) for r in zip(*X)]


def add(X, Y, s=1):
    return [[X[i][j] + s * Y[i][j] for j in range(len(X[0]))] for i in range(len(X))]


def scal(c, X):
    return [[c * x for x in r] for r in X]


A = mat([[0, 1], [0, 0]])
B = mat([[0], [1]])
Q = mat([[1, 0], [0, 1]])
R = mat([[1]])


def gain(K):
    """L+(K) = -(R + B'KB)^{-1} B'KA   (m = 1, so the inverse is a scalar)."""
    s = add(R, mul(mul(tr(B), K), B))[0][0]
    assert s > 0
    return scal(Fr(-1) / s, mul(mul(tr(B), K), A))


def riccati(K):
    """F(K) = Q + A'KA - A'KB (R + B'KB)^{-1} B'KA."""
    s = add(R, mul(mul(tr(B), K), B))[0][0]
    AKB = mul(mul(tr(A), K), B)
    return add(add(Q, mul(mul(tr(A), K), A)), scal(Fr(1) / s, mul(AKB, tr(AKB))), -1)


def closed_loop(K):
    return add(A, mul(B, gain(K)))


def is_psd_2x2(S):
    assert S[0][1] == S[1][0]
    return S[0][0] >= 0 and S[1][1] >= 0 and S[0][0] * S[1][1] - S[0][1] ** 2 >= 0


Kstar = mat([[1, 0], [0, 2]])
assert riccati(Kstar) == Kstar, "K* is not a Riccati solution"
Acl = closed_loop(Kstar)
assert mul(Acl, Acl) == mat([[0, 0], [0, 0]]), "A + B L* should be nilpotent"
print("1. K* = diag(1,2) solves K = F(K); A + B L* =", Acl, "(nilpotent, Schur stable)")

vvT = mat([[4, 2], [2, 1]])
for t in [Fr(1), Fr(2), Fr(3), Fr(4), Fr(10), Fr(1000)]:
    K = add(Kstar, scal(t, vvT))
    assert is_psd_2x2(add(K, Kstar, -1)), "K - K* must be PSD"
    Acl = closed_loop(K)
    assert Acl[0] == [Fr(0), Fr(1)] and Acl[1][0] == 0, "closed loop should be upper triangular"
    lam = Acl[1][1]
    assert lam == Fr(-2) * t / (3 + t)
    stable = abs(lam) < 1          # eigenvalues of a triangular matrix: 0 and lam
    super_sol = is_psd_2x2(add(K, riccati(K), -1))   # F(K) <= K ?
    print(f"   t = {str(t):>4}:  K >= K*,  eigenvalues {{0, {lam}}},  Schur stable: {stable},  F(K) <= K: {super_sol}")
    assert stable == (t < 3)
    if super_sol:
        assert stable, "sufficient condition F(K) <= K violated?!"
print("4. For every t >= 3 the lookahead policy from K_t >= K* is not Schur stable.  CONJECTURE REFUTED.")
