#!/usr/bin/env python3
"""Track T1 / ASSUMPTIONS_LOG A-009 — value iteration in ADP3 Example 3.4.2 is not linearly convergent.

ADP3 Example 3.4.2 (pp. 176-177; third variant of the blackmailer problem, c = 0):
    one non-terminal state,  U = [0,1],  (T J) = min_{0<=u<=1} { -u + u^2 + (1-u) J },  J* = J^ = -1.
For J in [-1,1] the minimizer is u = (1+J)/2 and  T J = J - (1+J)^2/4,  so the error e_k = T^k J + 1
obeys  e_{k+1} = e_k - e_k^2/4:  e_{k+1}/e_k -> 1 and k*e_k -> 4 (sublinear).
ADP3 Prop. 3.5.4(b) asserts linear convergence under the weak SSP conditions, which this example satisfies.
Truth label of what this script shows: [NUMERICAL] (the closed form itself is [PROOF-DRAFT]).
"""


def T_grid(J, n=200001):
    """T evaluated by brute force on a grid of controls (independent of the closed form)."""
    return min(-u + u * u + (1 - u) * J for u in (i / (n - 1) for i in range(n)))


print("closed form vs grid evaluation of T:")
J = 1.0
for k in range(1, 6):
    Jn = T_grid(J)
    e, en = J + 1, Jn + 1
    assert abs(en - (e - e * e / 4)) < 1e-9
    print(f"  k={k}: e_k={e:.6f}  e_k+1={en:.6f}  closed form={e - e * e / 4:.6f}  ratio={en / e:.4f}")
    J = Jn

print("long run of e_{k+1} = e_k - e_k^2/4 from e_0 = 2:")
e = 2.0
for k in range(1, 200001):
    e = e - e * e / 4
    if k in (10, 100, 1000, 10000, 100000, 200000):
        print(f"  k={k:6d}  e_k={e:.3e}  k*e_k={k * e:.4f}  e_k+1/e_k={1 - e / 4:.6f}")
assert abs(200000 * e - 4) < 1e-2
print("k*e_k -> 4 and the ratio tends to 1: the convergence is sublinear, not linear.")
