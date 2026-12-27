# P0 transcription — Semicontractive models (Layer SC, instances IM2–IM4)

Transcriber notes for the Lean formalization of Bertsekas, *Abstract Dynamic Programming*, 3rd ed. (2022).
This file transcribes statements; it contains no Lean and makes no novelty judgement.

## Sources and conventions of this file

| Tag | Source | File actually read |
|---|---|---|
| **ADP3** | Bertsekas, *Abstract Dynamic Programming*, 3rd ed., 2022 | `Bertsekas/Abstract Dynamic Programming/Abstract_DP_3rd_edition.pdf` |
| **SIAM17** | Bertsekas, "Regular Policies in Abstract Dynamic Programming", SIAM J. Optim. 27(3) (2017), pp. 1694–1727 (arXiv:1609.03115) | `_MIT_archive/Regular_policies_in_ADP.pdf` (journal version; printed pages 1696–1699 and 1708–1725 read on the rendered page) |
| **AM18** | Bertsekas, "Affine Monotonic and Risk-Sensitive Models in Dynamic Programming" (arXiv:1608.01393) | `_MIT_archive/Risk_Sensitive_Affine_Monotonic.pdf` — this is the IEEE TAC author version dated June 2018, not arXiv v1 |
| **SOC18** | Bertsekas, "Stable Optimal Control and Semicontractive Dynamic Programming", SIAM J. Control Optim. 56 (2018), pp. 231–252 (arXiv:1712.06659) | `_MIT_archive/Stable_Opt_Control.pdf` |
| **BeY16** | Bertsekas and Yu, "Stochastic Shortest Path Problems Under Weak Conditions", LIDS-2909 (rev. Jan 2016) | `_MIT_archive/SSP_Weak_Conditions.pdf` (text extraction only) |

- **Page offset, checked:** PDF p. 157 carries the printed folio 141, PDF p. 158 the folio 142, PDF p. 393 the folio 377. So printed book page = PDF page − 16 throughout.
- **Verification legend:** `[R]` = read on the rendered PDF page; `[T]` = taken from the text extraction only (symbols may be garbled; treat as UNVERIFIED).
- **Symbols.** ℜ = reals (the book's symbol), ℜ* = [−∞, ∞]. `J̄` (bar) is the given function that enters the definition of the cost of a policy. `Ĵ` (hat) is always a *restricted* optimal cost (over a sub-class of policies; the sub-class changes from section to section). `J̃` (tilde) is a generic element of S used as an upper bound. `M̂` (hat on script M) is a chosen subset of the S-regular policies. `J*_S` is the optimal cost over S-regular policies. `µ^k` (superscript) is the k-th policy of an algorithm; `µ_k` (subscript) is the k-th component of a nonstationary policy π.
- "Policy" without qualification in Ch. 3 statements means a stationary policy µ ∈ M, unless π is written.
- Prose is paraphrased; mathematics is reproduced as in the source.

---

## Part A — Book, Section 3.2 (SC0, SC1, SC3)

Standing assumptions for every entry of Parts A–C, where an entry does not repeat them: Assumption 3.2.1 (monotonicity); a fixed J̄ ∈ E(X); all functions take values in [−∞, ∞] with the conventions of Appendix A (in particular ∞ − ∞ = ∞); limits are pointwise.

### ADP3 Appendix A — Extended-real arithmetic and function conventions   (T1: SC0, background)
- **Where:** App. A.1–A.2, book pp. 377–379 (PDF pp. 393–395). `[R]`
- **Standing assumptions in force:** global for the whole book.
- **Hypotheses:** none.
- **Statement:**
  1. ℜ* = ℜ ∪ {∞, −∞}.
  2. ∞ − ∞ = −∞ + ∞ = ∞ (the one non-standard rule).
  3. α + ∞ = ∞ + α = ∞ ∀ α ∈ ℜ*; α − ∞ = −∞ + α = −∞ ∀ α ∈ [−∞, ∞).
  4. α·∞ = ∞, α·(−∞) = −∞ ∀ α ∈ (0, ∞]; α·∞ = −∞, α·(−∞) = ∞ ∀ α ∈ [−∞, 0); 0·∞ = ∞·0 = 0 = 0·(−∞) = (−∞)·0; −(−∞) = ∞.
  5. Addition and multiplication stay commutative and associative; α(α₁ + α₂) = αα₁ + αα₂ if either α ≥ 0 or (α₁ + α₂) is not of the form ∞ − ∞.
  6. sup ∅ = −∞, inf ∅ = ∞. "max"/"min" are written instead of sup/inf only to emphasise attainment.
  7. Writing f : X ↦ Y implicitly assumes X is nonempty.
  8. R(X) = all J : X ↦ ℜ; E(X) = all J : X ↦ ℜ*. J₁ ≤ J₂ means J₁(x) ≤ J₂(x) ∀ x ∈ X. inf of a family of functions is pointwise.
  9. (§3.2, p. 142) lim, limsup, liminf of sequences of functions are pointwise; J_k → J means J_k(x) → J(x) for each x ∈ X.
- **Proof ingredients:** n/a.
- **Remarks / ambiguities:** (i) Rule 2 differs from Mathlib's `EReal` addition (where ⊤ + ⊥ = ⊥). Every place where H adds a cost to an extended-real J is affected. (ii) "J_k ↓ J" is used throughout §3.2–3.4 without a local definition; SIAM17 p. 1696 defines it as "{J_k} is monotonically nonincreasing and J_k → J". (iii) Because of item 7, X ≠ ∅ is a silent global hypothesis.

### ADP3 §3.2 — Abstract model, mappings T_µ and T   (T1: SC0)
- **Where:** §3.2 "Problem Formulation", book pp. 142–143 (PDF pp. 158–159). `[R]`
- **Standing assumptions in force:** none beyond App. A.
- **Hypotheses:** data of the model:
  1. A set X (states), a set U (controls), and for each x ∈ X a nonempty set U(x) ⊂ U.
  2. M = set of all µ : X ↦ U with µ(x) ∈ U(x) for all x ∈ X. Π = set of all π = {µ₀, µ₁, …} with µ_k ∈ M for all k. A stationary policy {µ, µ, …} is written µ.
  3. A mapping H : X × U × E(X) ↦ ℜ*.
- **Statement (definitions):**
  - (TJ)(x) = inf_{u∈U(x)} H(x, u, J), ∀ x ∈ X, J ∈ E(X); T : E(X) ↦ E(X).
  - (T_µ J)(x) = H(x, µ(x), J), ∀ x ∈ X, J ∈ E(X); T_µ : E(X) ↦ E(X), for each µ ∈ M.
  - Stated consequences of Assumption 3.2.1, for all J, J′ ∈ E(X) and k = 0, 1, …:
    - J ≤ J′ ⇒ T^k J ≤ T^k J′, T_µ^k J ≤ T_µ^k J′, ∀ µ ∈ M;
    - J ≤ TJ ⇒ T^k J ≤ T^{k+1} J, T_µ^k J ≤ T_µ^{k+1} J, ∀ µ ∈ M.
- **Proof ingredients:** monotonicity of H; for the last implication also TJ ≤ T_µ J (so J ≤ TJ gives J ≤ T_µ J).
- **Remarks / ambiguities:** H is defined on all triples (x, u, J) with u ∈ U, but only u ∈ U(x) is ever used. The inf in T need not be attained.

### ADP3 Assumption 3.2.1 — Monotonicity   (T1: SC0)
- **Where:** §3.2, book p. 142 (PDF p. 158). `[R]`
- **Standing assumptions in force:** stated to be in effect throughout Chapter 3 and therefore *not repeated* in the propositions of the chapter.
- **Hypotheses:** —
- **Statement:** If J, J′ ∈ E(X) and J ≤ J′, then
  H(x, u, J) ≤ H(x, u, J′), ∀ x ∈ X, u ∈ U(x).
- **Proof ingredients:** n/a (assumption).
- **Remarks / ambiguities:** identical to SIAM17 Assumption 2.1. No contraction assumption is made in Ch. 3.

### ADP3 Definition 3.2.1 — Cost functions J_π, J_µ and J*   (T1: SC0)
- **Where:** §3.2, book p. 143 (PDF p. 159). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1. All functions are in E(X) (values in [−∞, ∞]).
- **Hypotheses:** a function J̄ ∈ E(X) is given (part of the problem data).
- **Statement:**
  - For π = {µ₀, µ₁, …} ∈ Π:  J_π(x) = limsup_{k→∞} (T_{µ₀} ··· T_{µ_k} J̄)(x), ∀ x ∈ X.
  - For a stationary µ:  J_µ(x) = limsup_{k→∞} (T_µ^k J̄)(x), ∀ x ∈ X.
  - J*(x) = inf_{π∈Π} J_π(x), ∀ x ∈ X.
  - π* ∈ Π is optimal if J_{π*} = J*.
- **Proof ingredients:** n/a.
- **Remarks / ambiguities:** (i) limsup, not lim: the limit need not exist. (ii) J_π and J_µ depend on J̄ in general. (iii) Index convention: the nonstationary formula composes k+1 maps (µ₀…µ_k), the stationary one k maps; later text uses T_{µ₀}···T_{µ_{k−1}} J̄ (proof of Prop. 3.3.1, p. 169) and T_{µ₀}···T_{µ_{N−1}} J̄ (§3.5.2, p. 188). All give the same limsup; a formalizer should fix one. (iv) J* is an infimum over *all* policies in Π, including nonstationary ones.

### ADP3 Definition 3.2.2 — S-regular stationary policy   (T1: SC0)
- **Where:** §3.2.1, book p. 144 (PDF p. 160). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1; J̄ ∈ E(X) fixed.
- **Hypotheses:** a set of functions S ⊂ E(X) is given.
- **Statement:** a stationary policy µ is *S-regular* if:
  - (a) J_µ ∈ S and J_µ = T_µ J_µ.
  - (b) T_µ^k J → J_µ for all J ∈ S.
  A policy that is not S-regular is called *S-irregular*.
- **Proof ingredients:** n/a.
- **Remarks / ambiguities:** (i) Convergence in (b) is pointwise in ℜ*, at every x ∈ X. (ii) S is not part of the problem data and is otherwise arbitrary; the definition box does not say "nonempty", but the text of §3.2.2 (p. 146) says "given a nonempty set S ⊂ E(X)", and SIAM17 Def. 5.1 says "nonempty". If S = ∅ no policy is S-regular. (iii) J̄ ∈ S is *not* required here (it is required later in Assumption 3.3.1(a)). (iv) (a) is not implied by (b): T_µ^k J_µ → J_µ does not give T_µ J_µ = J_µ without continuity.

### ADP3 §3.2.2 — M_S, J*_S, M_S-optimality, well-behaved region W_S   (T1: SC0)
- **Where:** §3.2.2, book pp. 146–147 (PDF pp. 162–163), eqs. (3.9)–(3.10). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:** a nonempty set S ⊂ E(X).
- **Statement (definitions):**
  - M_S = set of all S-regular (stationary) policies.
  - J*_S(x) = inf_{µ∈M_S} J_µ(x), ∀ x ∈ X.  (3.9)
  - µ* is *M_S-optimal* if µ* ∈ M_S and J_{µ*} = J*_S.
  - W_S = { J ∈ E(X) | J*_S ≤ J ≤ J̃ for some J̃ ∈ S }.  (3.10)  ("well-behaved region")
- **Proof ingredients:** n/a.
- **Remarks / ambiguities:** (i) Footnote on p. 146: M_S may be empty although S is nonempty; then J*_S(x) ≡ ∞ by (3.9). (ii) J_µ ∈ W_S for every µ ∈ M_S (since J_µ ∈ S). (iii) W_S can be empty (e.g. M_S = ∅ and S ⊂ R(X)). (iv) J*_S need not belong to S.

### ADP3 Prop. 3.2.1 — Well-behaved region theorem   (T1: SC1)
- **Where:** §3.2.2, book pp. 147–148 (PDF pp. 163–164); uses eq. (3.10). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1 (not restated). J, J′ range over E(X).
- **Hypotheses:**
  1. A set S ⊂ E(X) is given.
  2. J*_S is a fixed point of T.
- **Statement:**
  - (a) (*Uniqueness of Fixed Point*) If J′ is a fixed point of T and there exists J̃ ∈ S such that J′ ≤ J̃, then J′ ≤ J*_S. In particular, if W_S is nonempty, J*_S is the unique fixed point of T within W_S.
  - (b) (*VI Convergence*) T^k J → J*_S for every J ∈ W_S.
  - (c) (*Optimality Condition*) If µ is S-regular, J*_S ∈ S, and T_µ J*_S = T J*_S, then µ is M_S-optimal. Conversely, if µ is M_S-optimal, then T_µ J*_S = T J*_S.
- **Proof ingredients:**
  - (a) For every µ ∈ M_S: J′ = TJ′ ≤ T_µ J′ ≤ ··· ≤ T_µ^k J′ ≤ T_µ^k J̃; let k → ∞ using Def. 3.2.2(b) for J̃ ∈ S, then take inf over µ ∈ M_S. Uniqueness: a fixed point J′ ∈ W_S satisfies J*_S ≤ J′ and J′ ≤ J̃.
  - (b) J*_S = T^k J*_S ≤ T^k J ≤ T^k J̃ ≤ T_µ^k J̃ → J_µ, for all µ ∈ M_S; inf over µ.
  - (c) T_µ J*_S = J*_S and J*_S ∈ S give J_µ = lim T_µ^k J*_S = J*_S. Converse: T J*_S = J*_S = J_µ = T_µ J_µ = T_µ J*_S.
  - Nothing beyond monotonicity, TJ ≤ T_µJ, and Def. 3.2.2 is used. No attainment of the inf, no finiteness, no real-valuedness. The case M_S = ∅ is covered (J*_S ≡ ∞).
- **Remarks / ambiguities:** (i) The proposition box says "Given a set S ⊂ E(X)" (no "nonempty"); the uniqueness claim is explicitly conditional on W_S ≠ ∅. SIAM17 Prop. 5.1(a) omits that condition (see Part G). (ii) In (c) the forward direction needs J*_S ∈ S, the converse does not. (iii) Hypothesis 2 is the substantive one; book Fig. 3.2.6 (p. 151) shows all parts can fail without it. (iv) Project shape SC1 ("unique fixed point of T in W_S") matches (a) only with the proviso W_S ≠ ∅.

### ADP3 Prop. 3.2.2 — Convergence rate of VI   (T1: SC1)
- **Where:** §3.2.2, book pp. 150–152 (PDF pp. 166–168), eqs. (3.11)–(3.12). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:**
  1. S = B(X), the space of all functions over X that are bounded with respect to a weighted sup-norm ‖·‖_v corresponding to a positive function v : X ↦ ℜ.
  2. J*_S is a fixed point of T.
  3. There exists an M_S-optimal policy µ such that T_µ is a contraction with respect to ‖·‖_v, with modulus of contraction β.
- **Statement:** J*_S ∈ B(X), W_S ⊂ B(X), and
  - ‖TJ − J*_S‖_v ≤ β ‖J − J*_S‖_v, ∀ J ∈ W_S.  (3.11)
  - ‖J − J*_S‖_v ≤ (1/(1 − β)) · sup_{x∈X} ( J(x) − (TJ)(x) ) / v(x), ∀ J ∈ W_S.  (3.12)
- **Proof ingredients:** J*_S = J_µ ∈ B(X) because µ is S-regular with S = B(X). By Prop. 3.2.1(c), J*_S = T_µ J*_S = T J*_S. For J ∈ W_S: (TJ)(x) − J*_S(x) ≤ (T_µ J)(x) − (T_µ J*_S)(x) ≤ β·v(x)·‖J − J*_S‖_v, and TJ ≥ T J*_S = J*_S gives the absolute value. (3.12) by splitting J − J*_S = (J − TJ) + (TJ − J*_S).
- **Remarks / ambiguities:** (i) ‖J‖_v = sup_{x∈X} |J(x)|/v(x) (App. B; that definition was not re-read on the rendered page). (ii) "T_µ is a contraction with respect to ‖·‖_v" silently means T_µ maps B(X) into B(X) and is a contraction there; T_µ is defined on E(X). (iii) The proof writes "max_{x∈X}" where a sup is meant. (iv) The right side of (3.12) is a one-sided sup (no absolute value). (v) SIAM17 Prop. 5.2 quantifies over "∀ J ≥ J*_S" instead of "∀ J ∈ W_S" (see Part G).

### ADP3 eq. (3.13) and Prop. 3.2.3 — Policy improvement under S-regularity   (T1: SC3)
- **Where:** §3.2.3, book p. 153 (PDF p. 169), eqs. (3.13)–(3.15). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:**
  1. A set S ⊂ E(X).
  2. {µ^k} is a sequence generated by the PI algorithm, i.e. T_{µ^{k+1}} J_{µ^k} = T J_{µ^k}, k = 0, 1, ….  (3.13)
  3. Every µ^k is S-regular.
- **Statement:** J_{µ^k} ≥ J_{µ^{k+1}}, k = 0, 1, ….
- **Proof ingredients:** J_{µ^k} = T_{µ^k} J_{µ^k} ≥ T J_{µ^k} = T_{µ^{k+1}} J_{µ^k} (3.14), using regularity of µ^k. Monotonicity of T_{µ^{k+1}} then gives J_{µ^k} ≥ T J_{µ^k} ≥ lim_{m→∞} T^m_{µ^{k+1}} J_{µ^k} = J_{µ^{k+1}} (3.15), using regularity of µ^{k+1} and J_{µ^k} ∈ S.
- **Remarks / ambiguities:** (3.13) presupposes that the minimum of H(x, u, J_{µ^k}) over u ∈ U(x) is attained for every x; this is a property of the given sequence here, not a hypothesis on the model. PI is not deterministic: several µ^{k+1} may satisfy (3.13).

### ADP3 Def. 3.2.3 and Prop. 3.2.4 — Weak PI property and weak PI property theorem   (T1: SC3)
- **Where:** §3.2.3, book pp. 154–155 (PDF pp. 170–171), eq. (3.16). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Definition 3.2.3:** a set S ⊂ E(X) has the *weak PI property* if there exists a sequence of S-regular policies that can be generated by the PI algorithm, i.e. a sequence {µ^k} that satisfies (3.13) and consists of S-regular policies.
- **Hypotheses (Prop. 3.2.4):** given S ⊂ E(X),
  1. S has the weak PI property.
  2. For each sequence {J_m} ⊂ S with J_m ↓ J for some J ∈ E(X),
     H(x, u, J) = lim_{m→∞} H(x, u, J_m), ∀ x ∈ X, u ∈ U(x).  (3.16)
- **Statement:**
  - (a) J*_S is a fixed point of T and the conclusions of Prop. 3.2.1 hold.
  - (b) (*PI Convergence*) Every sequence of S-regular policies {µ^k} that can be generated by PI satisfies J_{µ^k} ↓ J*_S. If in addition the set of S-regular policies is finite, there exists k̄ ≥ 0 such that µ^k̄ is M_S-optimal.
- **Proof ingredients:** By Prop. 3.2.3, J_{µ^k} ↓ J_∞ ≥ J*_S. From (3.14): J_{µ^k} ≥ T J_{µ^k} ≥ T J_∞, hence J_∞ ≥ T J_∞. From (3.15): T J_{µ^k} ≥ J_{µ^{k+1}}; with (3.16) applied to J_m = J_{µ^m} ∈ S: H(x,u,J_∞) = lim_k H(x,u,J_{µ^k}) ≥ lim_k (T J_{µ^k})(x) ≥ J_∞(x), hence T J_∞ ≥ J_∞. Then J*_S ≤ J_∞ = T^k J_∞ ≤ T_µ^k J_∞ ≤ T_µ^k J_{µ^0} → J_µ for all µ ∈ M_S (uses J_{µ^0} ∈ S), so J_∞ = J*_S. (b): finiteness of M_S plus monotonicity makes {J_{µ^k}} eventually constant.
- **Remarks / ambiguities:** (i) The limit J in hypothesis 2 ranges over E(X), not S. (ii) (b) speaks only of PI sequences that consist of S-regular policies; under the weak PI property other PI sequences from the same µ^0 may contain S-irregular policies (book Example 3.2.2). (iii) Limits are pointwise limits of monotone sequences in ℜ*; no real-valuedness is used.

### ADP3 Def. 3.2.4 — Strong PI property   (T1: SC3)
- **Where:** §3.2.3, book p. 156 (PDF p. 172). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Statement:** a set S ⊂ E(X) has the *strong PI property* if:
  - (a) There exists at least one S-regular policy.
  - (b) For every S-regular policy µ, any policy µ′ such that T_{µ′} J_µ = T J_µ is S-regular, and there exists at least one such µ′.
- **Remarks / ambiguities:** Implies the weak PI property (stated in the text after the box). SIAM17 Def. 5.3 is the same with µ̄ in place of µ′.

### ADP3 Prop. 3.2.5 — Verifying the strong PI property   (T1: SC3)
- **Where:** §3.2.3, book p. 157 (PDF p. 173), eq. (3.17). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:** given S ⊂ E(X),
  1. J(x) < ∞ for all J ∈ S and x ∈ X.
  2. There exists at least one S-regular policy.
  3. For every J ∈ S there exists a policy µ such that T_µ J = T J.
  4. For every J ∈ S and S-irregular policy µ, there exists a state x ∈ X such that
     limsup_{k→∞} (T_µ^k J)(x) = ∞.  (3.17)
- **Statement:**
  - (a) A policy µ satisfying T_µ J ≤ J for some function J ∈ S is S-regular.
  - (b) S has the strong PI property.
- **Proof ingredients:** (a) T_µ J ≤ J and monotonicity give limsup_k T_µ^k J ≤ J < ∞ everywhere (hyp. 1), which contradicts (3.17) if µ were S-irregular; uses only hyps. 1 and 4. (b) for S-regular µ and any µ′ with T_{µ′} J_µ = T J_µ: T_{µ′} J_µ = T J_µ ≤ T_µ J_µ = J_µ, so µ′ is S-regular by (a); existence of µ′ from hyp. 3 (J_µ ∈ S); hyp. 2 gives Def. 3.2.4(a).
- **Remarks / ambiguities:** Hyp. 1 permits the value −∞ in S; only < ∞ is needed. Hyp. 4 quantifies "for every J ∈ S and every S-irregular µ, ∃ x" (x may depend on J and µ).

### ADP3 Prop. 3.2.6 — Strong PI property theorem   (T1: SC3; used for SC2)
- **Where:** §3.2.3, book pp. 158–159 (PDF pp. 174–175). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:** S satisfies the conditions (1)–(4) of Prop. 3.2.5.
- **Statement:**
  - (a) (*Uniqueness of Fixed Point*) If T has a fixed point within S, then this fixed point is equal to J*_S.
  - (b) (*Fixed Point Property and Optimality Condition*) If J*_S ∈ S, then J*_S is the unique fixed point of T within S and the conclusions of Prop. 3.2.1 hold. Moreover, every policy µ that satisfies T_µ J*_S = T J*_S is M_S-optimal and there exists at least one such policy.
  - (c) (*PI Convergence*) If for each sequence {J_m} ⊂ S with J_m ↓ J for some J ∈ E(X), we have
    H(x, u, J) = lim_{m→∞} H(x, u, J_m), ∀ x ∈ X, u ∈ U(x),
    then J*_S is a fixed point of T, and every sequence {µ^k} generated by the PI algorithm starting from an S-regular policy µ^0 satisfies J_{µ^k} ↓ J*_S. Moreover, if the set of S-regular policies is finite, there exists k̄ ≥ 0 such that µ^k̄ is M_S-optimal.
- **Proof ingredients:** (a) For a fixed point J′ ∈ S and µ ∈ M_S: J′ = T^k J′ ≤ T_µ^k J′ → J_µ, so J′ ≤ J*_S. Take µ′ with J′ = TJ′ = T_{µ′} J′ (hyp. 3); µ′ is S-regular by Prop. 3.2.5(a), and J′ ∈ S gives J′ = J_{µ′} ≥ J*_S. (b) J_µ = T_µ J_µ ≥ T_µ J*_S ≥ T J*_S for µ ∈ M_S, so J*_S ≥ T J*_S; choose µ with T_µ J*_S = T J*_S (hyp. 3, J*_S ∈ S); then J*_S ≥ T_µ J*_S makes µ S-regular (3.2.5(a)) and J*_S ≥ T J*_S = T_µ J*_S ≥ lim_k T_µ^k J*_S = J_µ ≥ J*_S. (c) strong ⇒ weak PI property, then Prop. 3.2.4(b).
- **Remarks / ambiguities:** (i) (c) does not assume J*_S ∈ S. (ii) "Unique fixed point within S" is about S, not W_S. (iii) Consequence noted in the text: if J* is a fixed point of T and J* ∈ S then J* = J*_S. (iv) Project shape SC3 ("PI started from an S-regular policy stays S-regular and converges") corresponds to Prop. 3.2.5(b) + Prop. 3.2.6(c): it needs conditions (1)–(4) *and* the continuity condition; under the weak PI property alone it is false for some PI sequences.

### ADP3 Props. 3.2.7, 3.2.8, 3.2.9 — one-line summaries   (T1: SC3, peripheral)
- **Where:** §3.2.4–3.2.5, book pp. 160–164 (PDF pp. 176–180), eqs. (3.18)–(3.23). `[R]`
- **Prop. 3.2.7 (optimistic PI):** for J₀ ∈ E(X) with J₀ ≥ T J₀ and the iteration T_{µ^k} J_k = T J_k, J_{k+1} = T_{µ^k}^{m_k} J_k (m_k positive integers) (3.18): assuming (1) J_µ = T_µ J_µ for all µ ∈ M, and for all J ∈ E(X) with J ≤ J₀ there exists µ̄ ∈ M with T_µ̄ J = T J; (2) for each {J_m} ⊂ E(X) with J_m ↓ J for some J ∈ E(X), H(x,u,J) = lim_m H(x,u,J_m) ∀ x, u ∈ U(x); then the algorithm is well defined, (a) J_k ↓ J_∞ with J_∞ a fixed point of T, and (b) if for a set S ⊂ E(X) all µ^k are S-regular and J_k ∈ S for all k, then J_k ↓ J*_S and J*_S is a fixed point of T.
- **Prop. 3.2.8 (λ-PI):** same hypotheses and conclusions for T_{µ^k} J_k = T J_k, J_{k+1} = T^{(λ)}_{µ^k} J_k (3.21), where (T^{(λ)}_µ J)(x) = (1 − λ) Σ_{t=0}^∞ λ^t (T_µ^{t+1} J)(x) (3.22), λ ∈ (0,1), under the extra assumptions that the series (3.22) is well defined in E(X) for all x, µ, J and that T_µ(T^{(λ)}_µ J) = T^{(λ)}_µ(T_µ J) ∀ µ ∈ M, J ∈ E(X) (3.23).
- **Prop. 3.2.9 (mathematical programming):** given a set S ⊂ E(X), for all J ∈ S satisfying J ≤ TJ, we have J ≤ J*_S. (Footnote p. 164: J*_S ≥ T J*_S always, so "J*_S ≤ T J*_S" is equivalent to "J*_S is a fixed point of T".)
- **Remarks / ambiguities:** In the proof of Prop. 3.2.7(a) the part "J_µ = T_µ J_µ for all µ ∈ M" of hypothesis (1) does not appear to be used (only the attainment part is); see findings.

---

## Part B — Book, Section 3.3 (SC2, SC3)

### ADP3 Assumption 3.3.1 — Irregular policies / infinite cost   (T1: SC2)
- **Where:** §3.3, book p. 165 (PDF p. 181). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1; J̄ ∈ E(X) given.
- **Statement:** We have a subset S ⊂ R(X) satisfying the following:
  - (a) S contains J̄, and has the property that if J₁, J₂ are two functions in S, then S contains all functions J with J₁ ≤ J ≤ J₂.
  - (b) The function J*_S = inf_{µ∈M_S} J_µ belongs to S.
  - (c) For each S-irregular policy µ and each J ∈ S, there is at least one state x ∈ X such that
    limsup_{k→∞} (T_µ^k J)(x) = ∞.
  - (d) The control set U is a metric space, and the set
    { u ∈ U(x) | H(x, u, J) ≤ λ }
    is compact for every J ∈ S, x ∈ X, and λ ∈ ℜ.
  - (e) For each sequence {J_m} ⊂ S with J_m ↑ J for some J ∈ S,
    lim_{m→∞} H(x, u, J_m) = H(x, u, J), ∀ x ∈ X, u ∈ U(x).
  - (f) For each function J ∈ S, there exists a function J′ ∈ S such that J′ ≤ J and J′ ≤ T J′.
- **Proof ingredients:** n/a.
- **Remarks / ambiguities:** (i) The preamble "S ⊂ R(X)" (real-valued functions) is a hypothesis in its own right; the text stresses it. The lemmas below quote only lettered parts but also use it. (ii) (a) forces J̄ ∈ R(X). (iii) (b) with S ⊂ R(X) and X ≠ ∅ forces M_S ≠ ∅ (otherwise J*_S ≡ ∞ ∉ R(X)). (iv) In (e) both the sequence and its limit are in S, and the sequence is nondecreasing ("↑"). (v) (c) is hypothesis (4) of Prop. 3.2.5; (d) yields hypothesis (3) of Prop. 3.2.5 via Lemma 3.3.1. (vi) Text after the box: if S = R(X) and J̄ ∈ R(X) then (a) holds automatically. (vii) Verbatim identical to SIAM17 Assumption 6.1.

### ADP3 Prop. 3.3.1 — Main theorem under Assumption 3.3.1   (T1: SC2, SC3)
- **Where:** §3.3, book p. 166 (PDF p. 182); proof pp. 168–170 (PDF pp. 184–186), eq. (3.26). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1.
- **Hypotheses:** Assumption 3.3.1 (all of (a)–(f), with its S ⊂ R(X)).
- **Statement:**
  - (a) The optimal cost function J* is the unique fixed point of T within the set S.
  - (b) We have T^k J → J* for all J ∈ S.
  - (c) A policy µ is optimal if and only if T_µ J* = T J*. Moreover, there exists an optimal policy that is S-regular.
  - (d) For any J ∈ S, if J ≤ TJ we have J ≤ J*, and if J ≥ TJ we have J ≥ J*.
  - (e) If in addition for each sequence {J_m} ⊂ S with J_m ↓ J for some J ∈ S, we have
    H(x, u, J) = lim_{m→∞} H(x, u, J_m), ∀ x ∈ X, u ∈ U(x),
    then every sequence {µ^k} generated by the PI algorithm starting from an S-regular policy µ^0 satisfies J_{µ^k} ↓ J*. Moreover, if the set of S-regular policies is finite, there exists k̄ ≥ 0 such that µ^k̄ is optimal.
- **Proof ingredients:**
  - (a),(b): fix J ∈ S; by (f) take J′ ∈ S with J′ ≤ J, J′ ≤ TJ′; then T^k J′ ↑ J_∞. With an S-regular µ such that J_µ = J*_S (Lemma 3.3.3(b)): J_∞ = lim T^k J′ ≤ limsup T^k J ≤ lim T_µ^k J = J_µ = J*_S (3.26). By (a) of the assumption, {T^k J′} ⊂ S and J_∞ ∈ S; Lemma 3.3.4 gives J_∞ = J*_S, so T^k J → J*_S. Then for any π: T_{µ₀}···T_{µ_{k−1}} J̄ ≥ T^k J̄, so J_π ≥ lim T^k J̄ = J*_S (uses J̄ ∈ S); hence J*_S = J* and µ is optimal.
  - (c): if µ is optimal, J_µ = J* ∈ S ⊂ R(X), so µ cannot be S-irregular (apply 3.3.1(c) with J = J̄ ∈ S: an irregular µ would have J_µ(x) = ∞ for some x); then T_µ J* = T_µ J_µ = J_µ = J* = T J*. Conversely J* = TJ* = T_µ J* and Lemma 3.3.2 give regularity and J* = lim T_µ^k J* = J_µ.
  - (d): J ≤ TJ ⇒ J ≤ T^k J → J*; similarly for ≥.
  - (e): as in Prop. 3.2.4, J_{µ^k} ↓ J_∞; J_∞ lies between J*_S ∈ S and J_{µ^0} ∈ S so J_∞ ∈ S by (a); J_∞ is a fixed point of T in S, hence equals J*.
- **Remarks / ambiguities:** (i) "Policy µ" in (c) is a stationary policy; optimality is over all of Π. (ii) In (e) the continuity is required only for limits J ∈ S (compare Prop. 3.2.4, where J ∈ E(X)); the book's proof first says J_∞ is a fixed point "as in the proof of Prop. 3.2.4(b)" and only then shows J_∞ ∈ S — the order must be reversed so that the continuity hypothesis applies. (iii) (e) silently uses that PI from an S-regular µ^0 is well defined and stays S-regular (Lemmas 3.3.1 and 3.3.2 ⇒ strong PI property). (iv) The chain (3.26) displays only limsup; the matching liminf bound follows from T^k J′ ≤ T^k J.

### ADP3 Lemma 3.3.1 — Attainment of the minimum   (T1: SC2)
- **Where:** §3.3, book pp. 166–167 (PDF pp. 182–183), eq. (3.24). `[R]`
- **Hypotheses:** Assumption 3.3.1(d).
- **Statement:** For every J ∈ S, there exists a policy µ such that T_µ J = T J.
- **Proof ingredients:** For x with (TJ)(x) < ∞ take a decreasing scalar sequence λ_m(x) ↓ inf_{u∈U(x)} H(x,u,J); the sets U_m(x) = {u ∈ U(x) | H(x,u,J) ≤ λ_m(x)} are nonempty, compact and nested, so their intersection is nonempty and any u_x in it attains the infimum. For x with (TJ)(x) = ∞ any u ∈ U(x) works. µ(x) := u_x.
- **Remarks / ambiguities:** (i) λ_m(x) must be taken strictly above the infimum (or the infimum must be known to be attained) for U_m(x) ≠ ∅; the text says only "decreasing". (ii) Uses that compact subsets of a metric space are closed (nested intersection), and a choice of u_x for every x. (iii) The S in the statement is the S ⊂ R(X) of the assumption. (iv) SIAM17 Lemma 6.1 states this without proof.

### ADP3 Lemma 3.3.2   (T1: SC2)
- **Where:** §3.3, book p. 167 (PDF p. 183). `[R]`
- **Hypotheses:** Assumption 3.3.1(c).
- **Statement:** A policy µ that satisfies T_µ J ≤ J for some J ∈ S is S-regular.
- **Proof ingredients:** "This is Prop. 3.2.5(a)."
- **Remarks / ambiguities:** Prop. 3.2.5(a) also needs J(x) < ∞ for all J ∈ S, x ∈ X, which here comes from the preamble S ⊂ R(X) of Assumption 3.3.1, not from part (c). SIAM17 Lemma 6.2 cites "Proposition 5.5(b)" for this; 5.5(a) is meant.

### ADP3 Lemma 3.3.3   (T1: SC2)
- **Where:** §3.3, book p. 167 (PDF p. 183). `[R]`
- **Hypotheses:** Assumption 3.3.1(b), (c), (d).
- **Statement:**
  - (a) The function J*_S of Assumption 3.3.1(b) is the unique fixed point of T within S.
  - (b) Every policy µ satisfying T_µ J*_S = T J*_S is optimal within the set of S-regular policies, i.e., µ is S-regular and J_µ = J*_S. Moreover, there exists at least one such policy.
- **Proof ingredients:** "This is Prop. 3.2.6(b)", with hypothesis (3) of Prop. 3.2.5 supplied by Lemma 3.3.1.
- **Remarks / ambiguities:** The four conditions of Prop. 3.2.5 are obtained as: (1) from S ⊂ R(X); (2) from (b) (J*_S real-valued ⇒ M_S ≠ ∅); (3) from (d) via Lemma 3.3.1; (4) from (c). So the preamble S ⊂ R(X) is again used silently. (The attainment condition is an assumption of Prop. 3.2.6 by inheritance from Prop. 3.2.5.)

### ADP3 Lemma 3.3.4   (T1: SC2)
- **Where:** §3.3, book p. 168 (PDF p. 184), eq. (3.25). `[R]`
- **Hypotheses:** Assumption 3.3.1(b), (c), (d), (e).
- **Statement:** If J ∈ S, {T^k J} ⊂ S, and T^k J ↑ J_∞ for some J_∞ ∈ S, we have J_∞ = J*_S.
- **Proof ingredients:** Fix x. U_k(x) = {u ∈ U(x) | H(x,u,T^k J) ≤ J_∞(x)} is compact by (d) (needs T^k J ∈ S and J_∞(x) ∈ ℜ). Take u_k attaining (T^{k+1}J)(x) (Lemma 3.3.1). For i ≥ k: H(x,u_i,T^k J) ≤ H(x,u_i,T^i J) ≤ J_∞(x), so {u_i}_{i≥k} ⊂ U_k(x); a limit point ũ lies in ∩_k U_k(x). Then H(x,ũ,T^k J) ≤ J_∞(x) for all k and (e) gives (T J_∞)(x) ≤ H(x,ũ,J_∞) ≤ J_∞(x). Reverse inequality from T^{k+1}J ≤ T J_∞. Finally J_∞ ∈ S is a fixed point, so J_∞ = J*_S by Lemma 3.3.3(a).
- **Remarks / ambiguities:** Uses sequential compactness (metric space). SIAM17 Lemma 6.4 lists only "6.1(d), (e)" as hypotheses although its last step also invokes the uniqueness lemma (which needs (b), (c)); the book's list is the complete one.

### ADP3 Prop. 3.3.2 — A sufficient condition for Assumption 3.3.1(f)   (T1: SC2)
- **Where:** §3.3, book p. 170 (PDF p. 186), eq. (3.27). `[R]`
- **Hypotheses:**
  1. S = R_b(X), the subset of R(X) that consists of functions J that are bounded above and below, in the sense that for some b ∈ ℜ, |J(x)| ≤ b for all x ∈ X.
  2. Parts (b), (c), and (d) of Assumption 3.3.1 hold.
  3. For all scalars r > 0:  T J*_S − r e ≤ T(J*_S − r e),  (3.27)  where e is the unit function, e(x) ≡ 1.
- **Statement:** Part (f) of Assumption 3.3.1 also holds.
- **Proof ingredients:** For J ∈ R_b(X) pick r > 0 with J*_S − re ≤ J (possible since J*_S ∈ R_b(X) by (b)); J′ = J*_S − re ∈ R_b(X); J*_S is a fixed point of T (Lemma 3.3.3), so J′ = T J*_S − re ≤ T(J*_S − re) = TJ′.
- **Remarks / ambiguities:** (i) SIAM17 Prop. 6.2 defines R_b(X) as functions "bounded below" only (J(x) ≥ b); the book requires bounded above *and* below. See findings. (ii) The text notes R_b(X) = R(X) when X is finite, and that (3.27) holds for H(x,u,J) = E{g(x,u,w) + αJ(f(x,u,w))}, α ∈ (0,1].

---

## Part C — Book, Section 3.4: perturbations (SC4)

### ADP3 §3.4 — δ-perturbed problem (definitions)   (T1: SC4)
- **Where:** §3.4, book p. 172 (PDF p. 188). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1; J̄ ∈ E(X).
- **Hypotheses:** a nonnegative "forcing function" p : X ↦ [0, ∞) is given.
- **Statement (definitions):** for each δ > 0 and policy µ,
  - (T_{µ,δ} J)(x) = H(x, µ(x), J) + δ p(x), x ∈ X;  T_δ J = inf_{µ∈M} T_{µ,δ} J.
  - J_{π,δ} = limsup_{k→∞} T_{µ₀,δ} ··· T_{µ_k,δ} J̄;  J_{µ,δ} = limsup_{k→∞} T^k_{µ,δ} J̄.
  - Ĵ_δ = inf_{π∈Π} J_{π,δ} (optimal cost function of the δ-perturbed problem).
- **Remarks / ambiguities:** (i) p is real-valued and only nonnegative (zero values allowed) here; §4.5 requires p(x) > 0 off the destination. (ii) SIAM17 writes J*_δ for Ĵ_δ and allows δ ≥ 0. (iii) Since p ≥ 0: T_{µ,δ} J ≥ T_µ J, J_{µ,δ} ≥ J_µ, and Ĵ_δ is nondecreasing in δ; the proofs use these facts without stating them. (iv) Project shape SC4 says "adding δ > 0 to the stage cost"; the book adds δ·p(x) with a state-dependent p ≥ 0, and the limit statement is about Ĵ_δ → Ĵ = J*_S, under the four conditions of Prop. 3.4.1.

### ADP3 Prop. 3.4.1 — Perturbation theorem   (T1: SC4)
- **Where:** §3.4, book pp. 172–174 (PDF pp. 188–190). `[R]`
- **Standing assumptions in force:** Assumption 3.2.1; p : X ↦ [0, ∞) fixed.
- **Hypotheses:** Given a set S ⊂ E(X), let M̂ be a subset of S-regular policies, and let Ĵ be the optimal cost function over the policies in M̂ only, i.e. Ĵ = inf_{µ∈M̂} J_µ. Assume that for every δ > 0:
  1. The optimal cost function Ĵ_δ of the δ-perturbed problem satisfies the corresponding Bellman equation Ĵ_δ = T_δ Ĵ_δ.
  2. We have inf_{µ∈M̂} J_{µ,δ} = Ĵ_δ, i.e., for every x ∈ X and ε > 0, there exists a policy µ_{x,ε} ∈ M̂ such that J_{µ_{x,ε},δ}(x) ≤ Ĵ_δ(x) + ε.
  3. For every µ ∈ M̂, we have J_{µ,δ} ≤ J_µ + w_{µ,δ}, where w_{µ,δ} is a function such that lim_{δ↓0} w_{µ,δ} = 0.
  4. For every sequence {J_m} ⊂ S with J_m ↓ J, we have lim_{m→∞} H(x, u, J_m) = H(x, u, J), ∀ x ∈ X, u ∈ U(x).
- **Statement:** J*_S is a fixed point of T and the conclusions of Prop. 3.2.1 hold. Moreover, we have
  J*_S = Ĵ = lim_{δ↓0} Ĵ_δ.
- **Proof ingredients:**
  - For all x, δ > 0, ε > 0, µ ∈ M̂: Ĵ(x) − ε ≤ J_{µ_{x,ε}}(x) − ε ≤ J_{µ_{x,ε},δ}(x) − ε ≤ Ĵ_δ(x) ≤ J_{µ,δ}(x) ≤ J_µ(x) + w_{µ,δ}(x) (uses hyps. 2, 3 and J_{µ,δ} ≥ J_µ). Hence Ĵ ≤ lim_{δ↓0} Ĵ_δ ≤ inf_{µ∈M̂} J_µ = Ĵ.
  - Ĵ_δ = T_δ Ĵ_δ ≥ T Ĵ_δ ≥ T Ĵ gives Ĵ ≥ T Ĵ. For δ_m ↓ 0: H(x,u,Ĵ_{δ_m}) + δ_m p(x) ≥ Ĵ_{δ_m}(x); "using condition (4) and Ĵ_{δ_m} ↓ Ĵ" gives H(x,u,Ĵ) ≥ Ĵ(x), so T Ĵ ≥ Ĵ.
  - J*_S ≤ Ĵ because M̂ ⊂ M_S. For any S-regular µ and any µ′ ∈ M̂: Ĵ = T Ĵ ≤ T_µ^k Ĵ ≤ T_µ^k J_{µ′} → J_µ; inf over µ gives Ĵ ≤ J*_S.
- **Remarks / ambiguities:** (i) Condition (4) is stated for sequences in S, but the proof applies it to {Ĵ_{δ_m}}, which is not assumed to lie in S. See findings. (ii) The two formulations in condition (2) are not literally equivalent in edge cases (M̂ = ∅, or Ĵ_δ(x) = −∞); the proof uses the ε-form. (iii) The final step needs some µ′ ∈ M̂ (M̂ ≠ ∅; implied by the ε-form of (2)). (iv) In (4) the limit J is not restricted ("with J_m ↓ J"). (v) The proof says "using part (a)" although the proposition has no parts; SIAM17 Prop. 6.5 has parts (a) and (b). (vi) The conclusion allows lim_{δ↓0} Ĵ_δ(x) > J*(x) (text p. 174). (vii) "S-regular" for M̂ refers to the *unperturbed* problem.

### ADP3 Assumption 3.4.1 and perturbed PI, eq. (3.28)   (T1: SC4)
- **Where:** §3.4, book p. 175 (PDF p. 191). `[R]`
- **Statement (Assumption 3.4.1):** The subset of S-regular policies M̂ is such that:
  - (a) The conditions of Prop. 3.4.1 are satisfied.
  - (b) Every policy µ ∈ M̂ is S-regular for all the δ-perturbed problems, δ > 0.
  - (c) Given a policy µ ∈ M̂ and a scalar δ > 0, every policy µ′ such that
    T_{µ′} J_{µ,δ} = T J_{µ,δ}
    belongs to M̂, and at least one such policy exists.
- **Perturbed PI:** {δ_k} a positive sequence with δ_k ↓ 0, µ^0 ∈ M̂; given µ^k ∈ M̂, generate µ^{k+1} ∈ M̂ according to
  T_{µ^{k+1}} J_{µ^k,δ_k} = T J_{µ^k,δ_k}.  (3.28)
- **Remarks / ambiguities:** (b) means: J_{µ,δ} ∈ S, J_{µ,δ} = T_{µ,δ} J_{µ,δ}, and T^k_{µ,δ} J → J_{µ,δ} for all J ∈ S. In (c) the improvement is written with the *unperturbed* T_{µ′}, T (equivalent to the perturbed ones because δp(x) does not depend on u).

### ADP3 Prop. 3.4.2 — Convergence of perturbed PI   (T1: SC4)
- **Where:** §3.4, book pp. 175–176 (PDF pp. 191–192), eqs. (3.29)–(3.30). `[R]`
- **Hypotheses:** Assumption 3.4.1.
- **Statement:** J*_S is a fixed point of T and for a sequence of S-regular policies {µ^k} generated by the perturbed PI algorithm (3.28), we have J_{µ^k,δ_k} ↓ J*_S and J_{µ^k} → J*_S.
- **Proof ingredients:** T^m_{µ^{k+1},δ_k} J_{µ^k,δ_k} ≤ T_{µ^{k+1},δ_k} J_{µ^k,δ_k} = T J_{µ^k,δ_k} + δ_k p ≤ J_{µ^k,δ_k}; hence J_{µ^{k+1},δ_{k+1}} ≤ J_{µ^{k+1},δ_k} = lim_m T^m_{µ^{k+1},δ_k} J_{µ^k,δ_k} ≤ J_{µ^k,δ_k} (uses 3.4.1(b)). So J_{µ^k,δ_k} ↓ J_∞ ≥ J*_S and J_∞ = lim_k T J_{µ^k,δ_k} (3.29). An exchange of lim and inf, justified by monotonicity and condition (4) applied to {J_{µ^k,δ_k}} ⊂ S, gives lim_k T J_{µ^k,δ_k} = T J_∞ (3.30). Then the last part of the proof of Prop. 3.4.1 with J_∞ in place of Ĵ gives J_∞ = J*_S; J_{µ^k,δ_k} ≥ J_{µ^k} ≥ J*_S gives J_{µ^k} → J*_S.
- **Remarks / ambiguities:** (3.29) uses δ_k p(x) → 0 pointwise (p real-valued). The text notes: no claim about convergence of the policies themselves; with infinite U the limit of {µ^k} can be S-irregular (Example 3.4.2).

---

## Part D — Stochastic shortest path (IM2)

Standing assumptions for every entry of Part D from §3.5.1 on, where not repeated: the SSP model of §3.5.1 (X = {1, …, n}, J̄ ≡ 0, H(x, u, J) = g(x, u) + Σ_{y=1}^n p_xy(u) J(y)); Assumption 3.5.1 is announced as holding throughout §3.5.1.

### ADP3 Example 1.2.6 — SSP model (Chapter 1 version)   (T1: IM2)
- **Where:** §1.2, book pp. 15–17 (PDF pp. 31–33). `[R]`
- **Statement (model):** special case of the stochastic optimal control Example 1.2.1 where:
  - (a) There is no discounting (α = 1).
  - (b) The state space is X = {t, 1, …, n} with transition probabilities p_xy(u) = P(x_{k+1} = y | x_k = x, u_k = u), x, y ∈ X, u ∈ U(x).
  - (c) The control constraint set U(x) is finite for all x ∈ X.
  - (d) A cost g(x, u) is incurred when control u ∈ U(x) is selected at state x.
  - (e) State t is a termination state, cost-free and absorbing: for all u ∈ U(t), g(t, u) = 0, p_tt(u) = 1.
  - Ignoring the component at t: H(x, u, J) = g(x, u) + Σ_{y=1}^n p_xy(u) J(y), x = 1, …, n, u ∈ U(x), J ∈ ℜ^n.
  - (T_µ J)(x) = g(x, µ(x)) + Σ_{y=1}^n p_xy(µ(x)) J(y); (TJ)(x) = min_{u∈U(x)} [ g(x, u) + Σ_{y=1}^n p_xy(u) J(y) ], x = 1, …, n.
  - *Proper* (Ch. 1 wording): µ ∈ M is proper if, when using µ, there is positive probability that termination will be reached after at most n stages, regardless of the initial state; i.e., if ρ_µ = max_{x=1,…,n} P{x_n ≠ 0 | x₀ = x, µ} < 1. Otherwise µ is improper. Equivalently: in the Markov chain of µ each state x is connected to t by a path of positive-probability transitions.
  - Ch. 1 "strong SSP conditions" (p. 17): (a) there exists at least one proper policy; (b) for every improper policy there is an initial state that has infinite cost under this policy.
- **Remarks / ambiguities:** (i) The display prints "x_n ≠ 0"; the termination state is t, so "x_n ≠ t" is meant. (ii) Here U(x) is finite and T uses min; §3.5.1 allows infinite U(x). (iii) The Ch. 1 list of "strong SSP conditions" has two items; §3.5.1 defines them as three assumptions (the extra one, 3.5.2, is automatic when U(x) is finite). (iv) The matrix [p_xy(u)]_{x,y=1..n} is substochastic. (v) Project description of IM2 quotes the two-condition form: that form is the finite-control case.

### ADP3 §3.5.1 — SSP as an abstract DP model; proper policy   (T1: IM2)
- **Where:** §3.5.1, book pp. 178–180 (PDF pp. 194–196). `[R]`
- **Statement (model):**
  - (a) State space X = {1, …, n}; control constraint set U(x) for all x ∈ X (destination t excluded from X).
  - (b) H(x, u, J) = g(x, u) + Σ_{y=1}^n p_xy(u) J(y), x = 1, …, n.
  - (c) J̄(x) = 0 for all x.
  - (T_µ J)(x) = g(x, µ(x)) + Σ_{y=1}^n p_xy(µ(x)) J(y); T_µ maps R(X) to R(X).
  - J_µ(x₀) = limsup_{k→∞} (T_µ^k J̄)(x₀) = limsup_{k→∞} Σ_{m=0}^{k−1} E{ g(x_m, µ(x_m)) }.
  - **Proper policy (as used in §3.5.1):** a stationary policy µ is *proper* if for every initial state there is positive probability that the destination will be reached under that policy after at most n stages. A stationary policy that is not proper is *improper*.
- **Remarks / ambiguities:** (i) g(x, u) is implicitly real-valued; p_xy(u) ≥ 0 with Σ_{y=1}^n p_xy(u) ≤ 1 (the remainder is p_xt(u)). (ii) U(x) may be infinite; the inf in T need not be attained without Assumption 3.5.2. (iii) For J ∈ E(X) with infinite values, H is evaluated with the conventions 0·∞ = 0 and ∞ − ∞ = ∞.

### ADP3 Prop. 3.5.1 — Proper policies and regularity   (T1: IM2)
- **Where:** §3.5.1, book p. 180 (PDF p. 196). `[R]`
- **Standing assumptions in force:** the SSP model of §3.5.1.
- **Hypotheses:** none.
- **Statement:** A policy is proper if and only if it is R(X)-regular.
- **Proof ingredients:** µ is R(X)-regular iff the n×n matrix P_µ with components p_xy(µ(x)) "is a contraction" (T_µ is affine with matrix P_µ). Proper ⇒ P_µ is a contraction w.r.t. some weighted sup-norm: cited from [BeT89], Section 4.2, not proved. Improper ⇒ P_µ not a contraction: "it can be seen", because the chain of µ has more than one ergodic class so ξ′ = ξ′P_µ has multiple solutions.
- **Remarks / ambiguities:** Both directions are by citation or sketch. A formalizer needs: proper ⟺ P_µ^k → 0 ⟺ spectral radius of P_µ < 1; and R(X)-regular ⟺ P_µ^k → 0 (take J = 0 and J = e in Def. 3.2.2(b)). Requires g(x, µ(x)) ∈ ℜ.

### ADP3 Assumptions 3.5.1, 3.5.2, 3.5.3 and the "strong SSP conditions"   (T1: IM2)
- **Where:** §3.5.1, book p. 181 (PDF p. 197). `[R]`
- **Statement:**
  - **Assumption 3.5.1:** There exists at least one proper policy. (Stated to be assumed throughout §3.5.1.)
  - **Assumption 3.5.2:** The control space U is a metric space. Moreover, for each state x, the set U(x) is a compact subset of U, the functions p_xy(·), y = 1, …, n, are continuous over U(x), and the function g(x, ·) is lower semicontinuous over U(x).
  - **Assumption 3.5.3:** For every improper policy µ and function J ∈ R(X), there exists at least one state x ∈ X such that J_µ(x) = ∞.
  - **Strong SSP conditions** := Assumptions 3.5.1, 3.5.2 and 3.5.3 together ("the preceding three assumptions").
- **Remarks / ambiguities:** (i) In Assumption 3.5.3 the quantifier "and function J ∈ R(X)" is vacuous: J does not occur in the conclusion J_µ(x) = ∞. (ii) Text: 3.5.2 implies Assumption 3.3.1(d); 3.5.3 implies 3.3.1(c) (shown in the proof of Prop. 3.5.2). (iii) Continuity of p_xy(·) is required only for y = 1, …, n.

### ADP3 Prop. 3.5.2 — SSP under the strong conditions   (T1: IM2)
- **Where:** §3.5.1, book pp. 181–183 (PDF pp. 197–199). `[R]`
- **Hypotheses:** the strong SSP conditions (Assumptions 3.5.1, 3.5.2, 3.5.3).
- **Statement:**
  - (a) The optimal cost function J* is the unique solution of Bellman's equation J = TJ within R(X).
  - (b) The VI sequence {T^k J} converges to J* starting from any J ∈ R(X).
  - (c) A policy µ is optimal if and only if T_µ J* = T J*. Moreover, there exists an optimal policy that is proper.
  - (d) The PI algorithm, starting from any proper policy, is valid in the sense described by the conclusions of Prop. 3.3.1(e).
- **Proof ingredients:** Take S = R(X) (so M_S = proper policies by Prop. 3.5.1) and verify Assumption 3.3.1: (a), (e) trivial; (b) by Prop. 3.5.3; (d) from Assumption 3.5.2; (f) from Prop. 3.3.2 since R(X) = R_b(X) for finite X and (3.27) holds; (c) from Assumption 3.5.3, since (T_µ^k J)(x) and (T_µ^k J̄)(x) differ by E{J(x_k)}, which is bounded for real-valued J on a finite state space. Then Prop. 3.3.1.
- **Remarks / ambiguities:** (i) Part (b) of Assumption 3.3.1 rests on Prop. 3.5.3, which the book does not prove. (ii) (d) also needs the continuity condition of Prop. 3.3.1(e) for decreasing sequences; it holds because H is a finite linear form in J and S = R(X). (iii) (3.27) holds because Σ_{y=1}^n p_xy(u) ≤ 1 (not spelled out).

### ADP3 Prop. 3.5.3 — Real-valuedness of the optimal cost over proper policies   (T1: IM2)
- **Where:** §3.5.1, book p. 182 (PDF p. 198). `[R]`
- **Hypotheses:** the strong SSP conditions.
- **Statement:** The optimal cost function Ĵ over proper policies only,
  Ĵ(x) = inf_{µ: proper} J_µ(x), x ∈ X,
  is real-valued.
- **Proof ingredients:** none given. Stated "without proof", from [BeT91] (Prop. 2 and Lemma 3 there; described as a fairly complicated argument). Trivial if U is finite, or if J* is known to be real-valued (e.g. g ≥ 0).
- **Remarks / ambiguities:** For the general compact-control case a formalizer must either import/prove the [BeT91] argument or add "Ĵ real-valued" as a hypothesis. The first blackmailer variant (all policies proper, Ĵ = −∞) shows it can fail without Assumption 3.5.2.

### ADP3 Assumption 3.5.4 and the "weak SSP conditions"   (T1: IM2)
- **Where:** §3.5.1, book p. 183 (PDF p. 199). `[R]`
- **Statement:**
  - **Assumption 3.5.4:** The optimal cost function J* is real-valued.
  - **Weak SSP conditions** := Assumptions 3.5.1, 3.5.2, and 3.5.4.
- **Remarks / ambiguities:** Under the weak conditions J* ≠ Ĵ = inf_{µ: proper} J_µ is possible and J* need not be a fixed point of T (text, with reference to §3.1.1–3.1.2).

### ADP3 Prop. 3.5.4 — SSP under the weak conditions   (T1: IM2)
- **Where:** §3.5.1, book pp. 183–185 (PDF pp. 199–201). `[R]`
- **Hypotheses:** the weak SSP conditions (Assumptions 3.5.1, 3.5.2, 3.5.4).
- **Statement:** with Ĵ = inf_{µ: proper} J_µ,
  - (a) The optimal cost function over proper policies, Ĵ, is the largest solution of Bellman's equation J = TJ within R(X), i.e., Ĵ is a solution that belongs to R(X), and if J′ ∈ R(X) is another solution, we have J′ ≤ Ĵ.
  - (b) The VI sequence {T^k J} converges linearly to Ĵ starting from any J ∈ R(X) with J ≥ Ĵ.
  - (c) Let µ be a proper policy. Then µ is optimal within the class of proper policies (i.e., J_µ = Ĵ) if and only if T_µ Ĵ = T Ĵ.
  - (d) For every J ∈ R(X) such that J ≤ TJ, we have J ≤ Ĵ.
- **Proof ingredients:** S = R(X), M̂ = proper policies, forcing function p(x) ≡ 1. "From Prop. 3.5.2 it follows that Prop. 3.4.1 applies" (i.e. the δ-perturbed problem satisfies the strong SSP conditions), so Ĵ is a fixed point of T and Prop. 3.2.1 gives T^k J → Ĵ for J ∈ R(X), J ≥ Ĵ. "Largest": for another real solution J′, take J ≥ Ĵ, J ≥ J′; then T^k J → Ĵ and T^k J ≥ J′. Linear rate: "in view of Prop. 3.2.2 and the existence of an optimal proper policy to be shown in part (c)". (c): direct from the fixed point property and properness. (d): J ≤ TJ ⇒ J ≤ T_δ^k J → Ĵ_δ, then δ ↓ 0 with Prop. 3.4.1.
- **Remarks / ambiguities:** (i) **The word "linearly" in (b) is not supported:** part (c) does not establish existence of an optimal proper policy, and the text right after the proof says that under the weak conditions such a policy may not exist when the control space is infinite. See findings. (ii) That the δ-perturbed problem satisfies the strong SSP conditions (every improper policy gets infinite perturbed cost at some state) is asserted in the text before the proposition, not proved; it relies on Assumption 3.5.4. (iii) BeY16 Prop. 2.2(a) `[T]` states instead "Ĵ is the unique fixed point of T within {J ∈ ℜ^n | J ≥ Ĵ}".

### ADP3 eq. (3.31) and Prop. 3.5.5 — Perturbed PI for SSP   (T1: IM2)
- **Where:** §3.5.1, book pp. 185–186 (PDF pp. 201–202). `[R]`
- **Algorithm:** forcing function p(x) ≡ 1, (T_{µ,δ} J)(x) = H(x, µ(x), J) + δ. {δ_k} positive with δ_k ↓ 0, µ^0 any proper policy; given a proper µ^k, generate µ^{k+1} by
  T_{µ^{k+1}} J_{µ^k,δ_k} = T J_{µ^k,δ_k},  (3.31)
  where J_{µ^k,δ_k} is the unique fixed point of T_{µ^k,δ_k} J = T_{µ^k} J + δ_k e.
- **Hypotheses (Prop. 3.5.5):** the weak SSP conditions.
- **Statement:** The sequence {J_{µ^k}} generated by the perturbed PI algorithm (3.31) satisfies J_{µ^k} → Ĵ.
- **Proof ingredients:** Perturbation framework of §3.4 with S = R(X), M̂ = proper policies, p ≡ 1; "clearly Assumption 3.4.1 holds", then Prop. 3.4.2. The text before the proposition argues that µ^{k+1} exists (compactness, Assumption 3.5.2) and is proper (otherwise T^m_{µ^{k+1},δ_k} J_{µ^k,δ_k} would be unbounded at some state "because of the perturbation δ_k").
- **Remarks / ambiguities:** The properness argument again uses, without proof, that improper policies have infinite δ-perturbed cost at some state.

---

## Part E — Affine monotonic problems (IM3)

Standing assumptions for every entry of Part E from §3.5.2 on, where not repeated: X = {1, …, n}; b(x, u) ≥ 0, A_xy(u) ≥ 0; functions in E⁺(X) (values in [0, ∞]); J̄ as discussed in the model entry.

### ADP3 Examples 1.2.8 and 1.2.9 — Multiplicative and affine monotonic models (Chapter 1 version)   (T1: IM3)
- **Where:** §1.2, book pp. 18–20 (PDF pp. 34–36), eqs. (1.15)–(1.18). `[R]`
- **Statement (Example 1.2.9):** finite state space X = {1, …, n}, (possibly infinite) control constraint set U(x) for each x. For each policy µ:
  T_µ J = b_µ + A_µ J,  (1.18)
  where b_µ ∈ ℜ^n has components b(x, µ(x)), x = 1, …, n, and A_µ is an n × n matrix with components A_xy(µ(x)), x, y = 1, …, n, with
  b(x, u) ≥ 0, A_xy(u) ≥ 0, ∀ x, y = 1, …, n, u ∈ U(x).
  T_µ and T map nonnegative functions J : X ↦ [0, ∞] to nonnegative functions.
- **Statement (Example 1.2.8, multiplicative model):** H(x, u, J) = Σ_{y∈X} p_xy(u) g(x, u, y) J(y) = E{ g(x, u, y) J(y) | x, u } (1.15), with g(x, u, y) ≥ 0 for all x, y, u, and J̄(x) ≡ 1; then J_π(x₀) = limsup_{N→∞} E{ g(x₀, µ₀(x₀), x₁) ··· g(x_{N−1}, µ_{N−1}(x_{N−1}), x_N) | x₀ } (1.16)–(1.17). Exponential case: g(x, u, y) = e^{h(x,u,y)}.
- **Remarks / ambiguities:** Example 1.2.9 does not specify J̄ for the general model (only J̄ ≡ 1 for the multiplicative special case, and nonnegative-cost SSP as a special case).

### ADP3 §3.5.2 — Affine monotonic model   (T1: IM3)
- **Where:** §3.5.2, book pp. 186–187 (PDF pp. 202–203). `[R]`
- **Statement (model):** X = {1, …, n}; (possibly infinite) U(x). For each µ ∈ M: T_µ J = b_µ + A_µ J, with b_µ ∈ ℜ^n, components b(x, µ(x)); A_µ an n × n matrix with components A_xy(µ(x)); and
  b(x, u) ≥ 0, A_xy(u) ≥ 0, ∀ x, y = 1, …, n, u ∈ U(x).
  - E⁺(X) = set of J : X ↦ [0, ∞]; R⁺(X) = set of J : X ↦ [0, ∞). T_µ maps E⁺(X) into E⁺(X) and R⁺(X) into R⁺(X).
  - T : E⁺(X) ↦ E⁺(X), (TJ)(x) = inf_{µ∈M} (T_µ J)(x) = inf_{u∈U(x)} [ b(x, u) + Σ_{y=1}^n A_xy(u) J(y) ], x ∈ X.
  - Cost of a policy (p. 190): T_µ^N J = A_µ^N J + Σ_{k=0}^{N−1} A_µ^k b_µ, ∀ J ∈ E⁺(X), N = 1, 2, …; hence
    J_µ = limsup_{N→∞} T_µ^N J̄ = limsup_{N→∞} A_µ^N J̄ + Σ_{k=0}^∞ A_µ^k b_µ.  (3.36)
- **Remarks / ambiguities:** (i) The book's §3.5.2 never states which J̄ is used in the general model; AM18 says "a special vector J̄ ∈ ℜ^n_+". J̄ ∈ R⁺(X) is needed below (Assumption 3.3.1(a) with S = R⁺(X); and "A_µ^N J̄ → 0" for contractive µ). (ii) The model lives on E⁺(X), not E(X): the abstract results are applied with nonnegative functions only. (iii) A_µ is not assumed substochastic.

### ADP3 §3.5.2 — Multiplicative / exponential-cost SSP (set-up of the instance)   (T1: IM3)
- **Where:** §3.5.2, book pp. 187–190 (PDF pp. 203–206), eqs. (3.32)–(3.35). `[R]`
- **Statement:** states x = 1, …, n plus a cost-free absorbing state t; p_xt(u) + Σ_{y=1}^n p_xy(u) = 1, x = 1, …, n, u ∈ U(x). Nonnegative scalars h(x, u, t) ≥ 0, h(x, u, y) ≥ 0, ∀ x, y = 1, …, n, u ∈ U(x). Define
  A_xy(u) = p_xy(u) h(x, u, y), x, y = 1, …, n, u ∈ U(x);  b(x, u) = p_xt(u) h(x, u, t);  J̄(x) = 1, x = 1, …, n.
  Then J_π(x₀) = limsup_{N→∞} (T_{µ₀} ··· T_{µ_{N−1}} J̄)(x₀) = limsup_{N→∞} E{ Π_{k=0}^{N−1} h(x_k, µ_k(x_k), x_{k+1}) }  (3.32), with the convention h(x_k, µ_k(x_k), x_{k+1}) = 1 if x_k = x_{k+1} = t. Verification via
  T_{µ₀} ··· T_{µ_{N−1}} J̄ = A_{µ₀} ··· A_{µ_{N−1}} J̄ + b_{µ₀} + Σ_{k=1}^{N−1} A_{µ₀} ··· A_{µ_{k−1}} b_{µ_k}.  (3.33)
  **Exponential cost:** h(x, u, y) = exp(g(x, u, y)), y = 1, …, n, t, with g of either sign;
  (T_µ J)(x) = p_xt(µ(x)) exp(g(x, µ(x), t)) + Σ_{y=1}^n p_xy(µ(x)) exp(g(x, µ(x), y)) J(y), x = 1, …, n.  (3.35)
- **Remarks / ambiguities:** The expectation in (3.32) is defined through (3.33) (finite sums); no measure theory is needed for finite n.

### ADP3 §3.5.2 — Contractive policy   (T1: IM3)
- **Where:** §3.5.2, book p. 190 (PDF p. 206). `[R]`
- **Statement (definition):** µ is *contractive* if A_µ has eigenvalues that are strictly within the unit circle. Stated consequences: T_µ is then a contraction with respect to some weighted sup-norm (ref. Prop. B.3, App. B); A_µ^N J̄ → 0; J_µ = Σ_{k=0}^∞ A_µ^k b_µ = (I − A_µ)^{−1} b_µ ∈ R⁺(X); and µ is R⁺(X)-regular.
- **Remarks / ambiguities:** AM18 (p. 4) defines: µ is contractive if A_µ^N → 0 as N → ∞, "equivalently" all eigenvalues of A_µ lie strictly within the unit circle. Prop. B.3 (book p. 386, PDF p. 402 `[R]`): for Fy = b + Ay, (a) |A| has a real eigenvalue equal to its spectral radius with a nonnegative eigenvector; (b) F is a contraction w.r.t. some weighted sup-norm iff σ(|A|) < 1 — both by citation of [BeT89].

### ADP3 Prop. 3.5.6 — Contractive ⟺ R⁺(X)-regular   (T1: IM3)
- **Where:** §3.5.2, book p. 191 (PDF p. 207). `[R]`
- **Hypotheses:** none beyond the model.
- **Statement:** A policy µ is contractive if and only if it is R⁺(X)-regular. Moreover, if µ is noncontractive and all the components of b_µ are strictly positive, there exists a state x such that the corresponding component of the vector Σ_{k=0}^∞ A_µ^k b_µ is ∞.
- **Proof ingredients:** "contractive ⇒ regular" was noted before the proposition. Then: "it will thus suffice" to show the second sentence; Perron–Frobenius gives λ = spectral radius ≥ 1 with eigenvector ξ ≥ 0, ξ ≠ 0; pick γ > 0 with b_µ ≥ γξ; Σ_k A_µ^k b_µ ≥ γ (Σ_k λ^k) ξ.
- **Remarks / ambiguities:** The printed proof does not establish "R⁺(X)-regular ⇒ contractive" when b_µ has zero components. The implication is nevertheless true by a direct argument: apply Def. 3.2.2(b) with J = 0 and J = e to get A_µ^k e → 0. See findings. AM18 has no statement of this exact form: its Prop. 3 reads "Let Assumption 3 hold. A policy µ is contractive if and only if it satisfies J ≥ T_µ J for some vector J ∈ ℜ^n_+", and its Prop. 5 is the "Moreover" part.

### ADP3 Assumptions 3.5.5, 3.5.6, 3.5.7   (T1: IM3)
- **Where:** §3.5.2, book pp. 191–192 (PDF pp. 207–208). `[R]`
- **Statement:**
  - **Assumption 3.5.5:** There exists at least one contractive policy.
  - **Assumption 3.5.6 (Compactness and Continuity):** The control space U is a metric space, and A_xy(·) and b(x, ·) are continuous functions of u over U(x), for all x and y. Moreover, for each state x, the sets
    { u ∈ U(x) | b(x, u) + Σ_{y=1}^n A_xy(u) J(y) ≤ λ }
    are compact subsets of U for all scalars λ ∈ ℜ and J ∈ R⁺(X).
  - **Assumption 3.5.7 (Infinite Cost Condition):** For every noncontractive policy µ, there is at least one state such that the corresponding component of the vector Σ_{k=0}^∞ A_µ^k b_µ is equal to ∞.
- **Remarks / ambiguities:** Verbatim the same as AM18 Assumptions 1, 2, 3 (with i, j for x, y and ℜ^n_+ for R⁺(X)). Assumption 3.5.7 is about Σ A_µ^k b_µ, not about J_µ: J_µ(x) = ∞ does not imply it, because A_µ^N J̄ may be unbounded (AM18 remark after its Assumption 3).

### ADP3 Prop. 3.5.7 — Affine monotonic, infinite-cost noncontractive policies   (T1: IM3)
- **Where:** §3.5.2, book p. 192 (PDF p. 208). `[R]`
- **Hypotheses:** Assumptions 3.5.5, 3.5.6, and 3.5.7.
- **Statement:**
  - (a) The optimal cost vector J* is the unique fixed point of T within R⁺(X).
  - (b) We have T^k J → J* for all J ∈ R⁺(X).
  - (c) A policy µ is optimal if and only if T_µ J* = T J*. Moreover there exists an optimal policy that is contractive.
  - (d) For any J ∈ R⁺(X), if J ≤ TJ we have J ≤ J*, and if J ≥ TJ we have J ≥ J*.
  - (e) Every sequence {µ^k} generated by the PI algorithm starting from a contractive policy µ^0 satisfies J_{µ^k} ↓ J*. Moreover, if the set of contractive policies is finite, there exists k̄ ≥ 0 such that µ^k̄ is optimal.
- **Proof ingredients:** Assumption 3.3.1 is verified for S = R⁺(X): (a), (e) "clearly hold"; (b) because a contractive (hence S-regular) policy exists, so J*_S ∈ R⁺(X); (d) from 3.5.6; (c) from 3.5.7; (f) with J′ ≡ 0 (0 ≤ T0 by nonnegativity). Then Prop. 3.3.1.
- **Remarks / ambiguities:** (i) 3.3.1(a) needs J̄ ∈ R⁺(X) (not stated in the book, see above). (ii) (e) uses Prop. 3.3.1(e), whose extra continuity condition holds for finite linear H on R⁺(X). (iii) AM18 Prop. 4 has the same hypotheses; its PI claim is different in form ("starting with any contractive policy µ^0, the sequence {µ^k} generated by the PI algorithm consists of contractive policies, and any limit point of this sequence is a contractive and optimal policy").

### ADP3 Example 3.5.1 — Exponential cost shortest path problem (set-up)   (T1: IM3)
- **Where:** §3.5.2, book pp. 192–193 (PDF pp. 208–209), Fig. 3.5.2. `[R]`
- **Statement:** the deterministic shortest path example of §3.1.1 (single state 1 plus destination t) with the exponential cost of (3.35). Two policies: µ moves 1 → t (length b), µ′ stays at 1 (self-loop, length a). (T_µ J)(1) = exp(b), J_µ(1) = exp(b); (T_{µ′} J)(1) = exp(a) J(1), J_{µ′}(1) = lim_{N→∞} exp(aN). Bellman's equation: J(1) = (TJ)(1) = min{ exp(b), exp(a) J(1) }.
  - (a) a > 0: µ′ is R⁺(X)-irregular (noncontractive) with J_{µ′}(1) = ∞; the assumptions of Prop. 3.5.7 hold; J*(1) = exp(b) is the unique solution of Bellman's equation.
  - (b) a = 0: µ′ is noncontractive with finite cost J_{µ′}(1) = 1; the assumptions of Prop. 3.5.7 are violated; the set of solutions of Bellman's equation within S = R⁺(X) is the interval [0, exp(b)].
  - (c) a < 0: both policies are contractive; assumptions hold; J*(1) = 0 is the unique solution.
- **Remarks / ambiguities:** J̄ ≡ 1 here (multiplicative model). Continued in Example 3.5.2 (case a = 0 under Prop. 3.5.8: Ĵ(1) = exp(b) is the largest fixed point).

### ADP3 Prop. 3.5.8 — Affine monotonic, finite-cost noncontractive policies   (T1: IM3)
- **Where:** §3.5.2, book pp. 193–194 (PDF pp. 209–210), eq. (3.37); proof in Exercise 3.10, book pp. 229–230 (PDF pp. 245–246, exercise read from text only `[T]`).
- **Hypotheses:** Assumptions 3.5.5 and 3.5.6. `[R]`
- **Statement:** with Ĵ(x) = inf_{µ: contractive} J_µ(x), x = 1, …, n  (3.37):
  - (a) The optimal cost function over contractive policies, Ĵ, is the largest solution of Bellman's equation J = TJ within R⁺(X), i.e., Ĵ is a solution that belongs to R⁺(X), and if J′ ∈ R⁺(X) is another solution, we have J′ ≤ Ĵ.
  - (b) We have T^k J → Ĵ for every J ∈ R⁺(X) with J ≥ Ĵ.
  - (c) Let µ be a contractive policy. Then µ is optimal within the class of contractive policies (i.e., J_µ = Ĵ) if and only if T_µ Ĵ = T Ĵ.
  - (d) For every J ∈ R⁺(X) such that J ≤ TJ, we have J ≤ Ĵ.
- **Proof ingredients:** δ-perturbation: add a constant δ > 0 to all components of b_µ; by the "Moreover" part of Prop. 3.5.6 every noncontractive policy then has an infinite component of Σ A^k (b + δe), so Prop. 3.5.7 applies to the perturbed problem; then let δ ↓ 0 (Exercise 3.10(a)–(e)).
- **Remarks / ambiguities:** No rate is claimed in (b) (contrast Prop. 3.5.4(b)). Book Example 3.5.3 (p. 195): exponential blackmailer with H(1, u, J) = u + (1 − u) exp(−u) J, u ∈ [0, 1]; Ĵ(1) = J*(1) = 1/2 but there is no optimal policy and no optimal contractive policy.

### Cross-check: AM18 (arXiv:1608.01393, TAC version) against ADP3 §3.5.2   (T1: IM3)
- **Where:** AM18 pp. 2–11 (pp. 3–11 `[R]`; p. 2, which contains the model and "J̄ ∈ ℜ^n_+", `[T]`).
- **Concordance and differences:**

| AM18 | ADP3 | Difference in hypotheses or statement |
|---|---|---|
| Model, Sec. II | §3.5.2 | AM18: "special vector J̄ ∈ ℜ^n_+". Book: J̄ not specified for the general model. |
| Def. of contractive (Sec. III) | p. 190 | AM18: A_µ^N → 0; book: eigenvalues strictly inside the unit circle. Equivalent. |
| Prop. 1 | text p. 190 | AM18: for contractive µ, J_µ is the unique solution of J = T_µ J within ℜ^n and lim_k (T_µ^k J)(i) = J_µ(i) for every J ∈ ℜ^n. |
| Assumptions 1, 2, 3 | Assumptions 3.5.5, 3.5.6, 3.5.7 | None (verbatim). |
| Prop. 2 (Ass. 1, 2) | — | (a) minimizers form a nonempty compact set for J ∈ ℜ^n_+; (b) T^k J₀ (J₀ ≡ 0) increases to a limit J̃ ∈ ℜ^n_+ with J̃ ≤ J* and J̃ = T J̃. No separate book counterpart (subsumed in Lemmas 3.3.1, 3.3.4). |
| Prop. 3 (Ass. 3) | — (cf. Lemma 3.3.2) | "µ contractive iff J ≥ T_µ J for some J ∈ ℜ^n_+". Not the same statement as book Prop. 3.5.6. |
| Prop. 4 (Ass. 1, 2, 3) | Prop. 3.5.7 | Same hypotheses. AM18 (b): PI policies are contractive and every limit point of {µ^k} is a contractive optimal policy. Book (e): J_{µ^k} ↓ J*, finite termination if finitely many contractive policies; book (c) adds existence of a contractive optimal policy (AM18 derives it in the proof). |
| Prop. 5 | Prop. 3.5.6, second sentence | Same. |
| Prop. 6 (Ass. 1, 2) | Exercise 3.10(a)–(d) | Same content. |
| Prop. 7 (Ass. 1, 2) | Prop. 3.5.8(a)–(c) | Same. |
| Prop. 8 (Ass. 1, 2 **and** existence of a contractive µ̂ with J_µ̂ = Ĵ) | no counterpart in §3.5.2 | Linear rate ‖TJ − Ĵ‖_v ≤ β‖J − Ĵ‖_v ∀ J ≥ Ĵ requires the extra existence hypothesis. |
| Prop. 9 (Ass. 1, 2) | Prop. 3.5.8(d) | AM18 quantifies over "a vector J ∈ ℜ^n" with J ≤ TJ; book over J ∈ R⁺(X). |
| Example 1 | Example 3.5.3 | Same example. |

---

## Part F — Deterministic optimal control and stable policies (IM4, stretch)

### ADP3 §3.5.4 — Linear-quadratic optimal control   (T1: IM4)
- **Where:** §3.5.4, book pp. 205–207 (PDF pp. 221–223). `[R]`
- **Standing assumptions in force:** x_{k+1} = A x_k + B u_k, x_k ∈ ℜ^n, u_k ∈ ℜ^m; J_π(x₀) = lim_{N→∞} Σ_{k=0}^{N−1} ( x_k′ Q x_k + µ_k(x_k)′ R µ_k(x_k) ); Q positive semidefinite symmetric n × n, R positive definite symmetric m × m.
- **Hypotheses:** there exists at least one linear stable policy (µ(x) = Lx with the eigenvalues of A + BL strictly within the unit circle).
- **Statement (no numbered proposition):** abstract format X = ℜ^n, U(x) = ℜ^m, J̄(x) = 0 ∀ x, H(x, u, J) = x′Qx + u′Ru + J(Ax + Bu). S = { J | J(x) = x′Px, P positive semidefinite symmetric }. M̂ = set of linear stable policies; every linear stable policy is S-regular. With forcing function p(x) = ‖x‖², (T_{µ,δ} J)(x) = x′(Q + δI)x + µ(x)′Rµ(x) + J(Ax + Bµ(x)). Claimed: all conditions of Prop. 3.4.1 can be verified; hence J*_S equals the optimal cost Ĵ over the linear stable policies, Ĵ = lim_{δ→0} Ĵ_δ, Ĵ(x) = x′P̂x with P̂ = lim_{δ→0} P*_δ, where Ĵ_δ(x) = x′P*_δ x is the optimal cost of the problem with Q replaced by Q + δI.
- **Proof ingredients:** classical Riccati theory for Q + δI > 0 (quoted from [AnM79], [Ber17a]); S-regularity because (T_µ^k J)(x) and (T_µ^k J̄)(x) differ by x′((A+BL)^k)′P(A+BL)^k x → 0.
- **Remarks / ambiguities:** The verification of conditions (1)–(4) of Prop. 3.4.1 is asserted, not written out. Here Ĵ_δ ∈ S, so the gap noted for Prop. 3.4.1(4) does not arise. Same material as SIAM17 Example 6.1.

### ADP3 Assumption 3.5.9 and Prop. 3.5.13 — Continuous-state deterministic optimal control   (T1: IM4)
- **Where:** §3.5.5, book pp. 207–211 (PDF pp. 223–227), eqs. (3.44)–(3.45). `[R]`
- **Standing assumptions in force:** x_{k+1} = f(x_k, u_k) (3.44), f : X × U ↦ X, u_k ∈ U(x_k); X, U arbitrary sets; cost per stage g(x, u) a real number (either sign); J_π(x₀) = limsup_{N→∞} Σ_{k=0}^{N−1} g(x_k, µ_k(x_k)). A nonempty stopping set X₀ ⊂ X with g(x, u) = 0, x = f(x, u), ∀ x ∈ X₀, u ∈ U(x) (3.45). (T_µ J)(x) = g(x, µ(x)) + J(f(x, µ(x))), declared as T_µ : R(X) ↦ R(X); (TJ)(x) = inf_{u∈U(x)} { g(x, u) + J(f(x, u)) }, T : E(X) ↦ E(X); J̄ ≡ 0. J* is a fixed point of T (deterministic problem; Exercise 3.1).
- **Definitions:** X* = { x ∈ X | J*(x) < ∞ }. A policy µ is *terminating* if starting from any x₀ ∈ X*, the state sequence {x_k} generated using µ reaches X₀ in finite time, i.e. x_k̄ ∈ X₀ for some index k̄. M̂ = set of terminating policies. Ĵ(x) = inf_{µ∈M̂} J_µ(x).
  S = { J ∈ E(X) | J(x) = 0, ∀ x ∈ X₀, J(x) ∈ ℜ, ∀ x ∈ X* }.
- **Hypotheses — Assumption 3.5.9 (Near-Optimal Termination):** For every pair (x, ε) with x ∈ X* and ε > 0, there exists a terminating policy µ [possibly dependent on (x, ε)] that satisfies J_µ(x) ≤ J*(x) + ε.
- **Statement (Prop. 3.5.13):** Let Assumption 3.5.9 hold. Then:
  - (a) J* is the unique solution of the Bellman equation J = TJ within the set of all J ∈ S such that J ≥ J*.
  - (b) We have T^k J → J* for every J ∈ S such that J ≥ J*.
  - (c) If µ* is terminating and T_{µ*} J* = T J*, then µ* is optimal. Conversely, if µ* is terminating and is optimal, then T_{µ*} J* = T J*.
- **Proof ingredients:** stated to follow from Prop. 3.2.1, Exercise 3.1 (J* is a fixed point of T) and Assumption 3.5.9 (Ĵ = J*, hence J*_S = J*), using "every terminating policy is S-regular, i.e. M̂ ⊂ M_S" because (T_µ^k J)(x) = (T_µ^k J̄)(x) = J_µ(x) for µ ∈ M̂, x ∈ X*, and k sufficiently large.
- **Remarks / ambiguities:** (i) The S-regularity argument covers only x ∈ X*; at x ∉ X* the set S places no restriction on J and pointwise convergence T_µ^k J(x) → J_µ(x) = ∞ is not guaranteed. See findings. (ii) SIAM17 eq. (6.10) defines S with the additional clause "J(x) > −∞ ∀ x ∈ X", and writes X_f for X* and 𝒯 for M̂. (iii) T_µ is declared on R(X) but applied to J ∈ S ⊂ E(X). (iv) Book p. 286 refers to this assumption as "Assumption 3.5.10".
- **Supporting statement — ADP3 Exercise 3.1** (book pp. 222–223, PDF pp. 238–239 `[R]`): let Π̂ ⊂ Π satisfy (1) (µ, π) ∈ Π̂ iff µ ∈ M, π ∈ Π̂, where (µ, π) = {µ, µ₀, µ₁, …}; (2) for every π = {µ₀, µ₁, …} ∈ Π̂, J_π = T_{µ₀} J_{π₁} with π₁ = {µ₁, µ₂, …}; (3) inf_{µ∈M, π∈Π̂} T_µ J_π = inf_{µ∈M} T_µ Ĵ, where Ĵ(x) = inf_{π∈Π̂} J_π(x). Then (a) Ĵ is a fixed point of T; in particular if Π̂ = Π, J* is a fixed point of T. (b) (1)–(3) hold with Π̂ = Π for the deterministic mapping H(x, u, J) = g(x, u) + J(f(x, u)) (3.60) — the solution says only "this is evident".

### ADP3 §4.5 — Stable policies: set-up, Def. 4.5.1, Props. 4.5.1–4.5.6   (T1: IM4)
- **Where:** §4.5–4.5.2, book pp. 283–297 (PDF pp. 299–313); pp. 286–297 `[R]`, pp. 283–285 (problem formulation, eqs. (4.45)–(4.49)) `[T]`.
- **Standing assumptions in force (main assumption of the section):** x_{k+1} = f(x_k, u_k) (4.45), f : X × U ↦ X, u_k ∈ U(x_k) ⊂ U; cost per stage nonnegative and possibly extended real-valued: 0 ≤ g(x, u) ≤ ∞, ∀ x ∈ X, u ∈ U(x) (4.46); X contains a destination t, cost-free and absorbing: f(t, u) = t, g(t, u) = 0, ∀ u ∈ U(t). J_π(x₀) = Σ_{k=0}^∞ g(x_k, µ_k(x_k)); J* = inf_{π∈Π} J_π. E⁺(X) = functions J : X ↦ [0, ∞]; 𝒥 = { J ∈ E⁺(X) | J(t) = 0 }. H(x, u, J) = g(x, u) + J(f(x, u)), J̄ ≡ 0; VI: J_{k+1}(x) = inf_{u∈U(x)} { g(x, u) + J_k(f(x, u)) } (4.47). No other assumption (no compactness, no stabilizability).
- **Definitions:**
  - Forcing function: p : X ↦ [0, ∞) with p(t) = 0, p(x) > 0 ∀ x ≠ t.
  - J_{π,p,δ}(x₀) = J_π(x₀) + δ Σ_{k=0}^∞ p(x_k) (4.50); Ĵ_{p,δ}(x) = inf_{π∈Π} J_{π,p,δ}(x).
  - **Def. 4.5.1:** π is *p-stable from x₀* if J_π(x₀) < ∞ and Σ_{k=0}^∞ p(x_k) < ∞ (4.51), equivalently J_{π,p,δ}(x₀) < ∞ ∀ δ > 0. Π_{p,x₀} = set of policies p-stable from x₀. Ĵ_p(x) = inf_{π∈Π_{p,x}} J_π(x) (4.52) (inf ∅ = ∞). π is *p-stable* if π ∈ Π_{p,x} for all x ∈ X such that Π_{p,x} ≠ ∅; Π_p = set of all p-stable policies.
  - p⁺(x) = 0 if x = t, 1 if x ≠ t (4.56); p⁺-stable from x = terminating from x; Π⁺_x, Π⁺, Ĵ⁺(x) = inf_{π∈Π⁺_x} J_π(x); J*(x) ≤ Ĵ_p(x) ≤ Ĵ⁺(x).
  - X̂_p = { x ∈ X | Ĵ_p(x) < ∞ } = { x | Π_{p,x} ≠ ∅ } = { x | Ĵ_{p,δ}(x) < ∞ } ∀ δ > 0.
  - S_p = { J ∈ 𝒥 | J(x_k) → 0 for all sequences {x_k} generated from initial state-policy pairs (π, x₀) with x₀ ∈ X and π ∈ Π_{p,x₀} } (4.59).
  - W_p = { J ∈ S_p | Ĵ_p ≤ J } (4.64); W⁺ = { J ∈ 𝒥 | Ĵ⁺ ≤ J }.
- **Statements:**
  - **Prop. 4.5.1:** for a forcing function p and δ > 0: (a) J_{π,p,δ}(x) = J_π(x) + w_{π,p,δ}(x), ∀ x ∈ X, π ∈ Π_{p,x} (4.57), where lim_{δ↓0} w_{π,p,δ}(x) = 0 for all x ∈ X. (b) lim_{δ↓0} Ĵ_{p,δ}(x) = Ĵ_p(x), ∀ x ∈ X.
  - **Prop. 4.5.2:** for p and δ > 0: for every ε > 0, a policy π that is ε-optimal for the p-δ-perturbed problem is p-ε-optimal (i.e. π ∈ Π_p and J_π(x) ≤ Ĵ_p(x) + ε ∀ x ∈ X), and hence belongs to Π_p.
  - **Prop. 4.5.3:** for p and δ > 0: Ĵ_{p,δ} belongs to S_p and is the unique solution within S_p of
    Ĵ_{p,δ}(x) = inf_{u∈U(x)} { g(x, u) + δ p(x) + Ĵ_{p,δ}(f(x, u)) }, x ∈ X.  (4.60)
    Moreover S_p contains Ĵ_p and all functions J satisfying 0 ≤ J ≤ c Ĵ_{p,δ} for some scalar c > 0.
  - **Prop. 4.5.4 (main):** for a forcing function p: (a) Ĵ_p is the unique solution of Bellman's equation J(x) = inf_{u∈U(x)} { g(x, u) + J(f(x, u)) }, x ∈ X (4.65), within the set W_p. (b) (VI convergence) if {J_k} is generated by VI (4.47) starting with some J₀ ∈ W_p, then J_k → Ĵ_p. (c) (optimality condition) if µ̂ is a p-stable stationary policy and µ̂(x) ∈ arg min_{u∈U(x)} { g(x, u) + Ĵ_p(f(x, u)) }, ∀ x ∈ X (4.66), then µ̂ is optimal over the set of p-stable policies; conversely, if µ̂ is optimal within the set of p-stable policies, then it satisfies (4.66).
  - **Prop. 4.5.5:** with S* = { J ∈ 𝒥 | J(x_k) → 0 for all sequences {x_k} generated from initial state-policy pairs (π, x₀) with J_π(x₀) < ∞ } and W* = { J ∈ S* | J* ≤ J }: J* belongs to S* and is the unique solution of Bellman's equation within S*; moreover T^k J → J* for all J ∈ W*.
  - **Prop. 4.5.6:** (a) Ĵ⁺ is the largest solution of the Bellman equation (4.65) within 𝒥, i.e., Ĵ⁺ is a solution and if J′ ∈ 𝒥 is another solution, then J′ ≤ Ĵ⁺. (b) (VI convergence) if {J_k} is generated by VI (4.47) starting with some J₀ ∈ 𝒥 with J₀ ≥ Ĵ⁺, then J_k → Ĵ⁺. (c) (optimality condition) if µ⁺ is a terminating stationary policy and µ⁺(x) ∈ arg min_{u∈U(x)} { g(x, u) + Ĵ⁺(f(x, u)) }, ∀ x ∈ X (4.69), then µ⁺ is optimal over the set of terminating policies; conversely, if µ⁺ is optimal within the set of terminating policies, then it satisfies (4.69).
- **Proof ingredients:** Prop. 4.5.4 is obtained from Prop. 4.5.3 by letting δ ↓ 0 (two monotone-limit inequalities (4.67), (4.68)) and from Prop. 4.4.2 applied to the S_p-regular collection C_p = { (π, x₀) | π ∈ Π_{p,x₀} } with J*_{C_p} = Ĵ_p. Props. 4.4.4, 4.4.5 (nonnegative-cost theory: Bellman equation for J*, ε-optimal policies) are used and are not transcribed here.
- **Remarks / ambiguities:** (i) S_p-regularity of C_p is asserted ("similar to the analysis of Section 4.4.2, we can prove"). (ii) Prop. 4.5.5's J* statement: "unique solution within S*" and VI from W*. (iii) Regularity here is the policy–state-pair notion of Def. 4.4.1, not Def. 3.2.2.

### ADP3 Prop. 4.5.7, Assumption 4.5.1, Prop. 4.5.8 — PI for stable policies   (T1: IM4)
- **Where:** §4.5.3, book pp. 303–304 (PDF pp. 319–320). `[R]` (eqs. (4.72)–(4.73), on book p. 302, were not viewed; they are the PI evaluation and improvement steps, cf. (4.48)–(4.49) `[T]`.)
- **Prop. 4.5.7 (Convergence of PI):** Assume that J* = Ĵ⁺. Then the sequence {J_{µ^k}} generated by the PI algorithm (4.72), (4.73) satisfies J_{µ^k}(x) ↓ J*(x) for all x ∈ X. (The text implicitly assumes that (4.72) can be solved for J_{µ^k} and that the minimum in (4.73) is attained for each x.)
- **Assumption 4.5.1:** For each δ > 0 there exists at least one p-stable stationary policy µ such that J_{µ,p,δ} ∈ S_p. Moreover, given a p-stable stationary policy µ and a scalar δ > 0, every stationary policy µ̄ such that
  µ̄(x) ∈ arg min_{u∈U(x)} { g(x, u) + J_{µ,p,δ}(f(x, u)) }, ∀ x ∈ X,
  is p-stable, and at least one such policy exists.
- **Perturbed PI (4.75):** {δ_k} positive with δ_k ↓ 0; µ^0 p-stable with J_{µ^0,p,δ_0} ∈ S_p; µ^{k+1}(x) ∈ arg min_{u∈U(x)} { g(x, u) + J_{µ^k,p,δ_k}(f(x, u)) }, x ∈ X.
- **Prop. 4.5.8:** Let Assumption 4.5.1 hold. Then for a sequence of p-stable policies {µ^k} generated by the perturbed PI algorithm (4.75), we have J_{µ^k,p,δ_k} ↓ Ĵ_p and J_{µ^k} → Ĵ_p.
- **Remarks / ambiguities:** Prop. 4.5.7's proof ends by invoking Prop. 4.5.6(a) for a solution J_∞ ∈ 𝒥 with J_∞ ≥ J* = Ĵ⁺.

### Cross-check: SOC18 (arXiv:1712.06659) against ADP3 §4.5   (T1: IM4)
- **Where:** SOC18 pp. 241–244 `[R]` (Props. 3.3, 3.4, 3.5); pp. 232–233 and 249 `[T]` (formulation, Assumption 4.1, Prop. 4.2).
- **Result of comparison:** same standing assumptions (deterministic system, 0 ≤ g ≤ ∞, cost-free absorbing destination t) and same definitions. SOC18 Prop. 3.4 = ADP3 Prop. 4.5.4 (identical statement; SOC18 proves (b) directly, the book via Prop. 4.4.2). SOC18 Prop. 3.5 = ADP3 Prop. 4.5.6, with J⁺ for Ĵ⁺; SOC18 (b) says "starting with some J₀ ≥ J⁺" without "J₀ ∈ 𝒥". SOC18 Prop. 3.3 says S_p contains all J with 0 ≤ J ≤ h(Ĵ_{p,δ}) "for some h : X ↦ X with h(J) → 0 as J → 0" (sic), where the book says 0 ≤ J ≤ c Ĵ_{p,δ} for some scalar c > 0. SOC18 Assumption 4.1 / Prop. 4.2 = ADP3 Assumption 4.5.1 / Prop. 4.5.8 `[T]`.

---

## Part G — SIAM 2017 paper (SC0, SC1) and comparison with the book

### SIAM17 §2 — Model, Assumption 2.1, Definition 2.1   (T1: SC0)
- **Where:** SIAM17 pp. 1696–1697. `[R]`
- **Statement:** X, U sets; U(x) ⊂ U nonempty; M, Π as in the book; H : X × U × E(X) ↦ ℜ ∪ {−∞, ∞}. Assumption 2.1 (monotonicity): if J, J′ ∈ E(X) and J ≤ J′, then H(x, u, J) ≤ H(x, u, J′) ∀ x ∈ X, u ∈ U(x). Definition 2.1: given J̄ ∈ E(X), J_π(x) = limsup_{k→∞} (T_{µ₀} ··· T_{µ_k} J̄)(x) ∀ x ∈ X (2.1); J*(x) = inf_{π∈Π} J_π(x); π* optimal if J_{π*} = J*.
- **Remarks / ambiguities:** No difference from ADP3 Assumption 3.2.1 / Def. 3.2.1. The paper defines "J_k ↓ J" explicitly.

### SIAM17 Def. 3.1, Props. 3.1–3.2 (policy–state pairs) and their book counterparts ADP3 Def. 4.4.1, Props. 4.4.1–4.4.2   (T1: SC0, SC1)
- **Where:** SIAM17 pp. 1698–1699 `[R]`; ADP3 §4.4, book pp. 265–268 (PDF pp. 281–284) `[R]`.
- **Hypotheses:** Assumption 2.1 / 3.2.1.
- **Statement (SIAM17):**
  - Def. 3.1: for a nonempty S ⊂ E(X), a set C of policy–state pairs (π, x), π ∈ Π, x ∈ X, is *S-regular* if J_π(x) = limsup_{k→∞} (T_{µ₀} ··· T_{µ_k} J)(x) ∀ (π, x) ∈ C, J ∈ S. (C and S implicitly nonempty.) J*_C(x) = inf_{ {π | (π,x)∈C} } J_π(x).
  - Prop. 3.1: given S ⊂ E(X) and an S-regular C: (a) for all J ∈ S, liminf_k T^k J ≤ limsup_k T^k J ≤ J*_C. (b) for all J′ ∈ E(X) with J′ ≤ TJ′, and all J ∈ E(X) such that J′ ≤ J ≤ J̃ for some J̃ ∈ S: J′ ≤ liminf_k T^k J ≤ limsup_k T^k J ≤ J*_C.
  - Prop. 3.2: given S ⊂ E(X), C an S-regular set, and J*_C a fixed point of T: J*_C is the only possible fixed point of T within the set of all J ∈ E(X) such that J*_C ≤ J ≤ J̃ for some J̃ ∈ S. Moreover T^k J → J*_C for all J ∈ E(X) such that J*_C ≤ J ≤ J̃ for some J̃ ∈ S.
- **Statement (ADP3):** Def. 4.4.1 as SIAM17 Def. 3.1 (with "nonempty collection C"). Prop. 4.4.1 (Well-Behaved Region Theorem): (a) for all J ∈ E(X) such that J ≤ J̃ for some J̃ ∈ S, limsup_k T^k J ≤ J*_C; (b) as SIAM17 Prop. 3.1(b). W_{S,C} = { J ∈ E(X) | J*_C ≤ J ≤ J̃ for some J̃ ∈ S } (4.30). Prop. 4.4.2: (a) if J′ is a fixed point of T with J′ ≤ J̃ for some J̃ ∈ S, then J′ ≤ J*_C; moreover J*_C is the only possible fixed point of T within W_{S,C}. (b) limsup_k T^k J ≤ J*_C for all J ∈ W_{S,C}, and if J*_C is a fixed point of T, then T^k J → J*_C for all J ∈ W_{S,C}. (c) if W_{S,C} = { J ∈ E(X) | J*_C ≤ J }, then J′ ≤ J*_C for every fixed point J′ of T; in particular, if J*_C is a fixed point of T, it is the largest fixed point of T.
- **Remarks / ambiguities:** The pair-based notion uses limsup and only the value at x; it does *not* require J_π ∈ S, nor a fixed-point property of the policy. Stationary S-regularity (Def. 3.2.2 / SIAM17 Def. 5.1) is stronger: µ is S-regular iff C = {(µ, x) | x ∈ X} is S-regular with a true limit, *and* J_µ ∈ S and J_µ = T_µ J_µ (SIAM17 p. 1708 makes the comparison with "S-regular set" plus the two extra conditions).

### SIAM17 Def. 5.1, eqs. (5.1)–(5.2), Prop. 5.1 — stationary S-regularity and well-behaved region   (T1: SC0, SC1)
- **Where:** SIAM17 pp. 1708–1709. `[R]`
- **Hypotheses (Prop. 5.1):** given a set S ⊂ E(X), assume that J*_S is a fixed point of T.
- **Statement:**
  - Def. 5.1: for a nonempty set S ⊂ E(X), a stationary policy µ is S-regular if J_µ ∈ S, J_µ = T_µ J_µ, and T_µ^k J → J_µ for all J ∈ S.
  - J*_S(x) = inf_{µ∈M_S} J_µ(x) (5.1); M_S-optimal as in the book; M_S may be empty, then J*_S ≡ ∞.
  - W_S = { J ∈ E(X) | J*_S ≤ J ≤ J̃ for some J̃ ∈ S } (5.2).
  - Prop. 5.1: (a) (uniqueness of fixed point) J*_S is the unique fixed point of T within W_S; (b) (VI convergence) T^k J → J*_S for every J ∈ W_S; (c) (optimality condition) if µ* is S-regular, J*_S ∈ S, and T_{µ*} J*_S = T J*_S, then µ* is M_S-optimal; conversely, if µ* is M_S-optimal, then T_{µ*} J*_S = T J*_S.
- **Proof ingredients:** (a), (b) from Prop. 3.2 with C = { (µ, x) | µ ∈ M_S, x ∈ X }, for which J*_C = J*_S; (c) as in the book.
- **Differences from ADP3 Prop. 3.2.1:**
  1. Same set W_S, same single hypothesis (J*_S fixed point of T), same (b) and (c).
  2. Part (a): the book states the stronger and more careful form "if J′ is a fixed point of T and J′ ≤ J̃ for some J̃ ∈ S then J′ ≤ J*_S; in particular, *if W_S is nonempty*, J*_S is the unique fixed point within W_S". The paper states uniqueness within W_S unconditionally (the upper-bound property appears in the paper only as a remark after Prop. 3.1 and in the wording "only possible fixed point" of Prop. 3.2).
  3. The paper's proof goes through the pair-based Prop. 3.2, whose S-regular set C is implicitly nonempty, so the case M_S = ∅ is not covered by the paper's proof; the book's direct proof covers it.

### SIAM17 Prop. 5.2 — Convergence rate of VI   (T1: SC1)
- **Where:** SIAM17 p. 1711, eqs. (5.3)–(5.4). `[R]`
- **Hypotheses:** S = B(X) (bounded w.r.t. ‖·‖_v, v : X ↦ ℜ positive); J*_S is a fixed point of T; there exists an M_S-optimal policy µ* such that T_{µ*} is a contraction with respect to ‖·‖_v with modulus β.
- **Statement:** ‖TJ − J*_S‖_v ≤ β‖J − J*_S‖_v ∀ J ≥ J*_S (5.3), and ‖J − J*_S‖_v ≤ (1/(1 − β)) sup_{x∈X} ( J(x) − (TJ)(x) ) / v(x) ∀ J ≥ J*_S (5.4).
- **Differences from ADP3 Prop. 3.2.2:** same hypotheses. The paper quantifies over all J ≥ J*_S; the book over J ∈ W_S and adds the conclusions J*_S ∈ B(X), W_S ⊂ B(X). With S = B(X), W_S = { J ∈ B(X) | J ≥ J*_S }, so the book's version is the paper's restricted to bounded J (for unbounded J ≥ J*_S the norms in (5.3)–(5.4) are infinite or undefined).

### SIAM17 §5.2–§6 — Concordance with ADP3 §3.2.3–§3.5.5   (T1: SC2, SC3, SC4)
- **Where:** SIAM17 pp. 1712–1725. `[R]`

| SIAM17 | ADP3 | Difference |
|---|---|---|
| eq. (5.5), Prop. 5.3 | eq. (3.13), Prop. 3.2.3 | None in the statement. |
| Def. 5.2, Prop. 5.4 | Def. 3.2.3, Prop. 3.2.4 | None in the statement; the proofs of T J_∞ ≥ J_∞ differ in detail. |
| Def. 5.3, Props. 5.5, 5.6 | Def. 3.2.4, Props. 3.2.5, 3.2.6 | None. (5.6(c) says "a sequence", the book "every sequence".) |
| Prop. 5.7 | Prop. 3.2.9 | None. |
| Prop. 5.8 | Prop. 3.2.7 | None. (λ-PI, Prop. 3.2.8, is not in the paper.) |
| Assumption 6.1 | Assumption 3.3.1 | None (verbatim (a)–(f), S ⊂ R(X)). |
| Prop. 6.1 | Prop. 3.3.1 | None. |
| Lemma 6.1 (no proof) | Lemma 3.3.1 (proved) | — |
| Lemma 6.2 | Lemma 3.3.2 | Paper's proof cites "Proposition 5.5(b)"; 5.5(a) is the relevant part. |
| Lemma 6.3 | Lemma 3.3.3 | None. |
| Lemma 6.4: "Let Assumptions 6.1(d), (e) hold" | Lemma 3.3.4: "Let Assumption 3.3.1(b),(c),(d),(e) hold" | Paper lists fewer hypotheses than its proof uses (the last step uses uniqueness of the fixed point in S, which needs (b), (c)). Paper's proof also prints "≤ J(x)" where "≤ J_∞(x)" is meant. |
| Prop. 6.2: R_b(X) = functions "bounded below, i.e., for some b ∈ ℜ, J(x) ≥ b for all x" | Prop. 3.3.2: R_b(X) = functions with \|J(x)\| ≤ b for some b | Different set S. See findings. |
| Assumption 6.2; S of eq. (6.10) = { J ∈ E(X) \| J(x) = 0 ∀ x ∈ X₀, J(x) ∈ ℜ ∀ x ∈ X_f, J(x) > −∞ ∀ x ∈ X }; Prop. 6.3 | Assumption 3.5.9; S (p. 210) without the clause "J(x) > −∞ ∀ x ∈ X"; Prop. 3.5.13 | Different set S; conclusions (a)–(c) the same ("only fixed point" vs. "unique solution"). |
| Prop. 6.4 (stronger conclusions on Ŝ = functions in S uniformly bounded below, under three extra conditions) | no counterpart located in §3.5.5 | — |
| Prop. 6.5 | Prop. 3.4.1 | (i) Paper's hypothesis (2): for every ε > 0 there exists µ_ε ∈ M̂ with J_{µ_ε,δ} ≤ J*_δ + ε e (one policy, uniform in x). Book: for every x and ε a policy µ_{x,ε} ∈ M̂ with J_{µ_{x,ε},δ}(x) ≤ Ĵ_δ(x) + ε (pointwise; weaker hypothesis). (ii) Paper splits the conclusion: (a) lim_{δ↓0} J*_δ = Ĵ needs only (1)–(3); (b) fixed point and J*_S = Ĵ needs in addition the continuity property (6.12). Book merges all into one statement with four conditions. (iii) Both apply the continuity property, stated for sequences in S, to {J*_{δ_m}}. |
| Example 6.1 | §3.5.4 | Same. |

---

## Candidate assumption findings

Each item: location — what is missing, ambiguous or discrepant — confidence. "Rendered" means the statement in question was read on the rendered page.

1. **ADP3 Prop. 3.5.4(b), book p. 184 (SSP, weak conditions) — "converges linearly" needs an extra hypothesis.** The proof obtains the linear rate from Prop. 3.2.2 "and the existence of an optimal proper policy to be shown in part (c)". Part (c) does not show existence, and the paragraph after the proof (p. 185) says that under the weak SSP conditions an optimal proper policy may fail to exist when the control space is infinite. Prop. 3.2.2 itself, BeY16 Prop. 2.3 `[T]` and AM18 Prop. 8 all carry the hypothesis "there exists a proper (contractive) policy that is optimal within its class"; BeY16 notes it holds when U(x) is finite. Sanity check done by me (not in the book): in the model of book Example 3.4.2 (single state, U = [0,1], TJ = min_{0≤u≤1} { −u + u² + (1−u)J }, Ĵ = J* = −1; Assumptions 3.5.1, 3.5.2, 3.5.4 hold) one gets TJ = J − (1+J)²/4 on [−1, 1], i.e. e_{k+1} = e_k − e_k²/4 for e_k = J_k + 1, which converges like 4/k (numerically k·e_k ≈ 4 for k up to 2·10⁵, and e_{k+1}/e_k → 1), not linearly. **Confidence: high** that the hypothesis is missing (rendered); the counter-check is my own computation and should be re-verified before being relied on. Plain convergence in (b) is unaffected.

2. **ADP3 Prop. 3.4.1, book pp. 172–174 — condition (4) is applied outside its stated scope.** (4) is assumed for sequences {J_m} ⊂ S; the proof applies it to {Ĵ_{δ_m}}, and nothing in the hypotheses places Ĵ_δ in S. The proof therefore silently uses "Ĵ_δ ∈ S for δ along some sequence δ_m ↓ 0" (or (4) for all monotone sequences in E(X)). The same step occurs in SIAM17 Prop. 6.5(b). In the applications (SSP with S = R(X), LQ with quadratic S) Ĵ_δ ∈ S does hold. **Confidence: high** that the proof uses it (rendered); whether the statement can fail without it was not determined.

3. **ADP3 Prop. 3.4.1 — smaller points.** (a) Condition (2) is given in two forms joined by "i.e."; they differ when M̂ = ∅ or Ĵ_δ(x) = −∞; the proof uses the ε-form, and the final step needs some µ′ ∈ M̂. (b) J_{µ,δ} ≥ J_µ and monotonicity of Ĵ_δ in δ (both from p ≥ 0) are used without mention. (c) The proof refers to "part (a)" of a proposition that has no parts, and p. 211 refers to "Prop. 3.4.1(b)" — residue of SIAM17 Prop. 6.5(a)/(b). **Confidence: high** (rendered); low severity.

4. **ADP3 Lemmas 3.3.2 and 3.3.3, book p. 167 — the preamble "S ⊂ R(X)" of Assumption 3.3.1 is used although only lettered parts are cited.** Lemma 3.3.2 cites only 3.3.1(c) but its proof (Prop. 3.2.5(a)) needs J(x) < ∞ on S. Lemma 3.3.3 needs all four conditions of Prop. 3.2.5: (1) from S ⊂ R(X), (2) from 3.3.1(b) plus real-valuedness and X ≠ ∅, (3) from (d), (4) from (c). **Confidence: high** (rendered); bookkeeping, not an error.

5. **SIAM17 Lemma 6.4 vs ADP3 Lemma 3.3.4 — hypothesis list.** Paper: "Assumptions 6.1(d), (e)"; book: "(b), (c), (d), (e)". The proof (identical in both) ends by invoking uniqueness of the fixed point in S, which needs (b), (c), (d). The book's list is the correct one. **Confidence: high** (both rendered).

6. **SIAM17 Prop. 6.2 vs ADP3 Prop. 3.3.2 — different definition of R_b(X).** Paper: functions bounded below. Book: functions bounded above and below. With the paper's definition the proof step "choose r > 0 with J*_S − re ≤ J, which exists since J*_S ∈ R_b(X)" is not justified when J*_S is unbounded above; the book's definition repairs this. **Confidence: high** for the discrepancy (both rendered); medium-high that the paper's version has a gap.

7. **SIAM17 Prop. 5.1(a) vs ADP3 Prop. 3.2.1(a) — nonemptiness of W_S.** The paper asserts "J*_S is the unique fixed point of T within W_S" with no proviso; the book adds "if W_S is nonempty" (W_S = ∅ is possible, e.g. M_S = ∅ with S ⊂ R(X), and then J*_S ∉ W_S). The paper's proof also needs M_S ≠ ∅ implicitly (through the nonempty S-regular set C). **Confidence: high** (both rendered).

8. **SIAM17 Prop. 5.2 vs ADP3 Prop. 3.2.2 — domain of the bounds.** Paper: ∀ J ≥ J*_S; book: ∀ J ∈ W_S, plus J*_S ∈ B(X), W_S ⊂ B(X). In both, "T_µ is a contraction with respect to ‖·‖_v" silently presupposes T_µ : B(X) ↦ B(X). **Confidence: high** (rendered); low severity.

9. **ADP3 Prop. 3.5.6, book p. 191 — the printed proof does not cover "R⁺(X)-regular ⇒ contractive" in general.** It reduces the equivalence to the case of strictly positive b_µ ("it will thus suffice"), which is not a valid reduction when b_µ has zero components. The statement itself holds by a short direct argument (Def. 3.2.2(b) with J = 0 and J = e gives A_µ^k e → 0). No hypothesis is missing; the proof is incomplete. **Confidence: high** for the gap (rendered); the repair is my own argument.

10. **ADP3 §3.5.2 — J̄ is not specified for the general affine monotonic model.** AM18 assumes J̄ ∈ ℜ^n_+ `[T]`. The book uses J̄ ∈ R⁺(X) implicitly: in "A_µ^N J̄ → 0" for contractive µ, and in "parts (a), (e) of Assumption 3.3.1 clearly hold" for S = R⁺(X) (part (a) requires J̄ ∈ S). **Confidence: high** that it is unstated in §3.5.2 and Example 1.2.9 (rendered); the paper's wording is from text extraction.

11. **AM18 vs ADP3 §3.5.2 — hypotheses.** No difference in Assumptions 1–3 vs 3.5.5–3.5.7 (verbatim). Differences are in the conclusions and domains: PI claim (limit points of policies in AM18 Prop. 4(b) vs cost convergence in book Prop. 3.5.7(e)); AM18 Prop. 9 quantifies over J ∈ ℜ^n where the book's Prop. 3.5.8(d) has J ∈ R⁺(X); the linear-rate result AM18 Prop. 8 (with its extra existence hypothesis) has no counterpart in §3.5.2; book Prop. 3.5.6 has no exact counterpart in AM18. **Confidence: high** (rendered).

12. **ADP3 Assumption 3.5.3, book p. 181 — vacuous quantifier.** "For every improper policy µ and function J ∈ R(X), there exists at least one state x ∈ X such that J_µ(x) = ∞": J does not occur in the conclusion. **Confidence: high** (rendered).

13. **ADP3 Example 1.2.6 vs §3.5.1 — two versions of the SSP model and of the "strong SSP conditions".** Ch. 1: U(x) finite, T with min, strong conditions = two items. §3.5.1: U(x) arbitrary, strong conditions = Assumptions 3.5.1, 3.5.2, 3.5.3. Consistent only because finite U(x) makes 3.5.2 automatic. Also: the Ch. 1 definition of ρ_µ prints "x_n ≠ 0" for "x_n ≠ t"; g is not explicitly declared real-valued in Example 1.2.6 or in §3.5.1. **Confidence: high** (rendered).

14. **ADP3 §3.5.1 — results used without proof.** (a) Prop. 3.5.3 (Ĵ real-valued under the strong conditions) is quoted from [BeT91] without proof and is what delivers Assumption 3.3.1(b) in the proof of Prop. 3.5.2. (b) That under Assumption 3.5.4 every improper policy has infinite cost at some state in the δ-perturbed problem — the fact that lets Prop. 3.5.2 be applied to the perturbed problem in Props. 3.5.4 and 3.5.5 — is asserted in one sentence. (c) Prop. 3.5.1 is proved by citation ([BeT89]) and "it can be seen". These are proof obligations for a formalizer, not missing hypotheses. **Confidence: high** that the text gives no proof (rendered).

15. **ADP3 Prop. 3.5.13 / SIAM17 Prop. 6.3 — S-regularity of terminating policies is argued only on X*.** The claim "every terminating policy is S-regular" (Def. 3.2.2 requires T_µ^k J → J_µ at every x ∈ X, for every J ∈ S) is justified only for x ∈ X*. For x ∉ X* one has J_µ(x) = ∞, the trajectory stays outside X*, and S does not constrain J there (book), or constrains it only by J > −∞ (paper); with g of either sign even T_µ^k J̄(x) need not converge. So the claim is not literally established unless X* = X; the proposition's conclusions concern only J ≥ J* (hence J = ∞ off X*) and can be recovered by restricting S to functions equal to ∞ off X*, or by using pair-based regularity (Def. 4.4.1 / Prop. 4.4.2) with C = { (µ, x) | µ ∈ M̂, x ∈ X* }. Also the two sources define S differently, and T_µ is declared on R(X) but applied on S ⊂ E(X). **Confidence: medium** (statements rendered; the analysis is mine and was not checked against a worked example).

16. **ADP3 Prop. 3.3.1(e), book pp. 169–170 — order of the argument.** The proof invokes the fixed-point argument of Prop. 3.2.4 before showing J_∞ ∈ S, but in Prop. 3.3.1(e) the continuity hypothesis is available only for limits in S. Reordering fixes it; no hypothesis is missing. **Confidence: high** (rendered); low severity.

17. **ADP3 Props. 3.2.7 and 3.2.8 — possibly superfluous hypothesis.** The clause "for all µ ∈ M, J_µ = T_µ J_µ" in condition (1) is not used in the printed proof of part (a) (only the attainment clause is), and in part (b) it follows from S-regularity. **Confidence: medium** (rendered; proof read once).

18. **ADP3 Lemma 3.3.1, book pp. 166–167 — wording.** The sequence λ_m(x) ↓ inf must be chosen strictly above the infimum for the level sets to be nonempty before attainment is known. **Confidence: high**; trivial to repair.

19. **Cross-reference slips in ADP3 (no mathematical content):** p. 286 calls the near-optimal termination assumption "Assumption 3.5.10" (it is 3.5.9); p. 185 speaks of "the first variant of the blackmailer Example 3.4.2" (Example 3.4.2 is the third variant with c = 0). **Confidence: high** (rendered).

Items for which **none found**: Assumption 3.2.1; Definitions 3.2.1, 3.2.2, 3.2.3, 3.2.4; Prop. 3.2.1 (the book's version is self-contained, including M_S = ∅); Prop. 3.2.3; Prop. 3.2.4; Prop. 3.2.5; Prop. 3.2.6; Prop. 3.2.9; Lemma 3.3.4; Prop. 3.3.2 (book version); Assumption 3.4.1 / Prop. 3.4.2 (beyond what is inherited from Prop. 3.4.1); Prop. 3.5.7 and Prop. 3.5.8 (beyond item 10); §4.5 Props. 4.5.1–4.5.8 (statements transcribed, proofs only skimmed — UNVERIFIED as to hidden hypotheses).

## Coverage

| Item | Status |
|---|---|
| ADP3 App. A conventions (∞ − ∞, 0·∞, inf ∅) | transcribed from rendered page |
| ADP3 §3.2 model, T, T_µ | transcribed from rendered page |
| ADP3 Assumption 3.2.1 | transcribed from rendered page |
| ADP3 Definition 3.2.1 (J_π, J_µ, J*) | transcribed from rendered page |
| ADP3 Definition 3.2.2 (S-regular) | transcribed from rendered page |
| ADP3 M_S, J*_S, M_S-optimal, W_S (eqs. 3.9, 3.10) | transcribed from rendered page |
| ADP3 Prop. 3.2.1 | transcribed from rendered page |
| ADP3 Prop. 3.2.2 | transcribed from rendered page (definition of ‖·‖_v from App. B not re-read) |
| ADP3 Prop. 3.2.3 | transcribed from rendered page |
| ADP3 Def. 3.2.3, Prop. 3.2.4 | transcribed from rendered page |
| ADP3 Def. 3.2.4, Props. 3.2.5, 3.2.6 | transcribed from rendered page |
| ADP3 Props. 3.2.7, 3.2.8, 3.2.9 (summaries) | transcribed from rendered page |
| ADP3 Assumption 3.3.1 (a)–(f) | transcribed from rendered page |
| ADP3 Prop. 3.3.1 | transcribed from rendered page |
| ADP3 Lemmas 3.3.1–3.3.4 | transcribed from rendered page |
| ADP3 Prop. 3.3.2 | transcribed from rendered page |
| ADP3 §3.4 perturbed problem, Prop. 3.4.1 | transcribed from rendered page |
| ADP3 Assumption 3.4.1, eq. (3.28), Prop. 3.4.2 | transcribed from rendered page |
| ADP3 Example 1.2.6 (SSP model) | transcribed from rendered page |
| ADP3 §3.5.1 SSP model, proper policy | transcribed from rendered page |
| ADP3 Prop. 3.5.1 | transcribed from rendered page |
| ADP3 Assumptions 3.5.1–3.5.4, strong / weak SSP conditions | transcribed from rendered page |
| ADP3 Props. 3.5.2, 3.5.3, 3.5.4, 3.5.5, eq. (3.31) | transcribed from rendered page |
| BeY16 Props. 2.2, 2.3 (used for comparison only) | transcribed from text only |
| ADP3 Examples 1.2.8, 1.2.9 | transcribed from rendered page |
| ADP3 §3.5.2 model, multiplicative / exponential set-up, contractive policy | transcribed from rendered page |
| ADP3 Prop. 3.5.6, Assumptions 3.5.5–3.5.7, Props. 3.5.7, 3.5.8 | transcribed from rendered page |
| ADP3 Example 3.5.1 (and 3.5.2, 3.5.3 in passing) | transcribed from rendered page |
| ADP3 Exercise 3.10 (proof of Prop. 3.5.8) | transcribed from text only |
| ADP3 Prop. B.3 (App. B) | transcribed from rendered page |
| AM18 pp. 3–11 (Props. 1–9, Assumptions 1–3) | transcribed from rendered page |
| AM18 p. 2 (model, J̄ ∈ ℜ^n_+) | transcribed from text only |
| ADP3 §3.5.4 linear-quadratic | transcribed from rendered page |
| ADP3 §3.5.5 Assumption 3.5.9, Prop. 3.5.13 | transcribed from rendered page |
| ADP3 Exercise 3.1 | transcribed from rendered page |
| ADP3 §4.5 formulation, eqs. (4.45)–(4.49) (book pp. 283–285) | transcribed from text only |
| ADP3 Def. 4.5.1, Props. 4.5.1–4.5.6 | transcribed from rendered page |
| ADP3 Prop. 4.5.7, Assumption 4.5.1, Prop. 4.5.8 | transcribed from rendered page (eqs. (4.72)–(4.73) not viewed) |
| ADP3 Def. 4.4.1, Props. 4.4.1, 4.4.2 | transcribed from rendered page |
| ADP3 Props. 4.4.4, 4.4.5 (used by §4.5) | not transcribed (out of the requested scope) |
| SOC18 Props. 3.3, 3.4, 3.5 | transcribed from rendered page |
| SOC18 formulation, Assumption 4.1, Prop. 4.2 | transcribed from text only |
| SIAM17 Assumption 2.1, Def. 2.1 | transcribed from rendered page |
| SIAM17 Def. 3.1, Props. 3.1, 3.2 | transcribed from rendered page |
| SIAM17 Def. 5.1, eqs. (5.1)–(5.2), Props. 5.1, 5.2 | transcribed from rendered page |
| SIAM17 Props. 5.3–5.8, Assumption 6.1, Prop. 6.1, Lemmas 6.1–6.4, Props. 6.2–6.5, Assumption 6.2, Example 6.1 (concordance) | transcribed from rendered page |
| SIAM17 Prop. 3.3 and Section 4 (stochastic optimal control applications) | not transcribed (not requested) |
| `Stable_SSP_Proper_Policies.pdf` (arXiv:1711.10129, infinite-state SSP, book §4.6) | not used (outside the requested targets) |
| Linear-quadratic "regions of convergence" theorem as a numbered proposition in Ch. 3 | not found (§3.5.4 has no numbered proposition; the numbered results are Prop. 3.5.13 and Props. 4.5.4–4.5.8) |
