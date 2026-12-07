# Zeros of GKP sequences of polynomials (`arXiv:2607.06578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonio J. Durán, Mario Pérez, and Juan L. Varona,
*Zeros of GKP sequences of polynomials* (`arXiv:2607.06578v1`, `math.GM`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Source Clarifications and Formalization notes (`arXiv:2607.06578v1`)

All citations below refer to the compiled LaTeX source `GKP-pol-para-arxiv.tex` of
Antonio J. Durán, Mario Pérez, and Juan L. Varona, *Zeros of GKP sequences of polynomials*,
`arXiv:2607.06578v1`.

---

### 1. Section 2.1: Sign of `T_n(x) = -i^n P_n(ix)` at `n = 0`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 2.1, lines 307–316.
* **Statement in `arXiv:2607.06578v1`**: Defining the tangent polynomials by `P_0 = 1` and
  `\frac{d^n}{dx^n}\tan(x) = P_{n+1}(\tan x)`, the source introduces
  `T_n(x) = -i^n P_n(ix)` together with `T_0 = 1`, `T_1(x) = x`, and
  `T_{n+1}(x) = (1 - x^2) T_n'(x)` for `n \ge 1`.
* **Note**: At `n = 0`, evaluating `-i^0 P_0(ix)` yields `-1 \ne 1 = T_0(x)`, while the
  complex-substitution formula `T_n(x) = -i^n P_n(ix)` holds for every `n \ge 1`.
* **Lean verification**:
  * Counterexample: `tangentPoly_zero_sign_counterexample` in [`Examples.lean`](Papers/arxiv_2607_06578/Examples.lean).
  * Positive theorem for `n \ge 1`: `tanhDerivPoly_eq_tangentPoly_complex` in
    [`Examples.lean`](Papers/arxiv_2607_06578/Examples.lean).

---

### 2. Section 4 (composition expansion of `\Omega(c, d)\Omega(a, b)`): Missing exponent in `(1 - x^2)^2 p''(x)`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 4, composition expansion of `\Omega(c, d)\Omega(a, b)`, line 634.
* **Statement in `arXiv:2607.06578v1`**: The displayed expansion of
  `\Omega(c, d)\Omega(a, b) p(x)` includes the second-derivative term `(1 - x^2) p''(x)`.
* **Note**: Expanding `(1 - x^2)\big((1 - x^2)p'(x) + (a + bx)p(x)\big)' + \dots` yields
  `(1 - x^2)^2 p''(x)` rather than `(1 - x^2) p''(x)`. For `a = b = c = d = 0` and `p(x) = x^2`,
  evaluating `\Omega(0,0)\Omega(0,0)p` at `x = 2` gives `66`, whereas the printed expression with
  `(1 - x^2)p''(x)` gives `42`.
* **Lean verification**:
  * Counterexample: `eqref_Omegacdab_counterexample` in
    [`OperatorSymmetry.lean`](Papers/arxiv_2607_06578/OperatorSymmetry.lean).
  * Amended identity: `gkpStepOp_comp_gkpStepOp` in
    [`OperatorSymmetry.lean`](Papers/arxiv_2607_06578/OperatorSymmetry.lean).

---

### 3. Section 4, Lemma 4.5: Non-vanishing of `\gamma_K`, `u \notin \mathbb{N}`, and initial segment for `K \ge 2`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 4, Lemma 4.5, lines 821–833.
* **Statement in `arXiv:2607.06578v1`**: For real numbers `u, v`, `K \in \mathbb{N}`, and sequences
  `\phi, \psi`, the source states equivalence between:
  1. `\psi_i = u` for `i \ge 1` and `\phi_i = v` for `i \ge K + 1`; and
  2. There exist real numbers `\gamma_0, \dots, \gamma_K` with `\gamma_0 = 1` and `\gamma_K \ne 0`
     such that `s_n^{\phi,\psi}(x) = \sum_{j=0}^K \gamma_j s_{n-j}^{v,u}(x)` for `n \ge K` and
     `P(x) = \sum_{j=0}^K \gamma_j x^{K-j}` has only real zeros.
* **Note**:
  1. *(Forward direction)* Because `\gamma_K = \prod_{i=1}^K (\phi_i - v)`, the condition
     `\gamma_K \ne 0` holds if and only if `\phi_i \ne v` for every `1 \le i \le K`. For example,
     taking `K = 1`, `v = 0`, `u = -2`, and constant sequences `\phi_i = 0`, `\psi_i = -2` gives
     `s_n^{0,-2} = 1 \cdot s_n^{0,-2} + 0 \cdot s_{n-1}^{0,-2}` (`\gamma_1 = 0`), so no choice of
     `\gamma` with `\gamma_0 = 1` and `\gamma_1 \ne 0` satisfies the identity at `n = 1`.
  2. *(Converse direction for `K \ge 2`)* The linear-combination relation is asserted only for
     `n \ge K`, which constrains the single polynomial `s_K^{\phi,\psi}` (and hence the recurrence
     for `n \ge K + 1` once `\phi_i = v` and `\psi_i = u` for `i \ge K + 1`), but does not uniquely
     determine the initial parameters `(\phi_1, \dots, \phi_K)` and `(\psi_1, \dots, \psi_K)` when
     `K \ge 2`. For example, for `K = 2`, `v = 0`, `u = -2`, the sequences `\phi = (-2, 1, 0, \dots)`
     and `\psi = (2, 4, -2, \dots)` yield the exact same polynomial `s_2^{\phi,\psi} = s_2^{(1,2,0,\dots),-2}`
     and satisfy the linear-combination identity for all `n \ge 2` with `\gamma = (1, 3, 2)`
     (`P(x) = (x+1)(x+2)`), even though `\psi_1 = 2 \ne -2` and `\psi_2 = 4 \ne -2`. Moreover,
     when `\psi_1, \dots, \psi_K` are not fixed to `u` (`K \ge 2`), Definition 1.2 (`\psi_i \ne i - 1`)
     on `i \ge K + 1` alone only excludes integer values `u \ge K`, so the converse identification
     of `\psi_i = u` on `i \ge K + 1` also requires `u \notin \mathbb{N}` (which is automatic
     whenever `\psi_i = u` holds for all `i \ge 1`).
* **Lean verification**:
  * Counterexamples: `lemma_4_5_counterexample` and `lemma_4_5_converse_counterexample` in
    [`EventuallyConstantParams.lean`](Papers/arxiv_2607_06578/EventuallyConstantParams.lean).
  * Amended statements: `gkpSeq_linear_comb_of_eventually_const` (forward direction without
    `\gamma_K \ne 0`), `gkpSeq_eventually_const_iff_linear_comb` (exact equivalence when `u \notin \mathbb{N}`),
    `gkpSeq_eventually_const_iff_linear_comb_repaired` (exact equivalence with `\gamma_K \ne 0` via
    `\forall i \in \mathrm{Icc}\ 1\ K,\ \phi'_i \ne v`), and
    `gkpSeq_const_psi_eventually_const_iff_linear_comb` (converse under constant `\psi_i = u` and
    `u \notin \mathbb{N}`) in [`EventuallyConstantParams.lean`](Papers/arxiv_2607_06578/EventuallyConstantParams.lean).

---

### 4. Section 6, Remark 6.1: Reduction to `v = 0`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 6, Remark 6.1 (`v = 0` reduction),
  lines 1062–1076.
* **Statement in `arXiv:2607.06578v1`**: The source writes
  `q_n^{\phi, v, u}(x) = q_n^{\phi + v, 0, u}(x) = s_n^{\phi + v, u}(2x + 1)` and states that
  `q_n^{\phi, v, u}` is the `v = 0` case associated to `P(x + v)`.
* **Note**: While `q_n^{\phi, v, u}(x) = s_n^{\phi + v, u}(2x + 1)` holds for all `v, u` and
  `n \ge K`, replacing `(v, \phi)` by `(0, \phi + v)` in `q_n^{\phi, v, u}` is not valid for
  `v \ne 0` and `n \ge 2`: `q_n^{\phi + v, 0, u}(x)` expands in `s_{n-j}^{0, u}(2x + 1)` rather than
  `s_{n-j}^{v, u}(2x + 1)`, so shifting `P(x) \mapsto P(x + v)` also shifts the step-operator
  parameters `(u + v)` to `u`. For example, at `v = 1`, `u = -2`, `K = 1`, `P(x) = x`
  (`\phi = (0, 0, \dots)`), and `n = 2`,
  `q_2^{(0), 1, -2}(x) = 24x^2 + 16x + 1 \ne 24x^2 + 20x + 2 = q_2^{(1), 0, -2}(x)`.
* **Lean verification**:
  * Counterexample: `remark_6_1_phexz_counterexample` in
    [`LinearCombinationsOperators.lean`](Papers/arxiv_2607_06578/LinearCombinationsOperators.lean).
  * Valid identity: `gkpLinComb_eq_comp_gkpSeq_add_const` (`q_n^{\phi, v, u}(x) = s_n^{\phi + v, u}(2x + 1)`)
    in [`LinearCombinationsOperators.lean`](Papers/arxiv_2607_06578/LinearCombinationsOperators.lean).

---

### 5. Section 1 & Section 6, Theorem 1.3, Theorem 6.2, and Corollary 6.3: `l = 0`, `-u + v + 2l`, and `N^-`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 1 (Theorem 1.3 and its non-vanishing
  condition), lines 212–244; Section 6.1 (the non-vanishing condition, Theorem 6.2, and
  Corollary 6.3), lines 1097–1108, 1120–1136, and 1212–1216.
* **Statement in `arXiv:2607.06578v1`**: The source writes
  `P(u + v - 2l), P(-u - v + 2l) \ne 0` for `l \in \mathbb{N}` (meaning `l \ge 1` under the paper's
  `\mathbb{N}` convention, cf. lines 456, 739, 1373, 1426), and defines
  `N^- = |\{l \ge 0 : P(-u - v + 2l) P(-u - v + 2l + 2) < 0\}|`.
* **Discrepancies**:
  1. *(Omission of `l = 0`)* If `P(u + v) = 0` (or `P(-u + v) = 0`), then `q_n^{v, u}(0) = 0`
     (respectively `q_n^{v, u}(-1) = 0`) for every `n \ge K`, so the three open intervals
     `(-\infty, -1)`, `(-1, 0)`, and `(0, +\infty)` together contain strictly fewer than `n` zeros.
     For `v = 0`, `u = -2`, `K = 1`, `P(x) = x + 2`, the non-vanishing condition holds for every `l \ge 1`,
     yet `q_n^{0, -2}(0) = 0` for all `n \ge 1`.
  2. *(Sign `-u - v + 2l` vs `-u + v + 2l` in non-vanishing)* By the reflection identity
     `q_n^{\phi, v, u}(x) = (-1)^n q_n^{-\phi, -v, u}(-1 - x)`, sending
     `(v, \theta_i) \mapsto (-v, -\theta_i)` replaces `P(x)` by `\tilde{P}(x) = (-1)^K P(-x)` and
     evaluates `\tilde{P}(u - v - 2l) = (-1)^K P(-u + v + 2l)`. For `v = 1/2`, `u = -2`, `K = 1`,
     `P(x) = x - 5/2`, both `P(u + v - 2l) \ne 0` and `P(-u - v + 2l) \ne 0` hold for every
     `l \ge 0`, yet `P(-u + v + 2\cdot 0) = 0` and `q_n^{1/2, -2}(-1) = 0` for all `n \ge 1`.
  3. *(Evaluation point in `N^-`)* For the same reflection reason, the zero count in
     `(-\infty, -1)` is `negFlipCount (-v) u P = |\{l \ge 0 : P(-u + v + 2l) P(-u + v + 2l + 2) < 0\}|`,
     which agrees with `P(-u - v + 2l)` when `v = 0`. For `v = 1`, `u = -2`, `K = 2`,
     `P(x) = (x - 2)(x + 9/2)`, all hypotheses hold yet `q_n^{1, -2}` has `0` zeros in
     `(-\infty, -1)` while `negFlipCount 1 (-2) P = 1`.
* **Lean verification**:
  * Counterexamples: `eqref_conci_l_zero_counterexample`, `theorem_1_3_conci_sign_counterexample`,
    and `theorem_1_3_negFlipCount_counterexample` in
    [`LinearCombinationsMain.lean`](Papers/arxiv_2607_06578/LinearCombinationsMain.lean).
  * Amended statements: formalized with `\forall l : \mathbb{N},\ P(u + v - 2l) \ne 0 \land P(-u + v + 2l) \ne 0`
    and `negFlipCount (-v) u P` in [`LinearCombinationsAsymptotics.lean`](Papers/arxiv_2607_06578/LinearCombinationsAsymptotics.lean)
    and [`LinearCombinationsMain.lean`](Papers/arxiv_2607_06578/LinearCombinationsMain.lean).

---

### 6. Section 6.2, Conjecture: Evaluation sign in `P(\pm(u + v - 2l)) \ne 0`

* **Source location**: `GKP-pol-para-arxiv.tex`, Section 6.2, Conjecture, lines 1382–1384.
* **Statement in `arXiv:2607.06578v1`**: The source conjectures that if `|v| + u < 0` and
  `P(\pm(u + v - 2l)) \ne 0` for `l \in \mathbb{N}`, then for sufficiently large `n` all zeros
  of `q_n^{u, v}` (for `q_n^{v, u}`) are real.
* **Note**: For `v \ne 0`, `-(u + v - 2l) = -u - v + 2l` differs from `-u + v + 2l`, so the
  printed condition does not rule out a double root of `P` at `-u + v + 2l`. Taking `v = 1/2`,
  `u = -2`, `K = 2`, and `P(x) = (x - 9/2)^2`, we have `P(\pm(u + v - 2l)) \ne 0` and
  `P(-u - v + 2l) \ne 0` for every `l \ge 0`, yet the reflection identity maps `q_n^{1/2, -2}`
  to `q_n^{-1/2, -2}` with double-root polynomial `(x + 9/2)^2 = (x - (u - v - 2))^2`, which by
  Lemma 6.4 has two strictly non-real complex zeros for every `n \ge 2`.
* **Lean verification**:
  * Counterexample: `gkpLinCombConjecture_printed_sign_counterexample` in
    [`DoubleRootNonRealZeros.lean`](Papers/arxiv_2607_06578/DoubleRootNonRealZeros.lean).
  * Repaired conjecture statement: `GkpLinCombConjecture` in
    [`DoubleRootNonRealZeros.lean`](Papers/arxiv_2607_06578/DoubleRootNonRealZeros.lean).

## Source & Attribution

* **Title**: *Zeros of GKP sequences of polynomials*
* **Authors**: Antonio J. Durán, Mario Pérez, Juan L. Varona
* **Source**: [arXiv:2607.06578](https://arxiv.org/abs/2607.06578) (`arXiv:2607.06578v1`, submitted 2 July 2026, updated 9 July 2026)
* **Copyright**: Copyright © 2026 Antonio J. Durán, Mario Pérez, Juan L. Varona
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of warranties**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license.
* **Modification / adaptation notice**: The Lean 4 modules in `Papers/arxiv-2607.06578/` and `Papers/arxiv-2607.06578.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
* **Non-endorsement**: No endorsement of this formalization by the original authors is implied.

## Scope

All declarations in `Papers.arxiv_2607_06578` are proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external
megatheorems, and zero `sorry`s.

* **Covered results**: Every formalizable definition, theorem, lemma, corollary, and remark in
  Sections 1–7 of `arXiv:2607.06578v1`, including Theorems 1.1–1.3, Remark 2.1, Section 2
  polynomial and analytic identities (Sections 2.1–2.3), Lemmas 3.1–3.4, Section 4
  commutativity and permutation symmetry characterizations, Lemma 4.1, Theorem 4.2, Corollaries
  4.3–4.4, Lemma 4.5, Lemma 5.1, Theorem 5.2, Section 5 generating function PDE
  and local Maclaurin power-series expansion (`hasSum_gkpGenFun`), Lemma 6.1, Remark 6.1,
  Theorem 6.2, Corollary 6.3, Lemma 6.4, and Appendix Lemmas
  7.1–7.3 and Remarks 7.1–7.4.
* **Open conjecture**: The unproved Section 6.2 Conjecture (`GKP-pol-para-arxiv.tex`, lines
  1382–1384) is defined as a named `Prop` predicate `GkpLinCombConjecture` (together with
  `gkpLinCombConjecture_printed_sign_counterexample` refuting the printed `P(\pm(u + v - 2l))`
  condition).
* **Remark 7.3 scope**: For Remark 7.3 (`F > 0`), interlacing of consecutive polynomials `P_n` and
  `P_{n-1}` is formalized on every finite leading prefix `1..m` on which `G` is monotone
  (`eventually_asympPoly_first_zeros_interlace_of_{decreasing,increasing}`).
* **Source clarifications & formalization notes**: Six discrepancies in `arXiv:2607.06578v1` (the `n = 0` sign
  of `T_n = -i^n P_n(ix)`, the missing exponent in the `\Omega(c, d)\Omega(a, b)` expansion, Lemma 4.5 non-vanishing
  and initial-segment conditions, Remark 6.1's `v = 0` reduction, Theorem 1.3's non-vanishing condition and `N^-`,
  and the Section 6.2 Conjecture sign) are documented with compiling Lean counterexamples and
  amended formulations in [Formalization Notes](#formalization-notes).

## Section-to-Module Correspondence

| Source Section (`GKP-pol-para-arxiv.tex`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1–1.2 and coefficient recurrences), Section 2 (Remark 2.1, endpoint values, and `±1` factorization), Section 3 (Definition 3.1) | [`Defs.lean`](Papers/arxiv_2607_06578/Defs.lean) | `gkpPoly`, `gkpSeq`, degree and leading-coefficient formulas, coefficient recurrences, affine normalization, endpoint evaluations, `Interlaces`, `AllRealSimpleZeros`, `nthAscZero`, `rightmostZero` |
| Section 2 (Sections 2.1–2.3) | [`Examples.lean`](Papers/arxiv_2607_06578/Examples.lean) | Tangent/secant derivative identities, hyperbolic `T_n`/`R_n` (`tangentPoly_zero_sign_counterexample`), Eulerian recurrence & `\zeta(-n)`, Fubini (`Polynomial.fubini`), Jacobi (`Polynomial.jacobiPoly`) |
| Section 3 (Lemmas 3.1–3.4), Theorem 1.1 | [`ZerosAndInterlacing.lean`](Papers/arxiv_2607_06578/ZerosAndInterlacing.lean) | Step operator `\Omega(a,b)` (`gkpStepOp`), boundary values at `\pm 1`, multiplicity parity, real simplicity in `(-1, 1)` and interlacing of `s_{n+1}^{\phi,\psi}` and `s_n^{\phi,\psi}` |
| Section 4 (composition expansion & permutation symmetry) | [`OperatorSymmetry.lean`](Papers/arxiv_2607_06578/OperatorSymmetry.lean) | Two-step operator composition (`eqref_Omegacdab_counterexample`), commutation criteria, full-sequence converse permutation symmetry (`gkpSeq_const_psi_of_perm_{phi,psi,both}`) |
| Section 4 (Lemma 4.1, Theorem 4.2, Corollaries 4.3–4.4) | [`SymmetricDependence.lean`](Papers/arxiv_2607_06578/SymmetricDependence.lean) | `\Phi_i^n` expansion, deletion recurrence, parameter monotonicity `\zeta_k(\phi) \le \zeta_k(\rho)`, lower bound `n - N` on zeros in `(-1, 1)` |
| Section 4 (binomial identity, Lemma 4.5) | [`EventuallyConstantParams.lean`](Papers/arxiv_2607_06578/EventuallyConstantParams.lean) | Binomial identity for `s_n^{v,u}`, forward linear combination for eventually constant `\phi`, counterexamples and sharp repaired equivalences for Lemma 4.5 |
| Section 7 (Appendix: Lemmas 7.1–7.3) | [`LogConcaveTruncated.lean`](Papers/arxiv_2607_06578/LogConcaveTruncated.lean) | Unimodality & geometric decay for log-concave sequences, localization intervals `I_{m,n}, I'_{m,n}, J_{m,n}` (`sSup < sInf`), root isolation and uniform lower bounds for truncated polynomials |
| Section 5 (Theorem 5.2) & Section 7 (Remarks 7.1–7.4) | [`LogConcaveAsymptotics.lean`](Papers/arxiv_2607_06578/LogConcaveAsymptotics.lean) | Asymptotic zero formula `\zeta_{n,m} \sim -\frac{F(m-1)}{F(m)}(G(m-1)/G(m))^{n-K}`, Remark 7.1 ratio/lower-bound variant, Remark 7.2 tail log-concavity, Remark 7.3 finite-prefix interlacing, Remark 7.4 `C^n` growth bound |
| Section 5 (Lemma 5.1, reflection symmetry, Theorem 1.2) | [`ConstantParameters.lean`](Papers/arxiv_2607_06578/ConstantParameters.lean) | Stirling bounds and coefficient asymptotics for `s_n^{v,u}(2x+1)`, reflection symmetry, rightmost and leftmost zero asymptotics |
| Section 5 (generating function & PDE) | [`GeneratingFunction.lean`](Papers/arxiv_2607_06578/GeneratingFunction.lean) | Generating function `(\cosh z + x \sinh z)^u e^{vz}`, governing PDE, iterated `z`-derivatives, and local convergent Maclaurin series `hasSum_gkpGenFun` |
| Section 6 & 6.1 (Lemma 6.1, Remark 6.1, reflection symmetry) | [`LinearCombinationsOperators.lean`](Papers/arxiv_2607_06578/LinearCombinationsOperators.lean) | Shifted step operator `\tilde{\Lambda}_{v,u}`, regional zero-increasing and interlacing, Remark 6.1 reduction & `remark_6_1_phexz_counterexample`, reflection symmetry, flip sets `\mathcal{H}^+, \mathcal{H}^-`, `\tau_j(n)` bounds |
| Section 6.1 (Coefficient bounds & Descartes sign variations) | [`LinearCombinationsCoeffBounds.lean`](Papers/arxiv_2607_06578/LinearCombinationsCoeffBounds.lean) | Eventual equality `(gkpLinComb v u \gamma K n).signVariations = posFlipCount v u P` and eventual log-concavity of `linCombF` |
| Section 6.1 (Theorem 6.2, Corollary 6.3) | [`LinearCombinationsAsymptotics.lean`](Papers/arxiv_2607_06578/LinearCombinationsAsymptotics.lean) | Exact count `N^+` of positive simple zeros, asymptotics for positive and negative zeros, counts and regional interlacing for general `|v| + u < 0` |
| Section 6.2 (Lemma 6.4 & Section 6.2 Conjecture) | [`DoubleRootNonRealZeros.lean`](Papers/arxiv_2607_06578/DoubleRootNonRealZeros.lean) | Newton's real-root inequality, `P(x) = (x - u - v + 2l)^2` has two strictly non-real zeros for all `n \ge 2`, `GkpLinCombConjecture`, `gkpLinCombConjecture_printed_sign_counterexample` |
| Section 6.2 (Theorem 1.3, Part (1) & inductive helpers) | [`LinearCombinationsZeros.lean`](Papers/arxiv_2607_06578/LinearCombinationsZeros.lean) | Reality, simplicity, localization in `(-1, 0)`, and interlacing when all roots of `P` lie in `(v+u, v-u)`, plus IVT/interlacing sign helpers |
| Section 6.2 (Theorem 1.3, Part (2)) | [`LinearCombinationsMain.lean`](Papers/arxiv_2607_06578/LinearCombinationsMain.lean) | Induction on `K` and full regional localization/interlacing; `theorem_1_3_negFlipCount_counterexample`, `eqref_conci_l_zero_counterexample`, `theorem_1_3_conci_sign_counterexample` |
