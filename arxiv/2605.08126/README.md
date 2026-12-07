# Formalization of `arXiv:2605.08126`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record statement discrepancies observed in the compiled source
`main.tex` (`arXiv:2605.08126`), together with formalized
counterexamples and amended statements under standard Lean axioms.

### 1. Weight-zero Rota–Baxter idempotents with two-sided ideal image (Remark 2.6)

- **Source location**: `main.tex`, lines 374–376 and 404–406 (Remark 2.6).
- **Note**: Remark 2.6 states that if $P^2 = P$ is an idempotent whose image $P(\mathcal{A})$
  is a two-sided ideal of $\mathcal{A}$ satisfying $P(\mathcal{A}) \cdot (I - P)(\mathcal{A})
  \subset \ker P$, then $P$ is a Rota–Baxter operator of weight $0$. However, for any nonzero
  unital algebra (in particular $\mathcal{A} = M_n(\mathbb{C})$ with $n \ge 1$), the identity map
  $P = \mathrm{id}_{\mathcal{A}}$ satisfies $P^2 = P$, $\mathrm{im}(P) = \mathcal{A}$ is a
  two-sided ideal, and $(I - P)(\mathcal{A}) = \{0\}$ so $P(\mathcal{A}) \cdot (I - P)(\mathcal{A})
  = \{0\} \subset \ker P$, yet $P(1) P(1) = 1 \neq 2 = P(1 \cdot P(1)) + P(P(1) \cdot 1)$.
- **Formalized counterexample**: `Papers.arxiv_2605_08126.not_isRotaBaxterOperator_zero_id_matrix`
  in `Papers/arxiv_2605_08126/Classification.lean`.
- **Formalization**: Over a commutative ring without additive $2$-torsion (e.g. $\mathbb{C}$), an
  idempotent $P$ whose image is a left ideal (in particular, a two-sided ideal) or which
  satisfies $P(\mathcal{A}) \cdot \ker P \subset \ker P$ and
  $\ker P \cdot P(\mathcal{A}) \subset \ker P$ is a weight-$0$ Rota–Baxter operator if and only
  if $P(\mathcal{A}) \cdot P(\mathcal{A}) = \{0\}$ (and in a unital $\mathbb{C}$-algebra with
  left-ideal image, if and only if $P = 0$; see `isRotaBaxterOperator_zero_of_idempotent_mul_ker_iff`
  and `isRotaBaxterOperator_zero_of_idempotent_leftIdeal_unital_iff`). By contrast, an idempotent
  whose range and kernel are both subalgebras is a Rota–Baxter operator of weight $-1$.

### 2. Spectral operator norm of $P_+$ on $M_2(\mathbb{C})$ (Example 3.5(b))

- **Source location**: `main.tex`, lines 770–773 (Example 3.5(b)).
- **Note**: Example 3.5(b) asserts that for $n = 2$, the estimate $\|P_+\|_F = 1$ together
  with $\|X\|_{\mathrm{op}} \le \|X\|_F \le \sqrt{n}\|X\|_{\mathrm{op}}$ implies
  $\|P_+\|_{\mathrm{op}} \le 1$, and hence $\|P_+\|_{\mathrm{op}} = 1$. In fact, the norm
  comparison gives $\|P_+(X)\|_{\mathrm{op}} \le \|P_+(X)\|_F \le \|X\|_F \le
  \sqrt{n}\|X\|_{\mathrm{op}}$, yielding $\|P_+\|_{\mathrm{op}} \le \sqrt{n}$ rather than $1$.
  For the real orthogonal (hence unitary) matrix
  $X = \begin{bmatrix} 3/5 & 4/5 \\ 4/5 & -3/5 \end{bmatrix} \in M_2(\mathbb{C})$, we have
  $\|X\|_{\mathrm{op}} = 1$, while $P_+(X) = \begin{bmatrix} 3/5 & 4/5 \\ 0 & -3/5 \end{bmatrix}$
  has $\|P_+(X)\|_{\mathrm{op}} > 27/25 > 1$ (exact value $\sqrt{(17 + \sqrt{145})/25} \approx
  1.0778 > 1$), so $\|P_+\|_{\mathrm{op}} > 1$ already at $n = 2$.
- **Formalized counterexample**: `Papers.arxiv_2605_08126.erratum2UnitaryWitness_unitary_and_norm`
  and `Papers.arxiv_2605_08126.one_lt_l2_opNorm_upperTriMatrixProj_fin_two` in
  `Papers/arxiv_2605_08126/Classification.lean`.
- **Formalization**: For every $n \ge 1$, the spectral operator norm of $P_+$ on $M_n(\mathbb{C})$
  satisfies $1 \le \|P_+\|_{\mathrm{op}} \le \sqrt{n}$
  (`l2_opNorm_upperTriMatrixProj_bounds`), while its Frobenius operator norm equals $1$
  (`frobenius_opNorm_upperTriMatrixProj`).

### 3. Frobenius orthogonality of $\mathcal{A}_+$ and $\mathcal{A}_-$ for $n \ge 3$ (Example 3.5(b) and Remark 3.9)

- **Source location**: `main.tex`, lines 773–777 (Example 3.5(b)) and lines 791–796
  (Remark 3.9).
- **Note**: Example 3.5(b) and Remark 3.9 assert that for $n \ge 3$, the subspaces
  $\mathcal{A}_+$ (upper triangular matrices) and $\mathcal{A}_-$ (strictly lower triangular
  matrices) are no longer orthogonal in the Frobenius inner product $\langle X, Y \rangle_F =
  \mathrm{tr}(Y^* X)$. In fact, the entry supports $\{(i, j) : i \le j\}$ and
  $\{(i, j) : j < i\}$ are disjoint for every $n$, so $\langle A, B \rangle_F =
  \sum_{i, j} \overline{A_{ij}} B_{ij} = 0$ identically for all $A \in \mathcal{A}_+$,
  $B \in \mathcal{A}_-$, and all $n \ge 1$. Consequently, $P_+$ is the Frobenius-orthogonal
  projection onto $\mathcal{A}_+$ with Frobenius operator norm $\|P_+\|_F = 1$ for every $n \ge 1$.
- **Formalized counterexample & repair**:
  `Papers.arxiv_2605_08126.frobenius_inner_upperTri_strictLower_eq_zero`,
  `Papers.arxiv_2605_08126.frobenius_inner_upperTri_strictLower_fin_three`, and
  `Papers.arxiv_2605_08126.frobenius_opNorm_upperTriMatrixProj` in
  `Papers/arxiv_2605_08126/Classification.lean`.

### 4. Uniform state-bound inequality during the reaching phase (Remark 4.3)

- **Source location**: `main.tex`, lines 904–921 (Remark 4.3, Eq. (4.5)).
- **Note**: Remark 4.3 claims that condition Eq. (4.5),
  $r_0 \ge (\|A_{d,P}\|_{\mathrm{op}} r_{d,0} + \rho_{\max}\|B_P\|_{\mathrm{op}} +
  \delta_{\max}\|D\|_{\mathrm{op}}) / (1 - \|A_P - B_P K\|_{\mathrm{op}})$, implies
  $\|x(k)\|_2 \le r_0$ for all $k \ge 0$ along closed-loop trajectories Eq. (4.1). Two
  obstacles arise in the multi-input / delayed setting:
  1. For componentwise saturation $\mathrm{sat}(s/\phi) \in [-1, 1]^m$, the Euclidean norm bound is
     $\|\mathrm{sat}(s/\phi)\|_2 \le \sqrt{m}$ rather than $1$; for $m = n = 2$, the missing factor
     $\sqrt{m}$ allows $\|x(1)\|_2 = \sqrt{2} > r_0 = 11/10$ even when Eq. (4.5)
     holds.
  2. For $k \ge \tau$, the delayed term $x(k - \tau)$ is a post-activation state bounded by $r_0$
     rather than the pre-activation bound $r_{d,0}$; when $r_{d,0} < r_0$, even for $m = n = 1$
     with $\tau = 1$, $\rho = \rho_{\max} = 1/10 > 0$, $\phi = 1/2$, $A_P = \frac{1}{10} I_1$,
     $A_{d,P} = 2 I_1$, $B_P = C = I_1$, $K = D = 0$, $r_0 = 1$, $r_{d,0} = 0$, $x(0) = 1$,
     and $x(-1) = 0$, one has $x(1) = 0$ and $\|x(2)\|_2 = 2 > 1 = r_0$ (with
     $\|\eta_1\|_2 = 2 > 1/10 = \alpha_0$).
- **Formalized counterexamples**:
  `Papers.arxiv_2605_08126.reaching_r0_sufficient_counterexample_fin_two` and
  `Papers.arxiv_2605_08126.reaching_r0_sufficient_delay_counterexample_fin_one` in
  `Papers/arxiv_2605_08126/SlidingMode.lean`.
- **Formalization**: Replacing $\|B_P\|_{\mathrm{op}}$ by $\sqrt{m}\|B_P\|_{\mathrm{op}}$ and
  $r_{d,0}$ by $\max(r_0, r_{d,0})$ yields the sufficient condition
  $\|A_P - B_P K\|_{\mathrm{op}} r_0 + \|A_{d,P}\|_{\mathrm{op}} \max(r_0, r_{d,0}) +
  \rho_{\max}\sqrt{m}\|B_P\|_{\mathrm{op}} + \delta_{\max}\|D\|_{\mathrm{op}} \le r_0$,
  which certifies $\|x(k)\|_2 \le r_0$, $\|x(k-\tau)\|_2 \le \max(r_0, r_{d,0})$, and
  $\|\eta_k\|_2 \le \alpha_0(r_0, \max(r_0, r_{d,0}))$ for all $k \ge 0$
  (`closedLoop_uniform_norm_and_eta_le_repaired`,
  `closedLoop_uniform_norm_of_opNorm_lt_one_repaired`). In the scalar-input regime $m = 1$ with
  $r_0 \le r_{d,0}$ (matching Section 7.2), the original inequality Eq. (4.5) holds
  unchanged (`closedLoop_uniform_norm_of_card_one_and_r0_le_rd0`).

### 5. One-step reaching in the boundary case $s^* = \phi$ (Remark 4.4)

- **Source location**: `main.tex`, lines 949–955 (Remark 4.4).
- **Note**: In the boundary case $s^* = \phi$ (where $\rho \|C B_P\|_{\mathrm{op}} =
  \phi - \alpha_0$ and $\beta = (\phi - \alpha_0)/\phi$) with $\|s(0)\|_2 > \phi$, Remark 4.4
  evaluates Eq. (4.12) as $\|s(1)\|_2 \le \alpha_0 + \beta \phi = \phi$ and concludes
  that $T^* = 1$. Because Eq. (4.12) contains $\beta \|s(0)\|_2$ rather than
  $\beta \phi$, and for $m \ge 2$ the uniform saturation bound is $\|v_0\|_2 \le \sqrt{m}$ rather
  than $1$, the trajectory need not enter the band in one step—or at all. For $m = n = p = 2$,
  $\phi = 1$, $\alpha_0 = 1/2$, $\rho = 1/2$, $\tau = 1$, $A_P = A_{d,P} = K = 0$,
  $B_P = C = D = I_2$, initial state $x(0) = (1, 1)^\top$ (and $x(z) = 0$ for $z < 0$, so
  $\|s(0)\|_2 = \sqrt{2} > 1$), and alternating disturbance
  $\eta_k = \delta(k) = ((-1)^{k+1}\frac{\sqrt{2}}{4},\, (-1)^{k+1}\frac{\sqrt{2}}{4})^\top$
  (satisfying $\|\eta_k\|_2 = 1/2 = \alpha_0$), the closed-loop trajectory satisfies
  $s(k) = x(k) = (-1)^k a_k (1, 1)^\top$ with $a_0 = 1$, $a_{k+1} = \frac{\sqrt{2}}{4} +
  \frac{a_k}{2} > \frac{\sqrt{2}}{2}$, and hence $\|s(k)\|_2 > 1 = \phi$ for every
  $k \in \mathbb{N}$.
- **Formalized counterexample**:
  `Papers.arxiv_2605_08126.slidingSurface_boundary_sStar_eq_phi_counterexample_fin_two` in
  `Papers/arxiv_2605_08126/SlidingMode.lean`.
- **Formalization**: When $m = 1$, $\|v_0\|_2 \le 1$ yields
  $\|s(1)\|_2 \le \alpha_0 + \rho \|C B_P\|_{\mathrm{op}} \le \phi$ unconditionally in one step
  (`slidingSurface_one_step_of_card_eq_one`); for general $m$, finite-time band entry via
  Eq. (4.7) holds under the strict condition $\rho \|C B_P\|_{\mathrm{op}} < \phi -
  \alpha_0$ (`slidingSurface_reaching_at_reachingTimeBound`).

### 6. Commutativity characterization $C P_+(M) = P_+(C M)$ (Example 3.5(b) and Proposition 6.3(ii)(b))

- **Source location**: `main.tex`, lines 802–804 (Example 3.5(b)) and lines 1672–1686
  (Proposition 6.3).
- **Note**: Example 3.5(b) and Proposition 6.3(ii)(b) state that $C P_+(M) = P_+(C M)$ is
  equivalent to $C(\mathcal{A}_-) \subset \mathcal{A}_-$ and that $C$ being upper triangular is a
  sufficient condition for both. Neither implication holds in general for $n \ge 2$:
  1. Left multiplication by an upper triangular matrix $C$ preserves $\mathcal{A}_+$ but need not
     preserve $\mathcal{A}_-$. For $C = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$ (upper
     triangular, admissible with $B = I_2$) and $M = e_{21} \in \mathcal{A}_-$, we have
     $C M = e_{11} + e_{21} \notin \mathcal{A}_-$, so $C P_+(M) = 0 \neq e_{11} = P_+(C M)$.
  2. Conversely, $C(\mathcal{A}_-) \subset \mathcal{A}_-$ is equivalent to $C$ being *lower*
     triangular, which need not preserve $\mathcal{A}_+$. For
     $C = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ (lower triangular, admissible with
     $B = I_2$) and $M = I_2 \in \mathcal{A}_+$, $C(\mathcal{A}_-) \subset \mathcal{A}_-$ holds,
     yet $C P_+(I_2) = C \neq I_2 = P_+(C I_2)$.
- **Formalized counterexamples**:
  `Papers.arxiv_2605_08126.erratum6_upperTri_not_sufficient_witness` and
  `Papers.arxiv_2605_08126.erratum6_ker_invariance_not_sufficient_witness` in
  `Papers/arxiv_2605_08126/SpectralAndAlgebraic.lean`.
- **Formalization**: Over any commutative ring $R$ on $M_n(R)$ ($n$ linearly ordered finite),
  $C(\mathcal{A}_-) \subset \mathcal{A}_-$ holds if and only if $C$ is lower triangular
  (`mul_mem_ker_upperTriMatrixProj_iff`), $C(\mathcal{A}_+) \subset \mathcal{A}_+$ holds if and
  only if $C$ is upper triangular (`mul_mem_range_upperTriMatrixProj_iff`), and global
  commutativity $\forall M,\; C P_+(M) = P_+(C M)$ holds if and only if $C$ is diagonal
  (`mul_comm_upperTriMatrixProj_iff_isDiag`). On $\mathrm{span}\{A, A_d\}$, commutativity is
  equivalent to $C P_+(A) = P_+(C A)$ and $C P_+(A_d) = P_+(C A_d)$
  (`mul_comm_span_upperTriMatrixProj_iff`).

## Source & Attribution

- **Title**: *Study of Rota-Baxter Operators in Matrix $C^*$-Algebras Motivated by Toeplitz Structures, and Applications to Sliding Mode Control*
- **Author(s)**: Marwa Ennaceur
- **Copyright**: Copyright © 2026 Marwa Ennaceur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08126 (`arXiv:2605.08126v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes all definitions, lemmas, propositions, theorems, remarks, and numerical
illustrations of `arXiv:2605.08126` (`main.tex`) in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or
`sorry` placeholders.

All declarations live in `namespace Papers.arxiv_2605_08126` and are stated on canonical shared
types: `IsRotaBaxterOperator`, `RotaBaxterOperator`, and `IsWeightedDerivation`
(`PaperLib.RingTheory.RotaBaxter.*`), `CStarAlgebra` and `Matrix.Norms.L2Operator`
(`Mathlib.Analysis.CStarAlgebra.Matrix`), `Matrix.Norms.Frobenius`
(`TauCeti.Analysis.Matrix.Frobenius`, `PaperLib.Analysis.Matrix.OperatorNormFrobenius`),
`LieRing`/`LieAlgebra`/`LieSubalgebra` (`Mathlib.Algebra.Lie.*`, `TauCeti.Algebra.Lie.GeneralLinear.Borel`), `lp.unilateralShift`
(`PaperLib.Analysis.KasparovAssembly.IndexPairing.ShiftWitness`), `EuclideanSpace ℝ n`,
`Matrix.PosDef`, and `Matrix.IsHermitian.minEigenvalue` (`Mathlib.Analysis.Matrix.PosDef`,
`PaperLib.Analysis.Matrix.HermitianInverse`, `PaperLib.LinearAlgebra.Matrix.AlbertSchur`),
and `Matrix.IsSchurStable` / `Matrix.delayCompanionMatrix`
(`PaperLib.Optimization.Control.DiscreteLyapunov.Stein`,
`PaperLib.Dynamics.DifferenceEquation.DelayLinearization`).

Several statement discrepancies identified in the source preprint (Remark 2.6, Example 3.5(b),
Remark 3.9, Remark 4.3, Remark 4.4, and Proposition 6.3(ii)(b)) are recorded in
`## Formalization Notes`, each accompanied by a formalized counterexample and sharp
amended statement.

## Module Structure

- `Papers/arxiv_2605_08126.lean`: top-level export module.
- `Papers/arxiv_2605_08126/Defs.lean`: shared definitions for Rota–Baxter brackets and operators,
  boundary-layer saturation, closed-loop and reduced sliding trajectories, oblique sliding
  projections, Lyapunov–Krasovskii functionals, BMI/LMI block matrices, and delayed companion
  realizations.
- `Papers/arxiv_2605_08126/Classification.lean`: Section 1 Remark 1.1 (Toeplitz unilateral shift
  non-invariance), Section 2 (commutator Lie bracket, $C^*$-identity, weight-zero Rota–Baxter
  operators and Peirce corners in Remark 2.6, derivation compatibility in Theorem 2.8), and
  Section 3 (boundedness dichotomy in Lemma 3.1 including an explicit unbounded weight-zero
  Rota–Baxter operator on an infinite-dimensional unital $C^*$-algebra; induced Lie algebra
  structure and Jacobi group-cancellation witnesses in Lemma 3.2 and Remarks 3.3–3.4; scalar
  scaling and triangular projection $P_+$ analyses in Example 3.5 and Remarks 3.6–3.11).
- `Papers/arxiv_2605_08126/SlidingMode.lean`: Section 4 closed-loop and sliding-surface dynamics,
  saturation bounds, repaired uniform reaching-phase state bounds (Remark 4.3), QSM contraction
  and reaching-time upper bounds (Proposition 4.2(a), Remark 4.4), Phase 2 positive band
  invariance (Proposition 4.2(b)), and parameter monotonicity (Remark 4.6).
- `Papers/arxiv_2605_08126/Stability.lean`: Section 5 equivalent control and oblique projection
  identities (Remarks 5.1–5.2), Lyapunov–Krasovskii telescoping (Remark 5.3), Schur-complement
  BMI equivalence, asymptotic stability, and cumulative/infinite-horizon $\mathcal{L}_2$-gain
  bounds (Theorem 5.4), congruence linearization to a tractable LMI (Remark 5.7), trial-point
  small-gain feasibility (Remark 5.9), and Rota–Baxter deformed specializations. Note on the
  square $m = n$ wrappers `rotaBaxter_tractableLMI_asymptotic_stability` and
  `rotaBaxter_tractableLMI_l2_gain`: while the core Theorem 5.4 results
  (`tendsto_zero_of_schurBMIMatrix`, `cumulative_l2_gain_bound_of_schurBMIMatrix`, etc.) are
  proved for arbitrary reduced matrices $(\bar{A}, \bar{A}_d, \bar{D})$ and instantiated
  non-degenerately in `NumericalExamples.lean` ($m = 1, n = 2$), the standing square actuation
  assumption $m = n$ (`B, C : Matrix n n ℝ`) combined with `IsAdmissibleDeformation (P B) C`
  forces $\Pi = I - P(B)(C P(B))^{-1} C = 0$ and $x(k + 1) = 0$, making `hLMI` mathematically
  redundant in those two square wrappers (cf. Remark 3.6 and Section 7.1 of the paper).
- `Papers/arxiv_2605_08126/SpectralAndAlgebraic.lean`: Section 6 companion state augmentation,
  explicit block lower-bidiagonal inversion, exact characteristic polynomial identity, and
  spectral stability equivalence (Proposition 6.1); algebraic output invariance and commutativity
  characterizations (Proposition 6.3, Remark 6.4); and Lie-subalgebra compatibility and
  separation (Proposition 6.5, Remarks 6.6–6.7).
- `Papers/arxiv_2605_08126/NumericalExamples.lean`: Section 7 exact algebraic verification of the
  degenerate $m = n = 2$ example (Section 7.1) and the non-degenerate $m = 1, n = 2, p = 1$
  example (Section 7.2), including exact LMI feasibility for the reported $(Q, \tilde{Y}, \gamma)$,
  controller norm verification, reaching bound $T^* = 3$, delayed characteristic polynomial check
  at $z = -2/5$, asymptotic stability, $\mathcal{L}_2$-gain, and Phase 2 band invariance.
- `## Formalization Notes`: statement discrepancies, formalized counterexamples, and
  adjusted formulations.

## Verification

Build and audit with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_08126
lake exe axioms --module Papers.arxiv_2605_08126
```
