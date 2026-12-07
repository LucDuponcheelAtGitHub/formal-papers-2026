# Formalization of `arXiv:2601.10370`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) with standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Jian-Wen Peng, Jun-Jie Luo, and Abubakar Adamu, *"A Two-Step
Inertial Method with a New Step-Size Rule for Variational Inequalities in Hilbert Spaces"*.

## Formalization Notes

Formalization notes for Jian-Wen Peng, Jun-Jie Luo, and Abubakar Adamu, *"A Two-Step Inertial
Method with a New Step-Size Rule for Variational Inequalities in Hilbert Spaces"* (`arXiv:2601.10370v1`,
submitted 2026-01-15, compiled source `A_TWO-STEP_INERTIAL_METHOD-VI.tex`).

### 1. Coupled Step-Size Equations in Algorithm 3 (Section 3)

- **Source location**: `A_TWO-STEP_INERTIAL_METHOD-VI.tex` (`arXiv:2601.10370v1`, submitted
  2026-01-15), lines 536–560 (Algorithm 3, Eqs. (3.1)–(3.2)).
- **Note**: In Step 1 of Algorithm 3, `y_k = P_C(w_k - λ_k A w_k)` depends on `λ_k =
  min(λ_k^{(1)}, λ_k^{(2)})`, while both `λ_k^{(1)}` and the integer Armijo exponent `m_k`
  defining `λ_k^{(2)} = γ l^{m_k}` are specified in terms of `y_k`. Even under every hypothesis of
  Assumption 1(i)–(v), Assumption 2, and `∀ x ∈ C, A x ≠ 0`, this coupled fixed-point system need
  not have a solution `(y_k, λ_k, λ_k^{(1)}, λ_k^{(2)}, m_k)`.
- **Lean counterexample**: `Papers.arxiv_2601_10370.not_exists_alg3Step_counterexample` in
  [`Algorithm.lean`](Papers/arxiv_2601_10370/Algorithm.lean). On `H = ℝ` with `C = [9/20, 1]`, monotone `10`-Lipschitz
  operator `A x = if 1/2 ≤ x then 1 else 10 * x - 4`, `γ = 3/5`, `l = 1/2`, `μ = 1/2`, `λ₀ = 10`,
  `α = 0`, `β = 0`, and initial point `w = 1`, all assumptions of the paper hold (`9/20 ∈ S_D`,
  `A x ≥ 1/2 > 0` on `C`), yet no `(y, xNext, lam, lam1, lam2, m)` satisfies `IsAlg3Step`.
- **Amended formalization**: Decouple the Armijo trial projection by defining
  `trialLam j = min λ_{k-1} (γ l^j)` and `trialY j = P_C(w_k - trialLam j • A w_k)`, choosing `m_k`
  as the least nonnegative integer satisfying `trialLam m_k * ‖A w_k - A (trialY m_k)‖ ≤
  μ * ‖w_k - trialY m_k‖`, and setting `λ_k = trialLam m_k` and `y_k = trialY m_k`
  (`IsExplicitAlg3Step`, `IsExplicitAlg3Trajectory`). Under Lipschitz continuity of `A`, existence
  of a full trajectory from arbitrary `(u₀, u₁, u₂)` is proved unconditionally in
  `exists_explicitAlg3Trajectory`, and all Section 4 results (including weak convergence in
  `exists_explicitAlg3Trajectory_tendsto_toWeakSpace`) hold for this explicit rule as well as
  conditionally for `IsAlg3Trajectory`.

### 2. Omitted `γ` in Step-Size Lower Bound (Section 4, Lemma 4.1, Eq. (4.1))

- **Source location**: `A_TWO-STEP_INERTIAL_METHOD-VI.tex` (`arXiv:2601.10370v1`, submitted
  2026-01-15), lines 602–624 (Lemma 4.1, Eq. (4.1)).
- **Note**: Lemma 4.1 (Eq. (4.1)) states `min { l μ / L, λ₀ } ≤ λ_k ≤ λ₀`. In the proof (line 617),
  the inequality `(λ_k^{(2)} / l) ‖A w_k - A y_k‖ ≥ μ ‖w_k - y_k‖` invokes minimality of `m_k`
  at `m_k - 1`, which only applies when `m_k ≥ 1`. When `m_k = 0`, `λ_k^{(2)} = γ`, so `λ_k` can
  be `γ` even if `γ < min { l μ / L, λ₀ }`.
- **Lean counterexample**: `Papers.arxiv_2601_10370.lambda_lt_min_l_mu_div_L_counterexample` in
  [`Algorithm.lean`](Papers/arxiv_2601_10370/Algorithm.lean). On `H = ℝ`, `C = Set.univ`, `A = id` (`L = 1`), with
  `γ = 1/100`, `l = 1/2`, `μ = 1/2`, `λ₀ = 1`, `α = 0`, and `β = 0`, there is a valid
  `IsAlg3Trajectory` satisfying Assumption 1 and Assumption 2 for which
  `λ₁ = 1/100 < 1/4 = min (l * μ / L) λ₀`.
- **Amended formalization**: `IsAlg3Trajectory.lambda_ge_min` and
  `IsExplicitAlg3Trajectory.lambda_ge_min` in [`Algorithm.lean`](Papers/arxiv_2601_10370/Algorithm.lean) prove the sharp
  lower bound `min (min γ (l * μ / L)) λ₀ ≤ λ_k ≤ λ₀`.

### 3. Omitted Nonempty-Interior Hypothesis in Lemma 2.5 (Ye–He) Parts (c)–(d) (Section 2)

- **Source location**: `A_TWO-STEP_INERTIAL_METHOD-VI.tex` (`arXiv:2601.10370v1`, submitted
  2026-01-15), lines 447–456 (Lemma 2.5 citing Ye–He, parts (c) and (d)).
- **Note**: While part (e) of Lemma 2.5 includes `int C ≠ ∅`, parts (c) and (d)
  state only quasimonotonicity on `C`, `A ≠ 0` on `C`, and boundedness (or coercivity), omitting
  `(interior C).Nonempty` (together with the paper's standing closedness, convexity, and continuity
  assumptions). Without `(interior C).Nonempty`, parts (c) and (d) fail even in `ℝ³` because `A` can
  be nonvanishing via a constant component normal to `C` while its tangential component exhibits a
  cyclic non-Minty pattern.
- **Lean counterexample**:
  `Papers.arxiv_2601_10370.yeHe_bounded_coercive_without_interior_counterexample` in
  [`Preliminaries.lean`](Papers/arxiv_2601_10370/Preliminaries.lean). On `EuclideanSpace ℝ (Fin 3)` with the closed bounded
  convex planar disk `C = {x | x 2 = 0 ∧ ‖x‖ ≤ 2}`, a continuous operator `A` is constructed that is
  quasimonotone on `C`, satisfies `A x ≠ 0` for all `x ∈ C`, and satisfies the coercivity condition
  of part (d) (with `r = 2`), yet `dualVISolSet C A = ∅`.
- **Amended formalization**: `dualVISolSet_nonempty_of_bounded` and
  `dualVISolSet_nonempty_of_coercive` in [`Preliminaries.lean`](Papers/arxiv_2601_10370/Preliminaries.lean) establish parts
  (c) and (d) in arbitrary complete real inner product spaces with explicit `(interior C).Nonempty`,
  `IsClosed C`, `Convex ℝ C`, and `ContinuousOn A C` hypotheses.

### Typographical Notes

Minor typographical slips in the compiled LaTeX that do not invalidate the corresponding claims once
interpreted according to standard context are recorded for reference:

- Section 2, Definition 2.1, item (iv) (line 396): writes `Ax_k → Ax` instead of weak
  convergence `Ax_k ⇀ Ax` (the formalization uses `IsWeakSeqContinuous` directly).
- Section 2, Lemma 2.2 (line 427): omits the exponent `^2` on `‖x - y‖` in the fourth
  term (`norm_linear_comb_sq` includes the square).
- Section 4, Lemma 4.2, Eq. (4.17) (lines 831–834): estimates `-α ‖x_{k-1} - q‖^2` with the loose
  constant `2α`, which can make `((1 - μ)/(1 + μ))(1 + β - α) - 2α` negative near the upper end of
  Assumption 2; `Assumption2.lyapunovCoeff_pos` in [`Algorithm.lean`](Papers/arxiv_2601_10370/Algorithm.lean) and
  `exists_lyapunov_pos_coeffs` in [`Convergence.lean`](Papers/arxiv_2601_10370/Convergence.lean) establish strict
  positivity using the sharp completing-the-square constant `α / (1 - α)`.
- Section 4, Theorem 4.1 (lines 1017, 1033, 1057, 1064, 1072, 1080): contain minor index/exponent
  typos (`x_{k-1}` vs `x_{k-2}`, `‖x*‖` vs `‖x*‖^2`, `n → ∞` vs `k → ∞`) that do not affect the
  theorem statement or proof structure (`tendsto_toWeakSpace_core`).

## Source & Attribution

- **Title**: *A Two-Step Inertial Method with a New Step-Size Rule for Variational Inequalities in Hilbert Spaces*
- **Author(s)**: Jian-Wen Peng, Jun-Jie Luo, Abubakar Adamu
- **Copyright**: Copyright © 2026 Jian-Wen Peng, Jun-Jie Luo, Abubakar Adamu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10370 (`arXiv:2601.10370v1`, submitted 2026-01-15); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Source version**: `arXiv:2601.10370v1` (`A_TWO-STEP_INERTIAL_METHOD-VI.tex`,
  submitted 2026-01-15).
- **Axioms**: Every theorem in `Papers.arxiv_2601_10370` is proved under standard Lean axioms
  only (`propext`, `Classical.choice`, `Quot.sound`), without `sorry` or external pillar axioms.
- **Scope**: Formalizes all mathematical definitions, assumptions, algorithms, lemmas, and theorems
  in Sections 1–4 of the preprint (Section 5 consists of brief concluding remarks). Three
  statement discrepancies in the source preprint are documented with Lean counterexamples and
  amended statements in `## Formalization Notes`:
  1. Algorithm 3's coupled equations for `y_k`, `λ_k^{(1)}`, and `λ_k^{(2)}` need not admit a
     solution on Lipschitz monotone problems, so both the coupled formulation (`IsAlg3Trajectory`)
     and a constructively realizable explicit rule (`IsExplicitAlg3Trajectory`, proved inhabited from
     arbitrary `(u₀, u₁, u₂)` via `exists_explicitAlg3Trajectory`) are carried through Section 4;
  2. Lemma 4.1 (Eq. (4.1)) omits `γ` in the lower bound; the sharp lower bound is
     `min (min γ (l * μ / L)) λ₀ ≤ λ_k ≤ λ₀`;
  3. Parts (c) and (d) of Lemma 2.5 (the Ye–He dual VI nonemptiness lemma) in Section 2 require
     `(interior C).Nonempty` (together with the paper's standing closedness, convexity, and
     continuity assumptions) when `A ≠ 0` on `C`.

## Section-to-Module Map

| Source Section | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Definition 2.1 (operator classes), `S_D`, Lemma 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5 (Ye–He (a)–(e)), Lemma 2.6 (step-size monotonicity) | [`Papers/arxiv_2601_10370/Preliminaries.lean`](Papers/arxiv_2601_10370/Preliminaries.lean) | `IsLipschitzOperator`, `IsWeakStrongSeqContinuous`, `IsStronglyPseudoMonotoneOperatorOn`, `dualVISolSet`, `dualVISolSet_subset_viSolSet`, `norm_linear_comb_sq`, `eq_nearestPointProj_iff`, `two_mul_inner_eq_norm_sub`, `dualVISolSet_nonempty_of_bounded`, `dualVISolSet_nonempty_of_coercive`, `dualVISolSet_nonempty_of_interior_sol`, `yeHe_bounded_coercive_without_interior_counterexample`, `norm_sub_nearestPointProj_div_le` |
| Section 3 & Section 4 (Lemma 4.1) | Assumption 1, Assumption 2, Algorithm 3 (Eqs. (3.1)–(3.2)), Lemma 4.1 (Eq. (4.1)) | [`Papers/arxiv_2601_10370/Algorithm.lean`](Papers/arxiv_2601_10370/Algorithm.lean) | `Assumption1`, `Assumption2`, `AlgParams`, `IsAlg3Step`, `IsAlg3Trajectory`, `IsExplicitAlg3Step`, `exists_explicitAlg3Trajectory`, `IsAlg3Trajectory.lambda_le_lambda0`, `IsAlg3Trajectory.lambda_ge_min`, `IsAlg3Step.isVariationalInequalitySol_of_eq`, `exists_nontrivial_alg3Trajectory`, `not_exists_alg3Step_counterexample`, `lambda_lt_min_l_mu_div_L_counterexample` |
| Section 4 (Lemma 4.2) | Lyapunov energies `Γ_k`, `Γ'_k` (Eq. (4.17)), boundedness & asymptotic regularity (Lemma 4.2) | [`Papers/arxiv_2601_10370/Convergence.lean`](Papers/arxiv_2601_10370/Convergence.lean) | `lyapunovGamma`, `lyapunovGammaPrime`, `IsAlg3Trajectory.lyapunovGammaPrime_descent`, `IsAlg3Trajectory.isBounded_range`, `IsAlg3Trajectory.tendsto_norm_sub_zero`, `IsAlg3Trajectory.tendsto_w_sub_y_zero` |
| Section 4 (Lemma 4.3) | Weak cluster-point dichotomy (Lemma 4.3) | [`Papers/arxiv_2601_10370/Convergence.lean`](Papers/arxiv_2601_10370/Convergence.lean) | `IsAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero`, `IsExplicitAlg3Trajectory.weakCluster_y_mem_dualVISolSet_or_eq_zero` |
| Section 4 (Theorem 4.1) | Weak convergence to `S_D ⊂ S` (Theorem 4.1) | [`Papers/arxiv_2601_10370/Convergence.lean`](Papers/arxiv_2601_10370/Convergence.lean) | `IsAlg3Trajectory.tendsto_toWeakSpace`, `IsExplicitAlg3Trajectory.tendsto_toWeakSpace`, `exists_explicitAlg3Trajectory_tendsto_toWeakSpace` |
| Umbrella Export | All sections | [`Papers/arxiv_2601_10370.lean`](Papers/arxiv_2601_10370/) | Re-exports `Preliminaries`, `Algorithm`, and `Convergence` |
