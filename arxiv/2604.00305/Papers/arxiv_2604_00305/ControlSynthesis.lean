module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00305.Approximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Quadratic Lyapunov Stage Costs, DOS Sublevel Estimates, and Three-Regime Control Synthesis

This module formalizes Section VI-A (`\label{sec:NumericalExamples}`, lines 944–969) of
Mohamed Serry, S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural
Approximation of Stabilization Domains for Input-Constrained Discrete-Time Systems"*
(`arXiv:2604.00305v2`), inside `namespace Papers.arxiv_2604_00305`.

We connect the paper's quadratic Lyapunov stage-cost and controller design directly to canonical
`PaperLib` invariant-set predicates (`Dynamics.IsControlInvariantSet`,
`Dynamics.IsPositiveInvariantSet`) and `TauCeti`'s uniform positive-definite quadratic form bounds
(`TauCeti.exists_uniform_quadratic_bounds`):

1. **Linear state-feedback and quadratic Lyapunov functions (lines 945, 949)**:
   $\Pi_{\mathrm{linear}}(x) = K x$ (`linearFeedback`), $\nu(x) = x^\top P x$ for $P \succ 0$
   (`quadLyapunov`), and proof that $\alpha = c\,\nu$ ($c > 0$) satisfies the two-sided quadratic
   stage-cost admissibility condition `\eqref{eq:AlphaBounds}` (`IsAdmissibleStageCost`) on both
   `EuclideanSpace ℝ ι` and `ι → ℝ`.
2. **Ellipsoidal and neural DOS sublevel sets (lines 945–954)**:
   $\mathbb{E}_c = \{x \in \mathbb{X} \mid \nu(x) \le c\}$ (`ellipsoidSublevel`) and
   $\mathbb{W}_r = \{x \in \mathbb{X} \mid \omega_{\mathrm{nn}}(x) \le r\}$ (`neuralSublevel`).
3. **Descent control sets and three-regime stabilizing controller (lines 947–966)**:
   $\mathcal{U}_\nu(x)$ (`decreasingControlsNu`), $\mathcal{U}_\omega(x)$
   (`decreasingControlsOmega`), the three-regime policy specification `IsThreeRegimeController`,
   existence (`exists_threeRegimeController`), input-constraint feasibility, controlled invariance
   of $\mathbb{E}_{c_2}$ (`isControlInvariantSet_ellipsoidSublevel`),
   $\mathcal{D}_{\mathrm{nn}} \cup \mathbb{E}_{c_2}$, and $\mathcal{D}_{\mathrm{nn}}$ (when
   $\mathbb{E}_{c_2} \subseteq \mathcal{D}_{\mathrm{nn}}$), and closed-loop positive invariance of
   $\mathcal{D}_{\mathrm{nn}}$ and $\mathcal{D}_{\mathrm{nn}} \cup \mathbb{E}_{c_2}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00305

open Matrix
open scoped Matrix

/-! ### 1. Linear Feedback, Quadratic Lyapunov Function $\nu$, and Stage Cost $\alpha = c\,\nu$ -/

/-- The quadratic Lyapunov function $\nu(x) = x^\top P x$ for a matrix $P \in \mathbb{R}^{\iota
\times \iota}$ and state $x \in \mathbb{R}^\iota$ (Section VI-A, line 945). -/
def quadLyapunov {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ P *ᵥ x

/-- Unfolding lemma for `quadLyapunov`. -/
theorem quadLyapunov_def {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadLyapunov P x = x ⬝ᵥ P *ᵥ x := by
  rfl

/-- Pointwise evaluation of `quadLyapunov`. -/
@[simp, grind =]
lemma quadLyapunov_apply {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadLyapunov P x = x ⬝ᵥ P *ᵥ x := by
  rfl

/-- At the origin, $\nu(0) = 0$. -/
theorem quadLyapunov_zero {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    quadLyapunov P 0 = 0 := by
  simp

/-- The quadratic Lyapunov function $\nu(x) = x^\top P x$ is continuous on $\mathbb{R}^\iota$. -/
theorem continuous_quadLyapunov {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    Continuous (quadLyapunov P) := by
  have hfn : quadLyapunov P = fun x : ι → ℝ ↦ ∑ i : ι, x i * ∑ j : ι, P i j * x j := by
    ext x
    simp [dotProduct, Matrix.mulVec]
  rw [hfn]
  fun_prop

/-- When $P \succ 0$ (`P.PosDef`), $\nu(x) = x^\top P x \ge 0$ for all $x$. -/
theorem quadLyapunov_nonneg_of_posDef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    (x : ι → ℝ) :
    0 ≤ quadLyapunov P x := by
  by_cases hx : x = 0
  · rw [hx, quadLyapunov_zero]
  · exact le_of_lt (hP.dotProduct_mulVec_pos hx)

/-- When $P \succ 0$ (`P.PosDef`), $\nu(x) = x^\top P x > 0$ for all $x \ne 0$. -/
theorem quadLyapunov_pos_of_posDef_of_ne_zero {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quadLyapunov P x :=
  hP.dotProduct_mulVec_pos hx

/-- When $P \succ 0$ (`P.PosDef`), $\nu(x) = 0$ if and only if $x = 0$. -/
theorem quadLyapunov_eq_zero_iff_of_posDef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) (x : ι → ℝ) :
    quadLyapunov P x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hx
    exact (quadLyapunov_pos_of_posDef_of_ne_zero hP hx).ne' h0
  · rintro rfl
    exact quadLyapunov_zero P

/-- Linear state-feedback law $\Pi_{\mathrm{linear}}(x) = K x$ (Section VI-A, line 945). -/
def linearFeedback {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℝ) (x : ι → ℝ) : κ → ℝ :=
  K *ᵥ x

/-- Unfolding lemma for `linearFeedback`. -/
theorem linearFeedback_def {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℝ) (x : ι → ℝ) :
    linearFeedback K x = K *ᵥ x := by
  rfl

/-- Pointwise evaluation of `linearFeedback`. -/
@[simp, grind =]
lemma linearFeedback_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℝ) (x : ι → ℝ) :
    linearFeedback K x = K *ᵥ x := by
  rfl

/-- At the origin, $\Pi_{\mathrm{linear}}(0) = 0$. -/
theorem linearFeedback_zero {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℝ) :
    linearFeedback K 0 = 0 := by
  simp

/-- The linear state-feedback controller $\Pi_{\mathrm{linear}}(x) = K x$ is continuous. -/
theorem continuous_linearFeedback {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℝ) :
    Continuous (linearFeedback K) := by
  rw [continuous_pi_iff]
  intro i
  have hfn : (fun x : ι → ℝ ↦ linearFeedback K x i) = fun x ↦ ∑ j : ι, K i j * x j := by
    ext x
    simp [Matrix.mulVec, dotProduct]
  rw [hfn]
  fun_prop

/-- For any positive-definite matrix $P \succ 0$ and any $c > 0$, the quadratic stage cost
$\alpha(x) = c\,\nu(x) = c\,x^\top P x$ satisfies `\eqref{eq:AlphaBounds}` (`IsAdmissibleStageCost`)
on `EuclideanSpace ℝ ι` with exponent $\bar{p} = 2$ (Section VI-A, line 949), derived from
`TauCeti.exists_uniform_quadratic_bounds`. -/
theorem isAdmissibleStageCost_const_mul_quadLyapunov_euclidean {ι : Type*}
    [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ∃ α_low α_high : ℝ,
      IsAdmissibleStageCost ({0} : Set (EuclideanSpace ℝ ι)) 2 α_low α_high
        (fun x ↦ c * quadLyapunov P (WithLp.ofLp x)) := by
  classical
  rcases TauCeti.exists_uniform_quadratic_bounds (ι := ι) (X := Unit)
    (fun _ ↦ P) continuous_const (fun _ ↦ hP) with ⟨a, b, ha, hb, hab⟩
  refine ⟨c * a, c * b, ?_⟩
  refine
    { continuous_α := continuous_const.mul
        ((continuous_quadLyapunov P).comp (EuclideanSpace.equiv ι ℝ).continuous)
      α_low_pos := mul_pos hc ha
      α_high_pos := mul_pos hc hb
      lower_bound := fun x ↦ ?_
      upper_bound := fun x ↦ ?_ }
  · have hq := (hab Unit.unit x).1
    rw [Matrix.toQuadraticForm'_apply] at hq
    have hinf : Metric.infDist x ({0} : Set (EuclideanSpace ℝ ι)) = ‖x‖ := by
      rw [Metric.infDist_singleton, dist_zero_right]
    rw [hinf, Real.rpow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hc.le
  · have hq := (hab Unit.unit x).2
    rw [Matrix.toQuadraticForm'_apply] at hq
    have hinf : Metric.infDist x ({0} : Set (EuclideanSpace ℝ ι)) = ‖x‖ := by
      rw [Metric.infDist_singleton, dist_zero_right]
    rw [hinf, Real.rpow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hq hc.le

/-- For any positive-definite matrix $P \succ 0$ and any $c > 0$, the quadratic stage cost
$\alpha(x) = c\,\nu(x) = c\,x^\top P x$ satisfies `\eqref{eq:AlphaBounds}` (`IsAdmissibleStageCost`)
on $\mathbb{R}^\iota = (\iota \to \mathbb{R})$ with exponent $\bar{p} = 2$
(Section VI-A, line 949). -/
theorem isAdmissibleStageCost_const_mul_quadLyapunov {ι : Type*}
    [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {c : ℝ} (hc : 0 < c) :
    ∃ α_low α_high : ℝ,
      IsAdmissibleStageCost ({0} : Set (ι → ℝ)) 2 α_low α_high
        (fun x ↦ c * quadLyapunov P x) := by
  classical
  rcases TauCeti.exists_uniform_quadratic_bounds (ι := ι) (X := Unit)
    (fun _ ↦ P) continuous_const (fun _ ↦ hP) with ⟨a, b, ha, hb, hab⟩
  let N : ℝ := max (Fintype.card ι : ℝ) 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨c * a, c * (b * N), ?_⟩
  refine
    { continuous_α := continuous_const.mul (continuous_quadLyapunov P)
      α_low_pos := mul_pos hc ha
      α_high_pos := mul_pos hc (mul_pos hb hN_pos)
      lower_bound := fun x ↦ ?_
      upper_bound := fun x ↦ ?_ }
  · let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hq := (hab Unit.unit ξ).1
    rw [Matrix.toQuadraticForm'_apply] at hq
    have h_norm_sq : ‖x‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h_coord : ∀ i : ι, ‖x i‖ ≤ √(∑ j : ι, x j ^ 2) := by
        intro i
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      have h_norm_le : ‖x‖ ≤ √(∑ j : ι, x j ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr h_coord
      have h_sq := sq_le_sq' (by linarith [norm_nonneg x, Real.sqrt_nonneg (∑ j : ι, x j ^ 2)])
        h_norm_le
      rwa [Real.sq_sqrt (Finset.sum_nonneg (fun j _ ↦ sq_nonneg (x j)))] at h_sq
    have hinf : Metric.infDist x ({0} : Set (ι → ℝ)) = ‖x‖ := by
      rw [Metric.infDist_singleton, dist_zero_right]
    rw [hinf, Real.rpow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h_norm_sq ha.le).trans hq) hc.le
  · let ξ : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hq := (hab Unit.unit ξ).2
    rw [Matrix.toQuadraticForm'_apply] at hq
    have h_norm_sq : ‖ξ‖ ^ 2 ≤ N * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h_sum_le : ∑ i : ι, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        have hi : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg x)] using hi)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_sum_le
      exact h_sum_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hinf : Metric.infDist x ({0} : Set (ι → ℝ)) = ‖x‖ := by
      rw [Metric.infDist_singleton, dist_zero_right]
    rw [hinf, Real.rpow_two, mul_assoc, mul_assoc b N]
    exact mul_le_mul_of_nonneg_left
      (hq.trans (mul_le_mul_of_nonneg_left h_norm_sq hb.le)) hc.le

/-! ### 2. Ellipsoidal and Neural Sublevel Sets -/

/-- The ellipsoidal sublevel set $\mathbb{E}_c = \{x \in \mathbb{X} \mid \nu(x) \le c\}$ within an
estimation domain $\mathbb{X}$ (Section VI-A, lines 945–947). -/
def ellipsoidSublevel {E : Type*} (𝕏 : Set E) (ν : E → ℝ) (c : ℝ) : Set E :=
  {x ∈ 𝕏 | ν x ≤ c}

/-- Unfolding lemma for `ellipsoidSublevel`. -/
theorem ellipsoidSublevel_def {E : Type*} (𝕏 : Set E) (ν : E → ℝ) (c : ℝ) :
    ellipsoidSublevel 𝕏 ν c = {x ∈ 𝕏 | ν x ≤ c} := by
  rfl

/-- Membership characterization for `ellipsoidSublevel`. -/
@[simp, grind =]
lemma mem_ellipsoidSublevel_iff {E : Type*} {𝕏 : Set E} {ν : E → ℝ} {c : ℝ} {x : E} :
    x ∈ ellipsoidSublevel 𝕏 ν c ↔ x ∈ 𝕏 ∧ ν x ≤ c := by
  rfl

/-- Every ellipsoidal sublevel set is a subset of $\mathbb{X}$. -/
theorem ellipsoidSublevel_subset {E : Type*} (𝕏 : Set E) (ν : E → ℝ) (c : ℝ) :
    ellipsoidSublevel 𝕏 ν c ⊆ 𝕏 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `ellipsoidSublevel` with respect to the threshold $c$. -/
theorem ellipsoidSublevel_mono {E : Type*} (𝕏 : Set E) (ν : E → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ellipsoidSublevel 𝕏 ν c₁ ⊆ ellipsoidSublevel 𝕏 ν c₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hc⟩

/-- The neural value-function sublevel set
$\mathbb{W}_r = \{x \in \mathbb{X} \mid \omega_{\mathrm{nn}}(x) \le r\}$ (with
$\mathcal{D}_{\mathrm{nn}} = \mathbb{W}_{\omega_2}$) within an estimation domain $\mathbb{X}$
(Section VI-A, lines 951–954). -/
def neuralSublevel {E : Type*} (𝕏 : Set E) (ω_nn : E → ℝ) (r : ℝ) : Set E :=
  {x ∈ 𝕏 | ω_nn x ≤ r}

/-- Unfolding lemma for `neuralSublevel`. -/
theorem neuralSublevel_def {E : Type*} (𝕏 : Set E) (ω_nn : E → ℝ) (r : ℝ) :
    neuralSublevel 𝕏 ω_nn r = {x ∈ 𝕏 | ω_nn x ≤ r} := by
  rfl

/-- Membership characterization for `neuralSublevel`. -/
@[simp, grind =]
lemma mem_neuralSublevel_iff {E : Type*} {𝕏 : Set E} {ω_nn : E → ℝ} {r : ℝ} {x : E} :
    x ∈ neuralSublevel 𝕏 ω_nn r ↔ x ∈ 𝕏 ∧ ω_nn x ≤ r := by
  rfl

/-- Every neural sublevel set is a subset of $\mathbb{X}$. -/
theorem neuralSublevel_subset {E : Type*} (𝕏 : Set E) (ω_nn : E → ℝ) (r : ℝ) :
    neuralSublevel 𝕏 ω_nn r ⊆ 𝕏 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `neuralSublevel` with respect to the threshold $r$. -/
theorem neuralSublevel_mono {E : Type*} (𝕏 : Set E) (ω_nn : E → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    neuralSublevel 𝕏 ω_nn r₁ ⊆ neuralSublevel 𝕏 ω_nn r₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans hr⟩

/-! ### 3. Descent Control Sets and Three-Regime Stabilizing Controller -/

/-- The set
$\mathcal{U}_\nu(x) = \{u \in U \mid \nu(f(x, u)) < \nu(x) \wedge f(x, u) \in \mathbb{X}\}$
of admissible control inputs strictly decreasing the quadratic Lyapunov function $\nu$ while
remaining in $\mathbb{X}$ (Section VI-A, line 966). -/
def decreasingControlsNu {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E)
    (ν : E → ℝ) (x : E) : Set U_sp :=
  {u ∈ U | ν (f x u) < ν x ∧ f x u ∈ 𝕏}

/-- Unfolding lemma for `decreasingControlsNu`. -/
theorem decreasingControlsNu_def {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E)
    (ν : E → ℝ) (x : E) :
    decreasingControlsNu f U 𝕏 ν x = {u ∈ U | ν (f x u) < ν x ∧ f x u ∈ 𝕏} := by
  rfl

/-- Membership characterization for `decreasingControlsNu`. -/
@[simp, grind =]
lemma mem_decreasingControlsNu_iff {E U_sp : Type*} {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E}
    {ν : E → ℝ} {x : E} {u : U_sp} :
    u ∈ decreasingControlsNu f U 𝕏 ν x ↔ u ∈ U ∧ ν (f x u) < ν x ∧ f x u ∈ 𝕏 := by
  rfl

/-- The set
$\mathcal{U}_\omega(x) = \{u \in U \mid \omega_{\mathrm{nn}}(f(x, u)) < \omega_{\mathrm{nn}}(x)
\wedge f(x, u) \in \mathbb{X}\}$ of admissible control inputs strictly decreasing the neural value
function $\omega_{\mathrm{nn}}$ while remaining in $\mathbb{X}$ (Section VI-A, line 966). -/
def decreasingControlsOmega {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E)
    (ω_nn : E → ℝ) (x : E) : Set U_sp :=
  {u ∈ U | ω_nn (f x u) < ω_nn x ∧ f x u ∈ 𝕏}

/-- Unfolding lemma for `decreasingControlsOmega`. -/
theorem decreasingControlsOmega_def {E U_sp : Type*} (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E)
    (ω_nn : E → ℝ) (x : E) :
    decreasingControlsOmega f U 𝕏 ω_nn x =
      {u ∈ U | ω_nn (f x u) < ω_nn x ∧ f x u ∈ 𝕏} := by
  rfl

/-- Membership characterization for `decreasingControlsOmega`. -/
@[simp, grind =]
lemma mem_decreasingControlsOmega_iff {E U_sp : Type*} {f : E → U_sp → E} {U : Set U_sp}
    {𝕏 : Set E} {ω_nn : E → ℝ} {x : E} {u : U_sp} :
    u ∈ decreasingControlsOmega f U 𝕏 ω_nn x ↔ u ∈ U ∧ ω_nn (f x u) < ω_nn x ∧ f x u ∈ 𝕏 := by
  rfl

/-- A feedback controller $\Pi : E \to U_{\mathrm{sp}}$ satisfies the three-regime stabilizing
controller specification on $\mathcal{D}_{\mathrm{nn}} = \{x \in \mathbb{X} \mid
\omega_{\mathrm{nn}}(x) \le \omega_2\}$ (Section VI-A, lines 955–966) if for every
$x \in \mathcal{D}_{\mathrm{nn}}$:
* $\omega_{\mathrm{nn}}(x) \le \omega_1 \wedge \nu(x) \le c_1 \implies
  \Pi(x) = \pi_{\mathrm{lin}}(x)$,
* $\omega_{\mathrm{nn}}(x) \le \omega_1 \wedge c_1 < \nu(x) \le c_2 \implies
  \Pi(x) \in \mathcal{U}_\nu(x)$, and
* $\omega_1 < \omega_{\mathrm{nn}}(x) \le \omega_2 \implies \Pi(x) \in \mathcal{U}_\omega(x)$. -/
def IsThreeRegimeController {E U_sp : Type*}
    (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E) (ν ω_nn : E → ℝ)
    (π_lin : E → U_sp) (c₁ c₂ ω₁ ω₂ : ℝ) (π_ctrl : E → U_sp) : Prop :=
  ∀ x ∈ neuralSublevel 𝕏 ω_nn ω₂,
    (ω_nn x ≤ ω₁ ∧ ν x ≤ c₁ → π_ctrl x = π_lin x) ∧
    (ω_nn x ≤ ω₁ ∧ c₁ < ν x ∧ ν x ≤ c₂ → π_ctrl x ∈ decreasingControlsNu f U 𝕏 ν x) ∧
    (ω₁ < ω_nn x ∧ ω_nn x ≤ ω₂ → π_ctrl x ∈ decreasingControlsOmega f U 𝕏 ω_nn x)

/-- Unfolding lemma for `IsThreeRegimeController`. -/
theorem isThreeRegimeController_def {E U_sp : Type*}
    (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E) (ν ω_nn : E → ℝ)
    (π_lin : E → U_sp) (c₁ c₂ ω₁ ω₂ : ℝ) (π_ctrl : E → U_sp) :
    IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl =
      (∀ x ∈ neuralSublevel 𝕏 ω_nn ω₂,
        (ω_nn x ≤ ω₁ ∧ ν x ≤ c₁ → π_ctrl x = π_lin x) ∧
        (ω_nn x ≤ ω₁ ∧ c₁ < ν x ∧ ν x ≤ c₂ → π_ctrl x ∈ decreasingControlsNu f U 𝕏 ν x) ∧
        (ω₁ < ω_nn x ∧ ω_nn x ≤ ω₂ → π_ctrl x ∈ decreasingControlsOmega f U 𝕏 ω_nn x)) := by
  rfl

/-- Characterization of `IsThreeRegimeController`. -/
@[simp, grind =]
lemma isThreeRegimeController_iff {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} {π_ctrl : E → U_sp} :
    IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl ↔
      ∀ x ∈ neuralSublevel 𝕏 ω_nn ω₂,
        (ω_nn x ≤ ω₁ ∧ ν x ≤ c₁ → π_ctrl x = π_lin x) ∧
        (ω_nn x ≤ ω₁ ∧ c₁ < ν x ∧ ν x ≤ c₂ → π_ctrl x ∈ decreasingControlsNu f U 𝕏 ν x) ∧
        (ω₁ < ω_nn x ∧ ω_nn x ≤ ω₂ → π_ctrl x ∈ decreasingControlsOmega f U 𝕏 ω_nn x) := by
  rfl

/-- Existence of a three-regime controller $\Pi$ whenever $\mathcal{U}_\nu(x)$ is nonempty on
$\{x \in \mathbb{X} \mid c_1 < \nu(x) \le c_2\}$ and $\mathcal{U}_\omega(x)$ is nonempty on
$\{x \in \mathbb{X} \mid \omega_1 < \omega_{\mathrm{nn}}(x) \le \omega_2\}$
(Section VI-A, lines 947–966). -/
theorem exists_threeRegimeController {E U_sp : Type*}
    (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E) (ν ω_nn : E → ℝ)
    (π_lin : E → U_sp) (c₁ c₂ ω₁ ω₂ : ℝ)
    (h_nu : ∀ x ∈ 𝕏, c₁ < ν x → ν x ≤ c₂ → (decreasingControlsNu f U 𝕏 ν x).Nonempty)
    (h_om : ∀ x ∈ 𝕏, ω₁ < ω_nn x → ω_nn x ≤ ω₂ →
      (decreasingControlsOmega f U 𝕏 ω_nn x).Nonempty) :
    ∃ π_ctrl : E → U_sp, IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl := by
  classical
  refine ⟨fun x ↦
    if hx : x ∈ 𝕏 then
      if hω₁ : ω_nn x ≤ ω₁ then
        if hν₁ : ν x ≤ c₁ then π_lin x
        else if hν₂ : ν x ≤ c₂ then (h_nu x hx (lt_of_not_ge hν₁) hν₂).some
        else π_lin x
      else if hω₂ : ω_nn x ≤ ω₂ then (h_om x hx (lt_of_not_ge hω₁) hω₂).some
      else π_lin x
    else π_lin x, ?_⟩
  rw [isThreeRegimeController_iff]
  intro x hx_mem
  rw [mem_neuralSublevel_iff] at hx_mem
  rcases hx_mem with ⟨hx𝕏, hxω₂⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hω₁, hν₁⟩
    simp [hx𝕏, hω₁, hν₁]
  · rintro ⟨hω₁, hν₁, hν₂⟩
    have hnot : ¬ ν x ≤ c₁ := not_le_of_gt hν₁
    simp only [hx𝕏, ↓reduceDIte, hω₁, hnot, hν₂]
    exact (h_nu x hx𝕏 (lt_of_not_ge hnot) hν₂).some_mem
  · rintro ⟨hω₁, _⟩
    have hnot : ¬ ω_nn x ≤ ω₁ := not_le_of_gt hω₁
    simp only [hx𝕏, ↓reduceDIte, hnot, hxω₂]
    exact (h_om x hx𝕏 (lt_of_not_ge hnot) hxω₂).some_mem

/-- Under the Section VI-A inclusion condition ($\omega_{\mathrm{nn}}(x) \le \omega_1 \implies
\nu(x) \le c_2$ on $\mathbb{X}$) and linear controller feasibility ($\pi_{\mathrm{lin}}(x) \in U$ on
$\mathbb{E}_{c_1}$), any three-regime controller $\Pi$ satisfies the input constraint
$\Pi(x) \in U$ for all $x \in \mathcal{D}_{\mathrm{nn}}$. -/
theorem IsThreeRegimeController.control_mem {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} {π_ctrl : E → U_sp}
    (hπ : IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl)
    (h_lin : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁, π_lin x ∈ U)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    {x : E} (hx : x ∈ neuralSublevel 𝕏 ω_nn ω₂) :
    π_ctrl x ∈ U := by
  rw [isThreeRegimeController_iff] at hπ
  rw [mem_neuralSublevel_iff] at hx
  rcases hπ x hx with ⟨h₁, h₂, h₃⟩
  by_cases hω₁ : ω_nn x ≤ ω₁
  · by_cases hν₁ : ν x ≤ c₁
    · rw [h₁ ⟨hω₁, hν₁⟩]
      exact h_lin x ⟨hx.1, hν₁⟩
    · have hmem := h₂ ⟨hω₁, lt_of_not_ge hν₁, h_incl x hx.1 hω₁⟩
      rw [mem_decreasingControlsNu_iff] at hmem
      exact hmem.1
  · have hmem := h₃ ⟨lt_of_not_ge hω₁, hx.2⟩
    rw [mem_decreasingControlsOmega_iff] at hmem
    exact hmem.1

/-- Under the Section VI-A conditions ($c_1 \le c_2$, invariance of $\mathbb{E}_{c_1}$ under
$\pi_{\mathrm{lin}}$, and $\omega_{\mathrm{nn}}(x) \le \omega_1 \implies \nu(x) \le c_2$ on
$\mathbb{X}$), any three-regime controller $\Pi$ maps $\mathcal{D}_{\mathrm{nn}}$ into
$\mathcal{D}_{\mathrm{nn}} \cup \mathbb{E}_{c_2}$. -/
theorem IsThreeRegimeController.step_mem_neuralSublevel_union_ellipsoidSublevel {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} {π_ctrl : E → U_sp}
    (hπ : IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl)
    (hc : c₁ ≤ c₂)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    {x : E} (hx : x ∈ neuralSublevel 𝕏 ω_nn ω₂) :
    f x (π_ctrl x) ∈ neuralSublevel 𝕏 ω_nn ω₂ ∪ ellipsoidSublevel 𝕏 ν c₂ := by
  rw [isThreeRegimeController_iff] at hπ
  rw [mem_neuralSublevel_iff] at hx
  rcases hπ x hx with ⟨h₁, h₂, h₃⟩
  by_cases hω₁ : ω_nn x ≤ ω₁
  · refine Or.inr ?_
    by_cases hν₁ : ν x ≤ c₁
    · rw [h₁ ⟨hω₁, hν₁⟩]
      exact ellipsoidSublevel_mono 𝕏 ν hc (h_lin_inv x ⟨hx.1, hν₁⟩)
    · have hc₂ := h_incl x hx.1 hω₁
      have hmem := h₂ ⟨hω₁, lt_of_not_ge hν₁, hc₂⟩
      rw [mem_decreasingControlsNu_iff] at hmem
      exact ⟨hmem.2.2, (le_of_lt hmem.2.1).trans hc₂⟩
  · refine Or.inl ?_
    have hmem := h₃ ⟨lt_of_not_ge hω₁, hx.2⟩
    rw [mem_decreasingControlsOmega_iff] at hmem
    exact ⟨hmem.2.2, (le_of_lt hmem.2.1).trans hx.2⟩

/-- The enlarged ellipsoidal sublevel set
$\mathbb{E}_{c_2} = \{x \in \mathbb{X} \mid \nu(x) \le c_2\}$ is a control invariant set
(`Dynamics.IsControlInvariantSet`) inside $\mathbb{X}$ under $U$ whenever $\mathbb{E}_{c_1}$ is
invariant under the feasible linear controller $\pi_{\mathrm{lin}}$, $c_1 \le c_2$, and
$\mathcal{U}_\nu(x)$ is nonempty for all $x \in \mathbb{X}$ with $c_1 < \nu(x) \le c_2$
(Section VI-A, lines 945–948). -/
theorem isControlInvariantSet_ellipsoidSublevel {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h_lin_U : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁, π_lin x ∈ U)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_nu : ∀ x ∈ 𝕏, c₁ < ν x → ν x ≤ c₂ → (decreasingControlsNu f U 𝕏 ν x).Nonempty) :
    Dynamics.IsControlInvariantSet f 𝕏 U (ellipsoidSublevel 𝕏 ν c₂) := by
  refine ⟨ellipsoidSublevel_subset 𝕏 ν c₂, fun x hx ↦ ?_⟩
  rw [mem_ellipsoidSublevel_iff] at hx
  rcases hx with ⟨hx𝕏, hxν₂⟩
  by_cases hν₁ : ν x ≤ c₁
  · refine ⟨π_lin x, h_lin_U x ⟨hx𝕏, hν₁⟩, ?_⟩
    exact ellipsoidSublevel_mono 𝕏 ν hc (h_lin_inv x ⟨hx𝕏, hν₁⟩)
  · rcases h_nu x hx𝕏 (lt_of_not_ge hν₁) hxν₂ with ⟨u, hu⟩
    rw [mem_decreasingControlsNu_iff] at hu
    exact ⟨u, hu.1, hu.2.2, (le_of_lt hu.2.1).trans hxν₂⟩

/-- The union $\mathcal{D}_{\mathrm{nn}} \cup \mathbb{E}_{c_2}$ of the neural sublevel estimate
and enlarged ellipsoidal estimate is a control invariant set (`Dynamics.IsControlInvariantSet`)
inside $\mathbb{X}$ under $U$ whenever the Section VI-A verification conditions hold. -/
theorem isControlInvariantSet_neuralSublevel_union_ellipsoidSublevel {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} (hc : c₁ ≤ c₂)
    (h_lin_U : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁, π_lin x ∈ U)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_nu : ∀ x ∈ 𝕏, c₁ < ν x → ν x ≤ c₂ → (decreasingControlsNu f U 𝕏 ν x).Nonempty)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    (h_om : ∀ x ∈ 𝕏, ω₁ < ω_nn x → ω_nn x ≤ ω₂ →
      (decreasingControlsOmega f U 𝕏 ω_nn x).Nonempty) :
    Dynamics.IsControlInvariantSet f 𝕏 U
      (neuralSublevel 𝕏 ω_nn ω₂ ∪ ellipsoidSublevel 𝕏 ν c₂) := by
  rcases exists_threeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ h_nu h_om with
    ⟨π_ctrl, hπ⟩
  refine ⟨Set.union_subset (neuralSublevel_subset 𝕏 ω_nn ω₂)
    (ellipsoidSublevel_subset 𝕏 ν c₂), fun x hx ↦ ?_⟩
  rcases hx with hx_nn | hx_ell
  · exact ⟨π_ctrl x, hπ.control_mem h_lin_U h_incl hx_nn,
      hπ.step_mem_neuralSublevel_union_ellipsoidSublevel hc h_lin_inv h_incl hx_nn⟩
  · rcases (isControlInvariantSet_ellipsoidSublevel hc h_lin_U h_lin_inv h_nu).exists_step_mem
        hx_ell with ⟨u, huU, hu_ell⟩
    exact ⟨u, huU, Or.inr hu_ell⟩

/-- Closed-loop positive invariance (`Dynamics.IsPositiveInvariantSet`) of the neural DOS estimate
$\mathcal{D}_{\mathrm{nn}}$ under any three-regime controller $\Pi$ whenever
$\mathbb{E}_{c_2} \subseteq \mathcal{D}_{\mathrm{nn}}$. -/
theorem isPositiveInvariantSet_neuralSublevel_of_ellipsoid_subset {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} {π_ctrl : E → U_sp}
    (hπ : IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl)
    (hc : c₁ ≤ c₂)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    (h_ell_sub : ellipsoidSublevel 𝕏 ν c₂ ⊆ neuralSublevel 𝕏 ω_nn ω₂) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_ctrl x)) 𝕏 (neuralSublevel 𝕏 ω_nn ω₂) := by
  refine ⟨neuralSublevel_subset 𝕏 ω_nn ω₂, fun x hx ↦ ?_⟩
  rcases hπ.step_mem_neuralSublevel_union_ellipsoidSublevel hc h_lin_inv h_incl hx with
    h_nn | h_ell
  · exact h_nn
  · exact h_ell_sub h_ell

/-- When $\mathbb{E}_{c_2} \subseteq \mathcal{D}_{\mathrm{nn}}$, the neural DOS estimate
$\mathcal{D}_{\mathrm{nn}}$ itself is a control invariant set (`Dynamics.IsControlInvariantSet`)
inside $\mathbb{X}$ under $U$. -/
theorem isControlInvariantSet_neuralSublevel_of_ellipsoid_subset {E U_sp : Type*}
    {f : E → U_sp → E} {U : Set U_sp} {𝕏 : Set E} {ν ω_nn : E → ℝ}
    {π_lin : E → U_sp} {c₁ c₂ ω₁ ω₂ : ℝ} {π_ctrl : E → U_sp}
    (hπ : IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ctrl)
    (hc : c₁ ≤ c₂)
    (h_lin_U : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁, π_lin x ∈ U)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    (h_ell_sub : ellipsoidSublevel 𝕏 ν c₂ ⊆ neuralSublevel 𝕏 ω_nn ω₂) :
    Dynamics.IsControlInvariantSet f 𝕏 U (neuralSublevel 𝕏 ω_nn ω₂) := by
  refine ⟨neuralSublevel_subset 𝕏 ω_nn ω₂, fun x hx ↦ ?_⟩
  exact ⟨π_ctrl x, hπ.control_mem h_lin_U h_incl hx,
    (isPositiveInvariantSet_neuralSublevel_of_ellipsoid_subset
      hπ hc h_lin_inv h_incl h_ell_sub).2 x hx⟩

/-- Even without assuming $\mathbb{E}_{c_2} \subseteq \mathcal{D}_{\mathrm{nn}}$, there exists
an input-feasible feedback controller extending a three-regime controller $\Pi$ that renders
$\mathcal{D}_{\mathrm{nn}} \cup \mathbb{E}_{c_2}$ positively invariant
(`Dynamics.IsPositiveInvariantSet`). -/
theorem exists_positiveInvariant_union_controller {E U_sp : Type*}
    (f : E → U_sp → E) (U : Set U_sp) (𝕏 : Set E) (ν ω_nn : E → ℝ)
    (π_lin : E → U_sp) (c₁ c₂ ω₁ ω₂ : ℝ) (hc : c₁ ≤ c₂)
    (h_lin_U : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁, π_lin x ∈ U)
    (h_lin_inv : ∀ x ∈ ellipsoidSublevel 𝕏 ν c₁,
      f x (π_lin x) ∈ ellipsoidSublevel 𝕏 ν c₁)
    (h_nu : ∀ x ∈ 𝕏, c₁ < ν x → ν x ≤ c₂ → (decreasingControlsNu f U 𝕏 ν x).Nonempty)
    (h_incl : ∀ x ∈ 𝕏, ω_nn x ≤ ω₁ → ν x ≤ c₂)
    (h_om : ∀ x ∈ 𝕏, ω₁ < ω_nn x → ω_nn x ≤ ω₂ →
      (decreasingControlsOmega f U 𝕏 ω_nn x).Nonempty) :
    ∃ π_ext : E → U_sp,
      IsThreeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ π_ext ∧
      (∀ x ∈ neuralSublevel 𝕏 ω_nn ω₂ ∪ ellipsoidSublevel 𝕏 ν c₂, π_ext x ∈ U) ∧
      Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_ext x)) 𝕏
        (neuralSublevel 𝕏 ω_nn ω₂ ∪ ellipsoidSublevel 𝕏 ν c₂) := by
  classical
  rcases exists_threeRegimeController f U 𝕏 ν ω_nn π_lin c₁ c₂ ω₁ ω₂ h_nu h_om with
    ⟨π_ctrl, hπ⟩
  let h_ell := isControlInvariantSet_ellipsoidSublevel hc h_lin_U h_lin_inv h_nu
  refine ⟨fun x ↦
    if hx_nn : x ∈ neuralSublevel 𝕏 ω_nn ω₂ then π_ctrl x
    else if hx_ell : x ∈ ellipsoidSublevel 𝕏 ν c₂ then (h_ell.exists_step_mem hx_ell).choose
    else π_ctrl x, ?_, ?_, ?_⟩
  · rw [isThreeRegimeController_iff]
    intro x hx
    simp only [hx, ↓reduceDIte]
    exact hπ x hx
  · intro x hx
    by_cases hx_nn : x ∈ neuralSublevel 𝕏 ω_nn ω₂
    · simp only [hx_nn, ↓reduceDIte]
      exact hπ.control_mem h_lin_U h_incl hx_nn
    · rcases hx with hx' | hx_ell
      · exact absurd hx' hx_nn
      · simp only [hx_nn, ↓reduceDIte, hx_ell]
        exact (h_ell.exists_step_mem hx_ell).choose_spec.1
  · refine ⟨Set.union_subset (neuralSublevel_subset 𝕏 ω_nn ω₂)
      (ellipsoidSublevel_subset 𝕏 ν c₂), fun x hx ↦ ?_⟩
    by_cases hx_nn : x ∈ neuralSublevel 𝕏 ω_nn ω₂
    · simp only [hx_nn, ↓reduceDIte]
      exact hπ.step_mem_neuralSublevel_union_ellipsoidSublevel hc h_lin_inv h_incl hx_nn
    · rcases hx with hx' | hx_ell
      · exact absurd hx' hx_nn
      · simp only [hx_nn, ↓reduceDIte, hx_ell]
        exact Or.inr (h_ell.exists_step_mem hx_ell).choose_spec.2

end Papers.arxiv_2604_00305
