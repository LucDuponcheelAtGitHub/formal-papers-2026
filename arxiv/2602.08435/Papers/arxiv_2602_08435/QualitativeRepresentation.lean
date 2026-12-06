module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "An
   Approach for the Qualitative Graphical Representation of the Describing Function in Nonlinear
   Systems Stability Analysis", arXiv:2602.08435 (v1), https://arxiv.org/abs/2602.08435v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08435.PiecewiseDecomposition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Qualitative Graphical Representation of the Describing Function

This module formalizes Section IV (Property 2, Rules 1–5, Algorithm 2, and Remark 1) of Davide
Tebaldi and Roberto Zanasi, *An Approach for the Qualitative Graphical Representation of the
Describing Function in Nonlinear Systems Stability Analysis* (`arXiv:2602.08435v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_08435.IsQualitativePhiKernel`,
  `Papers.arxiv_2602_08435.IsSmoothQualitativePhiKernel`: Admissible qualitative dead-zone
  transition kernel specifications, including the zero-slope condition at $u = 1$ from Rule 5a.
* `Papers.arxiv_2602_08435.exactPhiKernel`,
  `Papers.arxiv_2602_08435.quadraticRationalPhiKernel`,
  `Papers.arxiv_2602_08435.rationalPhiKernel`,
  `Papers.arxiv_2602_08435.literalRemark1PhiKernel`: Concrete dead-zone transition kernels,
  proving that `exactPhiKernel` and `quadraticRationalPhiKernel` satisfy
  `IsSmoothQualitativePhiKernel`, that `rationalPhiKernel` satisfies `IsQualitativePhiKernel` but
  fails the zero-slope condition at $u = 1$, and that the literal Remark 1 expression $1 - u$
  (`literalRemark1PhiKernel`) fails `IsQualitativePhiKernel` and diverges to $-\infty$.
* `Papers.arxiv_2602_08435.qualitativePsiKernel`: Rule 5b impulsive relay kernel
  $\tilde{\Psi}(X, X_j) = F_r(1, X_j, X)$, continuous on $\mathbb{R}$, with vertical right-hand
  tangent at $X_j$, global peak $\frac{2}{\pi X_j}$ at $\sqrt{2}\,X_j$, and decay to $0$.
* `Papers.arxiv_2602_08435.QualitativeProfile`,
  `Papers.arxiv_2602_08435.qualitativeBranch`,
  `Papers.arxiv_2602_08435.qualitativeDFUpTo`,
  `Papers.arxiv_2602_08435.qualitativeDF`,
  `Papers.arxiv_2602_08435.algo2QualitativeDF`: Recursive qualitative branches $\tilde{F}_j(X)$,
  spliced qualitative describing function $\tilde{F}(X)$, and Algorithm 2 sample-grid fold
  evaluation, together with continuity, initial/asymptotic limits, and exact agreement
  `algo2QualitativeDF_eq_qualitativeDF`.
* `Papers.arxiv_2602_08435.tendsto_firstHarmonic_isOddPiecewiseAffine_nhdsGT`,
  `Papers.arxiv_2602_08435.tendsto_describingFunction_isOddPiecewiseAffine_nhdsGT`,
  `Papers.arxiv_2602_08435.qualitativeDFWithOrigin`: General Rule 2 origin-discontinuity limits
  for arbitrary odd piecewise-affine nonlinearities and the origin-discontinuous qualitative
  describing function $\frac{4 Y_0}{\pi X} + \tilde{F}(X)$.

## Source correspondence

* Section IV:
  - Property 2, Rules 1–5: `IsQualitativePhiKernel`,
    `IsSmoothQualitativePhiKernel`, `exactPhiKernel`, `isSmoothQualitativePhiKernel_exactPhiKernel`,
    `quadraticRationalPhiKernel`, `isSmoothQualitativePhiKernel_quadraticRationalPhiKernel`,
    `qualitativePsiKernel`, `QualitativeProfile`, `qualitativeBranch`, `qualitativeDF`,
    `continuous_qualitativeDF`, `continuousOn_qualitativeDF_Ioi`,
    `tendsto_firstHarmonic_isOddPiecewiseAffine_nhdsGT`,
    `tendsto_describingFunction_isOddPiecewiseAffine_nhdsGT`, `qualitativeDFWithOrigin`,
    `continuousOn_qualitativeDFWithOrigin_Ioi`, `tendsto_qualitativeDFWithOrigin_nhdsGT`,
    `tendsto_qualitativeDFWithOrigin_atTop`, `qualitativeDF_of_le_first`,
    `tendsto_qualitativeDF_atTop`, `qualitativeBranch_at_breakpoint`,
    `tendsto_qualitativeBranch_atTop`.
  - Algorithm 2: `algo2QualitativeDF`,
    `algo2QualitativeDF_eq_qualitativeDF`.
  - Remark 1: `rationalPhiKernel`,
    `isQualitativePhiKernel_rationalPhiKernel`, `not_hasDerivAt_zero_rationalPhiKernel_one`,
    `not_isSmoothQualitativePhiKernel_rationalPhiKernel`, `literalRemark1PhiKernel`,
    `not_isQualitativePhiKernel_literalRemark1PhiKernel`, `tendsto_literalRemark1PhiKernel_atTop`.
-/

public section

namespace Papers.arxiv_2602_08435

open Filter Topology

/-! ### 1. Qualitative Dead-Zone and Relay Kernels -/

/-- Specification of an admissible qualitative dead-zone transition kernel
$\tilde{\Phi} : \mathbb{R} \to \mathbb{R}$: it vanishes on $(-\infty, 1]$, is continuous on
$\mathbb{R}$, is strictly increasing on $[1, \infty)$, and tends to $1$ as $u \to \infty$. -/
def IsQualitativePhiKernel (Φ_tilde : ℝ → ℝ) : Prop :=
  (∀ u ≤ 1, Φ_tilde u = 0) ∧ Continuous Φ_tilde ∧
    StrictMonoOn Φ_tilde (Set.Ici 1) ∧ Tendsto Φ_tilde atTop (nhds 1)

theorem isQualitativePhiKernel_def (Φ_tilde : ℝ → ℝ) :
    IsQualitativePhiKernel Φ_tilde =
      ((∀ u ≤ 1, Φ_tilde u = 0) ∧ Continuous Φ_tilde ∧
        StrictMonoOn Φ_tilde (Set.Ici 1) ∧ Tendsto Φ_tilde atTop (nhds 1)) := by rfl

@[grind =]
theorem isQualitativePhiKernel_iff (Φ_tilde : ℝ → ℝ) :
    IsQualitativePhiKernel Φ_tilde ↔
      (∀ u ≤ 1, Φ_tilde u = 0) ∧ Continuous Φ_tilde ∧
        StrictMonoOn Φ_tilde (Set.Ici 1) ∧ Tendsto Φ_tilde atTop (nhds 1) := by rfl

theorem IsQualitativePhiKernel.eq_zero_of_le_one {Φ_tilde : ℝ → ℝ}
    (h : IsQualitativePhiKernel Φ_tilde) {u : ℝ} (hu : u ≤ 1) : Φ_tilde u = 0 := h.1 u hu

theorem IsQualitativePhiKernel.continuous {Φ_tilde : ℝ → ℝ}
    (h : IsQualitativePhiKernel Φ_tilde) : Continuous Φ_tilde := h.2.1

theorem IsQualitativePhiKernel.strictMonoOn {Φ_tilde : ℝ → ℝ}
    (h : IsQualitativePhiKernel Φ_tilde) : StrictMonoOn Φ_tilde (Set.Ici 1) := h.2.2.1

theorem IsQualitativePhiKernel.tendsto_atTop {Φ_tilde : ℝ → ℝ}
    (h : IsQualitativePhiKernel Φ_tilde) : Tendsto Φ_tilde atTop (nhds 1) := h.2.2.2

/-- Specification of a smooth qualitative dead-zone transition kernel: an admissible qualitative
kernel $\tilde{\Phi}$ that additionally has zero derivative at the threshold $u = 1$. -/
def IsSmoothQualitativePhiKernel (Φ_tilde : ℝ → ℝ) : Prop :=
  IsQualitativePhiKernel Φ_tilde ∧ HasDerivAt Φ_tilde 0 1

theorem isSmoothQualitativePhiKernel_def (Φ_tilde : ℝ → ℝ) :
    IsSmoothQualitativePhiKernel Φ_tilde =
      (IsQualitativePhiKernel Φ_tilde ∧ HasDerivAt Φ_tilde 0 1) := by rfl

@[grind =]
theorem isSmoothQualitativePhiKernel_iff (Φ_tilde : ℝ → ℝ) :
    IsSmoothQualitativePhiKernel Φ_tilde ↔
      IsQualitativePhiKernel Φ_tilde ∧ HasDerivAt Φ_tilde 0 1 := by rfl

theorem IsSmoothQualitativePhiKernel.isQualitativePhiKernel {Φ_tilde : ℝ → ℝ}
    (h : IsSmoothQualitativePhiKernel Φ_tilde) : IsQualitativePhiKernel Φ_tilde := h.1

theorem IsSmoothQualitativePhiKernel.hasDerivAt_one {Φ_tilde : ℝ → ℝ}
    (h : IsSmoothQualitativePhiKernel Φ_tilde) : HasDerivAt Φ_tilde 0 1 := h.2

/-- The truncated exact dead-zone kernel equal to $0$ for $u < 1$ and $\Phi(u)$ for $u \ge 1$. -/
noncomputable def exactPhiKernel (u : ℝ) : ℝ := if u < 1 then 0 else phiKernel u

theorem exactPhiKernel_def (u : ℝ) : exactPhiKernel u = if u < 1 then 0 else phiKernel u := by rfl

/-- `exactPhiKernel` coincides with the unit dead-zone describing function $F_d(1, 1, u)$. -/
theorem exactPhiKernel_eq_deadZoneDF (u : ℝ) : exactPhiKernel u = deadZoneDF 1 1 u := by
  rw [exactPhiKernel_def, deadZoneDF_def]; simp

theorem exactPhiKernel_of_le_one {u : ℝ} (hu : u ≤ 1) : exactPhiKernel u = 0 := by
  rw [exactPhiKernel_eq_deadZoneDF]
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact deadZoneDF_of_lt 1 hlt
  · exact deadZoneDF_self 1 one_ne_zero

theorem exactPhiKernel_of_ge_one {u : ℝ} (hu : 1 ≤ u) : exactPhiKernel u = phiKernel u := by
  rw [exactPhiKernel_def]; split_ifs with hlt <;> [linarith; rfl]

/-- The truncated exact dead-zone kernel satisfies `IsQualitativePhiKernel`. -/
theorem isQualitativePhiKernel_exactPhiKernel : IsQualitativePhiKernel exactPhiKernel := by
  have h_eq : exactPhiKernel = deadZoneDF 1 1 := funext exactPhiKernel_eq_deadZoneDF
  refine ⟨fun _ hu ↦ exactPhiKernel_of_le_one hu, ?_, ?_, ?_⟩ <;> rw [h_eq]
  · exact continuous_deadZoneDF 1 zero_lt_one
  · exact strictMonoOn_deadZoneDF zero_lt_one zero_lt_one
  · exact tendsto_deadZoneDF_atTop 1 zero_lt_one

/-- At $u = 1$, the truncated exact dead-zone kernel is differentiable with zero slope. -/
theorem hasDerivAt_exactPhiKernel_one : HasDerivAt exactPhiKernel 0 1 := by
  rw [funext exactPhiKernel_eq_deadZoneDF]; exact hasDerivAt_deadZoneDF_self 1 zero_lt_one

/-- The truncated exact dead-zone kernel satisfies `IsSmoothQualitativePhiKernel`. -/
theorem isSmoothQualitativePhiKernel_exactPhiKernel :
    IsSmoothQualitativePhiKernel exactPhiKernel :=
  ⟨isQualitativePhiKernel_exactPhiKernel, hasDerivAt_exactPhiKernel_one⟩

/-- The rational qualitative dead-zone transition kernel $\tilde{\Phi}(u) = 1 - 1/u$ for $u > 1$
and $0$ for $u \le 1$. -/
noncomputable def rationalPhiKernel (u : ℝ) : ℝ := if u ≤ 1 then 0 else 1 - 1 / u

theorem rationalPhiKernel_def (u : ℝ) :
    rationalPhiKernel u = if u ≤ 1 then 0 else 1 - 1 / u := by rfl

theorem rationalPhiKernel_of_le_one {u : ℝ} (hu : u ≤ 1) : rationalPhiKernel u = 0 := by
  rw [rationalPhiKernel_def]; split_ifs; rfl

theorem rationalPhiKernel_of_ge_one {u : ℝ} (hu : 1 ≤ u) : rationalPhiKernel u = 1 - 1 / u := by
  rw [rationalPhiKernel_def]; split_ifs with h
  · rw [le_antisymm h hu]; norm_num
  · rfl

@[simp, grind =]
theorem rationalPhiKernel_one : rationalPhiKernel 1 = 0 := rationalPhiKernel_of_le_one le_rfl

private theorem rationalPhiKernel_eq_max (u : ℝ) : rationalPhiKernel u = 1 - 1 / max 1 u := by
  rcases le_or_gt u 1 with hu | hu
  · rw [rationalPhiKernel_of_le_one hu, max_eq_left hu]; ring
  · rw [rationalPhiKernel_of_ge_one hu.le, max_eq_right hu.le]

/-- The rational qualitative kernel `rationalPhiKernel` is continuous on $\mathbb{R}$. -/
theorem continuous_rationalPhiKernel : Continuous rationalPhiKernel := by
  rw [funext rationalPhiKernel_eq_max]
  refine continuous_const.sub (continuous_const.div (continuous_const.max continuous_id) fun u ↦ ?_)
  exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 u)).ne'

/-- The rational qualitative kernel `rationalPhiKernel` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_rationalPhiKernel : StrictMonoOn rationalPhiKernel (Set.Ici 1) := by
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb
  rw [rationalPhiKernel_of_ge_one ha, rationalPhiKernel_of_ge_one hb]
  linarith [one_div_lt_one_div_of_lt (lt_of_lt_of_le zero_lt_one ha) hab]

/-- The rational qualitative kernel `rationalPhiKernel` tends to $1$ as $u \to \infty$. -/
theorem tendsto_rationalPhiKernel_atTop : Tendsto rationalPhiKernel atTop (nhds 1) := by
  have h_inv : Tendsto (fun u : ℝ ↦ 1 / u) atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  refine (show Tendsto (fun u : ℝ ↦ 1 - 1 / u) atTop (nhds 1) by
    simpa using tendsto_const_nhds.sub h_inv).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  exact (rationalPhiKernel_of_ge_one hu).symm

/-- The rational qualitative kernel `rationalPhiKernel` satisfies `IsQualitativePhiKernel`. -/
theorem isQualitativePhiKernel_rationalPhiKernel : IsQualitativePhiKernel rationalPhiKernel :=
  ⟨fun _ hu ↦ rationalPhiKernel_of_le_one hu, continuous_rationalPhiKernel,
   strictMonoOn_rationalPhiKernel, tendsto_rationalPhiKernel_atTop⟩

private theorem hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c / y) (-c / x ^ 2) x := by
  convert (hasDerivAt_const x c).div (hasDerivAt_id' x) hx using 1; ring

/-- For $u > 1$, `rationalPhiKernel` is differentiable with derivative $1 / u^2$. -/
theorem hasDerivAt_rationalPhiKernel {u : ℝ} (hu : 1 < u) :
    HasDerivAt rationalPhiKernel (1 / u ^ 2) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - 1 / y) (1 / u ^ 2) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub
      (hasDerivAt_const_div 1 (lt_trans zero_lt_one hu).ne') using 1; ring
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with y hy; exact rationalPhiKernel_of_ge_one (le_of_lt hy)

/-- The rational kernel `rationalPhiKernel` does not have derivative $0$ at $u = 1$ (its right-hand
slope at $u = 1$ is $1$). -/
theorem not_hasDerivAt_zero_rationalPhiKernel_one : ¬ HasDerivAt rationalPhiKernel 0 1 := by
  intro hderiv
  have h_zero : Tendsto (fun t : ℝ ↦ t⁻¹ • (rationalPhiKernel (1 + t) - rationalPhiKernel 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have h_cont : ContinuousAt (fun t : ℝ ↦ 1 / (1 + t)) 0 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have h_one : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using h_cont.tendsto.mono_left nhdsWithin_le_nhds
  have h_one' : Tendsto (fun t : ℝ ↦ t⁻¹ • (rationalPhiKernel (1 + t) - rationalPhiKernel 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine h_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [rationalPhiKernel_of_ge_one (by linarith), rationalPhiKernel_one, smul_eq_mul, sub_zero]
    have ht_ne : t ≠ 0 := ht.ne'
    have h1t_ne : 1 + t ≠ 0 := by linarith
    field_simp; ring
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h_zero h_one'
  norm_num at h01

/-- The rational kernel `rationalPhiKernel` fails `IsSmoothQualitativePhiKernel`. -/
theorem not_isSmoothQualitativePhiKernel_rationalPhiKernel :
    ¬ IsSmoothQualitativePhiKernel rationalPhiKernel :=
  fun h ↦ not_hasDerivAt_zero_rationalPhiKernel_one h.2

/-- The squared rational qualitative dead-zone transition kernel
$\tilde{\Phi}(u) = (1 - 1/u)^2$ for $u > 1$ and $0$ for $u \le 1$, which additionally has zero
slope at $u = 1$. -/
noncomputable def quadraticRationalPhiKernel (u : ℝ) : ℝ :=
  if u ≤ 1 then 0 else (1 - 1 / u) ^ 2

theorem quadraticRationalPhiKernel_def (u : ℝ) :
    quadraticRationalPhiKernel u = if u ≤ 1 then 0 else (1 - 1 / u) ^ 2 := by rfl

theorem quadraticRationalPhiKernel_of_le_one {u : ℝ} (hu : u ≤ 1) :
    quadraticRationalPhiKernel u = 0 := by
  rw [quadraticRationalPhiKernel_def]; split_ifs; rfl

theorem quadraticRationalPhiKernel_of_ge_one {u : ℝ} (hu : 1 ≤ u) :
    quadraticRationalPhiKernel u = (1 - 1 / u) ^ 2 := by
  rw [quadraticRationalPhiKernel_def]; split_ifs with h
  · rw [le_antisymm h hu]; norm_num
  · rfl

@[simp, grind =]
theorem quadraticRationalPhiKernel_one : quadraticRationalPhiKernel 1 = 0 :=
  quadraticRationalPhiKernel_of_le_one le_rfl

theorem quadraticRationalPhiKernel_eq_sq (u : ℝ) :
    quadraticRationalPhiKernel u = (rationalPhiKernel u) ^ 2 := by
  rw [quadraticRationalPhiKernel_def, rationalPhiKernel_def]
  split_ifs <;> ring

/-- The squared rational kernel `quadraticRationalPhiKernel` is continuous on $\mathbb{R}$. -/
theorem continuous_quadraticRationalPhiKernel : Continuous quadraticRationalPhiKernel := by
  rw [funext quadraticRationalPhiKernel_eq_sq]
  exact continuous_rationalPhiKernel.pow 2

/-- The squared rational kernel `quadraticRationalPhiKernel` is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_quadraticRationalPhiKernel :
    StrictMonoOn quadraticRationalPhiKernel (Set.Ici 1) := by
  intro a ha b hb hab
  rw [quadraticRationalPhiKernel_eq_sq, quadraticRationalPhiKernel_eq_sq]
  have hlt : rationalPhiKernel a < rationalPhiKernel b :=
    strictMonoOn_rationalPhiKernel ha hb hab
  have ha_nonneg : 0 ≤ rationalPhiKernel a := by
    rw [← rationalPhiKernel_one]
    exact strictMonoOn_rationalPhiKernel.monotoneOn (Set.mem_Ici.mpr le_rfl) ha ha
  nlinarith

/-- The squared rational kernel `quadraticRationalPhiKernel` tends to $1$ as $u \to \infty$. -/
theorem tendsto_quadraticRationalPhiKernel_atTop :
    Tendsto quadraticRationalPhiKernel atTop (nhds 1) := by
  rw [funext quadraticRationalPhiKernel_eq_sq]
  simpa using tendsto_rationalPhiKernel_atTop.pow 2

/-- The squared rational kernel `quadraticRationalPhiKernel` satisfies `IsQualitativePhiKernel`. -/
theorem isQualitativePhiKernel_quadraticRationalPhiKernel :
    IsQualitativePhiKernel quadraticRationalPhiKernel :=
  ⟨fun _ hu ↦ quadraticRationalPhiKernel_of_le_one hu, continuous_quadraticRationalPhiKernel,
   strictMonoOn_quadraticRationalPhiKernel, tendsto_quadraticRationalPhiKernel_atTop⟩

/-- At $u = 1$, `quadraticRationalPhiKernel` is differentiable with zero slope. -/
theorem hasDerivAt_quadraticRationalPhiKernel_one :
    HasDerivAt quadraticRationalPhiKernel 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_abs : Tendsto (fun t : ℝ ↦ |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_) h_abs
  rw [quadraticRationalPhiKernel_one, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  rcases le_or_gt t 0 with ht | ht
  · rw [quadraticRationalPhiKernel_of_le_one (by linarith), mul_zero, abs_zero]
    exact abs_nonneg t
  · rw [quadraticRationalPhiKernel_of_ge_one (by linarith)]
    have h1t_pos : 0 < 1 + t := by linarith
    have h_eq : t⁻¹ * (1 - 1 / (1 + t)) ^ 2 = t / (1 + t) ^ 2 := by
      have ht_ne : t ≠ 0 := ht.ne'
      have h1t_ne : 1 + t ≠ 0 := h1t_pos.ne'
      field_simp; ring
    rw [h_eq, abs_of_nonneg (div_nonneg ht.le (sq_nonneg _)), abs_of_pos ht]
    exact div_le_self ht.le (by nlinarith)

/-- The squared rational kernel `quadraticRationalPhiKernel` satisfies
`IsSmoothQualitativePhiKernel`. -/
theorem isSmoothQualitativePhiKernel_quadraticRationalPhiKernel :
    IsSmoothQualitativePhiKernel quadraticRationalPhiKernel :=
  ⟨isQualitativePhiKernel_quadraticRationalPhiKernel, hasDerivAt_quadraticRationalPhiKernel_one⟩

/-- The literal expression $1 - u$ for $u > 1$ (and $0$ for $u \le 1$), serving as a
counterexample showing that $1 - X / X_j$ cannot be an admissible qualitative dead-zone kernel. -/
noncomputable def literalRemark1PhiKernel (u : ℝ) : ℝ := if u ≤ 1 then 0 else 1 - u

theorem literalRemark1PhiKernel_def (u : ℝ) :
    literalRemark1PhiKernel u = if u ≤ 1 then 0 else 1 - u := by rfl

theorem literalRemark1PhiKernel_of_le_one {u : ℝ} (hu : u ≤ 1) :
    literalRemark1PhiKernel u = 0 := by
  rw [literalRemark1PhiKernel_def]; split_ifs; rfl

theorem literalRemark1PhiKernel_of_gt_one {u : ℝ} (hu : 1 < u) :
    literalRemark1PhiKernel u = 1 - u := by
  rw [literalRemark1PhiKernel_def]; split_ifs with h <;> [linarith; rfl]

/-- Counterexample: `literalRemark1PhiKernel` does not satisfy `IsQualitativePhiKernel`, since its
value at $u = 2$ is $-1 < 0$, contradicting strict monotonicity on $[1, \infty)$. -/
theorem not_isQualitativePhiKernel_literalRemark1PhiKernel :
    ¬ IsQualitativePhiKernel literalRemark1PhiKernel := by
  intro h
  have hlt := h.strictMonoOn (Set.mem_Ici.mpr le_rfl) (show (2 : ℝ) ∈ Set.Ici 1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num)
  rw [literalRemark1PhiKernel_of_le_one le_rfl,
    literalRemark1PhiKernel_of_gt_one (by norm_num)] at hlt
  linarith

/-- As $u \to \infty$, `literalRemark1PhiKernel u` diverges to $-\infty$ rather than tending to
$1$. -/
theorem tendsto_literalRemark1PhiKernel_atTop :
    Tendsto literalRemark1PhiKernel atTop atBot := by
  have h_lin : Tendsto (fun u : ℝ ↦ 1 - u) atTop atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds (x := (1 : ℝ))).add_atBot tendsto_neg_atTop_atBot
  refine h_lin.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  exact (literalRemark1PhiKernel_of_gt_one hu).symm

/-- The qualitative impulsive relay kernel $\tilde{\Psi}(X, X_j) = F_r(1, X_j, X)$, equal to $0$
for $X < X_j$ and $\Psi(X_j, X)$ for $X \ge X_j$. -/
noncomputable def qualitativePsiKernel (X X_j : ℝ) : ℝ := relayDF 1 X_j X

theorem qualitativePsiKernel_def (X X_j : ℝ) : qualitativePsiKernel X X_j = relayDF 1 X_j X := by
  rfl

theorem qualitativePsiKernel_eq_ite (X X_j : ℝ) :
    qualitativePsiKernel X X_j = if X < X_j then 0 else psiKernel X_j X := by
  rw [qualitativePsiKernel_def, relayDF_def]; simp

theorem qualitativePsiKernel_of_le {X X_j : ℝ} (h : X ≤ X_j) : qualitativePsiKernel X X_j = 0 := by
  rw [qualitativePsiKernel_def]
  rcases lt_or_eq_of_le h with hlt | rfl <;> [exact relayDF_of_lt 1 hlt; exact relayDF_self 1 X]

theorem qualitativePsiKernel_of_ge {X X_j : ℝ} (h : X_j ≤ X) :
    qualitativePsiKernel X X_j = psiKernel X_j X := by
  rw [qualitativePsiKernel_def, relayDF_of_ge 1 h, one_mul]

@[simp, grind =]
theorem qualitativePsiKernel_self (X_j : ℝ) : qualitativePsiKernel X_j X_j = 0 :=
  qualitativePsiKernel_of_le le_rfl

/-- Continuity of the impulsive relay kernel: $X \mapsto \tilde{\Psi}(X, X_j)$ is continuous on
$\mathbb{R}$ for $X_j > 0$. -/
theorem continuous_qualitativePsiKernel {X_j : ℝ} (hX_j : 0 < X_j) :
    Continuous (fun X ↦ qualitativePsiKernel X X_j) := continuous_relayDF 1 hX_j

/-- Vertical right-hand tangent of the impulsive relay kernel: for $X_j > 0$, the right-hand
derivative of $X \mapsto \tilde{\Psi}(X, X_j)$ tends to $+\infty$ as $X \to X_j^+$. -/
theorem tendsto_deriv_qualitativePsiKernel_nhdsGT {X_j : ℝ} (hX_j : 0 < X_j) :
    Tendsto (deriv (fun X ↦ qualitativePsiKernel X X_j)) (nhdsWithin X_j (Set.Ioi X_j)) atTop :=
  tendsto_deriv_relayDF_nhdsGT zero_lt_one hX_j

/-- Peak attainment of the impulsive relay kernel: for $X_j > 0$,
$\tilde{\Psi}(\sqrt{2}\,X_j, X_j) = \frac{2}{\pi X_j}$. -/
theorem qualitativePsiKernel_max_at_sqrt_two {X_j : ℝ} (hX_j : 0 < X_j) :
    qualitativePsiKernel (Real.sqrt 2 * X_j) X_j = 2 / (Real.pi * X_j) := by
  have h := relayDF_relayPeakAmp 1 hX_j; rwa [relayPeakAmp_def, relayPeakVal_def, mul_one] at h

/-- Global maximum bound of the impulsive relay kernel: for $X_j > 0$,
$\tilde{\Psi}(X, X_j) \le \frac{2}{\pi X_j}$. -/
theorem qualitativePsiKernel_le_max {X_j : ℝ} (hX_j : 0 < X_j) (X : ℝ) :
    qualitativePsiKernel X X_j ≤ 2 / (Real.pi * X_j) := by
  have h := relayDF_le_relayPeakVal (Y₁ := 1) zero_le_one hX_j X
  rwa [relayPeakVal_def, mul_one] at h

/-- Asymptotic decay of the impulsive relay kernel: $\lim_{X \to \infty} \tilde{\Psi}(X, X_j) = 0$.
-/
theorem tendsto_qualitativePsiKernel_atTop (X_j : ℝ) :
    Tendsto (fun X ↦ qualitativePsiKernel X X_j) atTop (nhds 0) := tendsto_relayDF_atTop 1 X_j

/-! ### 2. Piecewise Profile, Branch Sequence, and Qualitative Describing Function -/

/-- A piecewise nonlinearity profile of order $r$ carrying positive strictly increasing breakpoints
$0 < X_1 < \dots < X_r$ ($\overline{\mathbf{X}} = [0, X_1, \dots, X_r]$), initial slope $m_0$,
segment slopes $m_1, \dots, m_r$ ($\mathbf{m} = [m_0, m_1, \dots, m_r]$), and discontinuity jump
amplitudes $Y_1, \dots, Y_r$ ($Y_j = 0$ when continuous at $X_j$). -/
structure QualitativeProfile (r : ℕ) where
  /-- Breakpoint abscissas $X_1, \dots, X_r$. -/
  xBar : Fin r → ℝ
  /-- All breakpoints are strictly positive: $0 < X_j$. -/
  hX_pos : ∀ j : Fin r, 0 < xBar j
  /-- Breakpoints are strictly increasing: $X_1 < X_2 < \dots < X_r$. -/
  hX_mono : StrictMono xBar
  /-- Slope $m_0$ of the initial segment on $[0, X_1]$. -/
  m₀ : ℝ
  /-- Slopes $m_1, \dots, m_r$ on $[X_j, X_{j+1}]$ and $[X_r, \infty)$. -/
  m : Fin r → ℝ
  /-- Discontinuity jump amplitudes $Y_1, \dots, Y_r$ at $X_1, \dots, X_r$. -/
  yJump : Fin r → ℝ

/-- Recursive sequence of qualitative branch functions $\tilde{F}_j(X)$ for
$j \in \{0, 1, \dots, r\}$: $\tilde{F}_0(X) = m_0$, and for $j < r$,
$\tilde{F}_{j+1}(X) = \tilde{F}_j(X_{j+1}) + (m_{j+1} - \tilde{F}_j(X_{j+1}))\,
\tilde{\Phi}(X / X_{j+1}) + Y_{j+1}\,\tilde{\Psi}(X, X_{j+1})$. -/
noncomputable def qualitativeBranch {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => P.m₀
  | j + 1, X =>
    if hj : j < r then
      let X_j := P.xBar ⟨j, hj⟩
      let F_j0 := qualitativeBranch P Φ_tilde j X_j
      F_j0 + (P.m ⟨j, hj⟩ - F_j0) * Φ_tilde (X / X_j) + P.yJump ⟨j, hj⟩ * qualitativePsiKernel X X_j
    else qualitativeBranch P Φ_tilde j X

@[simp, grind =]
theorem qualitativeBranch_zero {r : ℕ} (P : QualitativeProfile r) (Φ_tilde : ℝ → ℝ) (X : ℝ) :
    qualitativeBranch P Φ_tilde 0 X = P.m₀ := by rfl

theorem qualitativeBranch_succ_of_lt {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) {j : ℕ} (hj : j < r) (X : ℝ) :
    qualitativeBranch P Φ_tilde (j + 1) X =
      qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩) +
        (P.m ⟨j, hj⟩ - qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩)) *
          Φ_tilde (X / P.xBar ⟨j, hj⟩) +
        P.yJump ⟨j, hj⟩ * qualitativePsiKernel X (P.xBar ⟨j, hj⟩) := by
  simp [qualitativeBranch, hj]

theorem qualitativeBranch_of_le_breakpoint {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde)
    {j : ℕ} (hj : j < r) {X : ℝ} (hX : X ≤ P.xBar ⟨j, hj⟩) :
    qualitativeBranch P Φ_tilde (j + 1) X = qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩) := by
  rw [qualitativeBranch_succ_of_lt P Φ_tilde hj X]
  rw [hΦ.eq_zero_of_le_one ((div_le_one (P.hX_pos ⟨j, hj⟩)).mpr hX),
    qualitativePsiKernel_of_le hX]; ring

/-- Junction continuity across branches: each qualitative branch $\tilde{F}_{j+1}$ starts at
$X = X_{j+1}$ from the value $\tilde{F}_j(X_{j+1})$ of the preceding branch. -/
theorem qualitativeBranch_at_breakpoint {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) {j : ℕ} (hj : j < r) :
    qualitativeBranch P Φ_tilde (j + 1) (P.xBar ⟨j, hj⟩) =
      qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩) :=
  qualitativeBranch_of_le_breakpoint P hΦ hj le_rfl

/-- Asymptotic slope limit of each qualitative branch: $\tilde{F}_{j+1}(X)$ tends to $m_{j+1}$ as
$X \to \infty$. -/
theorem tendsto_qualitativeBranch_atTop {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) {j : ℕ} (hj : j < r) :
    Tendsto (qualitativeBranch P Φ_tilde (j + 1)) atTop (nhds (P.m ⟨j, hj⟩)) := by
  rw [funext (qualitativeBranch_succ_of_lt P Φ_tilde hj)]
  have h_phi := hΦ.tendsto_atTop.comp (Tendsto.atTop_div_const (P.hX_pos ⟨j, hj⟩) tendsto_id)
  have h_psi := tendsto_qualitativePsiKernel_atTop (P.xBar ⟨j, hj⟩)
  set F_j0 := qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩)
  have h_lim := (tendsto_const_nhds (x := F_j0).add
    (h_phi.const_mul (P.m ⟨j, hj⟩ - F_j0))).add (h_psi.const_mul (P.yJump ⟨j, hj⟩))
  have h_val : F_j0 + (P.m ⟨j, hj⟩ - F_j0) * 1 + P.yJump ⟨j, hj⟩ * 0 = P.m ⟨j, hj⟩ := by ring
  rwa [h_val] at h_lim

/-- Every qualitative branch $\tilde{F}_j$ is continuous on $\mathbb{R}$. -/
theorem continuous_qualitativeBranch {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) (j : ℕ) :
    Continuous (qualitativeBranch P Φ_tilde j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    by_cases hj : j < r
    · rw [funext (qualitativeBranch_succ_of_lt P Φ_tilde hj)]
      exact (continuous_const.add
        (continuous_const.mul (hΦ.continuous.comp (continuous_id.div_const _)))).add
        (continuous_const.mul (continuous_qualitativePsiKernel (P.hX_pos ⟨j, hj⟩)))
    · have h_eq : qualitativeBranch P Φ_tilde (j + 1) = qualitativeBranch P Φ_tilde j := by
        ext X; simp [qualitativeBranch, hj]
      rwa [h_eq]

/-- Inductive splicing prefix combining the first $k + 1$ qualitative branches across breakpoints.
-/
noncomputable def qualitativeDFUpTo {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, X => qualitativeBranch P Φ_tilde 0 X
  | j + 1, X =>
    if hj : j < r then
      if X ≤ P.xBar ⟨j, hj⟩ then qualitativeDFUpTo P Φ_tilde j X
      else qualitativeBranch P Φ_tilde (j + 1) X
    else qualitativeDFUpTo P Φ_tilde j X

/-- The spliced qualitative describing function $\tilde{F}(X)$: equal to $\tilde{F}_0(X) = m_0$ on
$(-\infty, X_1]$, $\tilde{F}_j(X)$ on $(X_j, X_{j+1}]$, and $\tilde{F}_r(X)$ on $(X_r, \infty)$. -/
noncomputable def qualitativeDF {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (X : ℝ) : ℝ := qualitativeDFUpTo P Φ_tilde r X

theorem qualitativeDF_def {r : ℕ} (P : QualitativeProfile r) (Φ_tilde : ℝ → ℝ) (X : ℝ) :
    qualitativeDF P Φ_tilde X = qualitativeDFUpTo P Φ_tilde r X := by rfl

private theorem qualitativeDFUpTo_eq_branch_of_gt {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) :
    ∀ (k : ℕ) (hk : k < r) {X : ℝ}, P.xBar ⟨k, hk⟩ ≤ X →
      qualitativeDFUpTo P Φ_tilde k X = qualitativeBranch P Φ_tilde k X
  | 0, _, _, _ => rfl
  | j + 1, hk, X, hX => by
    have hj : j < r := Nat.lt_of_succ_lt hk
    have hlt : P.xBar ⟨j, hj⟩ < P.xBar ⟨j + 1, hk⟩ :=
      P.hX_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    simp [qualitativeDFUpTo, hj, not_le.mpr (lt_of_lt_of_le hlt hX)]

private theorem continuous_if_le {f g : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : f a = g a) :
    Continuous (fun x ↦ if x ≤ a then f x else g x) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · refine hf.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y (hy : y < a)
    split_ifs with h <;> [rfl; linarith]
  · have hval : (if x ≤ x then f x else g x) = f x := by split_ifs with h <;> [rfl; linarith]
    rw [ContinuousAt, hval]
    have hf0 : Tendsto (fun y ↦ ‖f y - f x‖) (nhds x) (nhds 0) := by
      simpa using ((hf.tendsto x).sub (tendsto_const_nhds (x := f x))).norm
    have hg0 : Tendsto (fun y ↦ ‖g y - f x‖) (nhds x) (nhds 0) := by
      have h2 : ‖g x - f x‖ = 0 := by simp [hfg]
      simpa [h2] using ((hg.tendsto x).sub (tendsto_const_nhds (x := f x))).norm
    have hd : Tendsto (fun y ↦ ‖(if y ≤ x then f y else g y) - f x‖) (nhds x) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hf0.max hg0) (fun _ ↦ norm_nonneg _) fun y ↦ ?_
      split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hd).add (tendsto_const_nhds (x := f x))
  · refine hg.continuousAt.congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with y (hy : a < y)
    split_ifs with h <;> [linarith; rfl]

/-- Continuity of the qualitative describing function: when $\tilde{\Phi}$ satisfies
`IsQualitativePhiKernel`, the spliced function $\tilde{F}(X)$ is continuous on $\mathbb{R}$ (and
hence on $(0, \infty)$). -/
theorem continuous_qualitativeDF {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) :
    Continuous (qualitativeDF P Φ_tilde) := by
  rw [funext (qualitativeDF_def P Φ_tilde)]
  suffices ∀ k : ℕ, Continuous (qualitativeDFUpTo P Φ_tilde k) from this r
  intro k; induction k with
  | zero => exact continuous_qualitativeBranch P hΦ 0
  | succ j ih =>
    by_cases hj : j < r
    · have h_eq : qualitativeDFUpTo P Φ_tilde (j + 1) = fun X ↦
          if X ≤ P.xBar ⟨j, hj⟩ then qualitativeDFUpTo P Φ_tilde j X
          else qualitativeBranch P Φ_tilde (j + 1) X := by ext X; simp [qualitativeDFUpTo, hj]
      rw [h_eq]
      refine continuous_if_le ih (continuous_qualitativeBranch P hΦ (j + 1)) ?_
      rw [qualitativeDFUpTo_eq_branch_of_gt P Φ_tilde j hj le_rfl,
        qualitativeBranch_at_breakpoint P hΦ hj]
    · have h_eq : qualitativeDFUpTo P Φ_tilde (j + 1) = qualitativeDFUpTo P Φ_tilde j := by
        ext X; simp [qualitativeDFUpTo, hj]
      rwa [h_eq]

theorem continuousOn_qualitativeDF_Ioi {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) :
    ContinuousOn (qualitativeDF P Φ_tilde) (Set.Ioi 0) :=
  (continuous_qualitativeDF P hΦ).continuousOn

/-- Initial constant branch: for $X \le X_1$, the qualitative describing function satisfies
$\tilde{F}(X) = m_0$. -/
theorem qualitativeDF_of_le_first {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (hr : 0 < r) {X : ℝ} (hX : X ≤ P.xBar ⟨0, hr⟩) :
    qualitativeDF P Φ_tilde X = P.m₀ := by
  rw [qualitativeDF_def]
  suffices ∀ k : ℕ, qualitativeDFUpTo P Φ_tilde k X = P.m₀ from this r
  intro k; induction k with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < r
    · simp [qualitativeDFUpTo, hj,
        le_trans hX (P.hX_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j))), ih]
    · simp [qualitativeDFUpTo, hj, ih]

/-- For $X > X_r$ (when $r > 0$), $\tilde{F}(X)$ coincides with the final branch $\tilde{F}_r(X)$.
-/
theorem qualitativeDF_of_gt_last {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (hr : 0 < r) {X : ℝ}
    (hX : P.xBar ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ < X) :
    qualitativeDF P Φ_tilde X = qualitativeBranch P Φ_tilde r X := by
  rw [qualitativeDF_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hm : m < m + 1 := Nat.lt_succ_self m
  have hnot_le : ¬ X ≤ P.xBar ⟨m, hm⟩ := not_le.mpr hX
  simp [qualitativeDFUpTo, hm, hnot_le]

/-- On $(X_{j+1}, X_{j+2}]$, $\tilde{F}(X)$ coincides with $\tilde{F}_{j+1}(X)$. -/
theorem qualitativeDF_eq_branch_on_Ioc {r : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) {j : ℕ} (hj1 : j + 1 < r) {X : ℝ}
    (hgt : P.xBar ⟨j, Nat.lt_of_succ_lt hj1⟩ < X) (hle : X ≤ P.xBar ⟨j + 1, hj1⟩) :
    qualitativeDF P Φ_tilde X = qualitativeBranch P Φ_tilde (j + 1) X := by
  rw [qualitativeDF_def]
  have h_step : ∀ k : ℕ, j + 1 ≤ k →
      qualitativeDFUpTo P Φ_tilde k X = qualitativeBranch P Φ_tilde (j + 1) X := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      have hj : j < r := Nat.lt_of_succ_lt hj1
      have hnot_le : ¬ X ≤ P.xBar ⟨j, hj⟩ := not_le.mpr hgt
      simp [qualitativeDFUpTo, hj, hnot_le]
    | succ m hjm ih =>
      by_cases hm : m < r
      · simp [qualitativeDFUpTo, hm,
          le_trans hle (P.hX_mono.monotone (Fin.mk_le_mk.mpr hjm)), ih]
      · simp [qualitativeDFUpTo, hm, ih]
  exact h_step r (le_of_lt hj1)

/-- On $[X_{j+1}, X_{j+2}]$, when $\tilde{\Phi}$ satisfies `IsQualitativePhiKernel`, $\tilde{F}(X)$
coincides with $\tilde{F}_{j+1}(X)$. -/
theorem qualitativeDF_eq_branch_on_Icc {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) {j : ℕ} (hj1 : j + 1 < r) {X : ℝ}
    (hge : P.xBar ⟨j, Nat.lt_of_succ_lt hj1⟩ ≤ X) (hle : X ≤ P.xBar ⟨j + 1, hj1⟩) :
    qualitativeDF P Φ_tilde X = qualitativeBranch P Φ_tilde (j + 1) X := by
  have hj : j < r := Nat.lt_of_succ_lt hj1
  rcases lt_or_eq_of_le hge with hgt | rfl
  · exact qualitativeDF_eq_branch_on_Ioc P Φ_tilde hj1 hgt hle
  · rw [qualitativeBranch_at_breakpoint P hΦ hj, qualitativeDF_def]
    have h_above : ∀ k : ℕ, j ≤ k →
        qualitativeDFUpTo P Φ_tilde k (P.xBar ⟨j, hj⟩) =
          qualitativeBranch P Φ_tilde j (P.xBar ⟨j, hj⟩) := by
      intro k hk; induction k, hk using Nat.le_induction with
      | base => exact qualitativeDFUpTo_eq_branch_of_gt P Φ_tilde j hj le_rfl
      | succ m hjm ih =>
        by_cases hm : m < r
        · simp [qualitativeDFUpTo, hm, P.hX_mono.monotone (Fin.mk_le_mk.mpr hjm), ih]
        · simp [qualitativeDFUpTo, hm, ih]
    exact h_above r (le_of_lt hj)

/-- Asymptotic slope limit of the qualitative describing function: as $X \to \infty$,
$\tilde{F}(X)$ tends to the last segment slope $m_r$. -/
theorem tendsto_qualitativeDF_atTop {r : ℕ} (P : QualitativeProfile r)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) (hr : 0 < r) :
    Tendsto (qualitativeDF P Φ_tilde) atTop
      (nhds (P.m ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hk : k < k + 1 := Nat.lt_succ_self k
  refine (tendsto_qualitativeBranch_atTop P hΦ hk).congr' ?_
  filter_upwards [eventually_gt_atTop (P.xBar ⟨k, hk⟩)] with X hX
  exact (qualitativeDF_of_gt_last P Φ_tilde (Nat.succ_pos k) hX).symm

/-! ### 3. Sample-Grid Evaluation Loop -/

/-- Iterative sample-grid evaluation of the qualitative describing function $\tilde{\mathbf{F}}$ on
a vector of input amplitudes `X_grid : Fin n → ℝ`: initializes every entry to $m_0$ and sweeps
across breakpoints $j \in \mathrm{Fin}\, r$, overwriting entries with $X_k > X_{j+1}$ by
$\tilde{F}_{j+1}(X_k)$. -/
noncomputable def algo2QualitativeDF {r n : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (X_grid : Fin n → ℝ) : Fin n → ℝ :=
  Fin.foldl r
    (fun F_vec j k ↦
      if X_grid k > P.xBar j then qualitativeBranch P Φ_tilde (j.1 + 1) (X_grid k)
      else F_vec k)
    (fun _ ↦ P.m₀)

theorem algo2QualitativeDF_def {r n : ℕ} (P : QualitativeProfile r) (Φ_tilde : ℝ → ℝ)
    (X_grid : Fin n → ℝ) :
    algo2QualitativeDF P Φ_tilde X_grid =
      Fin.foldl r
        (fun F_vec j k ↦
          if X_grid k > P.xBar j then qualitativeBranch P Φ_tilde (j.1 + 1) (X_grid k)
          else F_vec k)
        (fun _ ↦ P.m₀) := by rfl

private theorem fin_foldl_qualitativeDFUpTo {r n : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (X_grid : Fin n → ℝ) (k : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ r),
      Fin.foldl m
        (fun F_vec (j : Fin m) i ↦
          if X_grid i > P.xBar ⟨j.1, lt_of_lt_of_le j.2 hm⟩ then
            qualitativeBranch P Φ_tilde (j.1 + 1) (X_grid i)
          else F_vec i)
        (fun _ ↦ P.m₀) k =
      qualitativeDFUpTo P Φ_tilde m (X_grid k)
  | 0, _ => by simp [Fin.foldl_zero, qualitativeDFUpTo]
  | m + 1, hm => by
    have hm_lt : m < r := Nat.lt_of_succ_le hm
    have ih := fin_foldl_qualitativeDFUpTo P Φ_tilde X_grid k m hm_lt.le
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_last, Fin.val_castSucc]
    rw [ih]
    simp only [qualitativeDFUpTo, hm_lt, ↓reduceDIte]
    split_ifs <;> first | rfl | linarith

/-- At every grid index $k$, `algo2QualitativeDF` agrees with `qualitativeDF P Φ_tilde (X_grid k)`.
-/
@[simp, grind =]
theorem algo2QualitativeDF_eq_qualitativeDF {r n : ℕ} (P : QualitativeProfile r)
    (Φ_tilde : ℝ → ℝ) (X_grid : Fin n → ℝ) (k : Fin n) :
    algo2QualitativeDF P Φ_tilde X_grid k = qualitativeDF P Φ_tilde (X_grid k) := by
  rw [algo2QualitativeDF_def, qualitativeDF_def]
  simpa using fin_foldl_qualitativeDFUpTo P Φ_tilde X_grid k r le_rfl

/-! ### 4. Origin Discontinuity Behavior for General Odd Piecewise-Affine Nonlinearities -/

private theorem eventually_describingFunction_isOddPiecewiseAffine_nhdsGT {r : ℕ} {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) :
    ∀ᶠ X_amp in nhdsWithin 0 (Set.Ioi 0),
      describingFunction y X_amp =
        describingFunction (originDiscontinuousNonlinearity (q 0) (m 0)) X_amp := by
  cases r with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with X_amp (hX_amp : 0 < X_amp)
    rw [hy.describingFunction_eq hX_pos hX_mono hX_amp,
      describingFunction_originDiscontinuousNonlinearity (q 0) (m 0) hX_amp]
    simp
  | succ r' =>
    filter_upwards [Ioo_mem_nhdsGT (hX_pos 0)] with X_amp hX_amp
    rw [hy.describingFunction_of_lt_first hX_pos hX_mono hX_amp.1 hX_amp.2,
      describingFunction_originDiscontinuousNonlinearity (q 0) (m 0) hX_amp.1]

/-- First-harmonic amplitude limit at an origin discontinuity for any odd piecewise-affine static
nonlinearity: as $X_{\mathrm{amp}} \to 0^+$, the fundamental harmonic amplitude
$X_{\mathrm{amp}}\,F(X_{\mathrm{amp}})$ tends to $\frac{4 q_0}{\pi}$. -/
theorem tendsto_firstHarmonic_isOddPiecewiseAffine_nhdsGT {r : ℕ} {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) :
    Tendsto (fun X_amp ↦ X_amp * describingFunction y X_amp)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * q 0 / Real.pi)) := by
  refine (tendsto_firstHarmonic_originDiscontinuous_nhdsGT (q 0) (m 0)).congr' ?_
  filter_upwards [eventually_describingFunction_isOddPiecewiseAffine_nhdsGT hX_pos hX_mono hy]
    with X_amp hEq
  rw [hEq]

/-- Divergence of the describing function at an origin discontinuity for any odd piecewise-affine
static nonlinearity: when $q_0 > 0$, $F(X_{\mathrm{amp}}) \to +\infty$ as
$X_{\mathrm{amp}} \to 0^+$. -/
theorem tendsto_describingFunction_isOddPiecewiseAffine_nhdsGT {r : ℕ} {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) (hq₀ : 0 < q 0) :
    Tendsto (describingFunction y) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  refine (tendsto_describingFunction_originDiscontinuous_nhdsGT hq₀ (m 0)).congr' ?_
  filter_upwards [eventually_describingFunction_isOddPiecewiseAffine_nhdsGT hX_pos hX_mono hy]
    with X_amp hEq
  exact hEq.symm

/-- Magnitude divergence at an origin discontinuity for any odd piecewise-affine static
nonlinearity with arbitrary nonzero jump $q_0 \ne 0$: $|F(X_{\mathrm{amp}})| \to +\infty$ as
$X_{\mathrm{amp}} \to 0^+$. -/
theorem tendsto_abs_describingFunction_isOddPiecewiseAffine_nhdsGT {r : ℕ} {y : ℝ → ℝ}
    {X : Fin r → ℝ} {m q : Fin (r + 1) → ℝ} (hX_pos : ∀ j, 0 < X j) (hX_mono : StrictMono X)
    (hy : IsOddPiecewiseAffine y X m q) (hq₀ : q 0 ≠ 0) :
    Tendsto (fun X_amp ↦ |describingFunction y X_amp|) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have h1 : Tendsto (fun X_amp ↦ |X_amp * describingFunction y X_amp|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |4 * q 0 / Real.pi|) :=
    (tendsto_firstHarmonic_isOddPiecewiseAffine_nhdsGT hX_pos hX_mono hy).abs
  have hc : 0 < |4 * q 0 / Real.pi| := by positivity
  have hinv : Tendsto (fun X_amp : ℝ ↦ X_amp⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hprod : Tendsto (fun X_amp ↦ |X_amp * describingFunction y X_amp| * X_amp⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.pos_mul_atTop hc h1 hinv
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X_amp (hX_amp : 0 < X_amp)
  rw [abs_mul, abs_of_pos hX_amp]
  field_simp

/-- Qualitative describing function incorporating an origin discontinuity of jump amplitude $Y_0$:
$\tilde{F}_{\mathrm{orig}}(X) = \frac{4 Y_0}{\pi X} + \tilde{F}(X)$. -/
noncomputable def qualitativeDFWithOrigin {r : ℕ} (P : QualitativeProfile r) (Y₀ : ℝ)
    (Φ_tilde : ℝ → ℝ) (X : ℝ) : ℝ :=
  4 * Y₀ / (Real.pi * X) + qualitativeDF P Φ_tilde X

theorem qualitativeDFWithOrigin_def {r : ℕ} (P : QualitativeProfile r) (Y₀ : ℝ)
    (Φ_tilde : ℝ → ℝ) (X : ℝ) :
    qualitativeDFWithOrigin P Y₀ Φ_tilde X =
      4 * Y₀ / (Real.pi * X) + qualitativeDF P Φ_tilde X := by rfl

/-- Continuity on $(0, \infty)$ of the qualitative describing function with an origin
discontinuity. -/
theorem continuousOn_qualitativeDFWithOrigin_Ioi {r : ℕ} (P : QualitativeProfile r) (Y₀ : ℝ)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) :
    ContinuousOn (qualitativeDFWithOrigin P Y₀ Φ_tilde) (Set.Ioi 0) := by
  rw [funext (qualitativeDFWithOrigin_def P Y₀ Φ_tilde)]
  refine (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun X hX ↦ ?_).add
    (continuousOn_qualitativeDF_Ioi P hΦ)
  exact mul_ne_zero Real.pi_ne_zero (Set.mem_Ioi.mp hX).ne'

/-- Divergence as $X \to 0^+$ of the qualitative describing function with a positive origin jump
$Y_0 > 0$. -/
theorem tendsto_qualitativeDFWithOrigin_nhdsGT {r : ℕ} (P : QualitativeProfile r)
    {Y₀ : ℝ} (hY₀ : 0 < Y₀) {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) :
    Tendsto (qualitativeDFWithOrigin P Y₀ Φ_tilde) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc_pos : 0 < 4 * Y₀ / Real.pi := div_pos (by linarith) Real.pi_pos
  have h_orig : Tendsto (fun X : ℝ ↦ 4 * Y₀ / (Real.pi * X)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_eq : (fun X : ℝ ↦ 4 * Y₀ / (Real.pi * X)) = fun X ↦ (4 * Y₀ / Real.pi) * X⁻¹ := by
      ext X; ring
    rw [h_eq]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos
  have h_reg : Tendsto (qualitativeDF P Φ_tilde) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (qualitativeDF P Φ_tilde 0)) :=
    ((continuous_qualitativeDF P hΦ).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [funext (qualitativeDFWithOrigin_def P Y₀ Φ_tilde)]
  exact h_orig.atTop_add h_reg

/-- Magnitude divergence as $X \to 0^+$ of the qualitative describing function with any nonzero
origin jump $Y_0 \ne 0$. -/
theorem tendsto_abs_qualitativeDFWithOrigin_nhdsGT {r : ℕ} (P : QualitativeProfile r)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) :
    Tendsto (fun X ↦ |qualitativeDFWithOrigin P Y₀ Φ_tilde X|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : 0 < |4 * Y₀ / Real.pi| := by positivity
  have h_orig : Tendsto (fun X : ℝ ↦ |4 * Y₀ / (Real.pi * X)|)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h_eq : (fun X : ℝ ↦ |4 * Y₀ / (Real.pi * X)|) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun X ↦ |4 * Y₀ / Real.pi| * X⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
      rw [show (4 * Y₀ / (Real.pi * X) : ℝ) = (4 * Y₀ / Real.pi) * X⁻¹ by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hX)]
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr' h_eq.symm
  have h_reg : Tendsto (fun X ↦ |qualitativeDF P Φ_tilde X|) (nhdsWithin 0 (Set.Ioi 0))
      (nhds |qualitativeDF P Φ_tilde 0|) :=
    ((continuous_qualitativeDF P hΦ).abs.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Filter.tendsto_atTop]
  intro b
  have h1 := (Filter.tendsto_atTop.mp h_orig) (b + |qualitativeDF P Φ_tilde 0| + 1)
  have h2 := h_reg.eventually (Ioo_mem_nhds (by linarith : |qualitativeDF P Φ_tilde 0| - 1 <
    |qualitativeDF P Φ_tilde 0|) (by linarith : |qualitativeDF P Φ_tilde 0| <
    |qualitativeDF P Φ_tilde 0| + 1))
  filter_upwards [h1, h2] with X hX1 hX2
  have htri : |4 * Y₀ / (Real.pi * X)| ≤
      |qualitativeDFWithOrigin P Y₀ Φ_tilde X| + |qualitativeDF P Φ_tilde X| := by
    have heq : 4 * Y₀ / (Real.pi * X) =
        qualitativeDFWithOrigin P Y₀ Φ_tilde X - qualitativeDF P Φ_tilde X := by
      rw [qualitativeDFWithOrigin_def]; ring
    rw [heq]
    exact abs_sub _ _
  linarith [hX2.2]

/-- Asymptotic slope limit as $X \to \infty$ of the qualitative describing function with an origin
discontinuity: the $\frac{4 Y_0}{\pi X}$ term vanishes and $\tilde{F}_{\mathrm{orig}}(X)$ tends to
the last segment slope $m_r$. -/
theorem tendsto_qualitativeDFWithOrigin_atTop {r : ℕ} (P : QualitativeProfile r) (Y₀ : ℝ)
    {Φ_tilde : ℝ → ℝ} (hΦ : IsQualitativePhiKernel Φ_tilde) (hr : 0 < r) :
    Tendsto (qualitativeDFWithOrigin P Y₀ Φ_tilde) atTop
      (nhds (P.m ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)) := by
  have h_orig : Tendsto (fun X : ℝ ↦ 4 * Y₀ / (Real.pi * X)) atTop (nhds 0) := by
    have h_eq : (fun X : ℝ ↦ 4 * Y₀ / (Real.pi * X)) = fun X ↦ (4 * Y₀ / Real.pi) * X⁻¹ := by
      ext X; ring
    rw [h_eq]
    simpa using tendsto_inv_atTop_zero.const_mul (4 * Y₀ / Real.pi)
  rw [funext (qualitativeDFWithOrigin_def P Y₀ Φ_tilde)]
  simpa using h_orig.add (tendsto_qualitativeDF_atTop P hΦ hr)

end Papers.arxiv_2602_08435
