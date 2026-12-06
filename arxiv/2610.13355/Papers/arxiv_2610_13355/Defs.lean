module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Displacement Spaces, Constitutive Laws, and Micromodulus Kernels

This module formalizes the spatial displacement space $L^\infty(\Omega)^d$, the Lipschitz-relaxed
constitutive force and damage laws $(g, \mu)$, and the radial micromodulus kernel classes and ball
integral estimates for the non-linear bond-based peridynamic model from Lukas Pflug, Michael
Stingl, and Max Zetzmann, *On the Convergence of the Mesh-Free Discretization of a Non-Linear
Bond-Based Peridynamic Model with a Bond-Breakage Criterion* (`arXiv:2610.13355`), verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.13355».SpatialLp`, `Papers.«arxiv-2610.13355».norm_toLp_le`,
  `Papers.«arxiv-2610.13355».abs_coord_le_norm_euclidean`,
  `Papers.«arxiv-2610.13355».norm_ofLp_le`: the spatial displacement space $L^\infty(\Omega)^d$
  and finite-dimensional Euclidean/supremum norm comparisons.
- `Papers.«arxiv-2610.13355».StretchThresholds`, `Papers.«arxiv-2610.13355».forceScalar`,
  `Papers.«arxiv-2610.13355».damageFunc`, `Papers.«arxiv-2610.13355».constitutiveLipConst`,
  `Papers.«arxiv-2610.13355».forceScalarMax`: critical stretch parameters, relaxed force scalar
  $g$, and damage law $\mu$, together with sharp Lipschitz and supremum bounds.
- `Papers.«arxiv-2610.13355».kernelConstL`, `Papers.«arxiv-2610.13355».IsKernelIntegrable`,
  `Papers.«arxiv-2610.13355».IsAdmissibleKernel`, `Papers.«arxiv-2610.13355».IsMonotoneKernel`,
  `Papers.«arxiv-2610.13355».IsConvergentKernel`: radial micromodulus kernel classes and ball
  integral estimates.

## Source correspondence

- Spatial displacement space, constitutive laws, and horizon-supported kernels: Section 2
  (`cnt/contmod.tex`).
- Monotone and convergent micromodulus kernel assumptions: Sections 3 and 5
  (`cnt/semidiscr.tex`, `cnt/propcontsol.tex`).

## Formalization notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

/-! ### Spatial spaces and finite-dimensional norm comparisons -/

/-- The spatial displacement space $L^\infty(\Omega; \mathbb{R}^d)$ over a domain
$\Omega \subset \mathbb{R}^d$ equipped with restricted Lebesgue measure. -/
abbrev SpatialLp (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp (Fin d → ℝ) ⊤ (MeasureTheory.volume.restrict Ω)

/-- The Euclidean $\ell^2$ norm of $v \in \mathbb{R}^d$ is bounded by $\sqrt{d}\,\|v\|_\infty$. -/
theorem norm_toLp_le {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt d * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin d, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg (v i), norm_le_pi_norm v i])
          (norm_le_pi_norm v i)
    _ = d * ‖v‖ ^ 2 := by simp

/-- Each coordinate of a Euclidean vector in $\mathbb{R}^d$ is bounded by its $\ell^2$ norm. -/
theorem abs_coord_le_norm_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    |x m| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x m

/-- The $\ell^\infty$ norm of a Euclidean vector in $\mathbb{R}^d$ is bounded by its $\ell^2$
norm. -/
theorem norm_ofLp_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun m ↦ abs_coord_le_norm_euclidean x m

/-! ### Critical stretch thresholds and Lipschitz constitutive laws -/

/-- Ordered critical bond-stretch thresholds $-1 < S^-_1 < S^-_0 < 0 < S^+_0 < S^+_1$ governing
compressive sub-critical cutoff and tensile bond breakage. -/
@[ext]
structure StretchThresholds where
  /-- Lower compressive cutoff stretch $S^-_1 > -1$. -/
  sNeg1 : ℝ
  /-- Compressive linear-regime threshold $S^-_0 \in (S^-_1, 0)$. -/
  sNeg0 : ℝ
  /-- Tensile elastic limit $S^+_0 > 0$. -/
  sPos0 : ℝ
  /-- Complete bond-breakage stretch $S^+_1 > S^+_0$. -/
  sPos1 : ℝ
  /-- Strict lower bound $-1 < S^-_1$ separating sub-critical and degenerate bonds. -/
  gt_neg_one : -1 < sNeg1
  /-- Ordering $S^-_1 < S^-_0$ of compressive thresholds. -/
  sNeg1_lt_sNeg0 : sNeg1 < sNeg0
  /-- Negativity $S^-_0 < 0$ of the compressive threshold. -/
  sNeg0_lt_zero : sNeg0 < 0
  /-- Positivity $0 < S^+_0$ of the tensile elastic limit. -/
  zero_lt_sPos0 : 0 < sPos0
  /-- Ordering $S^+_0 < S^+_1$ of tensile thresholds. -/
  sPos0_lt_sPos1 : sPos0 < sPos1

namespace StretchThresholds

/-- Positivity $0 < S^-_1 + 1$ of the non-degeneracy margin above $-1$. -/
theorem sNeg1_add_one_pos (th : StretchThresholds) : 0 < th.sNeg1 + 1 := by
  linarith [th.gt_neg_one]

/-- Positivity $0 < S^-_0 - S^-_1$ of the compressive transition width. -/
theorem sNeg0_sub_sNeg1_pos (th : StretchThresholds) : 0 < th.sNeg0 - th.sNeg1 := by
  linarith [th.sNeg1_lt_sNeg0]

/-- Positivity $0 < S^+_1 - S^+_0$ of the tensile softening width. -/
theorem sPos1_sub_sPos0_pos (th : StretchThresholds) : 0 < th.sPos1 - th.sPos0 := by
  linarith [th.sPos0_lt_sPos1]

/-- Negativity $S^-_1 < 0$ of the lower compressive cutoff. -/
theorem sNeg1_lt_zero (th : StretchThresholds) : th.sNeg1 < 0 :=
  th.sNeg1_lt_sNeg0.trans th.sNeg0_lt_zero

/-- Ordering $S^-_0 < S^+_0$ across zero stretch. -/
theorem sNeg0_lt_sPos0 (th : StretchThresholds) : th.sNeg0 < th.sPos0 :=
  th.sNeg0_lt_zero.trans th.zero_lt_sPos0

/-- Positivity $0 < S^+_1$ of the bond-breakage threshold. -/
theorem sPos1_pos (th : StretchThresholds) : 0 < th.sPos1 := by
  linarith [th.zero_lt_sPos0, th.sPos0_lt_sPos1]

/-- Ordering $S^-_1 < S^+_1$ of the outer stretch cutoffs. -/
theorem sNeg1_lt_sPos1 (th : StretchThresholds) : th.sNeg1 < th.sPos1 :=
  th.sNeg1_lt_zero.trans th.sPos1_pos

/-- Positivity $0 < S^+_1 + 2$. -/
theorem sPos1_add_two_pos (th : StretchThresholds) : 0 < th.sPos1 + 2 := by
  linarith [th.sPos1_pos]

/-- The breakage stretch $S^+_1$ strictly exceeds $-1$. -/
theorem neg_one_lt_sPos1 (th : StretchThresholds) : -1 < th.sPos1 := by
  linarith [th.sPos1_pos]

end StretchThresholds

/-- The Lipschitz-relaxed scalar bond-force law $g(s)$ vanishing below $S^-_1$ and above
$S^+_1$, linear with unit slope on $[S^-_0, S^+_0]$, and affine on the two transition intervals. -/
noncomputable def forceScalar (th : StretchThresholds) (s : ℝ) : ℝ :=
  if s < th.sNeg1 then 0
  else if s ≤ th.sNeg0 then th.sNeg0 * (s - th.sNeg1) / (th.sNeg0 - th.sNeg1)
  else if s ≤ th.sPos0 then s
  else if s < th.sPos1 then th.sPos0 * (th.sPos1 - s) / (th.sPos1 - th.sPos0)
  else 0

/-- Explicit piecewise formula for `forceScalar`. -/
theorem forceScalar_def (th : StretchThresholds) (s : ℝ) :
    forceScalar th s =
      if s < th.sNeg1 then 0
      else if s ≤ th.sNeg0 then th.sNeg0 * (s - th.sNeg1) / (th.sNeg0 - th.sNeg1)
      else if s ≤ th.sPos0 then s
      else if s < th.sPos1 then th.sPos0 * (th.sPos1 - s) / (th.sPos1 - th.sPos0)
      else 0 := by rfl

/-- The Lipschitz-relaxed bond-damage function $\mu(s)$, equal to $1$ on $(-\infty, S^+_0]$,
affine on $(S^+_0, S^+_1)$, and $0$ on $[S^+_1, \infty)$. -/
noncomputable def damageFunc (th : StretchThresholds) (s : ℝ) : ℝ :=
  if s ≤ th.sPos0 then 1
  else if s < th.sPos1 then (th.sPos1 - s) / (th.sPos1 - th.sPos0)
  else 0

/-- Explicit piecewise formula for `damageFunc`. -/
theorem damageFunc_def (th : StretchThresholds) (s : ℝ) :
    damageFunc th s =
      if s ≤ th.sPos0 then 1
      else if s < th.sPos1 then (th.sPos1 - s) / (th.sPos1 - th.sPos0)
      else 0 := by rfl

/-- Joint Lipschitz constant
$\ell = \max(1, \max(1, S^+_0)/(S^+_1 - S^+_0), |S^-_0|/(S^-_0 - S^-_1))$ of $g$ and $\mu$. -/
noncomputable def constitutiveLipConst (th : StretchThresholds) : ℝ :=
  max 1 (max (max 1 th.sPos0 / (th.sPos1 - th.sPos0)) (|th.sNeg0| / (th.sNeg0 - th.sNeg1)))

/-- Explicit formula for `constitutiveLipConst`. -/
theorem constitutiveLipConst_def (th : StretchThresholds) :
    constitutiveLipConst th =
      max 1 (max (max 1 th.sPos0 / (th.sPos1 - th.sPos0))
        (|th.sNeg0| / (th.sNeg0 - th.sNeg1))) := by rfl

/-- Maximum magnitude $g^+ = \max(|S^+_0|, |S^-_0|)$ of the relaxed force scalar $g$. -/
noncomputable def forceScalarMax (th : StretchThresholds) : ℝ :=
  max |th.sPos0| |th.sNeg0|

/-- Explicit formula for `forceScalarMax`. -/
theorem forceScalarMax_def (th : StretchThresholds) :
    forceScalarMax th = max |th.sPos0| |th.sNeg0| := by rfl

/-- The constitutive Lipschitz constant $\ell$ is at least $1$. -/
theorem one_le_constitutiveLipConst (th : StretchThresholds) : 1 ≤ constitutiveLipConst th :=
  le_max_left _ _

/-- The constitutive Lipschitz constant $\ell$ is strictly positive. -/
theorem constitutiveLipConst_pos (th : StretchThresholds) : 0 < constitutiveLipConst th :=
  zero_lt_one.trans_le (one_le_constitutiveLipConst th)

/-- The maximum force scalar bound $g^+$ is strictly positive. -/
theorem forceScalarMax_pos (th : StretchThresholds) : 0 < forceScalarMax th :=
  (abs_pos.mpr th.zero_lt_sPos0.ne').trans_le (le_max_left _ _)

/-- For stretches $s \in [S^-_0, S^+_0]$, the relaxed force scalar satisfies $g(s) = s$. -/
theorem forceScalar_of_mem_Icc {th : StretchThresholds} {s : ℝ}
    (hs : s ∈ Set.Icc th.sNeg0 th.sPos0) : forceScalar th s = s := by
  rcases hs with ⟨h1, h2⟩
  have hnot1 : ¬ s < th.sNeg1 := by linarith [th.sNeg1_lt_sNeg0]
  by_cases heq : s = th.sNeg0
  · subst heq
    simp [forceScalar, hnot1, mul_div_cancel_right₀ _ th.sNeg0_sub_sNeg1_pos.ne']
  · have hnot2 : ¬ s ≤ th.sNeg0 := fun h ↦ heq (le_antisymm h h1)
    simp [forceScalar, hnot1, hnot2, h2]

/-- At zero stretch, the relaxed force scalar vanishes. -/
@[simp]
theorem forceScalar_zero (th : StretchThresholds) : forceScalar th 0 = 0 :=
  forceScalar_of_mem_Icc ⟨th.sNeg0_lt_zero.le, th.zero_lt_sPos0.le⟩

/-- For stretches $s \le S^-_1$, the relaxed force scalar vanishes. -/
theorem forceScalar_of_le_sNeg1 {th : StretchThresholds} {s : ℝ} (hs : s ≤ th.sNeg1) :
    forceScalar th s = 0 := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · simp [forceScalar, hlt]
  · simp [forceScalar, th.sNeg1_lt_sNeg0.le]

/-- For stretches $s \ge S^+_1$, the relaxed force scalar vanishes. -/
theorem forceScalar_of_ge_sPos1 {th : StretchThresholds} {s : ℝ} (hs : th.sPos1 ≤ s) :
    forceScalar th s = 0 := by
  have h1 : ¬ s < th.sNeg1 := by linarith [th.sNeg1_lt_sNeg0, th.sNeg0_lt_zero, th.sPos1_pos]
  have h2 : ¬ s ≤ th.sNeg0 := by linarith [th.sNeg0_lt_zero, th.sPos1_pos]
  have h3 : ¬ s ≤ th.sPos0 := by linarith [th.sPos0_lt_sPos1]
  have h4 : ¬ s < th.sPos1 := not_lt.mpr hs
  simp [forceScalar, h1, h2, h3, h4]

/-- On the compressive transition interval $[S^-_1, S^-_0]$, the relaxed force scalar is affine. -/
theorem forceScalar_of_mem_Icc_neg {th : StretchThresholds} {s : ℝ}
    (hs : s ∈ Set.Icc th.sNeg1 th.sNeg0) :
    forceScalar th s = th.sNeg0 * (s - th.sNeg1) / (th.sNeg0 - th.sNeg1) := by
  have h1 : ¬ s < th.sNeg1 := not_lt.mpr hs.1
  simp [forceScalar, h1, hs.2]

/-- On the tensile softening interval $[S^+_0, S^+_1]$, the relaxed force scalar is affine. -/
theorem forceScalar_of_mem_Icc_pos {th : StretchThresholds} {s : ℝ}
    (hs : s ∈ Set.Icc th.sPos0 th.sPos1) :
    forceScalar th s = th.sPos0 * (th.sPos1 - s) / (th.sPos1 - th.sPos0) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [forceScalar_of_mem_Icc ⟨by linarith [th.sNeg0_lt_zero, th.zero_lt_sPos0], le_rfl⟩,
      mul_div_cancel_right₀ _ th.sPos1_sub_sPos0_pos.ne']
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [forceScalar_of_ge_sPos1 le_rfl]
    · have h1 : ¬ s < th.sNeg1 := by
        linarith [th.sNeg1_lt_sNeg0, th.sNeg0_lt_zero, th.zero_lt_sPos0]
      have h2 : ¬ s ≤ th.sNeg0 := by linarith [th.sNeg0_lt_zero, th.zero_lt_sPos0]
      have h3 : ¬ s ≤ th.sPos0 := not_le.mpr hgt
      simp [forceScalar, h1, h2, h3, hlt]

/-- Below the tensile elastic threshold $S^+_0$, the damage function equals $1$. -/
theorem damageFunc_of_le_sPos0 {th : StretchThresholds} {s : ℝ} (hs : s ≤ th.sPos0) :
    damageFunc th s = 1 := by
  simp [damageFunc, hs]

/-- At zero stretch, the damage function equals $1$. -/
@[simp]
theorem damageFunc_zero (th : StretchThresholds) : damageFunc th 0 = 1 :=
  damageFunc_of_le_sPos0 th.zero_lt_sPos0.le

/-- At and above the breakage threshold $S^+_1$, the damage function vanishes. -/
theorem damageFunc_of_ge_sPos1 {th : StretchThresholds} {s : ℝ} (hs : th.sPos1 ≤ s) :
    damageFunc th s = 0 := by
  have h1 : ¬ s ≤ th.sPos0 := by linarith [th.sPos0_lt_sPos1]
  have h2 : ¬ s < th.sPos1 := not_lt.mpr hs
  simp [damageFunc, h1, h2]

/-- On the tensile softening interval $[S^+_0, S^+_1]$, the damage function is affine. -/
theorem damageFunc_of_mem_Icc {th : StretchThresholds} {s : ℝ}
    (hs : s ∈ Set.Icc th.sPos0 th.sPos1) :
    damageFunc th s = (th.sPos1 - s) / (th.sPos1 - th.sPos0) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [damageFunc_of_le_sPos0 le_rfl, div_self th.sPos1_sub_sPos0_pos.ne']
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [damageFunc_of_ge_sPos1 le_rfl]
    · simp [damageFunc, not_le.mpr hgt, hlt]

private theorem damageFunc_eq_clamp (th : StretchThresholds) (s : ℝ) :
    damageFunc th s = (th.sPos1 - min th.sPos1 (max th.sPos0 s)) / (th.sPos1 - th.sPos0) := by
  by_cases h1 : s ≤ th.sPos0
  · rw [damageFunc_of_le_sPos0 h1, max_eq_left h1, min_eq_right th.sPos0_lt_sPos1.le,
      div_self th.sPos1_sub_sPos0_pos.ne']
  · push Not at h1
    by_cases h2 : s < th.sPos1
    · simp [damageFunc, not_le.mpr h1, h2, max_eq_right h1.le, min_eq_right h2.le]
    · rw [damageFunc_of_ge_sPos1 (not_lt.mp h2), max_eq_right h1.le, min_eq_left (not_lt.mp h2),
        sub_self, zero_div]

/-- The damage function $\mu(s)$ is non-negative everywhere. -/
theorem damageFunc_nonneg (th : StretchThresholds) (s : ℝ) : 0 ≤ damageFunc th s := by
  rw [damageFunc_eq_clamp]
  exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) th.sPos1_sub_sPos0_pos.le

/-- The damage function $\mu(s)$ never exceeds $1$. -/
theorem damageFunc_le_one (th : StretchThresholds) (s : ℝ) : damageFunc th s ≤ 1 := by
  rw [damageFunc_eq_clamp, div_le_one th.sPos1_sub_sPos0_pos]
  have hmin : th.sPos0 ≤ min th.sPos1 (max th.sPos0 s) :=
    le_min th.sPos0_lt_sPos1.le (le_max_left th.sPos0 s)
  linarith

/-- Uniform magnitude bound $|\mu(s)| \le 1$ on the damage function. -/
theorem abs_damageFunc_le_one (th : StretchThresholds) (s : ℝ) : |damageFunc th s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [damageFunc_nonneg th s], damageFunc_le_one th s⟩

/-- The damage function $\mu$ is monotonically non-increasing on $\mathbb{R}$. -/
theorem antitone_damageFunc (th : StretchThresholds) : Antitone (damageFunc th) := by
  intro s₁ s₂ hs
  rw [damageFunc_eq_clamp, damageFunc_eq_clamp]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (min_le_min_left th.sPos1 (max_le_max_left th.sPos0 hs)) th.sPos1)
    th.sPos1_sub_sPos0_pos.le

/-- Truncating the stretch at $S^+_1$ leaves the damage function unchanged. -/
theorem damageFunc_min_sPos1 (th : StretchThresholds) (s : ℝ) :
    damageFunc th (min s th.sPos1) = damageFunc th s := by
  rcases le_total s th.sPos1 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, damageFunc_of_ge_sPos1 le_rfl, damageFunc_of_ge_sPos1 hs]

/-- Truncating the stretch at $S^+_1$ leaves the relaxed force scalar unchanged. -/
theorem forceScalar_min_sPos1 (th : StretchThresholds) (s : ℝ) :
    forceScalar th (min s th.sPos1) = forceScalar th s := by
  rcases le_total s th.sPos1 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, forceScalar_of_ge_sPos1 le_rfl, forceScalar_of_ge_sPos1 hs]

/-- Pointwise bound $|g(s)| \le g^+$ on the relaxed force scalar. -/
theorem abs_forceScalar_le (th : StretchThresholds) (s : ℝ) :
    |forceScalar th s| ≤ forceScalarMax th := by
  have hmax0 : 0 ≤ forceScalarMax th := (forceScalarMax_pos th).le
  by_cases h1 : s < th.sNeg1
  · simp [forceScalar_of_le_sNeg1 h1.le, hmax0]
  · push Not at h1
    by_cases h2 : s ≤ th.sNeg0
    · rw [forceScalar_of_mem_Icc_neg ⟨h1, h2⟩, abs_div, abs_mul,
        abs_of_pos th.sNeg0_sub_sNeg1_pos, abs_of_nonneg (sub_nonneg.mpr h1)]
      calc |th.sNeg0| * (s - th.sNeg1) / (th.sNeg0 - th.sNeg1)
          ≤ |th.sNeg0| * (th.sNeg0 - th.sNeg1) / (th.sNeg0 - th.sNeg1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
              th.sNeg0_sub_sNeg1_pos.le
        _ = |th.sNeg0| := mul_div_cancel_right₀ _ th.sNeg0_sub_sNeg1_pos.ne'
        _ ≤ forceScalarMax th := le_max_right _ _
    · push Not at h2
      by_cases h3 : s ≤ th.sPos0
      · rw [forceScalar_of_mem_Icc ⟨h2.le, h3⟩, abs_le]
        refine ⟨?_, ?_⟩
        · have : -forceScalarMax th ≤ -|th.sNeg0| := neg_le_neg (le_max_right _ _)
          linarith [abs_of_neg th.sNeg0_lt_zero]
        · have : |th.sPos0| ≤ forceScalarMax th := le_max_left _ _
          linarith [abs_of_pos th.zero_lt_sPos0]
      · push Not at h3
        by_cases h4 : s < th.sPos1
        · rw [forceScalar_of_mem_Icc_pos ⟨h3.le, h4.le⟩, abs_div, abs_mul,
            abs_of_pos th.sPos1_sub_sPos0_pos, abs_of_nonneg (sub_nonneg.mpr h4.le)]
          calc |th.sPos0| * (th.sPos1 - s) / (th.sPos1 - th.sPos0)
              ≤ |th.sPos0| * (th.sPos1 - th.sPos0) / (th.sPos1 - th.sPos0) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
                  th.sPos1_sub_sPos0_pos.le
            _ = |th.sPos0| := mul_div_cancel_right₀ _ th.sPos1_sub_sPos0_pos.ne'
            _ ≤ forceScalarMax th := le_max_left _ _
        · simp [forceScalar_of_ge_sPos1 (not_lt.mp h4), hmax0]

/-- The supremum $\sup_{s \in \mathbb{R}} |g(s)|$ equals $g^+ = \max(|S^+_0|, |S^-_0|)$. -/
theorem sSup_range_abs_forceScalar (th : StretchThresholds) :
    sSup (Set.range fun s ↦ |forceScalar th s|) = forceScalarMax th := by
  have hbdd : BddAbove (Set.range fun s ↦ |forceScalar th s|) :=
    ⟨forceScalarMax th, by rintro _ ⟨s, rfl⟩; exact abs_forceScalar_le th s⟩
  refine le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨s, rfl⟩; exact abs_forceScalar_le th s)) ?_
  refine max_le ?_ ?_
  · have hp : forceScalar th th.sPos0 = th.sPos0 :=
      forceScalar_of_mem_Icc ⟨by linarith [th.sNeg0_lt_zero, th.zero_lt_sPos0], le_rfl⟩
    exact hp ▸ le_csSup hbdd ⟨th.sPos0, rfl⟩
  · have hn : forceScalar th th.sNeg0 = th.sNeg0 :=
      forceScalar_of_mem_Icc ⟨le_rfl, by linarith [th.sNeg0_lt_zero, th.zero_lt_sPos0]⟩
    exact hn ▸ le_csSup hbdd ⟨th.sNeg0, rfl⟩

private theorem abs_forceScalar_sub_le_of_le (th : StretchThresholds) {x y : ℝ} (hxy : x ≤ y) :
    |forceScalar th x - forceScalar th y| ≤ constitutiveLipConst th * (y - x) := by
  have hL0 : 0 ≤ constitutiveLipConst th := (constitutiveLipConst_pos th).le
  have hL1 : 1 ≤ constitutiveLipConst th := one_le_constitutiveLipConst th
  have hLneg : |th.sNeg0| / (th.sNeg0 - th.sNeg1) ≤ constitutiveLipConst th :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hLpos : th.sPos0 / (th.sPos1 - th.sPos0) ≤ constitutiveLipConst th := by
    calc th.sPos0 / (th.sPos1 - th.sPos0)
        ≤ max 1 th.sPos0 / (th.sPos1 - th.sPos0) :=
          div_le_div_of_nonneg_right (le_max_right _ _) th.sPos1_sub_sPos0_pos.le
      _ ≤ constitutiveLipConst th := (le_max_left _ _).trans (le_max_right _ _)
  have seg1 : ∀ u v, u ≤ v → v ≤ th.sNeg1 →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v huv hv
    rw [forceScalar_of_le_sNeg1 (huv.trans hv), forceScalar_of_le_sNeg1 hv, sub_self, abs_zero]
    exact mul_nonneg hL0 (sub_nonneg.mpr huv)
  have seg2 : ∀ u v, th.sNeg1 ≤ u → u ≤ v → v ≤ th.sNeg0 →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv hv
    rw [forceScalar_of_mem_Icc_neg ⟨hu, huv.trans hv⟩,
      forceScalar_of_mem_Icc_neg ⟨hu.trans huv, hv⟩]
    have hrewrite : th.sNeg0 * (u - th.sNeg1) / (th.sNeg0 - th.sNeg1) -
        th.sNeg0 * (v - th.sNeg1) / (th.sNeg0 - th.sNeg1) =
        th.sNeg0 / (th.sNeg0 - th.sNeg1) * (u - v) := by ring
    rw [hrewrite, abs_mul, abs_div, abs_of_pos th.sNeg0_sub_sNeg1_pos, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_right hLneg (sub_nonneg.mpr huv)
  have seg3 : ∀ u v, th.sNeg0 ≤ u → u ≤ v → v ≤ th.sPos0 →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv hv
    rw [forceScalar_of_mem_Icc ⟨hu, huv.trans hv⟩, forceScalar_of_mem_Icc ⟨hu.trans huv, hv⟩,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    nlinarith
  have seg4 : ∀ u v, th.sPos0 ≤ u → u ≤ v → v ≤ th.sPos1 →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv hv
    rw [forceScalar_of_mem_Icc_pos ⟨hu, huv.trans hv⟩,
      forceScalar_of_mem_Icc_pos ⟨hu.trans huv, hv⟩]
    have hrewrite : th.sPos0 * (th.sPos1 - u) / (th.sPos1 - th.sPos0) -
        th.sPos0 * (th.sPos1 - v) / (th.sPos1 - th.sPos0) =
        th.sPos0 / (th.sPos1 - th.sPos0) * (v - u) := by ring
    rw [hrewrite, abs_of_nonneg (mul_nonneg (div_nonneg th.zero_lt_sPos0.le
      th.sPos1_sub_sPos0_pos.le) (sub_nonneg.mpr huv))]
    exact mul_le_mul_of_nonneg_right hLpos (sub_nonneg.mpr huv)
  have seg5 : ∀ u v, th.sPos1 ≤ u → u ≤ v →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv
    rw [forceScalar_of_ge_sPos1 hu, forceScalar_of_ge_sPos1 (hu.trans huv), sub_self, abs_zero]
    exact mul_nonneg hL0 (sub_nonneg.mpr huv)
  have glue : ∀ {a b c : ℝ},
      |forceScalar th a - forceScalar th b| ≤ constitutiveLipConst th * (b - a) →
      |forceScalar th b - forceScalar th c| ≤ constitutiveLipConst th * (c - b) →
      |forceScalar th a - forceScalar th c| ≤ constitutiveLipConst th * (c - a) := by
    intro a b c h1 h2
    linarith [abs_sub_le (forceScalar th a) (forceScalar th b) (forceScalar th c)]
  have from_sPos0 : ∀ u v, th.sPos0 ≤ u → u ≤ v →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv
    by_cases hv : v ≤ th.sPos1
    · exact seg4 u v hu huv hv
    · push Not at hv
      by_cases hu1 : th.sPos1 ≤ u
      · exact seg5 u v hu1 huv
      · exact glue (seg4 u th.sPos1 hu (le_of_not_ge hu1) le_rfl)
          (seg5 th.sPos1 v le_rfl hv.le)
  have from_sNeg0 : ∀ u v, th.sNeg0 ≤ u → u ≤ v →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv
    by_cases hv : v ≤ th.sPos0
    · exact seg3 u v hu huv hv
    · push Not at hv
      by_cases hu1 : th.sPos0 ≤ u
      · exact from_sPos0 u v hu1 huv
      · exact glue (seg3 u th.sPos0 hu (le_of_not_ge hu1) le_rfl)
          (from_sPos0 th.sPos0 v le_rfl hv.le)
  have from_sNeg1 : ∀ u v, th.sNeg1 ≤ u → u ≤ v →
      |forceScalar th u - forceScalar th v| ≤ constitutiveLipConst th * (v - u) := by
    intro u v hu huv
    by_cases hv : v ≤ th.sNeg0
    · exact seg2 u v hu huv hv
    · push Not at hv
      by_cases hu1 : th.sNeg0 ≤ u
      · exact from_sNeg0 u v hu1 huv
      · exact glue (seg2 u th.sNeg0 hu (le_of_not_ge hu1) le_rfl)
          (from_sNeg0 th.sNeg0 v le_rfl hv.le)
  by_cases hy : y ≤ th.sNeg1
  · exact seg1 x y hxy hy
  · push Not at hy
    by_cases hx : th.sNeg1 ≤ x
    · exact from_sNeg1 x y hx hxy
    · exact glue (seg1 x th.sNeg1 (le_of_not_ge hx) le_rfl) (from_sNeg1 th.sNeg1 y le_rfl hy.le)

/-- Global Lipschitz difference bound $|g(s_1) - g(s_2)| \le \ell |s_1 - s_2|$ for the relaxed
force scalar. -/
theorem abs_forceScalar_sub_le (th : StretchThresholds) (s₁ s₂ : ℝ) :
    |forceScalar th s₁ - forceScalar th s₂| ≤ constitutiveLipConst th * |s₁ - s₂| := by
  rcases le_total s₁ s₂ with h | h
  · rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_forceScalar_sub_le_of_le th h
  · rw [abs_sub_comm (forceScalar th s₁), abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_forceScalar_sub_le_of_le th h

/-- The relaxed force scalar $g$ is Lipschitz continuous with constant $\ell$. -/
theorem lipschitzWith_forceScalar (th : StretchThresholds) :
    LipschitzWith (constitutiveLipConst th).toNNReal (forceScalar th) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  simpa [Real.dist_eq, Real.coe_toNNReal _ (constitutiveLipConst_pos th).le] using
    abs_forceScalar_sub_le th s₁ s₂

/-- Global Lipschitz difference bound $|\mu(s_1) - \mu(s_2)| \le \ell |s_1 - s_2|$ for the damage
function. -/
theorem abs_damageFunc_sub_le (th : StretchThresholds) (s₁ s₂ : ℝ) :
    |damageFunc th s₁ - damageFunc th s₂| ≤ constitutiveLipConst th * |s₁ - s₂| := by
  rw [damageFunc_eq_clamp, damageFunc_eq_clamp]
  have hcdist :
      |min th.sPos1 (max th.sPos0 s₁) - min th.sPos1 (max th.sPos0 s₂)| ≤ |s₁ - s₂| := by
    simpa [Real.dist_eq] using
      ((LipschitzWith.const th.sPos1).min
        ((LipschitzWith.const th.sPos0).max LipschitzWith.id)).dist_le_mul s₁ s₂
  have hrew : (th.sPos1 - min th.sPos1 (max th.sPos0 s₁)) / (th.sPos1 - th.sPos0) -
      (th.sPos1 - min th.sPos1 (max th.sPos0 s₂)) / (th.sPos1 - th.sPos0) =
      (min th.sPos1 (max th.sPos0 s₂) - min th.sPos1 (max th.sPos0 s₁)) /
        (th.sPos1 - th.sPos0) := by ring
  have h1le : 1 / (th.sPos1 - th.sPos0) ≤ constitutiveLipConst th := by
    calc 1 / (th.sPos1 - th.sPos0)
        ≤ max 1 th.sPos0 / (th.sPos1 - th.sPos0) :=
          div_le_div_of_nonneg_right (le_max_left _ _) th.sPos1_sub_sPos0_pos.le
      _ ≤ constitutiveLipConst th := (le_max_left _ _).trans (le_max_right _ _)
  rw [hrew, abs_div, abs_of_pos th.sPos1_sub_sPos0_pos, abs_sub_comm]
  calc |min th.sPos1 (max th.sPos0 s₁) - min th.sPos1 (max th.sPos0 s₂)| / (th.sPos1 - th.sPos0)
      ≤ |s₁ - s₂| / (th.sPos1 - th.sPos0) :=
        div_le_div_of_nonneg_right hcdist th.sPos1_sub_sPos0_pos.le
    _ = 1 / (th.sPos1 - th.sPos0) * |s₁ - s₂| := by ring
    _ ≤ constitutiveLipConst th * |s₁ - s₂| :=
        mul_le_mul_of_nonneg_right h1le (abs_nonneg _)

/-- The damage function $\mu$ is Lipschitz continuous with constant $\ell$. -/
theorem lipschitzWith_damageFunc (th : StretchThresholds) :
    LipschitzWith (constitutiveLipConst th).toNNReal (damageFunc th) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  simpa [Real.dist_eq, Real.coe_toNNReal _ (constitutiveLipConst_pos th).le] using
    abs_damageFunc_sub_le th s₁ s₂

/-- Continuity of the relaxed force scalar $g$. -/
theorem continuous_forceScalar (th : StretchThresholds) : Continuous (forceScalar th) :=
  (lipschitzWith_forceScalar th).continuous

/-- Continuity of the damage function $\mu$. -/
theorem continuous_damageFunc (th : StretchThresholds) : Continuous (damageFunc th) :=
  (lipschitzWith_damageFunc th).continuous

/-- Borel measurability of the relaxed force scalar $g$. -/
theorem measurable_forceScalar (th : StretchThresholds) : Measurable (forceScalar th) :=
  (continuous_forceScalar th).measurable

/-- Borel measurability of the damage function $\mu$. -/
theorem measurable_damageFunc (th : StretchThresholds) : Measurable (damageFunc th) :=
  (continuous_damageFunc th).measurable

/-! ### Micromodulus kernel classes and radial ball integral estimates -/

/-- Weighted kernel integral constant $\mathcal{L} = \int_{\mathbb{R}^d} \omega(\|\zeta\|_2) /
\|\zeta\|_2\,\mathrm{d}\zeta$. -/
noncomputable def kernelConstL (d : ℕ) (ω : ℝ → ℝ) : ℝ :=
  ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ / ‖ζ‖

/-- Explicit integral formula for `kernelConstL`. -/
theorem kernelConstL_def (d : ℕ) (ω : ℝ → ℝ) :
    kernelConstL d ω = ∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖ / ‖ζ‖ := by rfl

/-- Standing integrability and non-negativity assumptions on a radial micromodulus kernel
$\omega : \mathbb{R} \to \mathbb{R}$. -/
structure IsKernelIntegrable (d : ℕ) (ω : ℝ → ℝ) : Prop where
  /-- Borel measurability of $\omega$. -/
  measurable : Measurable ω
  /-- Non-negativity $\omega(r) \ge 0$ for all positive radii $r > 0$. -/
  nonneg : ∀ r > 0, 0 ≤ ω r
  /-- Integrability of $\zeta \mapsto \omega(\|\zeta\|_2) / \|\zeta\|_2$ on $\mathbb{R}^d$. -/
  integrable : MeasureTheory.Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖ / ‖ζ‖)

/-- Admissible horizon-supported micromodulus kernel vanishing outside the horizon $\delta > 0$. -/
structure IsAdmissibleKernel (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : Prop extends
    IsKernelIntegrable d ω where
  /-- Strictly positive interaction horizon $\delta > 0$. -/
  delta_pos : 0 < δ
  /-- Compact horizon support $\omega(r) = 0$ for all $r > \delta$. -/
  support_le : ∀ r > δ, ω r = 0

/-- Monotone integrable micromodulus kernel non-increasing on $(0, \infty)$. -/
structure IsMonotoneKernel (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : Prop extends
    IsKernelIntegrable d ω where
  /-- Strictly positive horizon parameter $\delta > 0$. -/
  delta_pos : 0 < δ
  /-- Monotone non-increasing profile on $(0, \infty)$. -/
  antitoneOn : AntitoneOn ω (Set.Ioi 0)

/-- Convergent discretization kernel combining horizon support with monotonicity on
$(0, \infty)$. -/
structure IsConvergentKernel (d : ℕ) (δ : ℝ) (ω : ℝ → ℝ) : Prop extends
    IsAdmissibleKernel d δ ω where
  /-- Monotone non-increasing profile on $(0, \infty)$. -/
  antitoneOn : AntitoneOn ω (Set.Ioi 0)

/-- Forgetful projection from `IsConvergentKernel` to `IsMonotoneKernel`. -/
theorem IsConvergentKernel.toIsMonotoneKernel {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (h : IsConvergentKernel d δ ω) : IsMonotoneKernel d δ ω :=
  ⟨h.toIsKernelIntegrable, h.delta_pos, h.antitoneOn⟩

/-- Non-negativity $\mathcal{L} \ge 0$ of the kernel moment constant. -/
theorem kernelConstL_nonneg {d : ℕ} {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω) :
    0 ≤ kernelConstL d ω := by
  refine integral_nonneg fun ζ ↦ ?_
  by_cases hζ : ζ = 0
  · simp [hζ]
  · exact div_nonneg (hω.nonneg ‖ζ‖ (norm_pos_iff.mpr hζ)) (norm_nonneg ζ)

/-- Any integrable kernel $\omega(\|\cdot\|_2)$ is integrable on every ball $B_r(0)$. -/
theorem integrableOn_ball_kernel {d : ℕ} {ω : ℝ → ℝ} (hω : IsKernelIntegrable d ω) (r : ℝ) :
    MeasureTheory.IntegrableOn (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr]
  · rcases eq_or_ne d 0 with rfl | hd
    · exact Integrable.integrableOn Integrable.of_finite
    · have : NeZero d := ⟨hd⟩
      refine ((hω.integrable.const_mul r).integrableOn).mono'
        (hω.measurable.comp continuous_norm.measurable).aestronglyMeasurable ?_
      have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 r), ζ ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [h0, ae_restrict_mem measurableSet_ball] with ζ hζ hball
      have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      have hnn : 0 ≤ ω ‖ζ‖ := hω.nonneg ‖ζ‖ hpos
      have hlt : ‖ζ‖ ≤ r := (mem_ball_zero_iff.mp hball).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc ω ‖ζ‖ = ‖ζ‖ * (ω ‖ζ‖ / ‖ζ‖) := (mul_div_cancel₀ _ hpos.ne').symm
        _ ≤ r * (ω ‖ζ‖ / ‖ζ‖) := mul_le_mul_of_nonneg_right hlt (div_nonneg hnn hpos.le)

/-- Ball integral bound $\int_{B_r(0)} \omega(\|\zeta\|_2)\,\mathrm{d}\zeta \le r \mathcal{L}$
for $r > 0$ in positive spatial dimension $d \ge 1$. -/
theorem setIntegral_ball_kernel_le {d : ℕ} [NeZero d] {ω : ℝ → ℝ}
    (hω : IsKernelIntegrable d ω) {r : ℝ} (hr : 0 < r) :
    (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ω ‖ζ‖) ≤ r * kernelConstL d ω := by
  have hdom : (∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ω ‖ζ‖) ≤
      ∫ ζ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, r * (ω ‖ζ‖ / ‖ζ‖) := by
    refine setIntegral_mono_ae_restrict (integrableOn_ball_kernel hω r)
      (hω.integrable.const_mul r).integrableOn ?_
    have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume.restrict (Metric.ball 0 r), ζ ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [h0, ae_restrict_mem measurableSet_ball] with ζ hζ hball
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    calc ω ‖ζ‖ = ‖ζ‖ * (ω ‖ζ‖ / ‖ζ‖) := (mul_div_cancel₀ _ hpos.ne').symm
      _ ≤ r * (ω ‖ζ‖ / ‖ζ‖) :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hball).le
          (div_nonneg (hω.nonneg ‖ζ‖ hpos) hpos.le)
  refine hdom.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  exact setIntegral_le_integral hω.integrable <| Filter.Eventually.of_forall fun ζ ↦ by
    by_cases hζ : ζ = 0
    · simp [hζ]
    · exact div_nonneg (hω.nonneg ‖ζ‖ (norm_pos_iff.mpr hζ)) (norm_nonneg ζ)

/-- Global integrability of $\zeta \mapsto \omega(\|\zeta\|_2)$ on $\mathbb{R}^d$ for any
admissible horizon-supported kernel. -/
theorem integrable_admissibleKernel {d : ℕ} {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) :
    MeasureTheory.Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ ω ‖ζ‖) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact Integrable.of_finite
  · have : NeZero d := ⟨hd⟩
    refine (hω.integrable.const_mul δ).mono'
      (hω.measurable.comp continuous_norm.measurable).aestronglyMeasurable ?_
    have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume, ζ ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [h0] with ζ hζ
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hnn : 0 ≤ ω ‖ζ‖ := hω.nonneg ‖ζ‖ hpos
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hle : ‖ζ‖ ≤ δ
    · calc ω ‖ζ‖ = ‖ζ‖ * (ω ‖ζ‖ / ‖ζ‖) := (mul_div_cancel₀ _ hpos.ne').symm
        _ ≤ δ * (ω ‖ζ‖ / ‖ζ‖) := mul_le_mul_of_nonneg_right hle (div_nonneg hnn hpos.le)
    · rw [hω.support_le ‖ζ‖ (not_le.mp hle), zero_div, mul_zero]

/-- Global integral bound $\int_{\mathbb{R}^d} \omega(\|\zeta\|_2)\,\mathrm{d}\zeta \le
\delta \mathcal{L}$ for an admissible horizon-supported kernel in dimension $d \ge 1$. -/
theorem integral_admissibleKernel_le {d : ℕ} [NeZero d] {δ : ℝ} {ω : ℝ → ℝ}
    (hω : IsAdmissibleKernel d δ ω) :
    (∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖) ≤ δ * kernelConstL d ω := by
  calc (∫ ζ : EuclideanSpace ℝ (Fin d), ω ‖ζ‖)
      ≤ ∫ ζ : EuclideanSpace ℝ (Fin d), δ * (ω ‖ζ‖ / ‖ζ‖) := by
        refine integral_mono_ae (integrable_admissibleKernel hω) (hω.integrable.const_mul δ) ?_
        have h0 : ∀ᵐ ζ : EuclideanSpace ℝ (Fin d) ∂volume, ζ ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [h0] with ζ hζ
        have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
        by_cases hle : ‖ζ‖ ≤ δ
        · calc ω ‖ζ‖ = ‖ζ‖ * (ω ‖ζ‖ / ‖ζ‖) := (mul_div_cancel₀ _ hpos.ne').symm
            _ ≤ δ * (ω ‖ζ‖ / ‖ζ‖) :=
              mul_le_mul_of_nonneg_right hle (div_nonneg (hω.nonneg ‖ζ‖ hpos) hpos.le)
        · simp [hω.support_le ‖ζ‖ (not_le.mp hle)]
    _ = δ * kernelConstL d ω := integral_const_mul δ _

end Papers.arxiv_2610_13355
