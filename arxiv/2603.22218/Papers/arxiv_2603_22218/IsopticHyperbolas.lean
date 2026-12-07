module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanori Nakazato, "Affine Angles via Area
   Cross Ratio and Isoptic Hyperbolas", arXiv:2603.22218, https://arxiv.org/abs/2603.22218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22218.Defs
public import Papers.arxiv_2603_22218.AngleAxioms
public import Papers.arxiv_2603_22218.TransformationGroups
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Isoptic Hyperbolas and Equivalent Representations

This module formalizes Section 5 and the Section 1 Main Theorem of Masanori Nakazato,
*Affine Angles via Area Cross Ratio and Isoptic Hyperbolas* (`arXiv:2603.22218v2`).

## Main declarations

* `Papers.arxiv_2603_22218.AffinePlaneWithDirections`: affine plane with basepoint and reference
  directions `(u, v)` (`affine-angles-acr.tex:1051-1061`, Definition 5).
* `Papers.arxiv_2603_22218.sigmaNorm_div_eq_exp_iff`,
  `Papers.arxiv_2603_22218.normA₀_mem_isopticHyperbola`,
  `Papers.arxiv_2603_22218.normB₀_mem_isopticHyperbola`,
  `Papers.arxiv_2603_22218.normalizedHyperbolaEq_iff_beta`: normalized isoptic hyperbola
  `p² - (q + β)² = 1 - β²` and `(q + coth θ)² - p² = 1 / sinh² θ`
  (`affine-angles-acr.tex:1120-1238`, Proposition 6, Corollary 1).
* `Papers.arxiv_2603_22218.sigmaNormA_pos_iff`, `Papers.arxiv_2603_22218.sigmaNormB_pos_iff`,
  `Papers.arxiv_2603_22218.sigmaNorm_neg_iff`,
  `Papers.arxiv_2603_22218.sigmaNorm_mul_pos_iff`,
  `Papers.arxiv_2603_22218.sigmaNorm_both_pos_iff`,
  `Papers.arxiv_2603_22218.normalizedHyperbolaEq_admissible_iff`,
  `Papers.arxiv_2603_22218.normalizedHyperbolaEq_branch_signs`,
  `Papers.arxiv_2603_22218.normalizedHyperbola_both_branches_nonempty`: sign conditions and
  admissible branches (`affine-angles-acr.tex:1307-1434`, Definition 6, Propositions 7–8).
* `Papers.arxiv_2603_22218.normalizeToDiag`, `Papers.arxiv_2603_22218.isopticHyperbolaEq`,
  `Papers.arxiv_2603_22218.isopticHyperbolaEq_center_coords_iff`,
  `Papers.arxiv_2603_22218.isopticHyperbola_asymptote_tendsto_zero`,
  `Papers.arxiv_2603_22218.equal_angle_set_eq_isopticHyperbola`,
  `Papers.arxiv_2603_22218.isopticHyperbola_iff_sigmaLambda_ratio_eq_exp`,
  `Papers.arxiv_2603_22218.fundamental_theorem_of_affine_angle_geometry`: Main Theorem 1,
  Main Theorem 2, and asymptote characterization (`affine-angles-acr.tex:95-119`, `1070-1087`,
  `1449-1466`).
* `Papers.arxiv_2603_22218.hyperbolicSectorArea`,
  `Papers.arxiv_2603_22218.hyperbolicSectorArea_eq_log`,
  `Papers.arxiv_2603_22218.hyperbolicSectorArea_eq_green_integral`,
  `Papers.arxiv_2603_22218.affineAngle_rectangular_hyperbola_eq_log`,
  `Papers.arxiv_2603_22218.affineAngle_rectangular_hyperbola_eq_integral`,
  `Papers.arxiv_2603_22218.affineAngle_rectangular_hyperbola_eq_sectorArea`,
  `Papers.arxiv_2603_22218.affineAngle_eq_half_log_sigmaLambda`,
  `Papers.arxiv_2603_22218.affineAngle_eq_half_log_signedArea`: equivalent representations via
  hyperbolic sector area on `xy = 1` and triangle area ratios on a transversal
  (`affine-angles-acr.tex:1494-1524`, Theorem 5.1).
* `Papers.arxiv_2603_22218.isopticHyperbolas_nonvacuity`: unconditional non-vacuity witness
  exhibiting concrete rational points on both branches of an admissible isoptic hyperbola.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Main Theorem 1 (Fundamental Theorem of Affine Angle Geometry, `affine-angles-acr.tex:95-119`):
  `fundamental_theorem_of_affine_angle_geometry`.
* Definition 5 (Affine plane with reference directions, `affine-angles-acr.tex:1051-1061`):
  `AffinePlaneWithDirections`.
* Proposition 6 (Hyperbolicity of the isoptic locus, `affine-angles-acr.tex:1120-1208`):
  `sigmaNorm_div_eq_exp_iff`, `normA₀_mem_isopticHyperbola`, `normB₀_mem_isopticHyperbola`,
  `one_sub_beta_sq_ne_zero`.
* Corollary 1 (`affine-angles-acr.tex:1210-1238`):
  `exp_ratio_eq_coth`, `normalizedHyperbolaEq`, `normalizedHyperbolaEq_iff_beta`.
* Definition 6 (Signed projection quantities, `affine-angles-acr.tex:1307-1320`):
  `sigmaNormA`, `sigmaNormB`.
* Proposition 7 (Sign conditions and connected components, `affine-angles-acr.tex:1322-1382`):
  `sigmaNormA_pos_iff`, `sigmaNormB_pos_iff`, `sigmaNorm_neg_iff`, `sigmaNorm_mul_pos_iff`,
  `sigmaNorm_both_pos_iff`.
* Proposition 8 (Admissible connected components, `affine-angles-acr.tex:1384-1434`):
  `normalizedHyperbolaEq_det_prod`, `normalizedHyperbolaEq_admissible_iff`,
  `normalizedHyperbolaEq_branch_signs`, `normalizedHyperbolaEq_angle_iff`,
  `normalizedHyperbola_both_branches_nonempty`.
* Main Theorem 2 (Shape of the isoptic locus, `affine-angles-acr.tex:1070-1087`, `1449-1466`):
  `normalizeToDiag`, `isopticHyperbolaEq`, `isopticHyperbolaEq_center_coords_iff`,
  `isopticHyperbola_asymptote_tendsto_zero`, `equal_angle_set_eq_isopticHyperbola`,
  `isopticHyperbola_iff_slopeRatio_eq_exp`, `isopticHyperbola_iff_sigmaLambda_ratio_eq_exp`.
* Theorem 5.1 (Equivalent representations, `affine-angles-acr.tex:1494-1524`):
  `hyperbolicSectorArea`, `hyperbolicSectorArea_eq_log`,
  `hyperbolicSectorArea_eq_green_integral`, `affineAngle_rectangular_hyperbola_eq_log`,
  `affineAngle_rectangular_hyperbola_eq_integral`,
  `affineAngle_rectangular_hyperbola_eq_sectorArea`,
  `affineAngle_eq_half_log_sigmaLambda`, `affineAngle_eq_half_log_signedArea`.

## Formalization notes

See `README.md` (`## Formalization Notes`, items 1 and 2: admissibility of both connected
components and non-parallelism of `AB` to `u, v`).
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization intervalIntegral

noncomputable section

/-! ### Section 5.1: Affine plane with reference directions -/

/-- Affine plane equipped with a distinguished basepoint `P` and linearly independent reference
directions `(u, v)`
(`arXiv:2603.22218v2`, Section 5.1, Definition 5, `affine-angles-acr.tex:1051-1061`). -/
@[ext] structure AffinePlaneWithDirections where
  /-- Distinguished basepoint `P ∈ ℝ²`. -/ basepoint : Plane
  /-- Pair of linearly independent reference directions `(u, v)`. -/ directions : RefDirections

/-- Reference line `U = P + ℝ u` through `A.basepoint`. -/
def AffinePlaneWithDirections.lineU (A : AffinePlaneWithDirections) : Set Plane :=
  {X | ∃ t : ℝ, X = A.basepoint + t • A.directions.u}

/-- Reference line `V = P + ℝ v` through `A.basepoint`. -/
def AffinePlaneWithDirections.lineV (A : AffinePlaneWithDirections) : Set Plane :=
  {X | ∃ t : ℝ, X = A.basepoint + t • A.directions.v}

/-- Membership characterization for `AffinePlaneWithDirections.lineU`. -/
@[simp] theorem AffinePlaneWithDirections.mem_lineU_iff (A : AffinePlaneWithDirections)
    (X : Plane) : X ∈ A.lineU ↔ ∃ t : ℝ, X = A.basepoint + t • A.directions.u := by
  have _ := A.basepoint; exact Iff.rfl

/-- Membership characterization for `AffinePlaneWithDirections.lineV`. -/
@[simp] theorem AffinePlaneWithDirections.mem_lineV_iff (A : AffinePlaneWithDirections)
    (X : Plane) : X ∈ A.lineV ↔ ∃ t : ℝ, X = A.basepoint + t • A.directions.v := by
  have _ := A.basepoint; exact Iff.rfl

/-! ### Section 5.2: Normalized isoptic hyperbola -/

/-- Normalized basepoint `A₀ = (-1, 0)`. -/
def normA₀ : Plane := mkPt (-1) 0

/-- Defining formula for `normA₀`. -/
theorem normA₀_def : normA₀ = mkPt (-1) 0 := by delta normA₀; rfl

/-- Normalized basepoint `B₀ = (1, 0)`. -/
def normB₀ : Plane := mkPt 1 0

/-- Defining formula for `normB₀`. -/
theorem normB₀_def : normB₀ = mkPt 1 0 := by delta normB₀; rfl

/-- Signed projection ratio `σ(L_{PA}) = (p - q + 1) / (p + q + 1)` under normalization
(`arXiv:2603.22218v2`, Section 5.3, Definition 6, `affine-angles-acr.tex:1307-1320`). -/
def sigmaNormA (p q : ℝ) : ℝ := (p - q + 1) / (p + q + 1)

/-- Defining formula for `sigmaNormA`. -/
theorem sigmaNormA_def (p q : ℝ) : sigmaNormA p q = (p - q + 1) / (p + q + 1) := by
  delta sigmaNormA; rfl

/-- Signed projection ratio `σ(L_{PB}) = (p - q - 1) / (p + q - 1)` under normalization
(`arXiv:2603.22218v2`, Section 5.3, Definition 6, `affine-angles-acr.tex:1307-1320`). -/
def sigmaNormB (p q : ℝ) : ℝ := (p - q - 1) / (p + q - 1)

/-- Defining formula for `sigmaNormB`. -/
theorem sigmaNormB_def (p q : ℝ) : sigmaNormB p q = (p - q - 1) / (p + q - 1) := by
  delta sigmaNormB; rfl

/-- Under `RefDirections.diag`, `canonicalSlopeRatio` of `normA₀ - mkPt p q` equals
`-sigmaNormA p q`. -/
theorem canonicalSlopeRatio_diag_normA₀ (p q : ℝ) :
    canonicalSlopeRatio RefDirections.diag (normA₀ - mkPt p q) = -sigmaNormA p q := by
  rw [canonicalSlopeRatio_def, normA₀_def, sigmaNormA_def, RefDirections.diag_u,
    RefDirections.diag_v, Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
  simp [Pi.sub_apply]; ring

/-- Under `RefDirections.diag`, `canonicalSlopeRatio` of `normB₀ - mkPt p q` equals
`-sigmaNormB p q`. -/
theorem canonicalSlopeRatio_diag_normB₀ (p q : ℝ) :
    canonicalSlopeRatio RefDirections.diag (normB₀ - mkPt p q) = -sigmaNormB p q := by
  rw [canonicalSlopeRatio_def, normB₀_def, sigmaNormB_def, RefDirections.diag_u,
    RefDirections.diag_v, Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
  simp [Pi.sub_apply]; ring

/-- Quotient of canonical slope ratios for `normA₀ - mkPt p q` and `normB₀ - mkPt p q`. -/
theorem canonicalSlopeRatio_diag_div (p q : ℝ) :
    canonicalSlopeRatio RefDirections.diag (normA₀ - mkPt p q) /
      canonicalSlopeRatio RefDirections.diag (normB₀ - mkPt p q) =
      sigmaNormA p q / sigmaNormB p q := by
  rw [canonicalSlopeRatio_diag_normA₀, canonicalSlopeRatio_diag_normB₀, neg_div_neg_eq]

/-- `SameComponent` under `RefDirections.diag` for `normA₀ - mkPt p q` and `normB₀ - mkPt p q`
is equivalent to `0 < sigmaNormA p q * sigmaNormB p q`. -/
theorem sameComponent_diag_norm_iff (p q : ℝ) :
    SameComponent RefDirections.diag (normA₀ - mkPt p q) (normB₀ - mkPt p q) ↔
      0 < sigmaNormA p q * sigmaNormB p q := by
  rw [sameComponent_iff, canonicalSlopeRatio_diag_normA₀, canonicalSlopeRatio_diag_normB₀,
    neg_mul_neg]

private theorem exp_two_mul_ne_one {θ : ℝ} (hθ : θ ≠ 0) : Real.exp (2 * θ) ≠ 1 := by
  intro h1; have h0 := congrArg Real.log h1
  rw [Real.log_exp, Real.log_one] at h0; exact mul_ne_zero two_ne_zero hθ h0

/-- **Hyperbolicity of the isoptic locus** (`arXiv:2603.22218v2`, Section 5.2,
Proposition 6, `affine-angles-acr.tex:1120-1208`): for `θ ≠ 0` and `(p, q)` off the four reference
asymptote lines `p ± q = ±1`, `sigmaNormA p q / sigmaNormB p q = exp (2 * θ)` is equivalent to
`p ^ 2 - (q + β) ^ 2 = 1 - β ^ 2` where `β = (exp (2 * θ) + 1) / (exp (2 * θ) - 1)`. -/
theorem sigmaNorm_div_eq_exp_iff {θ p q : ℝ} (hθ : θ ≠ 0)
    (hpq1 : p + q + 1 ≠ 0) (hpq4 : p - q - 1 ≠ 0) :
    sigmaNormA p q / sigmaNormB p q = Real.exp (2 * θ) ↔
      let β := (Real.exp (2 * θ) + 1) / (Real.exp (2 * θ) - 1)
      p ^ 2 - (q + β) ^ 2 = 1 - β ^ 2 := by
  dsimp only
  set lam := Real.exp (2 * θ)
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr (exp_two_mul_ne_one hθ)
  rw [sigmaNormA_def, sigmaNormB_def, div_div_div_eq, div_eq_iff (mul_ne_zero hpq1 hpq4)]
  have hid : lam * ((p + q + 1) * (p - q - 1)) - (p - q + 1) * (p + q - 1) =
      (lam - 1) *
        (p ^ 2 - (q + (lam + 1) / (lam - 1)) ^ 2 - (1 - ((lam + 1) / (lam - 1)) ^ 2)) := by
    field_simp [hlam_sub]; ring
  rw [← sub_eq_zero (b := 1 - ((lam + 1) / (lam - 1)) ^ 2),
    ← sub_eq_zero (b := lam * ((p + q + 1) * (p - q - 1))), ← neg_eq_zero, neg_sub, hid,
    mul_eq_zero_iff_left hlam_sub, sub_eq_zero]

/-- `normA₀ = (-1, 0)` lies on `p ^ 2 - (q + β) ^ 2 = 1 - β ^ 2`. -/
theorem normA₀_mem_isopticHyperbola (β : ℝ) :
    (normA₀ 0) ^ 2 - (normA₀ 1 + β) ^ 2 = 1 - β ^ 2 := by simp [normA₀_def]

/-- `normB₀ = (1, 0)` lies on `p ^ 2 - (q + β) ^ 2 = 1 - β ^ 2`. -/
theorem normB₀_mem_isopticHyperbola (β : ℝ) :
    (normB₀ 0) ^ 2 - (normB₀ 1 + β) ^ 2 = 1 - β ^ 2 := by simp [normB₀_def]

/-- Non-degeneracy of the isoptic conic: `1 - β ^ 2 ≠ 0` whenever `θ ≠ 0`. -/
theorem one_sub_beta_sq_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    1 - ((Real.exp (2 * θ) + 1) / (Real.exp (2 * θ) - 1)) ^ 2 ≠ 0 := by
  set lam := Real.exp (2 * θ)
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr (exp_two_mul_ne_one hθ)
  have hid : 1 - ((lam + 1) / (lam - 1)) ^ 2 = -(4 * lam / (lam - 1) ^ 2) := by
    field_simp [hlam_sub]; ring
  rw [hid, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt (Real.exp_pos _)))
    (pow_ne_zero 2 hlam_sub)

/-- Identity `(exp (2 * θ) + 1) / (exp (2 * θ) - 1) = Real.coth θ` for `θ ≠ 0`
(`arXiv:2603.22218v2`, Section 5.2, Corollary 1, `affine-angles-acr.tex:1210-1238`). -/
theorem exp_ratio_eq_coth {θ : ℝ} (hθ : θ ≠ 0) :
    (Real.exp (2 * θ) + 1) / (Real.exp (2 * θ) - 1) = Real.coth θ := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
  have hsub_ne : (Real.exp θ - Real.exp (-θ)) / 2 ≠ 0 := by
    rw [← Real.sinh_eq]; exact Real.sinh_ne_zero.mpr hθ
  have h2θ : Real.exp (2 * θ) = Real.exp θ * Real.exp θ := by rw [two_mul, Real.exp_add]
  have hinv : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_div_iff (sub_ne_zero.mpr (exp_two_mul_ne_one hθ)) hsub_ne, h2θ]
  linear_combination -Real.exp θ * hinv

/-- Identity `1 - Real.coth θ ^ 2 = -(1 / Real.sinh θ ^ 2)` for `θ ≠ 0`. -/
theorem one_sub_coth_sq {θ : ℝ} (hθ : θ ≠ 0) :
    1 - Real.coth θ ^ 2 = -(1 / Real.sinh θ ^ 2) := by
  have h := Real.coth_sq_sub_one hθ; linarith

/-- Normalized isoptic hyperbola equation `(q + Real.coth θ) ^ 2 - p ^ 2 = 1 / Real.sinh θ ^ 2`. -/
def normalizedHyperbolaEq (θ p q : ℝ) : Prop :=
  (q + Real.coth θ) ^ 2 - p ^ 2 = 1 / Real.sinh θ ^ 2

/-- Defining equivalence for `normalizedHyperbolaEq`. -/
theorem normalizedHyperbolaEq_iff (θ p q : ℝ) :
    normalizedHyperbolaEq θ p q ↔ (q + Real.coth θ) ^ 2 - p ^ 2 = 1 / Real.sinh θ ^ 2 := by
  delta normalizedHyperbolaEq; rfl

/-- **Hyperbolic cotangent form of the normalized isoptic hyperbola** (`arXiv:2603.22218v2`,
Section 5.2, Corollary 1, `affine-angles-acr.tex:1210-1238`). -/
theorem normalizedHyperbolaEq_iff_beta {θ p q : ℝ} (hθ : θ ≠ 0) :
    let β := (Real.exp (2 * θ) + 1) / (Real.exp (2 * θ) - 1)
    p ^ 2 - (q + β) ^ 2 = 1 - β ^ 2 ↔ normalizedHyperbolaEq θ p q := by
  dsimp only
  rw [exp_ratio_eq_coth hθ, one_sub_coth_sq hθ, normalizedHyperbolaEq_iff]
  constructor <;> intro h <;> linarith

/-! ### Section 5.3: Sign conditions and admissible connected components -/

/-- **Sign condition (i)** (`arXiv:2603.22218v2`, Section 5.3,
Proposition 7, `affine-angles-acr.tex:1322-1382`): `0 < sigmaNormA p q ↔ |q| < |p + 1|`. -/
theorem sigmaNormA_pos_iff {p q : ℝ} (hpq1 : p + q + 1 ≠ 0) :
    0 < sigmaNormA p q ↔ |q| < |p + 1| := by
  rw [sigmaNormA_def, div_pos_iff_mul_pos hpq1]
  have hid : (p - q + 1) * (p + q + 1) = (p + 1) ^ 2 - q ^ 2 := by ring
  rw [hid, sub_pos, sq_lt_sq]

/-- **Sign condition (ii)** (`arXiv:2603.22218v2`, Section 5.3,
Proposition 7, `affine-angles-acr.tex:1322-1382`): `0 < sigmaNormB p q ↔ |q| < |p - 1|`. -/
theorem sigmaNormB_pos_iff {p q : ℝ} (hpq2 : p + q - 1 ≠ 0) :
    0 < sigmaNormB p q ↔ |q| < |p - 1| := by
  rw [sigmaNormB_def, div_pos_iff_mul_pos hpq2]
  have hid : (p - q - 1) * (p + q - 1) = (p - 1) ^ 2 - q ^ 2 := by ring
  rw [hid, sub_pos, sq_lt_sq]

/-- **Sign condition (iii)** (`arXiv:2603.22218v2`, Section 5.3,
Proposition 7, `affine-angles-acr.tex:1322-1382`): negative sign conditions for `sigmaNormA` and
`sigmaNormB`. -/
theorem sigmaNorm_neg_iff {p q : ℝ} (hpq1 : p + q + 1 ≠ 0) (hpq2 : p + q - 1 ≠ 0) :
    (sigmaNormA p q < 0 ↔ |p + 1| < |q|) ∧ (sigmaNormB p q < 0 ↔ |p - 1| < |q|) := by
  refine ⟨?_, ?_⟩
  · rw [sigmaNormA_def, div_neg_iff_mul_neg hpq1]
    have hid : (p - q + 1) * (p + q + 1) = (p + 1) ^ 2 - q ^ 2 := by ring
    rw [hid, sub_neg, sq_lt_sq]
  · rw [sigmaNormB_def, div_neg_iff_mul_neg hpq2]
    have hid : (p - q - 1) * (p + q - 1) = (p - 1) ^ 2 - q ^ 2 := by ring
    rw [hid, sub_neg, sq_lt_sq]

/-- **Sign condition (iv)** (`arXiv:2603.22218v2`, Section 5.3,
Proposition 7, `affine-angles-acr.tex:1322-1382`): `0 < sigmaNormA p q * sigmaNormB p q` is
equivalent to `0 < ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2)`. -/
theorem sigmaNorm_mul_pos_iff {p q : ℝ} (hpq1 : p + q + 1 ≠ 0) (hpq2 : p + q - 1 ≠ 0) :
    0 < sigmaNormA p q * sigmaNormB p q ↔ 0 < ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) := by
  rw [sigmaNormA_def, sigmaNormB_def, div_mul_div_comm,
    div_pos_iff_mul_pos (mul_ne_zero hpq1 hpq2)]
  have hid : ((p - q + 1) * (p - q - 1)) * ((p + q + 1) * (p + q - 1)) =
      ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) := by ring
  rw [hid]

/-- **Sign condition (v)** (`arXiv:2603.22218v2`, Section 5.3,
Proposition 7, `affine-angles-acr.tex:1322-1382`): both rays lie in the positive component if and
only if `|q| < |p + 1|` and `|q| < |p - 1|`. -/
theorem sigmaNorm_both_pos_iff {p q : ℝ} (hpq1 : p + q + 1 ≠ 0) (hpq2 : p + q - 1 ≠ 0) :
    (0 < sigmaNormA p q ∧ 0 < sigmaNormB p q) ↔ (|q| < |p + 1| ∧ |q| < |p - 1|) :=
  and_congr (sigmaNormA_pos_iff hpq1) (sigmaNormB_pos_iff hpq2)

/-- Fundamental identity along the normalized isoptic hyperbola:
`((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) = 4 * q ^ 2 / Real.sinh θ ^ 2`. -/
theorem normalizedHyperbolaEq_det_prod {θ p q : ℝ} (hθ : θ ≠ 0)
    (hhyp : normalizedHyperbolaEq θ p q) :
    ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) = 4 * q ^ 2 / Real.sinh θ ^ 2 := by
  rw [normalizedHyperbolaEq_iff] at hhyp
  have hcoth : Real.coth θ ^ 2 - 1 = 1 / Real.sinh θ ^ 2 := Real.coth_sq_sub_one hθ
  have hmid : p ^ 2 - q ^ 2 - 1 = 2 * q * Real.coth θ := by linear_combination -hhyp + hcoth
  calc ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2)
      = (p ^ 2 - q ^ 2 - 1) ^ 2 - 4 * q ^ 2 := by ring
    _ = (2 * q * Real.coth θ) ^ 2 - 4 * q ^ 2 := by rw [hmid]
    _ = 4 * q ^ 2 * (Real.coth θ ^ 2 - 1) := by ring
    _ = 4 * q ^ 2 / Real.sinh θ ^ 2 := by rw [hcoth]; ring

/-- Along the normalized isoptic hyperbola, `0 < sigmaNormA p q * sigmaNormB p q` holds if and
only if `mkPt p q ≠ normA₀` and `mkPt p q ≠ normB₀` (`arXiv:2603.22218v2`, Section 5.3,
Proposition 8, `affine-angles-acr.tex:1384-1434`). -/
theorem normalizedHyperbolaEq_admissible_iff {θ p q : ℝ} (hθ : θ ≠ 0)
    (hhyp : normalizedHyperbolaEq θ p q) :
    0 < sigmaNormA p q * sigmaNormB p q ↔ mkPt p q ≠ normA₀ ∧ mkPt p q ≠ normB₀ := by
  have hdet := normalizedHyperbolaEq_det_prod hθ hhyp
  have hsinh : Real.sinh θ ≠ 0 := Real.sinh_ne_zero.mpr hθ
  constructor
  · intro hpos
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · have hp : p = -1 := by simpa [normA₀_def] using congrFun hA 0
      have hq : q = 0 := by simpa [normA₀_def] using congrFun hA 1
      rw [hp, hq, sigmaNormA_def] at hpos; norm_num at hpos
    · have hp : p = 1 := by simpa [normB₀_def] using congrFun hB 0
      have hq : q = 0 := by simpa [normB₀_def] using congrFun hB 1
      rw [hp, hq, sigmaNormB_def] at hpos; norm_num at hpos
  · rintro ⟨hA, hB⟩
    have hq0 : q ≠ 0 := by
      intro hq; rw [hq] at hdet
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        sub_zero] at hdet
      rcases mul_eq_zero.mp hdet with h1 | h2
      · apply hA; apply plane_ext <;> simp [normA₀_def, hq]; linarith [sq_eq_zero_iff.mp h1]
      · apply hB; apply plane_ext <;> simp [normB₀_def, hq]; linarith [sq_eq_zero_iff.mp h2]
    have hq_pos : ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) ≠ 0 := by
      rw [hdet]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0)) (pow_ne_zero 2 hsinh)
    have hpq1 : p + q + 1 ≠ 0 := fun h0 => hq_pos (by
      have hfac : (p + 1) ^ 2 - q ^ 2 = (p - q + 1) * (p + q + 1) := by ring
      rw [hfac, h0, mul_zero, zero_mul])
    have hpq2 : p + q - 1 ≠ 0 := fun h0 => hq_pos (by
      have hfac : (p - 1) ^ 2 - q ^ 2 = (p - q - 1) * (p + q - 1) := by ring
      rw [hfac, h0, mul_zero, mul_zero])
    rw [sigmaNorm_mul_pos_iff hpq1 hpq2, hdet]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hq0)) (sq_pos_of_ne_zero hsinh)

private theorem sigmaNorm_mul_denoms_ne_zero {p q : ℝ}
    (hmul : 0 < sigmaNormA p q * sigmaNormB p q) :
    p + q + 1 ≠ 0 ∧ p + q - 1 ≠ 0 ∧ p - q - 1 ≠ 0 :=
  ⟨fun h0 => by rw [sigmaNormA_def, h0, div_zero, zero_mul] at hmul; exact lt_irrefl 0 hmul,
   fun h0 => by rw [sigmaNormB_def, h0, div_zero, mul_zero] at hmul; exact lt_irrefl 0 hmul,
   fun h0 => by rw [sigmaNormB_def, h0, zero_div, mul_zero] at hmul; exact lt_irrefl 0 hmul⟩

/-- Equivalence between the normalized admissible isoptic condition
`affineAngle RefDirections.diag P normA₀ normB₀ = θ` and `normalizedHyperbolaEq θ (P 0) (P 1)`. -/
theorem normalizedHyperbolaEq_angle_iff {θ : ℝ} (hθ : θ ≠ 0) (P : Plane) :
    (P ≠ normA₀ ∧ P ≠ normB₀ ∧
      SameComponent RefDirections.diag (normA₀ - P) (normB₀ - P) ∧
      affineAngle RefDirections.diag P normA₀ normB₀ = θ) ↔
      (P ≠ normA₀ ∧ P ≠ normB₀ ∧ normalizedHyperbolaEq θ (P 0) (P 1)) := by
  have hP : P = mkPt (P 0) (P 1) := (mkPt_coords P).symm
  constructor
  · rintro ⟨hA, hB, hsc, hang⟩
    refine ⟨hA, hB, ?_⟩
    rw [hP] at hsc hang
    have hmul := (sameComponent_diag_norm_iff (P 0) (P 1)).mp hsc
    obtain ⟨hpq1, hpq2, hpq4⟩ := sigmaNorm_mul_denoms_ne_zero hmul
    rw [affineAngle_def, canonicalSlopeRatio_diag_div] at hang
    have hlog : Real.log (sigmaNormA (P 0) (P 1) / sigmaNormB (P 0) (P 1)) = 2 * θ := by linarith
    have hexp : sigmaNormA (P 0) (P 1) / sigmaNormB (P 0) (P 1) = Real.exp (2 * θ) := by
      rw [← hlog, Real.exp_log]
      rw [sigmaNormA_def, sigmaNormB_def, div_pos_iff_mul_pos (div_ne_zero hpq4 hpq2),
        ← sigmaNormA_def, ← sigmaNormB_def]
      exact hmul
    exact (normalizedHyperbolaEq_iff_beta hθ).mp
      ((sigmaNorm_div_eq_exp_iff hθ hpq1 hpq4).mp hexp)
  · rintro ⟨hA, hB, hhyp⟩
    have hmul := (normalizedHyperbolaEq_admissible_iff hθ hhyp).mpr ⟨hP ▸ hA, hP ▸ hB⟩
    obtain ⟨hpq1, _, hpq4⟩ := sigmaNorm_mul_denoms_ne_zero hmul
    have hexp := (sigmaNorm_div_eq_exp_iff hθ hpq1 hpq4).mpr
      ((normalizedHyperbolaEq_iff_beta hθ).mpr hhyp)
    refine ⟨hA, hB, ?_, ?_⟩
    · rw [hP, sameComponent_diag_norm_iff]; exact hmul
    · rw [hP, affineAngle_def, canonicalSlopeRatio_diag_div, hexp, Real.log_exp]; ring

/-- Both connected branches (`0 < q + coth θ` and `q + coth θ < 0`) of the normalized isoptic
hyperbola contain admissible points `P ≠ normA₀, normB₀` with
`affineAngle RefDirections.diag P normA₀ normB₀ = θ` (`arXiv:2603.22218v2`, Section 5.3,
Proposition 8, `affine-angles-acr.tex:1384-1434`). -/
theorem normalizedHyperbola_both_branches_nonempty {θ : ℝ} (hθ : θ ≠ 0) :
    (∃ P : Plane, 0 < P 1 + Real.coth θ ∧ P ≠ normA₀ ∧ P ≠ normB₀ ∧
      SameComponent RefDirections.diag (normA₀ - P) (normB₀ - P) ∧
      affineAngle RefDirections.diag P normA₀ normB₀ = θ) ∧
    (∃ P : Plane, P 1 + Real.coth θ < 0 ∧ P ≠ normA₀ ∧ P ≠ normB₀ ∧
      SameComponent RefDirections.diag (normA₀ - P) (normB₀ - P) ∧
      affineAngle RefDirections.diag P normA₀ normB₀ = θ) := by
  have hs_pos : 0 < |Real.sinh θ| := abs_pos.mpr (Real.sinh_ne_zero.mpr hθ)
  have hs_sq : |Real.sinh θ| ^ 2 = Real.sinh θ ^ 2 := sq_abs (Real.sinh θ)
  have hne : ∀ y : ℝ, mkPt 0 y ≠ normA₀ ∧ mkPt 0 y ≠ normB₀ := fun y =>
    ⟨fun h => by have h0 := congrFun h 0; simp only [mkPt_zero, normA₀_def] at h0; norm_num at h0,
     fun h => by have h0 := congrFun h 0; simp only [mkPt_zero, normB₀_def] at h0; norm_num at h0⟩
  refine ⟨?_, ?_⟩
  · refine ⟨mkPt 0 (1 / |Real.sinh θ| - Real.coth θ), ?_, ?_⟩
    · simp only [mkPt_one, sub_add_cancel]; exact one_div_pos.mpr hs_pos
    · rw [normalizedHyperbolaEq_angle_iff hθ]
      refine ⟨(hne _).1, (hne _).2, ?_⟩
      rw [normalizedHyperbolaEq_iff]
      simp only [mkPt_zero, mkPt_one, sub_add_cancel, one_div_pow, hs_sq]; ring
  · refine ⟨mkPt 0 (-1 / |Real.sinh θ| - Real.coth θ), ?_, ?_⟩
    · simp only [mkPt_one, sub_add_cancel]; exact div_neg_of_neg_of_pos (by norm_num) hs_pos
    · rw [normalizedHyperbolaEq_angle_iff hθ]
      refine ⟨(hne _).1, (hne _).2, ?_⟩
      rw [normalizedHyperbolaEq_iff]
      simp only [mkPt_zero, mkPt_one, sub_add_cancel]
      have hsq : (-1 / |Real.sinh θ|) ^ 2 = 1 / Real.sinh θ ^ 2 := by rw [← hs_sq]; ring
      rw [hsq]; ring

private theorem one_le_of_pos_of_one_le_sq {u : ℝ} (hu : 0 < u) (hsq : 1 ≤ u ^ 2) : 1 ≤ u := by
  nlinarith

/-- On the normalized isoptic hyperbola away from `normA₀` and `normB₀`, the two connected
branches `0 < Real.sinh θ * (q + Real.coth θ)` and `Real.sinh θ * (q + Real.coth θ) < 0`
correspond respectively to `0 < sigmaNormA p q ∧ 0 < sigmaNormB p q` and
`sigmaNormA p q < 0 ∧ sigmaNormB p q < 0` (`arXiv:2603.22218v2`, Section 5.3,
Proposition 8, `affine-angles-acr.tex:1384-1434`). -/
theorem normalizedHyperbolaEq_branch_signs {θ p q : ℝ} (hθ : θ ≠ 0)
    (hhyp : normalizedHyperbolaEq θ p q) (hA : mkPt p q ≠ normA₀) (hB : mkPt p q ≠ normB₀) :
    (0 < Real.sinh θ * (q + Real.coth θ) → 0 < sigmaNormA p q ∧ 0 < sigmaNormB p q) ∧
    (Real.sinh θ * (q + Real.coth θ) < 0 → sigmaNormA p q < 0 ∧ sigmaNormB p q < 0) := by
  set s := Real.sinh θ
  set c := Real.cosh θ
  set y := s * (q + Real.coth θ)
  set x := s * p
  have hs : s ≠ 0 := Real.sinh_ne_zero.mpr hθ
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hc_pos : 0 < c := Real.cosh_pos θ
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hscoth : s * Real.coth θ = c := by
    rw [Real.coth_def, mul_div_cancel₀ _ hs]
  have hsq : s * q = y - c := by
    have hy_exp : y = s * q + s * Real.coth θ := by dsimp only [y]; ring
    linarith
  have hyx : y ^ 2 - x ^ 2 = 1 := by
    rw [normalizedHyperbolaEq_iff] at hhyp
    have h1 : y ^ 2 - x ^ 2 = s ^ 2 * ((q + Real.coth θ) ^ 2 - p ^ 2) := by
      dsimp only [y, x]; ring
    rw [h1, hhyp, mul_one_div_cancel (ne_of_gt hs2)]
  have hA_id : ((p + 1) ^ 2 - q ^ 2) * s ^ 2 = 2 * (y * c + x * s - 1) := by
    have h1 : ((p + 1) ^ 2 - q ^ 2) * s ^ 2 = (s * p + s) ^ 2 - (s * q) ^ 2 := by ring
    rw [h1, hsq]
    linear_combination -hyx - hcs
  have hB_id : ((p - 1) ^ 2 - q ^ 2) * s ^ 2 = 2 * (y * c - x * s - 1) := by
    have h1 : ((p - 1) ^ 2 - q ^ 2) * s ^ 2 = (s * p - s) ^ 2 - (s * q) ^ 2 := by ring
    rw [h1, hsq]
    linear_combination -hyx - hcs
  have hmul := (normalizedHyperbolaEq_admissible_iff hθ hhyp).mpr ⟨hA, hB⟩
  obtain ⟨hpq1, hpq2, _⟩ := sigmaNorm_mul_denoms_ne_zero hmul
  have hprod_pos : 0 < ((p + 1) ^ 2 - q ^ 2) * ((p - 1) ^ 2 - q ^ 2) :=
    (sigmaNorm_mul_pos_iff hpq1 hpq2).mp hmul
  have hA_ne : (p + 1) ^ 2 - q ^ 2 ≠ 0 := left_ne_zero_of_mul (ne_of_gt hprod_pos)
  have hB_ne : (p - 1) ^ 2 - q ^ 2 ≠ 0 := right_ne_zero_of_mul (ne_of_gt hprod_pos)
  have hdom : (x * s) ^ 2 < (y * c) ^ 2 := by
    have hd : (y * c) ^ 2 - (x * s) ^ 2 = 1 + x ^ 2 + s ^ 2 := by
      linear_combination c ^ 2 * hyx + (1 + x ^ 2) * hcs
    linarith [sq_nonneg x, sq_nonneg s]
  have hplus_sq : 1 ≤ (y * c + x * s) ^ 2 := by
    have h1 : (y * c + x * s) ^ 2 - (x * c + y * s) ^ 2 = 1 := by
      linear_combination (c ^ 2 - s ^ 2) * hyx + hcs
    linarith [sq_nonneg (x * c + y * s)]
  have hminus_sq : 1 ≤ (y * c - x * s) ^ 2 := by
    have h1 : (y * c - x * s) ^ 2 - (x * c - y * s) ^ 2 = 1 := by
      linear_combination (c ^ 2 - s ^ 2) * hyx + hcs
    linarith [sq_nonneg (x * c - y * s)]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hyc_pos : 0 < y * c := mul_pos hy hc_pos
    have habs : |x * s| < y * c := by
      have h := sq_lt_sq.mp hdom
      rwa [abs_of_pos hyc_pos] at h
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    have hplus_ge : 1 ≤ y * c + x * s := one_le_of_pos_of_one_le_sq (by linarith) hplus_sq
    have hminus_ge : 1 ≤ y * c - x * s := one_le_of_pos_of_one_le_sq (by linarith) hminus_sq
    have hA_nonneg : 0 ≤ (p + 1) ^ 2 - q ^ 2 :=
      nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ((p + 1) ^ 2 - q ^ 2) * s ^ 2) hs2
    have hB_nonneg : 0 ≤ (p - 1) ^ 2 - q ^ 2 :=
      nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ((p - 1) ^ 2 - q ^ 2) * s ^ 2) hs2
    have hA_pos : 0 < (p + 1) ^ 2 - q ^ 2 := lt_of_le_of_ne hA_nonneg hA_ne.symm
    have hB_pos : 0 < (p - 1) ^ 2 - q ^ 2 := lt_of_le_of_ne hB_nonneg hB_ne.symm
    exact ⟨(sigmaNormA_pos_iff hpq1).mpr (sq_lt_sq.mp (sub_pos.mp hA_pos)),
      (sigmaNormB_pos_iff hpq2).mpr (sq_lt_sq.mp (sub_pos.mp hB_pos))⟩
  · have hyc_neg : y * c < 0 := mul_neg_of_neg_of_pos hy hc_pos
    have habs : |x * s| < -(y * c) := by
      have h := sq_lt_sq.mp hdom
      rwa [abs_of_neg hyc_neg] at h
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    have hA_neg : (p + 1) ^ 2 - q ^ 2 < 0 :=
      neg_of_mul_neg_left (by linarith : ((p + 1) ^ 2 - q ^ 2) * s ^ 2 < 0) (le_of_lt hs2)
    have hB_neg : (p - 1) ^ 2 - q ^ 2 < 0 :=
      neg_of_mul_neg_left (by linarith : ((p - 1) ^ 2 - q ^ 2) * s ^ 2 < 0) (le_of_lt hs2)
    exact ⟨(sigmaNorm_neg_iff hpq1 hpq2).1.mpr (sq_lt_sq.mp (sub_neg.mp hA_neg)),
      (sigmaNorm_neg_iff hpq1 hpq2).2.mpr (sq_lt_sq.mp (sub_neg.mp hB_neg))⟩

/-! ### Main Theorem 2 & Equivalent Representations -/

private def basisToDiagLinearEquiv (d : RefDirections) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Plane ≃ₗ[ℝ] Plane :=
  let L₁ := diagLinearEquiv d (inv_ne_zero hc₁) (inv_ne_zero hc₂)
  let L₀ : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun w =>
        (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.u +
          (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.v
      invFun := fun z => ((z 0 + z 1) / 2) • d.u + ((z 0 - z 1) / 2) • d.v
      left_inv := fun w => smul_right_injective Plane d.det_ne_zero (by
        dsimp only
        have h0 : ((Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.u +
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.v) 0 =
            Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v +
            Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v := by
          simp [RefDirections.diag_u, RefDirections.diag_v]
        have h1 : ((Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.u +
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) •
            RefDirections.diag.v) 1 =
            Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v -
            Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v := by
          simp [RefDirections.diag_u, RefDirections.diag_v]; ring
        rw [detFinTwo_cramer d.u d.v w, h0, h1, smul_add, smul_smul, smul_smul]
        congr 1 <;> congr 1 <;> field_simp [d.det_ne_zero] <;> ring)
      right_inv := fun z => by
        dsimp only
        rw [detFinTwo_add_left, detFinTwo_add_right, Projectivization.detFinTwo_smul_left,
          Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right,
          Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_self,
          Projectivization.detFinTwo_self, mul_zero, add_zero, mul_zero, zero_add,
          mul_div_cancel_right₀ _ d.det_ne_zero, mul_div_cancel_right₀ _ d.det_ne_zero]
        apply plane_ext <;> simp [RefDirections.diag_u, RefDirections.diag_v] <;> ring
      map_add' := fun w₁ w₂ => by
        rw [detFinTwo_add_left, detFinTwo_add_right, add_div, add_div, add_smul, add_smul]; abel
      map_smul' := fun r w => by
        rw [Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_right,
          mul_div_assoc, mul_div_assoc, RingHom.id_apply, smul_add, smul_smul, smul_smul] }
  L₁.trans L₀

private theorem basisToDiagLinearEquiv_u (d : RefDirections) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    basisToDiagLinearEquiv d hc₁ hc₂ d.u = c₁⁻¹ • RefDirections.diag.u := by
  dsimp [basisToDiagLinearEquiv]
  rw [diagLinearEquiv_u, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_self, mul_zero, zero_div,
    zero_smul, add_zero, mul_div_cancel_right₀ _ d.det_ne_zero]

private theorem basisToDiagLinearEquiv_v (d : RefDirections) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    basisToDiagLinearEquiv d hc₁ hc₂ d.v = c₂⁻¹ • RefDirections.diag.v := by
  dsimp [basisToDiagLinearEquiv]
  rw [diagLinearEquiv_v, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_self, mul_zero, zero_div,
    zero_smul, zero_add, mul_div_cancel_right₀ _ d.det_ne_zero]

private theorem basisToDiagLinearEquiv_apply (d : RefDirections) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (w : Plane) :
    basisToDiagLinearEquiv d hc₁ hc₂ w =
      ((Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) / c₁) •
          RefDirections.diag.u +
        ((Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) / c₂) •
          RefDirections.diag.v :=
  smul_right_injective Plane d.det_ne_zero (by
    dsimp only; rw [← map_smul, detFinTwo_cramer d.u d.v w, map_add, map_smul, map_smul,
      basisToDiagLinearEquiv_u, basisToDiagLinearEquiv_v, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [d.det_ne_zero, hc₁, hc₂])

private theorem detFinTwo_first_ne_zero {d : RefDirections} {A B : Plane}
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) :
    Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v ≠ 0 :=
  div_ne_zero hAv d.det_ne_zero

private theorem detFinTwo_second_ne_zero {d : RefDirections} {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0) :
    Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v ≠ 0 := by
  rw [Projectivization.detFinTwo_swap (B - A) d.u]
  exact div_ne_zero (neg_ne_zero.mpr hAu) d.det_ne_zero

/-- Explicit affine normalization mapping `A ↦ (-1, 0)`, `B ↦ (1, 0)`, and sending `(d.u, d.v)`
to nonzero multiples of `RefDirections.diag` (`(1, 1)` and `(1, -1)`). -/
def normalizeToDiag (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  let L := basisToDiagLinearEquiv d (detFinTwo_first_ne_zero hAv) (detFinTwo_second_ne_zero hAu)
  { toFun := fun P => L (P - A) + normA₀
    invFun := fun Q => L.symm (Q - normA₀) + A
    left_inv := fun P => by simp
    right_inv := fun Q => by simp
    linear := L
    map_vadd' := fun P w => by
      simp only [vadd_eq_add]
      change L ((w + P) - A) + normA₀ = L w + (L (P - A) + normA₀)
      rw [map_sub, map_add, map_sub]; abel }

/-- `normalizeToDiag` sends `A` to `normA₀ = (-1, 0)`. -/
@[simp] theorem normalizeToDiag_apply_left (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) :
    normalizeToDiag d hAu hAv A = normA₀ := by
  dsimp [normalizeToDiag]; rw [sub_self, map_zero, zero_add]

/-- `normalizeToDiag` sends `B` to `normB₀ = (1, 0)`. -/
@[simp] theorem normalizeToDiag_apply_right (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) :
    normalizeToDiag d hAu hAv B = normB₀ := by
  dsimp [normalizeToDiag]
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  have hc₁ : c₁ ≠ 0 := detFinTwo_first_ne_zero hAv
  have hc₂ : c₂ ≠ 0 := detFinTwo_second_ne_zero hAu
  have hBA : B - A = c₁ • d.u + c₂ • d.v :=
    smul_right_injective Plane d.det_ne_zero (by
      dsimp only [c₁, c₂]
      rw [detFinTwo_cramer d.u d.v (B - A), smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ d.det_ne_zero, mul_div_cancel₀ _ d.det_ne_zero])
  have hmap : basisToDiagLinearEquiv d hc₁ hc₂ (B - A) =
      basisToDiagLinearEquiv d hc₁ hc₂ (c₁ • d.u + c₂ • d.v) := congrArg _ hBA
  rw [hmap, map_add, map_smul, map_smul, basisToDiagLinearEquiv_u, basisToDiagLinearEquiv_v,
    smul_smul, mul_inv_cancel₀ hc₁, one_smul, smul_smul, mul_inv_cancel₀ hc₂, one_smul]
  apply plane_ext <;> simp [RefDirections.diag_u, RefDirections.diag_v, normA₀_def, normB₀_def]

/-- Action of `(normalizeToDiag d hAu hAv).linear` on `d.u` and `d.v`. -/
theorem normalizeToDiag_linear_basis (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) :
    let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
    let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
    (normalizeToDiag d hAu hAv).linear d.u = c₁⁻¹ • RefDirections.diag.u ∧
    (normalizeToDiag d hAu hAv).linear d.v = c₂⁻¹ • RefDirections.diag.v :=
  ⟨basisToDiagLinearEquiv_u d (detFinTwo_first_ne_zero hAv) (detFinTwo_second_ne_zero hAu),
   basisToDiagLinearEquiv_v d (detFinTwo_first_ne_zero hAv) (detFinTwo_second_ne_zero hAu)⟩

private theorem normalizeToDiag_slopeRatio (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) (P : Plane) :
    ∃ r : ℝ, r ≠ 0 ∧
      canonicalSlopeRatio RefDirections.diag (normA₀ - normalizeToDiag d hAu hAv P) =
        r * canonicalSlopeRatio d (A - P) ∧
      canonicalSlopeRatio RefDirections.diag (normB₀ - normalizeToDiag d hAu hAv P) =
        r * canonicalSlopeRatio d (B - P) := by
  set T := normalizeToDiag d hAu hAv
  have hA : normA₀ - T P = T.linear (A - P) := by
    rw [← normalizeToDiag_apply_left d hAu hAv, affineEquiv_sub]
  have hB : normB₀ - T P = T.linear (B - P) := by
    rw [← normalizeToDiag_apply_right d hAu hAv, affineEquiv_sub]
  obtain ⟨hu, hv⟩ := normalizeToDiag_linear_basis d hAu hAv
  have hc₁ := detFinTwo_first_ne_zero hAv
  have hc₂ := detFinTwo_second_ne_zero hAu
  refine ⟨(Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v)⁻¹ /
      (Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v)⁻¹,
    div_ne_zero (inv_ne_zero hc₂) (inv_ne_zero hc₁), ?_, ?_⟩
  · rw [hA, canonicalSlopeRatio_map_basis d RefDirections.diag T.linear (inv_ne_zero hc₁) hu hv]
  · rw [hB, canonicalSlopeRatio_map_basis d RefDirections.diag T.linear (inv_ne_zero hc₁) hu hv]

/-- `normalizeToDiag` preserves `SameComponent` between `d` and `RefDirections.diag`. -/
theorem normalizeToDiag_sameComponent_iff (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) (P : Plane) :
    SameComponent RefDirections.diag
        (normA₀ - normalizeToDiag d hAu hAv P)
        (normB₀ - normalizeToDiag d hAu hAv P) ↔
      SameComponent d (A - P) (B - P) := by
  obtain ⟨r, hr, hA, hB⟩ := normalizeToDiag_slopeRatio d hAu hAv P
  rw [sameComponent_iff, sameComponent_iff, hA, hB]
  have heq : (r * canonicalSlopeRatio d (A - P)) * (r * canonicalSlopeRatio d (B - P)) =
      r ^ 2 * (canonicalSlopeRatio d (A - P) * canonicalSlopeRatio d (B - P)) := by ring
  rw [heq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  exact ⟨fun h => pos_of_mul_pos_right h (le_of_lt hr2), fun h => mul_pos hr2 h⟩

/-- `normalizeToDiag` preserves `affineAngle` between `(d, P, A, B)` and
`(RefDirections.diag, T P, normA₀, normB₀)`. -/
theorem normalizeToDiag_affineAngle (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) (P : Plane) :
    affineAngle RefDirections.diag (normalizeToDiag d hAu hAv P) normA₀ normB₀ =
      affineAngle d P A B := by
  obtain ⟨r, hr, hA, hB⟩ := normalizeToDiag_slopeRatio d hAu hAv P
  rw [affineAngle_def, affineAngle_def, hA, hB, mul_div_mul_left _ _ hr]

/-- General isoptic hyperbola equation for fixed points `A, B`, reference directions `d = (u, v)`,
and constant angle `θ`, written in the `(u, v)`-coordinates `(x, y)` of `P - A`
(`B - A = c₁ u + c₂ v`):
`(-2 * y + (coth θ + 1) * c₂) * (2 * x + (coth θ - 1) * c₁) = (c₁ * c₂) / sinh θ ^ 2`. -/
def isopticHyperbolaEq (d : RefDirections) (A B : Plane) (θ : ℝ) (P : Plane) : Prop :=
  let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  let x := Projectivization.detFinTwo (P - A) d.v / Projectivization.detFinTwo d.u d.v
  let y := Projectivization.detFinTwo d.u (P - A) / Projectivization.detFinTwo d.u d.v
  (-2 * y + (Real.coth θ + 1) * c₂) * (2 * x + (Real.coth θ - 1) * c₁) =
    (c₁ * c₂) / Real.sinh θ ^ 2

/-- Defining equivalence for `isopticHyperbolaEq`. -/
theorem isopticHyperbolaEq_iff (d : RefDirections) (A B : Plane) (θ : ℝ) (P : Plane) :
    isopticHyperbolaEq d A B θ P ↔
      let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
      let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
      let x := Projectivization.detFinTwo (P - A) d.v / Projectivization.detFinTwo d.u d.v
      let y := Projectivization.detFinTwo d.u (P - A) / Projectivization.detFinTwo d.u d.v
      (-2 * y + (Real.coth θ + 1) * c₂) * (2 * x + (Real.coth θ - 1) * c₁) =
        (c₁ * c₂) / Real.sinh θ ^ 2 := by
  delta isopticHyperbolaEq; rfl

/-- `isopticHyperbolaEq d A B θ P` is the pullback of `normalizedHyperbolaEq θ` along
`normalizeToDiag d hAu hAv`. -/
theorem isopticHyperbolaEq_iff_normalized (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) (θ : ℝ) (P : Plane) :
    isopticHyperbolaEq d A B θ P ↔
      normalizedHyperbolaEq θ
        ((normalizeToDiag d hAu hAv P) 0) ((normalizeToDiag d hAu hAv P) 1) := by
  rw [isopticHyperbolaEq_iff, normalizedHyperbolaEq_iff]
  dsimp [normalizeToDiag]; rw [basisToDiagLinearEquiv_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RefDirections.diag_u,
    RefDirections.diag_v, normA₀_def, mkPt_zero, mkPt_one]
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  set x := Projectivization.detFinTwo (P - A) d.v / Projectivization.detFinTwo d.u d.v
  set y := Projectivization.detFinTwo d.u (P - A) / Projectivization.detFinTwo d.u d.v
  have hc₁ : c₁ ≠ 0 := detFinTwo_first_ne_zero hAv
  have hc₂ : c₂ ≠ 0 := detFinTwo_second_ne_zero hAu
  have hid : ((x / c₁ * 1 + y / c₂ * -1 + 0 + Real.coth θ) ^ 2 -
      (x / c₁ * 1 + y / c₂ * 1 + -1) ^ 2 - 1 / Real.sinh θ ^ 2) * (c₁ * c₂) =
      (-2 * y + (Real.coth θ + 1) * c₂) * (2 * x + (Real.coth θ - 1) * c₁) -
        (c₁ * c₂) / Real.sinh θ ^ 2 := by field_simp [hc₁, hc₂]; ring
  rw [← sub_eq_zero (b := 1 / Real.sinh θ ^ 2),
    ← mul_eq_zero_iff_right (mul_ne_zero hc₁ hc₂), hid, sub_eq_zero]

/-- The isoptic hyperbola `isopticHyperbolaEq d A B θ` passes through `A` whenever `θ ≠ 0`. -/
theorem left_mem_isopticHyperbola (d : RefDirections) (A B : Plane) {θ : ℝ} (hθ : θ ≠ 0) :
    isopticHyperbolaEq d A B θ A := by
  rw [isopticHyperbolaEq_iff]; dsimp only
  rw [sub_self, Projectivization.detFinTwo_zero_left, Projectivization.detFinTwo_zero_right,
    zero_div, ← mul_one_div _ (Real.sinh θ ^ 2), ← Real.coth_sq_sub_one hθ]; ring

/-- The isoptic hyperbola `isopticHyperbolaEq d A B θ` passes through `B` whenever `θ ≠ 0`. -/
theorem right_mem_isopticHyperbola (d : RefDirections) (A B : Plane) {θ : ℝ} (hθ : θ ≠ 0) :
    isopticHyperbolaEq d A B θ B := by
  rw [isopticHyperbolaEq_iff]; dsimp only
  rw [← mul_one_div _ (Real.sinh θ ^ 2), ← Real.coth_sq_sub_one hθ]; ring

/-- Center of the isoptic hyperbola `isopticHyperbolaEq d A B θ`. -/
def isopticCenter (d : RefDirections) (A B : Plane) (θ : ℝ) : Plane :=
  let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  A + (-(Real.coth θ - 1) * c₁ / 2) • d.u + ((Real.coth θ + 1) * c₂ / 2) • d.v

/-- Defining formula for `isopticCenter`. -/
theorem isopticCenter_def (d : RefDirections) (A B : Plane) (θ : ℝ) :
    isopticCenter d A B θ =
      let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
      let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
      A + (-(Real.coth θ - 1) * c₁ / 2) • d.u + ((Real.coth θ + 1) * c₂ / 2) • d.v := by
  delta isopticCenter; rfl

private theorem isoptic_rhs_ne_zero {d : RefDirections} {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    ((Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v) *
      (Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v)) /
        Real.sinh θ ^ 2 ≠ 0 :=
  div_ne_zero (mul_ne_zero (detFinTwo_first_ne_zero hAv) (detFinTwo_second_ne_zero hAu))
    (pow_ne_zero 2 (Real.sinh_ne_zero.mpr hθ))

private theorem detFinTwo_isopticCenter (d : RefDirections) (A B : Plane) (θ : ℝ) :
    Projectivization.detFinTwo (isopticCenter d A B θ - A) d.v /
        Projectivization.detFinTwo d.u d.v =
      -(Real.coth θ - 1) *
        (Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v) / 2 ∧
    Projectivization.detFinTwo d.u (isopticCenter d A B θ - A) /
        Projectivization.detFinTwo d.u d.v =
      (Real.coth θ + 1) *
        (Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v) / 2 := by
  rw [isopticCenter_def]; dsimp only
  rw [add_assoc, add_sub_cancel_left, detFinTwo_add_left, detFinTwo_add_right,
    Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_smul_right,
    Projectivization.detFinTwo_self, Projectivization.detFinTwo_self, mul_zero, add_zero,
    mul_zero, zero_add, mul_div_cancel_right₀ _ d.det_ne_zero,
    mul_div_cancel_right₀ _ d.det_ne_zero]
  exact ⟨rfl, rfl⟩

/-- The asymptote through `isopticCenter d A B θ` parallel to `d.u` is disjoint from the
non-degenerate isoptic hyperbola. -/
theorem isopticHyperbola_disjoint_asymptoteU (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) (t : ℝ) :
    ¬ isopticHyperbolaEq d A B θ (isopticCenter d A B θ + t • d.u) := by
  rw [isopticHyperbolaEq_iff]; dsimp only
  rw [add_sub_right_comm, detFinTwo_add_right, Projectivization.detFinTwo_smul_right,
    Projectivization.detFinTwo_self, mul_zero, add_zero, (detFinTwo_isopticCenter d A B θ).2]
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  intro h0; have hleft : -2 * ((Real.coth θ + 1) * c₂ / 2) + (Real.coth θ + 1) * c₂ = 0 := by ring
  rw [hleft, zero_mul] at h0; exact isoptic_rhs_ne_zero hAu hAv hθ h0.symm

/-- The asymptote through `isopticCenter d A B θ` parallel to `d.v` is disjoint from the
non-degenerate isoptic hyperbola. -/
theorem isopticHyperbola_disjoint_asymptoteV (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) (t : ℝ) :
    ¬ isopticHyperbolaEq d A B θ (isopticCenter d A B θ + t • d.v) := by
  rw [isopticHyperbolaEq_iff]; dsimp only
  rw [add_sub_right_comm, detFinTwo_add_left, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_self, mul_zero, add_zero, (detFinTwo_isopticCenter d A B θ).1]
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  intro h0; have hright : 2 * (-(Real.coth θ - 1) * c₁ / 2) + (Real.coth θ - 1) * c₁ = 0 := by ring
  rw [hright, mul_zero] at h0; exact isoptic_rhs_ne_zero hAu hAv hθ h0.symm

/-- Center-coordinate equation of the isoptic hyperbola: writing `P = C + s • d.u + t • d.v`
where `C = isopticCenter d A B θ`, the point `P` lies on `isopticHyperbolaEq d A B θ` if and
only if `s * t = -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)`. -/
theorem isopticHyperbolaEq_center_coords_iff (d : RefDirections) (A B : Plane) (θ s t : ℝ) :
    let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
    let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
    isopticHyperbolaEq d A B θ (isopticCenter d A B θ + s • d.u + t • d.v) ↔
      s * t = -(c₁ * c₂) / (4 * Real.sinh θ ^ 2) := by
  rw [isopticHyperbolaEq_iff]; dsimp only
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  have hsub : isopticCenter d A B θ + s • d.u + t • d.v - A =
      (isopticCenter d A B θ - A) + (s • d.u + t • d.v) := by abel
  have hx : Projectivization.detFinTwo (isopticCenter d A B θ + s • d.u + t • d.v - A) d.v /
      Projectivization.detFinTwo d.u d.v = -(Real.coth θ - 1) * c₁ / 2 + s := by
    rw [hsub, detFinTwo_add_left, detFinTwo_add_left,
      Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
      Projectivization.detFinTwo_self, mul_zero, add_zero, add_div,
      (detFinTwo_isopticCenter d A B θ).1, mul_div_cancel_right₀ _ d.det_ne_zero]
  have hy : Projectivization.detFinTwo d.u (isopticCenter d A B θ + s • d.u + t • d.v - A) /
      Projectivization.detFinTwo d.u d.v = (Real.coth θ + 1) * c₂ / 2 + t := by
    rw [hsub, detFinTwo_add_right, detFinTwo_add_right,
      Projectivization.detFinTwo_smul_right, Projectivization.detFinTwo_smul_right,
      Projectivization.detFinTwo_self, mul_zero, zero_add, add_div,
      (detFinTwo_isopticCenter d A B θ).2, mul_div_cancel_right₀ _ d.det_ne_zero]
  rw [hx, hy]
  have hlhs : (-2 * ((Real.coth θ + 1) * c₂ / 2 + t) + (Real.coth θ + 1) * c₂) *
      (2 * (-(Real.coth θ - 1) * c₁ / 2 + s) + (Real.coth θ - 1) * c₁) = -4 * (s * t) := by
    ring
  rw [hlhs]
  have hdiv : -(c₁ * c₂) / (4 * Real.sinh θ ^ 2) = ((c₁ * c₂) / Real.sinh θ ^ 2) / (-4) := by
    ring
  rw [hdiv, eq_div_iff (by norm_num : (-4 : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- **Asymptote characterization of the isoptic hyperbola**: for `B - A` not parallel to `d.u`
or `d.v` and `θ ≠ 0`, in center coordinates `isopticCenter d A B θ + s • d.u + t • d.v`, the
hyperbola is `s * t = κ` with nonzero constant `κ = -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)`.
Every line `s = s₀ ≠ 0` parallel to `d.v` and every line `t = t₀ ≠ 0` parallel to `d.u`
intersects the hyperbola at a unique point, and `κ / s → 0` as `s → ±∞`, confirming that
`isopticCenter d A B θ + ℝ • d.u` and `isopticCenter d A B θ + ℝ • d.v` are genuine asymptotes. -/
theorem isopticHyperbola_asymptote_tendsto_zero (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    let c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
    let c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
    let κ := -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)
    κ ≠ 0 ∧
    (∀ s t : ℝ,
      isopticHyperbolaEq d A B θ (isopticCenter d A B θ + s • d.u + t • d.v) ↔ s * t = κ) ∧
    (∀ s₀ : ℝ, s₀ ≠ 0 →
      ∃! t : ℝ, isopticHyperbolaEq d A B θ (isopticCenter d A B θ + s₀ • d.u + t • d.v)) ∧
    (∀ t₀ : ℝ, t₀ ≠ 0 →
      ∃! s : ℝ, isopticHyperbolaEq d A B θ (isopticCenter d A B θ + s • d.u + t₀ • d.v)) ∧
    Filter.Tendsto (fun s : ℝ => κ / s) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun s : ℝ => κ / s) Filter.atBot (nhds 0) := by
  dsimp only
  set c₁ := Projectivization.detFinTwo (B - A) d.v / Projectivization.detFinTwo d.u d.v
  set c₂ := Projectivization.detFinTwo d.u (B - A) / Projectivization.detFinTwo d.u d.v
  set κ := -(c₁ * c₂) / (4 * Real.sinh θ ^ 2)
  have hκ : κ ≠ 0 := div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (detFinTwo_first_ne_zero hAv) (detFinTwo_second_ne_zero hAu)))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.sinh_ne_zero.mpr hθ)))
  have hiff : ∀ s t : ℝ,
      isopticHyperbolaEq d A B θ (isopticCenter d A B θ + s • d.u + t • d.v) ↔ s * t = κ :=
    fun s t => isopticHyperbolaEq_center_coords_iff d A B θ s t
  refine ⟨hκ, hiff, ?_, ?_, ?_, ?_⟩
  · intro s₀ hs₀
    refine ⟨κ / s₀, (hiff s₀ (κ / s₀)).mpr (mul_div_cancel₀ κ hs₀), fun t ht => ?_⟩
    have hst := (hiff s₀ t).mp ht
    exact eq_div_of_mul_eq hs₀ (by linarith)
  · intro t₀ ht₀
    refine ⟨κ / t₀, (hiff (κ / t₀) t₀).mpr (div_mul_cancel₀ κ ht₀), fun s hs => ?_⟩
    have hst := (hiff s t₀).mp hs
    exact eq_div_of_mul_eq ht₀ hst
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul κ
  · simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atBot_zero (𝕜 := ℝ)).const_mul κ

/-- **Main Theorem 2 — Fundamental Theorem of Affine Angle Geometry**
(`arXiv:2603.22218v2`, `affine-angles-acr.tex:95-119, 1070-1087, 1449-1466`): for fixed distinct
points `A, B` (not aligned along `u` or `v`) and `θ ≠ 0`, the admissible isoptic locus of points `P`
satisfying `affineAngle d P A B = θ` coincides with the non-degenerate hyperbola
`isopticHyperbolaEq d A B θ` (minus the endpoints `A, B`) passing through `A` and `B` with
asymptotes parallel to `u` and `v`. -/
theorem equal_angle_set_eq_isopticHyperbola (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    {P : Plane | P ≠ A ∧ P ≠ B ∧ SameComponent d (A - P) (B - P) ∧ affineAngle d P A B = θ} =
      {P : Plane | P ≠ A ∧ P ≠ B ∧ isopticHyperbolaEq d A B θ P} := by
  ext P; simp only [Set.mem_ofPred_eq]
  set T := normalizeToDiag d hAu hAv
  have hneA : P ≠ A ↔ T P ≠ normA₀ := by
    rw [← normalizeToDiag_apply_left d hAu hAv]; exact T.injective.ne_iff.symm
  have hneB : P ≠ B ↔ T P ≠ normB₀ := by
    rw [← normalizeToDiag_apply_right d hAu hAv]; exact T.injective.ne_iff.symm
  rw [hneA, hneB, ← normalizeToDiag_sameComponent_iff d hAu hAv P,
    ← normalizeToDiag_affineAngle d hAu hAv P, normalizedHyperbolaEq_angle_iff hθ (T P),
    isopticHyperbolaEq_iff_normalized d hAu hAv θ P]

/-- Characterization of the isoptic locus in terms of constant slope ratio
`canonicalSlopeRatio d (A - P) / canonicalSlopeRatio d (B - P) = Real.exp (2 * θ)`. -/
theorem isopticHyperbola_iff_slopeRatio_eq_exp (d : RefDirections) {A B : Plane}
    (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) (P : Plane) :
    (P ≠ A ∧ P ≠ B ∧ SameComponent d (A - P) (B - P) ∧
      canonicalSlopeRatio d (A - P) / canonicalSlopeRatio d (B - P) = Real.exp (2 * θ)) ↔
      (P ≠ A ∧ P ≠ B ∧ isopticHyperbolaEq d A B θ P) := by
  have hset := congrArg (fun S : Set Plane => P ∈ S)
    (equal_angle_set_eq_isopticHyperbola d hAu hAv hθ)
  simp only [Set.mem_ofPred_eq] at hset
  rw [← hset]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hsc => ?_
  rw [sameComponent_iff] at hsc
  have hne : canonicalSlopeRatio d (B - P) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hsc; exact lt_irrefl 0 hsc
  have hpos : 0 < canonicalSlopeRatio d (A - P) / canonicalSlopeRatio d (B - P) :=
    (div_pos_iff_mul_pos hne).mpr hsc
  rw [affineAngle_def]
  exact ⟨fun hexp => by rw [hexp, Real.log_exp]; ring,
    fun hang => by rw [← Real.exp_log hpos]; congr 1; linarith⟩

/-- Characterization of the isoptic locus in terms of constant `Λ`-area ratio quotient
`sigmaLambda Λ P (A - P) / sigmaLambda Λ P (B - P) = Real.exp (2 * θ)` for any transversal
line `Λ` avoiding `A - P` and `B - P` (`arXiv:2603.22218v2`, Main Theorem 2,
`affine-angles-acr.tex:1081-1086`). -/
theorem isopticHyperbola_iff_sigmaLambda_ratio_eq_exp (d : RefDirections) (Λ : TransversalLine d)
    {A B : Plane} (hAu : Projectivization.detFinTwo (B - A) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (B - A) d.v ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) {P : Plane}
    (hfA : Λ.f (A - P) ≠ 0) (hfB : Λ.f (B - P) ≠ 0) :
    (P ≠ A ∧ P ≠ B ∧ SameComponent d (A - P) (B - P) ∧
      sigmaLambda Λ P (A - P) / sigmaLambda Λ P (B - P) = Real.exp (2 * θ)) ↔
      (P ≠ A ∧ P ≠ B ∧ isopticHyperbolaEq d A B θ P) := by
  rw [← isopticHyperbola_iff_slopeRatio_eq_exp d hAu hAv hθ P]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hsc => ?_
  rw [sameComponent_iff] at hsc
  have hσA : canonicalSlopeRatio d (A - P) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hsc)
  have hσB : canonicalSlopeRatio d (B - P) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hsc)
  have hAv' : Projectivization.detFinTwo (A - P) d.v ≠ 0 := fun h0 => by
    apply hσA; rw [canonicalSlopeRatio_def, h0, div_zero]
  have hBv' : Projectivization.detFinTwo (B - P) d.v ≠ 0 := fun h0 => by
    apply hσB; rw [canonicalSlopeRatio_def, h0, div_zero]
  rw [sigmaLambda_div_sigmaLambda_eq_canonicalSlopeRatio Λ P (A - P) (B - P) hfA hfB hAv' hBv']

/-- **Equivalent representation (i)** (`arXiv:2603.22218v2`, Section 5.3, Theorem): on the
rectangular hyperbola `x * y = 1` with asymptotes `RefDirections.std`,
`affineAngle RefDirections.std (mkPt 0 0) (mkPt xA (1 / xA)) (mkPt xB (1 / xB)) = log (xB / xA)`. -/
theorem affineAngle_rectangular_hyperbola_eq_log {xA xB : ℝ} (hxA : 0 < xA) (hxB : 0 < xB) :
    affineAngle RefDirections.std (mkPt 0 0) (mkPt xA (1 / xA)) (mkPt xB (1 / xB)) =
      Real.log (xB / xA) := by
  have hσ : ∀ {x : ℝ}, x ≠ 0 →
      canonicalSlopeRatio RefDirections.std (mkPt x (1 / x) - mkPt 0 0) = -(1 / x ^ 2) :=
    fun hx => by
      rw [canonicalSlopeRatio_def, RefDirections.std_u, RefDirections.std_v,
        Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
      simp only [Pi.sub_apply, mkPt_zero, mkPt_one, sub_zero]; field_simp [hx]; ring
  rw [affineAngle_def, hσ (ne_of_gt hxA), hσ (ne_of_gt hxB)]
  have hquot : -(1 / xA ^ 2) / -(1 / xB ^ 2) = (xB / xA) ^ 2 := by
    field_simp [ne_of_gt hxA, ne_of_gt hxB]
  rw [hquot, Real.log_pow, Nat.cast_ofNat]; ring

/-- **Equivalent representation (i), integral form** (`arXiv:2603.22218v2`, Section 5.3, Theorem):
`affineAngle` on the unit rectangular hyperbola `x * y = 1` equals the definite integral
`∫ x in xA..xB, x⁻¹`, which coincides exactly with the signed hyperbolic sector area bounded by
`OA`, `OB`, and `x * y = 1`. -/
theorem affineAngle_rectangular_hyperbola_eq_integral {xA xB : ℝ} (hxA : 0 < xA) (hxB : 0 < xB) :
    affineAngle RefDirections.std (mkPt 0 0) (mkPt xA (1 / xA)) (mkPt xB (1 / xB)) =
      ∫ x in xA..xB, x⁻¹ := by
  rw [affineAngle_rectangular_hyperbola_eq_log hxA hxB, integral_inv_of_pos hxA hxB]

/-- Signed hyperbolic sector area bounded by the rays `OA`, `OB`, and the rectangular hyperbola
`x * y = 1` for `A = (xA, 1 / xA)` and `B = (xB, 1 / xB)`, given by
`[O (xA, 0) A] + ∫_{xA}^{xB} x⁻¹ dx - [O (xB, 0) B]`. -/
def hyperbolicSectorArea (xA xB : ℝ) : ℝ :=
  signedArea (mkPt 0 0) (mkPt xA 0) (mkPt xA (1 / xA)) + (∫ x in xA..xB, x⁻¹) -
    signedArea (mkPt 0 0) (mkPt xB 0) (mkPt xB (1 / xB))

/-- Defining formula for `hyperbolicSectorArea`. -/
theorem hyperbolicSectorArea_def (xA xB : ℝ) :
    hyperbolicSectorArea xA xB =
      signedArea (mkPt 0 0) (mkPt xA 0) (mkPt xA (1 / xA)) + (∫ x in xA..xB, x⁻¹) -
        signedArea (mkPt 0 0) (mkPt xB 0) (mkPt xB (1 / xB)) := by
  delta hyperbolicSectorArea; rfl

/-- For `0 < xA` and `0 < xB`, `hyperbolicSectorArea xA xB` equals `Real.log (xB / xA)`. -/
theorem hyperbolicSectorArea_eq_log {xA xB : ℝ} (hxA : 0 < xA) (hxB : 0 < xB) :
    hyperbolicSectorArea xA xB = Real.log (xB / xA) := by
  have htri : ∀ {x : ℝ}, x ≠ 0 →
      signedArea (mkPt 0 0) (mkPt x 0) (mkPt x (1 / x)) = (1 / 2 : ℝ) := fun hx => by
    rw [signedArea_eq]; simp only [mkPt_zero, mkPt_one]; field_simp [hx]; ring
  rw [hyperbolicSectorArea_def, htri (ne_of_gt hxA), htri (ne_of_gt hxB),
    integral_inv_of_pos hxA hxB]
  ring

/-- Green's-theorem sector integral representation of `hyperbolicSectorArea` on `x * y = 1`:
`hyperbolicSectorArea xA xB = (1 / 2) * ∫ x in xA..xB, (x⁻¹ - x * (-(x ^ 2)⁻¹))`. -/
theorem hyperbolicSectorArea_eq_green_integral {xA xB : ℝ} (hxA : 0 < xA) (hxB : 0 < xB) :
    hyperbolicSectorArea xA xB = (1 / 2 : ℝ) * ∫ x in xA..xB, (x⁻¹ - x * (-(x ^ 2)⁻¹)) := by
  have hcongr : ∫ x in xA..xB, (x⁻¹ - x * (-(x ^ 2)⁻¹)) = ∫ x in xA..xB, (2 : ℝ) * x⁻¹ := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (lt_min hxA hxB) hx.1)
    field_simp [hxne]; ring
  rw [hyperbolicSectorArea_eq_log hxA hxB, ← integral_inv_of_pos hxA hxB, hcongr,
    intervalIntegral.integral_const_mul]
  ring

/-- **Equivalent representation (i), exact hyperbolic sector area form** (`arXiv:2603.22218v2`,
Section 5.3, Theorem): on the unit rectangular hyperbola `x * y = 1` with asymptotes
`RefDirections.std`, `affineAngle` coincides exactly with `hyperbolicSectorArea xA xB`. -/
theorem affineAngle_rectangular_hyperbola_eq_sectorArea {xA xB : ℝ} (hxA : 0 < xA) (hxB : 0 < xB) :
    affineAngle RefDirections.std (mkPt 0 0) (mkPt xA (1 / xA)) (mkPt xB (1 / xB)) =
      hyperbolicSectorArea xA xB := by
  rw [affineAngle_rectangular_hyperbola_eq_log hxA hxB, hyperbolicSectorArea_eq_log hxA hxB]

/-- **Equivalent representation (ii)** (`arXiv:2603.22218v2`, Section 5.3, Theorem): representation
of `affineAngle d O A B` via `Λ`-area ratios `sigmaLambda` on non-singular same-component rays,
together with strict positivity of the log argument. -/
theorem affineAngle_eq_half_log_sigmaLambda {d : RefDirections} (Λ : TransversalLine d)
    (O A B : Plane) (hfA : Λ.f (A - O) ≠ 0) (hfB : Λ.f (B - O) ≠ 0)
    (hAu : Projectivization.detFinTwo (A - O) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0)
    (hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0)
    (hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0)
    (hsc : SameComponent d (A - O) (B - O)) :
    0 < sigmaLambda Λ O (A - O) / sigmaLambda Λ O (B - O) ∧
      affineAngle d O A B =
        (1 / 2 : ℝ) * Real.log (sigmaLambda Λ O (A - O) / sigmaLambda Λ O (B - O)) := by
  have hquot : sigmaLambda Λ O (A - O) / sigmaLambda Λ O (B - O) =
      canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) := by
    rw [sigmaLambda_eq Λ O (A - O) hfA hAv, sigmaLambda_eq Λ O (B - O) hfB hBv,
      mul_div_mul_left _ _ (div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero),
      canonicalSlopeRatio_def, canonicalSlopeRatio_def]
  have hneA := canonicalSlopeRatio_ne_zero hAu hAv
  have hneB := canonicalSlopeRatio_ne_zero hBu hBv
  have hmul : 0 < canonicalSlopeRatio d (A - O) * canonicalSlopeRatio d (B - O) :=
    (sameComponent_iff d _ _).mp hsc
  refine ⟨?_, ?_⟩
  · rw [hquot, div_pos_iff_mul_pos hneB]; exact hmul
  · rw [affineAngle_def, hquot]

/-- **Equivalent representation (ii), explicit signed triangle area form**
(`arXiv:2603.22218v2`, Section 5.3, Theorem): representation in terms of signed areas
`[O A_Λ P_U]`, `[O A_Λ P_V]`, `[O B_Λ P_U]`, and `[O B_Λ P_V]` on non-singular same-component
rays. -/
theorem affineAngle_eq_half_log_signedArea {d : RefDirections} (Λ : TransversalLine d)
    (O A B : Plane) (hfA : Λ.f (A - O) ≠ 0) (hfB : Λ.f (B - O) ≠ 0)
    (hAu : Projectivization.detFinTwo (A - O) d.u ≠ 0)
    (hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0)
    (hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0)
    (hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0)
    (hsc : SameComponent d (A - O) (B - O)) :
    affineAngle d O A B =
      (1 / 2 : ℝ) * Real.log
        ((signedArea O (Λ.pointDir O (A - O)) (Λ.pointU O) /
            signedArea O (Λ.pointDir O (A - O)) (Λ.pointV O)) /
          (signedArea O (Λ.pointDir O (B - O)) (Λ.pointU O) /
            signedArea O (Λ.pointDir O (B - O)) (Λ.pointV O))) := by
  have h := (affineAngle_eq_half_log_sigmaLambda Λ O A B hfA hfB hAu hAv hBu hBv hsc).2
  rwa [sigmaLambda_def, sigmaLambda_def] at h

/-! ### Section 1 Bundled Main Theorem & Non-Vacuity Witness -/

/-- **Fundamental Theorem of Affine Angle Geometry** (`arXiv:2603.22218v2`, Section 1 Main Theorem,
lines 95–119): for any linearly independent reference directions `d = (u, v)`, the affine angle
`affineAngle d` satisfies angle axioms A1–A5 (antisymmetry, additivity, vanishing, ray scaling,
unique midpoint, and continuity), is invariant under `fullAffineAngleStabilizer d` (and hence
`affineAngleStabilizer d`), arises as a parabolic Cayley--Klein degeneration on the line at
infinity, and has non-degenerate isoptic hyperbolas through `A, B` with asymptotes parallel to
`d.u, d.v`. -/
theorem fundamental_theorem_of_affine_angle_geometry (d : RefDirections) :
    (∀ O A B : Plane, SameComponent d (A - O) (B - O) →
      SameComponent d (B - O) (A - O) ∧ affineAngle d O A B = -affineAngle d O B A) ∧
    (∀ O A B C : Plane, SameComponent d (A - O) (B - O) → SameComponent d (B - O) (C - O) →
      affineAngle d O A C = affineAngle d O A B + affineAngle d O B C) ∧
    (∀ (O A B : Plane) (hA : A - O ≠ 0) (hB : B - O ≠ 0), SameComponent d (A - O) (B - O) →
      (affineAngle d O A B = 0 ↔
        Projectivization.mk ℝ (A - O) hA = Projectivization.mk ℝ (B - O) hB)) ∧
    (∀ (O A B : Plane) {s t : ℝ}, 0 < s → 0 < t → SameComponent d (A - O) (B - O) →
      SameComponent d ((O + s • (A - O)) - O) ((O + t • (B - O)) - O) ∧
        affineAngle d O (O + s • (A - O)) (O + t • (B - O)) = affineAngle d O A B) ∧
    (∀ O r s : Plane, SameComponent d r s →
      ∃! p : ℙ ℝ Plane, ∃ (t : Plane) (ht : t ≠ 0),
        p = Projectivization.mk ℝ t ht ∧ SameComponent d r t ∧
        affineAngle d O (O + r) (O + t) = affineAngle d O (O + t) (O + s)) ∧
    ((∀ O r : Plane, canonicalSlopeRatio d r < 0 →
        ContinuousOn (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) (Set.Ioi 0)) ∧
      (∀ O r : Plane, 0 < canonicalSlopeRatio d r →
        ContinuousOn (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) (Set.Iio 0))) ∧
    (∀ T ∈ fullAffineAngleStabilizer d, ∀ O A B : Plane,
      Projectivization.detFinTwo (A - O) d.u ≠ 0 → Projectivization.detFinTwo (A - O) d.v ≠ 0 →
      Projectivization.detFinTwo (B - O) d.u ≠ 0 → Projectivization.detFinTwo (B - O) d.v ≠ 0 →
      SameComponent d (A - O) (B - O) → affineAngle d (T O) (T A) (T B) = affineAngle d O A B) ∧
    (∀ (O A B : Plane) (hA : A - O ≠ 0) (hB : B - O ≠ 0), SameComponent d (A - O) (B - O) →
      Projectivization.crossRatio (Projectivization.mk ℝ (A - O) hA)
          (Projectivization.mk ℝ (B - O) hB) (Projectivization.mk ℝ d.u d.u_ne_zero)
          (Projectivization.mk ℝ d.v d.v_ne_zero) =
        ((canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) : ℝ) : OnePoint ℝ) ∧
        (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)) =
          affineAngle d O A B) ∧
    (∀ (A B : Plane), Projectivization.detFinTwo (B - A) d.u ≠ 0 →
      Projectivization.detFinTwo (B - A) d.v ≠ 0 → ∀ θ : ℝ, θ ≠ 0 →
        {P : Plane | P ≠ A ∧ P ≠ B ∧ SameComponent d (A - P) (B - P) ∧ affineAngle d P A B = θ} =
          {P : Plane | P ≠ A ∧ P ≠ B ∧ isopticHyperbolaEq d A B θ P} ∧
        isopticHyperbolaEq d A B θ A ∧ isopticHyperbolaEq d A B θ B ∧
        (∀ t : ℝ, ¬ isopticHyperbolaEq d A B θ (isopticCenter d A B θ + t • d.u)) ∧
        (∀ t : ℝ, ¬ isopticHyperbolaEq d A B θ (isopticCenter d A B θ + t • d.v))) :=
  ⟨fun O A B h => affineAngle_antisymm d O A B h,
   fun O A B C h1 h2 => affineAngle_add d O A B C h1 h2,
   fun O A B hA hB h => affineAngle_eq_zero_iff d O A B hA hB h,
   fun O A B _ _ hs ht h => affineAngle_smul d O A B hs ht h,
   fun O r s h => existsUnique_midpoint_projDirection d O r s h,
   ⟨fun O r h => continuousOn_affineAngle_Ioi d O r h,
    fun O r h => continuousOn_affineAngle_Iio d O r h⟩,
   fun T hT _ _ _ hAu hAv hBu hBv h =>
     affineAngle_preservesAffineAngleOnly d ((mem_fullAffineAngleStabilizer_iff d T).mp hT)
       hAu hAv hBu hBv h,
   fun O A B hA hB h => affineAngle_eq_half_log_cayleyKlein d O A B hA hB h,
   fun A B hAu hAv _ hθ =>
     ⟨equal_angle_set_eq_isopticHyperbola d hAu hAv hθ,
      left_mem_isopticHyperbola d A B hθ, right_mem_isopticHyperbola d A B hθ,
      isopticHyperbola_disjoint_asymptoteU d hAu hAv hθ,
      isopticHyperbola_disjoint_asymptoteV d hAu hAv hθ⟩⟩

/-- Unconditional non-vacuity witness for the isoptic hyperbola locus: for `RefDirections.diag`,
`normA₀ = (-1, 0)`, `normB₀ = (1, 0)`, and `θ = (1 / 2) * Real.log 2`, the concrete rational points
`mkPt (7 / 2) (3 / 2)` (positive branch) and `mkPt 1 (-6)` (negative branch) both lie on
`isopticHyperbolaEq RefDirections.diag normA₀ normB₀ θ` away from `normA₀, normB₀` with
`affineAngle = θ`. -/
theorem isopticHyperbolas_nonvacuity :
    let θ := (1 / 2 : ℝ) * Real.log 2
    θ ≠ 0 ∧
    Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.u ≠ 0 ∧
    Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.v ≠ 0 ∧
    (let P := mkPt (7 / 2) (3 / 2)
     P ≠ normA₀ ∧ P ≠ normB₀ ∧
     0 < sigmaNormA (P 0) (P 1) ∧ 0 < sigmaNormB (P 0) (P 1) ∧
     SameComponent RefDirections.diag (normA₀ - P) (normB₀ - P) ∧
     isopticHyperbolaEq RefDirections.diag normA₀ normB₀ θ P ∧
     affineAngle RefDirections.diag P normA₀ normB₀ = θ) ∧
    (let P := mkPt 1 (-6)
     P ≠ normA₀ ∧ P ≠ normB₀ ∧
     sigmaNormA (P 0) (P 1) < 0 ∧ sigmaNormB (P 0) (P 1) < 0 ∧
     SameComponent RefDirections.diag (normA₀ - P) (normB₀ - P) ∧
     isopticHyperbolaEq RefDirections.diag normA₀ normB₀ θ P ∧
     affineAngle RefDirections.diag P normA₀ normB₀ = θ) := by
  dsimp only
  set θ := (1 / 2 : ℝ) * Real.log 2
  have hθ : θ ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos (by norm_num)))
  have hAu : Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.u ≠ 0 := by
    rw [Projectivization.detFinTwo_def, normB₀_def, normA₀_def, RefDirections.diag_u]
    simp only [Pi.sub_apply, mkPt_zero, mkPt_one]; norm_num
  have hAv : Projectivization.detFinTwo (normB₀ - normA₀) RefDirections.diag.v ≠ 0 := by
    rw [Projectivization.detFinTwo_def, normB₀_def, normA₀_def, RefDirections.diag_v]
    simp only [Pi.sub_apply, mkPt_zero, mkPt_one]; norm_num
  have hset := equal_angle_set_eq_isopticHyperbola RefDirections.diag hAu hAv hθ
  refine ⟨hθ, hAu, hAv, ?_, ?_⟩
  · have hneA : mkPt (7 / 2) (3 / 2) ≠ normA₀ := fun h => by
      have h0 := congrFun h 0; simp only [mkPt_zero, normA₀_def] at h0; norm_num at h0
    have hneB : mkPt (7 / 2) (3 / 2) ≠ normB₀ := fun h => by
      have h0 := congrFun h 0; simp only [mkPt_zero, normB₀_def] at h0; norm_num at h0
    have hσA : sigmaNormA (7 / 2) (3 / 2) = 1 / 2 := by rw [sigmaNormA_def]; norm_num
    have hσB : sigmaNormB (7 / 2) (3 / 2) = 1 / 4 := by rw [sigmaNormB_def]; norm_num
    have hsc : SameComponent RefDirections.diag (normA₀ - mkPt (7 / 2) (3 / 2))
        (normB₀ - mkPt (7 / 2) (3 / 2)) := by
      rw [sameComponent_diag_norm_iff, hσA, hσB]; norm_num
    have hang : affineAngle RefDirections.diag (mkPt (7 / 2) (3 / 2)) normA₀ normB₀ = θ := by
      rw [affineAngle_def, canonicalSlopeRatio_diag_div, hσA, hσB]; dsimp only [θ]; norm_num
    have hhyp : isopticHyperbolaEq RefDirections.diag normA₀ normB₀ θ (mkPt (7 / 2) (3 / 2)) := by
      have hmem := congrArg (fun S : Set Plane => mkPt (7 / 2) (3 / 2) ∈ S) hset
      simp only [Set.mem_ofPred_eq] at hmem
      exact (hmem.mp ⟨hneA, hneB, hsc, hang⟩).2.2
    exact ⟨hneA, hneB, by simp only [mkPt_zero, mkPt_one, hσA]; norm_num,
      by simp only [mkPt_zero, mkPt_one, hσB]; norm_num, hsc, hhyp, hang⟩
  · have hneA : mkPt 1 (-6) ≠ normA₀ := fun h => by
      have h0 := congrFun h 0; simp only [mkPt_zero, normA₀_def] at h0; norm_num at h0
    have hneB : mkPt 1 (-6) ≠ normB₀ := fun h => by
      have h1 := congrFun h 1; simp only [mkPt_one, normB₀_def] at h1; norm_num at h1
    have hσA : sigmaNormA 1 (-6) = -2 := by rw [sigmaNormA_def]; norm_num
    have hσB : sigmaNormB 1 (-6) = -1 := by rw [sigmaNormB_def]; norm_num
    have hsc : SameComponent RefDirections.diag (normA₀ - mkPt 1 (-6))
        (normB₀ - mkPt 1 (-6)) := by
      rw [sameComponent_diag_norm_iff, hσA, hσB]; norm_num
    have hang : affineAngle RefDirections.diag (mkPt 1 (-6)) normA₀ normB₀ = θ := by
      rw [affineAngle_def, canonicalSlopeRatio_diag_div, hσA, hσB]; dsimp only [θ]; norm_num
    have hhyp : isopticHyperbolaEq RefDirections.diag normA₀ normB₀ θ (mkPt 1 (-6)) := by
      have hmem := congrArg (fun S : Set Plane => mkPt 1 (-6) ∈ S) hset
      simp only [Set.mem_ofPred_eq] at hmem
      exact (hmem.mp ⟨hneA, hneB, hsc, hang⟩).2.2
    exact ⟨hneA, hneB, by simp only [mkPt_zero, mkPt_one, hσA]; norm_num,
      by simp only [mkPt_zero, mkPt_one, hσB]; norm_num, hsc, hhyp, hang⟩

end

end Papers.arxiv_2603_22218
