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
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties and Angle Axioms for the Area-Cross-Ratio Affine Angle

This module formalizes Sections 2 and 3 of Masanori Nakazato, *Affine Angles via Area Cross Ratio
and Isoptic Hyperbolas* (`arXiv:2603.22218v2`), establishing the sign behavior of the
`Λ`-area ratio, the independence of the area cross-ratio from the auxiliary transversal line `Λ`,
affine invariance, the angle axioms A1--A5 on each connected component, and the identification
with a degenerate Cayley--Klein angle.

## Main declarations

* `Papers.arxiv_2603_22218.sigmaLambda_neg_of_between`,
  `Papers.arxiv_2603_22218.sigmaLambda_pos_of_outside`: sign of `σ_Λ(L)` along `Λ \ {P_U, P_V}`.
* `Papers.arxiv_2603_22218.areaCrossRatio_indep_transversal`: independence of `CR_area` from `Λ`.
* `Papers.arxiv_2603_22218.areaCrossRatio_affineEquiv`: affine invariance of `CR_area`.
* `Papers.arxiv_2603_22218.onePoint_crossRatio_coe_coe_zero_infty`,
  `Papers.arxiv_2603_22218.onePoint_crossRatio_sigmaLambda_u_infty`,
  `Papers.arxiv_2603_22218.sigmaLambda_div_sigmaLambda_eq_canonicalSlopeRatio`: evaluation of
  `CR_area` at `(R₁, R₂) = (U, V)` in `OnePoint ℝ`.
* `Papers.arxiv_2603_22218.canonicalSlopeRatio_div_pos_of_sameComponent`,
  `Papers.arxiv_2603_22218.not_real_exp_of_oppositeComponent`,
  `Papers.arxiv_2603_22218.complex_affineAngle_im_ne_zero_of_oppositeComponent`: real-valuedness
  and non-reality criterion on connected components.
* `Papers.arxiv_2603_22218.sigmaLambda_lt_sigmaLambda_iff`,
  `Papers.arxiv_2603_22218.sigmaLambda_eq_iff_mk_eq`: strict monotonicity and projective
  injectivity of `σ_Λ`.
* `Papers.arxiv_2603_22218.affineAngle_antisymm`,
  `Papers.arxiv_2603_22218.affineAngle_add`,
  `Papers.arxiv_2603_22218.affineAngle_eq_zero_iff`,
  `Papers.arxiv_2603_22218.affineAngle_smul`: verification of angle axioms A1--A4.
* `Papers.arxiv_2603_22218.affineAngle_midpointDirection`,
  `Papers.arxiv_2603_22218.existsUnique_midpoint_projDirection`,
  `Papers.arxiv_2603_22218.continuousOn_affineAngle_Ioi`,
  `Papers.arxiv_2603_22218.continuousOn_affineAngle_Iio`: verification of A5(i) and A5(ii).
* `Papers.arxiv_2603_22218.affineAngle_affineEquiv`: affine invariance of `φ_{u,v}`.
* `Papers.arxiv_2603_22218.affineAngle_eq_half_log_cayleyKlein`: parabolic Cayley--Klein
  interpretation via `Projectivization.crossRatio`.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Lemma 1 (Sign of `σ_Λ(L)`, `affine-angles-acr.tex:288-311`):
  `TransversalLine.pointDir_eq_affineCombination`, `sigmaLambda_eq_neg_div_one_sub`,
  `sigmaLambda_neg_of_between`, `sigmaLambda_pos_of_outside`.
* Theorem 2.1 (`CR_area` is independent of `Λ`, `affine-angles-acr.tex:339-393`):
  `areaCrossRatio_eq_crossRatioReal`, `areaCrossRatio_indep_transversal`,
  `areaCrossRatio_eq_projectivization_crossRatio`.
* Theorem 2.2 (Affine invariance of `CR_area`, `affine-angles-acr.tex:405-418`):
  `sigmaLambda_affineEquiv`, `areaCrossRatio_affineEquiv`,
  `areaCrossRatio_affineEquiv_any_transversal`.
* Theorem 2.3 (Evaluation at `(U, V)`, `affine-angles-acr.tex:421-463`):
  `onePoint_crossRatio_coe_coe_zero_infty`, `onePoint_crossRatio_sigmaLambda_u_infty`,
  `sigmaLambda_div_sigmaLambda_eq_canonicalSlopeRatio`.
* Proposition 1 (Reality of the `(u, v)`-affine angle, `affine-angles-acr.tex:536-570`):
  `canonicalSlopeRatio_div_pos_of_sameComponent`, `exp_two_mul_affineAngle_of_sameComponent`,
  `canonicalSlopeRatio_div_neg_of_oppositeComponent`, `not_real_exp_of_oppositeComponent`,
  `complex_affineAngle_im_ne_zero_of_oppositeComponent`.
* Lemma 2 (Injectivity on each component, `affine-angles-acr.tex:621-652`):
  `sigmaLambda_lt_sigmaLambda_iff`, `sigmaLambda_eq_iff_mk_eq`,
  `continuousOn_sigmaLambda_Ioi`, `continuousOn_sigmaLambda_Iio`.
* Proposition 2 (Satisfaction of A1--A4, `affine-angles-acr.tex:654-711`):
  `affineAngle_antisymm`, `affineAngle_add`, `affineAngle_eq_zero_iff`, `affineAngle_smul`.
* Lemma 3 (A5(i): existence and uniqueness of midpoint subdivision,
  `affine-angles-acr.tex:718-741`):
  `midpointDirection`, `affineAngle_midpointDirection`, `existsUnique_midpoint_projDirection`.
* Lemma 4 (A5(ii): continuity, `affine-angles-acr.tex:744-760`):
  `continuousOn_affineAngle_Ioi`, `continuousOn_affineAngle_Iio`.
* Proposition 3 (Affine invariance, `affine-angles-acr.tex:780-807`):
  `sameComponent_affineEquiv`, `affineAngle_affineEquiv`.
* Theorem 3.1 (Affine angle as a parabolic Cayley--Klein degeneration,
  `affine-angles-acr.tex:809-899`):
  `projectivization_crossRatio_uv_eq_div`, `affineAngle_eq_half_log_cayleyKlein`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization OnePoint

noncomputable section

private theorem detFinTwo_add_left (u₁ u₂ v : Plane) :
    Projectivization.detFinTwo (u₁ + u₂) v =
      Projectivization.detFinTwo u₁ v + Projectivization.detFinTwo u₂ v := by
  rw [Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
    Projectivization.detFinTwo_def]
  simp only [Pi.add_apply]
  ring

private theorem detFinTwo_cramer (u v w : Plane) :
    Projectivization.detFinTwo u v • w =
      Projectivization.detFinTwo w v • u + Projectivization.detFinTwo u w • v := by
  apply plane_ext
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Projectivization.detFinTwo_def]
    ring
  · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Projectivization.detFinTwo_def]
    ring

private theorem detFinTwo_plucker (w z u v : Plane) :
    Projectivization.detFinTwo w u * Projectivization.detFinTwo z v -
        Projectivization.detFinTwo z u * Projectivization.detFinTwo w v =
      Projectivization.detFinTwo w z * Projectivization.detFinTwo u v := by
  rw [Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
    Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
    Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
  ring

/-! ### Section 2: Sign of `σ_Λ(L)` and Independence of `CR_area` from `Λ` -/

/-- Expression of the intersection point `P_L = Λ.pointDir O w` as an affine combination
`(1 - t) • P_U + t • P_V` along the transversal line `Λ`. -/
theorem TransversalLine.pointDir_eq_affineCombination {d : RefDirections}
    (Λ : TransversalLine d) (O w : Plane) (hfw : Λ.f w ≠ 0) :
    let t := (Λ.f d.v / Λ.f w) *
      (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
    Λ.pointDir O w = (1 - t) • Λ.pointU O + t • Λ.pointV O := by
  intro t
  have hdet : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
  have hw_exp :
      w = (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) • d.u +
        (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) • d.v := by
    have hc := detFinTwo_cramer d.u d.v w
    calc
      w = (Projectivization.detFinTwo d.u d.v)⁻¹ • (Projectivization.detFinTwo d.u d.v • w) := by
          rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
      _ = (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) • d.u +
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) • d.v := by
          rw [hc, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hfw_exp :
      Λ.f w =
        (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) * Λ.f d.u +
          (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) * Λ.f d.v := by
    conv_lhs => rw [hw_exp]
    simp only [map_add, map_smul, smul_eq_mul]
  have h1t :
      1 - t =
        (Λ.f d.u / Λ.f w) *
          (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) := by
    dsimp only [t]
    calc
      1 - (Λ.f d.v / Λ.f w) *
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
        = (Λ.f w - Λ.f d.v *
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)) / Λ.f w := by
          field_simp [hfw]
      _ = ((Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) * Λ.f d.u) /
            Λ.f w := by
          rw [hfw_exp]; ring
      _ = (Λ.f d.u / Λ.f w) *
            (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) := by
          ring
  rw [TransversalLine.pointDir_def, TransversalLine.pointU_def, TransversalLine.pointV_def]
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul]
  congr 1
  rw [smul_smul, smul_smul, h1t]
  dsimp only [t]
  have hcu :
      (Λ.f d.u / Λ.f w) *
          (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) *
          (Λ.f d.u)⁻¹ =
        (Λ.f w)⁻¹ *
          (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) := by
    field_simp [Λ.fu_ne_zero, hfw, hdet]
  have hcv :
      (Λ.f d.v / Λ.f w) *
          (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) *
          (Λ.f d.v)⁻¹ =
        (Λ.f w)⁻¹ *
          (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) := by
    field_simp [Λ.fv_ne_zero, hfw, hdet]
  rw [hcu, hcv, ← smul_smul, ← smul_smul, ← smul_add, ← hw_exp]

/-- Displacement identity `P_L - P_U = t • (P_V - P_U)` along the transversal line `Λ`. -/
theorem TransversalLine.pointDir_sub_pointU {d : RefDirections}
    (Λ : TransversalLine d) (O w : Plane) (hfw : Λ.f w ≠ 0) :
    let t := (Λ.f d.v / Λ.f w) *
      (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
    Λ.pointDir O w - Λ.pointU O = t • (Λ.pointV O - Λ.pointU O) := by
  intro t
  have haff := Λ.pointDir_eq_affineCombination O w hfw
  dsimp only at haff
  rw [haff, sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, add_sub_cancel_left,
    ← smul_sub]

/-- Relation between `sigmaLambda Λ O w` and the affine parameter `t` of `P_L` on `P_U P_V`. -/
theorem sigmaLambda_eq_neg_div_one_sub {d : RefDirections}
    (Λ : TransversalLine d) (O w : Plane) (hfw : Λ.f w ≠ 0)
    (hwv : Projectivization.detFinTwo w d.v ≠ 0) :
    let t := (Λ.f d.v / Λ.f w) *
      (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
    sigmaLambda Λ O w = -t / (1 - t) := by
  intro t
  have hdet : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
  have hw_exp :
      w = (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) • d.u +
        (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) • d.v := by
    have hc := detFinTwo_cramer d.u d.v w
    calc
      w = (Projectivization.detFinTwo d.u d.v)⁻¹ • (Projectivization.detFinTwo d.u d.v • w) := by
          rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
      _ = (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) • d.u +
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) • d.v := by
          rw [hc, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hfw_exp :
      Λ.f w =
        (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) * Λ.f d.u +
          (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) * Λ.f d.v := by
    conv_lhs => rw [hw_exp]
    simp only [map_add, map_smul, smul_eq_mul]
  have h1t :
      1 - t =
        (Λ.f d.u / Λ.f w) *
          (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) := by
    dsimp only [t]
    calc
      1 - (Λ.f d.v / Λ.f w) *
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
        = (Λ.f w - Λ.f d.v *
            (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)) / Λ.f w := by
          field_simp [hfw]
      _ = ((Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) * Λ.f d.u) /
            Λ.f w := by
          rw [hfw_exp]; ring
      _ = (Λ.f d.u / Λ.f w) *
            (Projectivization.detFinTwo w d.v / Projectivization.detFinTwo d.u d.v) := by
          ring
  rw [sigmaLambda_eq Λ O w hfw hwv, h1t]
  dsimp only [t]
  have hswap : Projectivization.detFinTwo d.u w = -Projectivization.detFinTwo w d.u :=
    Projectivization.detFinTwo_swap w d.u
  rw [hswap]
  field_simp [Λ.fu_ne_zero, Λ.fv_ne_zero, hfw, hwv, hdet]

/-- When `P_L` lies strictly between `P_U` and `P_V` (`0 < t < 1`), `sigmaLambda Λ O w < 0`. -/
theorem sigmaLambda_neg_of_between {d : RefDirections}
    (Λ : TransversalLine d) (O w : Plane) (hfw : Λ.f w ≠ 0)
    (hwv : Projectivization.detFinTwo w d.v ≠ 0)
    (ht0 : 0 < (Λ.f d.v / Λ.f w) *
      (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v))
    (ht1 : (Λ.f d.v / Λ.f w) *
      (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) < 1) :
    sigmaLambda Λ O w < 0 := by
  rw [sigmaLambda_eq_neg_div_one_sub Λ O w hfw hwv]
  set t := (Λ.f d.v / Λ.f w) *
    (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ht0) (sub_pos.mpr ht1)

/-- When `P_L` lies on `Λ` outside the closed segment `[P_U, P_V]` (`t < 0 ∨ 1 < t`),
`0 < sigmaLambda Λ O w`. -/
theorem sigmaLambda_pos_of_outside {d : RefDirections}
    (Λ : TransversalLine d) (O w : Plane) (hfw : Λ.f w ≠ 0)
    (hwv : Projectivization.detFinTwo w d.v ≠ 0)
    (ht : (Λ.f d.v / Λ.f w) *
        (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v) < 0 ∨
      1 < (Λ.f d.v / Λ.f w) *
        (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)) :
    0 < sigmaLambda Λ O w := by
  rw [sigmaLambda_eq_neg_div_one_sub Λ O w hfw hwv]
  set t := (Λ.f d.v / Λ.f w) *
    (Projectivization.detFinTwo d.u w / Projectivization.detFinTwo d.u d.v)
  rcases ht with hlt | hgt
  · exact div_pos (neg_pos.mpr hlt) (by linarith)
  · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (by linarith)) (sub_neg.mpr hgt)

/-- Scaling all four arguments of `OnePoint.projCrossRatio` by a nonzero scalar `c : ℝ` leaves it
invariant (via the diagonal matrix `diag(c, 1) ∈ GL(2, ℝ)`). -/
theorem onePoint_crossRatio_smul_real {c : ℝ} (hc : c ≠ 0) (a b e g : ℝ) :
    OnePoint.projCrossRatio ((c * a : ℝ) : OnePoint ℝ) ((c * b : ℝ) : OnePoint ℝ)
        ((c * e : ℝ) : OnePoint ℝ) ((c * g : ℝ) : OnePoint ℝ) =
      OnePoint.projCrossRatio (a : OnePoint ℝ) (b : OnePoint ℝ)
        (e : OnePoint ℝ) (g : OnePoint ℝ) := by
  classical
  have heq : ∀ x : ℝ, OnePoint.equivProjectivization ℝ ((c * x : ℝ) : OnePoint ℝ) =
      Projectivization.mk ℝ ![c * x, 1] (by simp) := fun _ ↦ rfl
  have heq0 : ∀ x : ℝ, OnePoint.equivProjectivization ℝ (x : OnePoint ℝ) =
      Projectivization.mk ℝ ![x, 1] (by simp) := fun _ ↦ rfl
  rw [OnePoint.crossRatio_def, OnePoint.crossRatio_def, heq, heq, heq, heq,
    heq0, heq0, heq0, heq0, Projectivization.crossRatio_mk, Projectivization.crossRatio_mk]
  have hd (x y : ℝ) : Projectivization.detFinTwo ![c * x, 1] ![c * y, 1] =
      c * Projectivization.detFinTwo ![x, 1] ![y, 1] := by
    rw [Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hd a g, hd b e, hd a e, hd b g]
  have hmul : (c * Projectivization.detFinTwo ![a, 1] ![g, 1]) *
      (c * Projectivization.detFinTwo ![b, 1] ![e, 1]) =
      (c * c) * (Projectivization.detFinTwo ![a, 1] ![g, 1] *
        Projectivization.detFinTwo ![b, 1] ![e, 1]) := by ring
  have hmul' : (c * Projectivization.detFinTwo ![a, 1] ![e, 1]) *
      (c * Projectivization.detFinTwo ![b, 1] ![g, 1]) =
      (c * c) * (Projectivization.detFinTwo ![a, 1] ![e, 1] *
        Projectivization.detFinTwo ![b, 1] ![g, 1]) := by ring
  rw [hmul, hmul']
  by_cases h0 :
      Projectivization.detFinTwo ![a, 1] ![g, 1] * Projectivization.detFinTwo ![b, 1] ![e, 1] = 0
  · simp [h0]
  · have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
    have h0' :
        c * c * (Projectivization.detFinTwo ![a, 1] ![g, 1] *
          Projectivization.detFinTwo ![b, 1] ![e, 1]) ≠ 0 :=
      mul_ne_zero hc2 h0
    simp only [h0, h0', ↓reduceIte]
    congr 1
    exact mul_div_mul_left _ _ hc2

/-- Expression of `areaCrossRatio` directly in terms of `canonicalSlopeRatio`. -/
theorem areaCrossRatio_eq_canonicalSlopeRatio {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0) (hfz₁ : Λ.f z₁ ≠ 0) (hfz₂ : Λ.f z₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0) :
    areaCrossRatio Λ O w₁ w₂ z₁ z₂ =
      OnePoint.projCrossRatio
        (canonicalSlopeRatio d w₁ : OnePoint ℝ)
        (canonicalSlopeRatio d w₂ : OnePoint ℝ)
        (canonicalSlopeRatio d z₁ : OnePoint ℝ)
        (canonicalSlopeRatio d z₂ : OnePoint ℝ) := by
  have hc : Λ.f d.v / Λ.f d.u ≠ 0 := div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero
  rw [areaCrossRatio_def,
    sigmaLambda_eq Λ O w₁ hfw₁ hw₁v, sigmaLambda_eq Λ O w₂ hfw₂ hw₂v,
    sigmaLambda_eq Λ O z₁ hfz₁ hz₁v, sigmaLambda_eq Λ O z₂ hfz₂ hz₂v,
    ← canonicalSlopeRatio_def, ← canonicalSlopeRatio_def,
    ← canonicalSlopeRatio_def, ← canonicalSlopeRatio_def]
  exact onePoint_crossRatio_smul_real hc _ _ _ _

/-- Real-valued formula for `areaCrossRatio Λ O w₁ w₂ z₁ z₂` when `σ(w₁) ≠ σ(z₂)` and
`σ(w₂) ≠ σ(z₁)`. -/
theorem areaCrossRatio_eq_crossRatioReal {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0) (hfz₁ : Λ.f z₁ ≠ 0) (hfz₂ : Λ.f z₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0)
    (had : canonicalSlopeRatio d w₁ ≠ canonicalSlopeRatio d z₂)
    (hbc : canonicalSlopeRatio d w₂ ≠ canonicalSlopeRatio d z₁) :
    areaCrossRatio Λ O w₁ w₂ z₁ z₂ =
      ((crossRatioReal (canonicalSlopeRatio d w₁) (canonicalSlopeRatio d w₂)
        (canonicalSlopeRatio d z₁) (canonicalSlopeRatio d z₂) : ℝ) : OnePoint ℝ) := by
  rw [areaCrossRatio_eq_canonicalSlopeRatio Λ O w₁ w₂ z₁ z₂ hfw₁ hfw₂ hfz₁ hfz₂
      hw₁v hw₂v hz₁v hz₂v,
    onePoint_crossRatio_coe_eq_crossRatioReal had hbc]

/-- Independence of `areaCrossRatio` from the choice of transversal line `Λ`. -/
theorem areaCrossRatio_indep_transversal {d : RefDirections}
    (Λ₁ Λ₂ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane)
    (h1w₁ : Λ₁.f w₁ ≠ 0) (h1w₂ : Λ₁.f w₂ ≠ 0) (h1z₁ : Λ₁.f z₁ ≠ 0) (h1z₂ : Λ₁.f z₂ ≠ 0)
    (h2w₁ : Λ₂.f w₁ ≠ 0) (h2w₂ : Λ₂.f w₂ ≠ 0) (h2z₁ : Λ₂.f z₁ ≠ 0) (h2z₂ : Λ₂.f z₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0) :
    areaCrossRatio Λ₁ O w₁ w₂ z₁ z₂ = areaCrossRatio Λ₂ O w₁ w₂ z₁ z₂ := by
  rw [areaCrossRatio_eq_canonicalSlopeRatio Λ₁ O w₁ w₂ z₁ z₂ h1w₁ h1w₂ h1z₁ h1z₂
      hw₁v hw₂v hz₁v hz₂v,
    areaCrossRatio_eq_canonicalSlopeRatio Λ₂ O w₁ w₂ z₁ z₂ h2w₁ h2w₂ h2z₁ h2z₂
      hw₁v hw₂v hz₁v hz₂v]

/-- Relation of `Projectivization.crossRatio` on `ℙ ℝ (Fin 2 → ℝ)` to `OnePoint.projCrossRatio`
of `canonicalSlopeRatio`s in the exact paper slot order `(w₁, w₂; z₁, z₂)`. -/
theorem projectivization_crossRatio_eq_onePoint_crossRatio_canonicalSlopeRatio
    {d : RefDirections} {w₁ w₂ z₁ z₂ : Plane}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0) :
    Projectivization.crossRatio (Projectivization.mk ℝ w₁ hw₁) (Projectivization.mk ℝ w₂ hw₂)
        (Projectivization.mk ℝ z₁ hz₁) (Projectivization.mk ℝ z₂ hz₂) =
      OnePoint.projCrossRatio
        (canonicalSlopeRatio d w₁ : OnePoint ℝ)
        (canonicalSlopeRatio d w₂ : OnePoint ℝ)
        (canonicalSlopeRatio d z₁ : OnePoint ℝ)
        (canonicalSlopeRatio d z₂ : OnePoint ℝ) := by
  classical
  have hsub (a b : Plane) (hav : Projectivization.detFinTwo a d.v ≠ 0)
      (hbv : Projectivization.detFinTwo b d.v ≠ 0) :
      canonicalSlopeRatio d a - canonicalSlopeRatio d b =
        (Projectivization.detFinTwo a b * Projectivization.detFinTwo d.u d.v) /
          (Projectivization.detFinTwo a d.v * Projectivization.detFinTwo b d.v) := by
    rw [canonicalSlopeRatio_def, canonicalSlopeRatio_def, div_sub_div _ _ hav hbv]
    congr 1
    linear_combination detFinTwo_plucker a b d.u d.v
  have hdet : Projectivization.detFinTwo d.u d.v ≠ 0 := d.det_ne_zero
  by_cases hden : Projectivization.detFinTwo w₁ z₂ * Projectivization.detFinTwo w₂ z₁ = 0
  · have hden' :
        canonicalSlopeRatio d w₁ = canonicalSlopeRatio d z₂ ∨
          canonicalSlopeRatio d w₂ = canonicalSlopeRatio d z₁ := by
      rcases mul_eq_zero.mp hden with h1 | h2
      · left; exact sub_eq_zero.mp (by rw [hsub w₁ z₂ hw₁v hz₂v, h1, zero_mul, zero_div])
      · right; exact sub_eq_zero.mp (by rw [hsub w₂ z₁ hw₂v hz₁v, h2, zero_mul, zero_div])
    rw [Projectivization.crossRatio_mk]
    simp only [hden, ↓reduceIte]
    rcases hden' with h1 | h2
    · rw [h1, OnePoint.crossRatio_self_first]
    · rw [h2, OnePoint.crossRatio_def]
      change ∞ = Projectivization.crossRatio
        (Projectivization.mk ℝ ![canonicalSlopeRatio d w₁, 1] (by simp))
        (Projectivization.mk ℝ ![canonicalSlopeRatio d z₁, 1] (by simp))
        (Projectivization.mk ℝ ![canonicalSlopeRatio d z₁, 1] (by simp))
        (Projectivization.mk ℝ ![canonicalSlopeRatio d z₂, 1] (by simp))
      rw [Projectivization.crossRatio_mk]
      simp [Projectivization.detFinTwo_def]
  · have had : canonicalSlopeRatio d w₁ ≠ canonicalSlopeRatio d z₂ := fun h ↦ by
      apply hden
      have h0 := sub_eq_zero.mpr h
      rw [hsub w₁ z₂ hw₁v hz₂v, div_eq_zero_iff] at h0
      rcases h0 with hnum | hzv
      · rw [(mul_eq_zero.mp hnum).resolve_right hdet, zero_mul]
      · exact absurd hzv (mul_ne_zero hw₁v hz₂v)
    have hbc : canonicalSlopeRatio d w₂ ≠ canonicalSlopeRatio d z₁ := fun h ↦ by
      apply hden
      have h0 := sub_eq_zero.mpr h
      rw [hsub w₂ z₁ hw₂v hz₁v, div_eq_zero_iff] at h0
      rcases h0 with hnum | hzv
      · rw [(mul_eq_zero.mp hnum).resolve_right hdet, mul_zero]
      · exact absurd hzv (mul_ne_zero hw₂v hz₁v)
    rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero hw₁ hw₂ hz₁ hz₂ hden,
      OnePoint.projCrossRatio_coe had hbc]
    congr 1
    have hnum : (canonicalSlopeRatio d w₁ - canonicalSlopeRatio d z₁) *
        (canonicalSlopeRatio d w₂ - canonicalSlopeRatio d z₂) /
        ((canonicalSlopeRatio d w₁ - canonicalSlopeRatio d z₂) *
          (canonicalSlopeRatio d w₂ - canonicalSlopeRatio d z₁)) =
        (Projectivization.detFinTwo w₁ z₁ * Projectivization.detFinTwo w₂ z₂) /
        (Projectivization.detFinTwo w₁ z₂ * Projectivization.detFinTwo w₂ z₁) := by
      rw [hsub w₁ z₁ hw₁v hz₁v, hsub w₂ z₂ hw₂v hz₂v, hsub w₁ z₂ hw₁v hz₂v, hsub w₂ z₁ hw₂v hz₁v]
      have hw₁z₂ : Projectivization.detFinTwo w₁ z₂ ≠ 0 := left_ne_zero_of_mul hden
      have hw₂z₁ : Projectivization.detFinTwo w₂ z₁ ≠ 0 := right_ne_zero_of_mul hden
      field_simp [hw₁v, hw₂v, hz₁v, hz₂v, hdet, hw₁z₂, hw₂z₁]
    exact hnum.symm

/-- Exact equality between `areaCrossRatio Λ O w₁ w₂ z₁ z₂` and
`Projectivization.crossRatio [w₁] [w₂] [z₁] [z₂]` in the exact paper slot order
`(L₁, L₂; R₁, R₂)`. -/
theorem areaCrossRatio_eq_projectivization_crossRatio {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ z₁ z₂ : Plane)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0) (hfz₁ : Λ.f z₁ ≠ 0) (hfz₂ : Λ.f z₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0) :
    areaCrossRatio Λ O w₁ w₂ z₁ z₂ =
      Projectivization.crossRatio (Projectivization.mk ℝ w₁ hw₁) (Projectivization.mk ℝ w₂ hw₂)
        (Projectivization.mk ℝ z₁ hz₁) (Projectivization.mk ℝ z₂ hz₂) := by
  rw [areaCrossRatio_eq_canonicalSlopeRatio Λ O w₁ w₂ z₁ z₂ hfw₁ hfw₂ hfz₁ hfz₂
      hw₁v hw₂v hz₁v hz₂v,
    projectivization_crossRatio_eq_onePoint_crossRatio_canonicalSlopeRatio
      hw₁ hw₂ hz₁ hz₂ hw₁v hw₂v hz₁v hz₂v]

/-! ### Section 2 (cont.): Affine Invariance and Evaluation at `(U, V)` -/

private theorem linearEquiv_det_ne_zero (e : Plane ≃ₗ[ℝ] Plane) :
    (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := by
  have hinv :
      (LinearMap.toMatrix' e.toLinearMap) * (LinearMap.toMatrix' e.symm.toLinearMap) = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  intro h0
  have h1 := congrArg Matrix.det hinv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Pushforward of a transversal line `Λ` along a linear equivalence `e : Plane ≃ₗ[ℝ] Plane`. -/
def TransversalLine.mapLinear {d : RefDirections} (Λ : TransversalLine d)
    (e : Plane ≃ₗ[ℝ] Plane) : TransversalLine (d.mapLinear e) where
  f := Λ.f.comp e.symm.toLinearMap
  fu_ne_zero := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RefDirections.mapLinear_u,
      LinearEquiv.symm_apply_apply]
    exact Λ.fu_ne_zero
  fv_ne_zero := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, RefDirections.mapLinear_v,
      LinearEquiv.symm_apply_apply]
    exact Λ.fv_ne_zero

/-- Defining formula for the linear functional of `TransversalLine.mapLinear`. -/
theorem TransversalLine.mapLinear_f {d : RefDirections} (Λ : TransversalLine d)
    (e : Plane ≃ₗ[ℝ] Plane) (w : Plane) :
    (Λ.mapLinear e).f w = Λ.f (e.symm w) := by
  delta TransversalLine.mapLinear
  rfl

private theorem affineEquiv_sub (T : Plane ≃ᵃ[ℝ] Plane) (P Q : Plane) :
    T P - T Q = T.linear (P - Q) := by
  have hP : P = (P - Q) +ᵥ Q := (sub_add_cancel P Q).symm
  conv_lhs => rw [hP, T.map_vadd, vadd_eq_add, add_sub_cancel_right]

/-- Invariance of `sigmaLambda` under an affine equivalence `T : Plane ≃ᵃ[ℝ] Plane`. -/
theorem sigmaLambda_affineEquiv {d : RefDirections} (Λ : TransversalLine d)
    (T : Plane ≃ᵃ[ℝ] Plane) (O w : Plane) :
    sigmaLambda (Λ.mapLinear T.linear) (T O) (T.linear w) = sigmaLambda Λ O w := by
  have hPU : (Λ.mapLinear T.linear).pointU (T O) = T (Λ.pointU O) := by
    rw [TransversalLine.pointU_def, TransversalLine.pointU_def,
      TransversalLine.mapLinear_f, RefDirections.mapLinear_u, LinearEquiv.symm_apply_apply,
      ← LinearEquiv.map_smul, add_comm (T O), ← vadd_eq_add, ← T.map_vadd, vadd_eq_add, add_comm]
  have hPV : (Λ.mapLinear T.linear).pointV (T O) = T (Λ.pointV O) := by
    rw [TransversalLine.pointV_def, TransversalLine.pointV_def,
      TransversalLine.mapLinear_f, RefDirections.mapLinear_v, LinearEquiv.symm_apply_apply,
      ← LinearEquiv.map_smul, add_comm (T O), ← vadd_eq_add, ← T.map_vadd, vadd_eq_add, add_comm]
  have hPL : (Λ.mapLinear T.linear).pointDir (T O) (T.linear w) = T (Λ.pointDir O w) := by
    rw [TransversalLine.pointDir_def, TransversalLine.pointDir_def,
      TransversalLine.mapLinear_f, LinearEquiv.symm_apply_apply,
      ← LinearEquiv.map_smul, add_comm (T O), ← vadd_eq_add, ← T.map_vadd, vadd_eq_add, add_comm]
  have hdet : (LinearMap.toMatrix' T.linear.toLinearMap).det ≠ 0 :=
    linearEquiv_det_ne_zero T.linear
  rw [sigmaLambda_def, hPL, hPU, hPV, signedArea_affineEquiv, signedArea_affineEquiv,
    mul_div_mul_left _ _ hdet, ← sigmaLambda_def]

/-- Affine invariance of `areaCrossRatio` along the transported transversal
`Λ.mapLinear T.linear`. -/
theorem areaCrossRatio_affineEquiv {d : RefDirections} (Λ : TransversalLine d)
    (T : Plane ≃ᵃ[ℝ] Plane) (O w₁ w₂ z₁ z₂ : Plane) :
    areaCrossRatio (Λ.mapLinear T.linear) (T O)
        (T.linear w₁) (T.linear w₂) (T.linear z₁) (T.linear z₂) =
      areaCrossRatio Λ O w₁ w₂ z₁ z₂ := by
  rw [areaCrossRatio_def, areaCrossRatio_def,
    sigmaLambda_affineEquiv, sigmaLambda_affineEquiv,
    sigmaLambda_affineEquiv, sigmaLambda_affineEquiv]

/-- Invariance of `canonicalSlopeRatio` under a linear equivalence `e : Plane ≃ₗ[ℝ] Plane`. -/
theorem canonicalSlopeRatio_mapLinear (d : RefDirections) (e : Plane ≃ₗ[ℝ] Plane) (w : Plane) :
    canonicalSlopeRatio (d.mapLinear e) (e w) = canonicalSlopeRatio d w := by
  have hmat (x : Plane) : e x = (LinearMap.toMatrix' e.toLinearMap).mulVec x := by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hdet : (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := linearEquiv_det_ne_zero e
  rw [canonicalSlopeRatio_def, canonicalSlopeRatio_def,
    RefDirections.mapLinear_u, RefDirections.mapLinear_v,
    hmat w, hmat d.u, hmat d.v, Projectivization.detFinTwo_mulVec,
    Projectivization.detFinTwo_mulVec, mul_div_mul_left _ _ hdet]

/-- Affine invariance of `areaCrossRatio` for any transversal line `Λ'` on
`d.mapLinear T.linear`. -/
theorem areaCrossRatio_affineEquiv_any_transversal {d : RefDirections}
    (Λ : TransversalLine d) (T : Plane ≃ᵃ[ℝ] Plane)
    (Λ' : TransversalLine (d.mapLinear T.linear)) (O w₁ w₂ z₁ z₂ : Plane)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0) (hfz₁ : Λ.f z₁ ≠ 0) (hfz₂ : Λ.f z₂ ≠ 0)
    (h'w₁ : Λ'.f (T.linear w₁) ≠ 0) (h'w₂ : Λ'.f (T.linear w₂) ≠ 0)
    (h'z₁ : Λ'.f (T.linear z₁) ≠ 0) (h'z₂ : Λ'.f (T.linear z₂) ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hz₁v : Projectivization.detFinTwo z₁ d.v ≠ 0)
    (hz₂v : Projectivization.detFinTwo z₂ d.v ≠ 0) :
    areaCrossRatio Λ' (T O) (T.linear w₁) (T.linear w₂) (T.linear z₁) (T.linear z₂) =
      areaCrossRatio Λ O w₁ w₂ z₁ z₂ := by
  have h1 : (Λ.mapLinear T.linear).f (T.linear w₁) ≠ 0 := by
    rw [TransversalLine.mapLinear_f, LinearEquiv.symm_apply_apply]; exact hfw₁
  have h2 : (Λ.mapLinear T.linear).f (T.linear w₂) ≠ 0 := by
    rw [TransversalLine.mapLinear_f, LinearEquiv.symm_apply_apply]; exact hfw₂
  have h3 : (Λ.mapLinear T.linear).f (T.linear z₁) ≠ 0 := by
    rw [TransversalLine.mapLinear_f, LinearEquiv.symm_apply_apply]; exact hfz₁
  have h4 : (Λ.mapLinear T.linear).f (T.linear z₂) ≠ 0 := by
    rw [TransversalLine.mapLinear_f, LinearEquiv.symm_apply_apply]; exact hfz₂
  have hdet : (LinearMap.toMatrix' T.linear.toLinearMap).det ≠ 0 :=
    linearEquiv_det_ne_zero T.linear
  have hv_map (x : Plane) (hx : Projectivization.detFinTwo x d.v ≠ 0) :
      Projectivization.detFinTwo (T.linear x) (d.mapLinear T.linear).v ≠ 0 := by
    have hmat (y : Plane) : T.linear y = (LinearMap.toMatrix' T.linear.toLinearMap).mulVec y := by
      rw [LinearMap.toMatrix'_mulVec]; rfl
    rw [RefDirections.mapLinear_v, hmat x, hmat d.v, Projectivization.detFinTwo_mulVec]
    exact mul_ne_zero hdet hx
  rw [areaCrossRatio_indep_transversal Λ' (Λ.mapLinear T.linear) (T O)
    (T.linear w₁) (T.linear w₂) (T.linear z₁) (T.linear z₂)
    h'w₁ h'w₂ h'z₁ h'z₂ h1 h2 h3 h4
    (hv_map w₁ hw₁v) (hv_map w₂ hw₂v) (hv_map z₁ hz₁v) (hv_map z₂ hz₂v)]
  exact areaCrossRatio_affineEquiv Λ T O w₁ w₂ z₁ z₂

/-- Cross-ratio identity `cr(x, y; 0, ∞) = x / y` on `OnePoint ℝ` for `y ≠ 0`. -/
theorem onePoint_crossRatio_coe_coe_zero_infty (x y : ℝ) (hy : y ≠ 0) :
    OnePoint.projCrossRatio (x : OnePoint ℝ) (y : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ =
      ((x / y : ℝ) : OnePoint ℝ) := by
  classical
  rw [OnePoint.crossRatio_def]
  have hx : OnePoint.equivProjectivization ℝ (x : OnePoint ℝ) =
      Projectivization.mk ℝ ![x, 1] (by simp) := rfl
  have hy' : OnePoint.equivProjectivization ℝ (y : OnePoint ℝ) =
      Projectivization.mk ℝ ![y, 1] (by simp) := rfl
  have h0 : OnePoint.equivProjectivization ℝ ((0 : ℝ) : OnePoint ℝ) =
      Projectivization.mk ℝ ![0, 1] (by simp) := rfl
  have hinf : OnePoint.equivProjectivization ℝ (∞ : OnePoint ℝ) =
      Projectivization.mk ℝ ![1, 0] (by simp) := rfl
  have hden :
      Projectivization.detFinTwo ![x, 1] ![1, 0] *
        Projectivization.detFinTwo ![y, 1] ![0, 1] ≠ 0 := by
    rw [Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : (x * 0 - 1 * 1) * (y * 1 - 1 * 0) = -y := by ring
    rw [hmul]
    exact neg_ne_zero.mpr hy
  rw [hx, hy', h0, hinf, Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden]
  congr 1
  rw [Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
    Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy]
  ring

/-- `sigmaLambda` vanishes along the first reference direction `d.u`. -/
@[simp] theorem sigmaLambda_u_eq_zero {d : RefDirections} (Λ : TransversalLine d) (O : Plane) :
    sigmaLambda Λ O d.u = 0 := by
  rw [sigmaLambda_def, TransversalLine.pointDir_def, ← TransversalLine.pointU_def,
    signedArea_self_right, zero_div]

/-- Evaluation of `areaCrossRatio` as `d.u` and the limiting direction `d.v` (`σ_Λ(V) = ∞`):
`OnePoint.projCrossRatio (σ_Λ(w₁)) (σ_Λ(w₂)) (σ_Λ(u)) ∞ = σ_Λ(w₁) / σ_Λ(w₂)`, and as `z` approaches
`d.v` (`w₂ ≠ z`, `det(w₁, v) ≠ 0`, `det(w₂, u) ≠ 0`), `areaCrossRatio` coincides with
`Projectivization.crossRatio [w₁] [w₂] [d.u] [d.v] = σ(w₁)/σ(w₂)`. -/
theorem onePoint_crossRatio_sigmaLambda_u_infty {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ : Plane)
    (hfw₂ : Λ.f w₂ ≠ 0) (hw₂u : Projectivization.detFinTwo w₂ d.u ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0) :
    OnePoint.projCrossRatio (sigmaLambda Λ O w₁ : OnePoint ℝ) (sigmaLambda Λ O w₂ : OnePoint ℝ)
        (sigmaLambda Λ O d.u : OnePoint ℝ) ∞ =
      ((sigmaLambda Λ O w₁ / sigmaLambda Λ O w₂ : ℝ) : OnePoint ℝ) := by
  have hσ2 : sigmaLambda Λ O w₂ ≠ 0 := by
    rw [sigmaLambda_eq Λ O w₂ hfw₂ hw₂v]
    exact mul_ne_zero (div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero) (div_ne_zero hw₂u hw₂v)
  rw [sigmaLambda_u_eq_zero]
  exact onePoint_crossRatio_coe_coe_zero_infty _ _ hσ2

/-- Direct link between `areaCrossRatio Λ O w₁ w₂ d.u z` and `σ_Λ(w₁) / σ_Λ(w₂)`: when `z` is
not parallel to `u` or `v`, `areaCrossRatio Λ O w₁ w₂ d.u z` equals
`(σ_Λ(w₁)/σ_Λ(w₂)) * ((1 - σ_Λ(w₂)/σ_Λ(z)) / (1 - σ_Λ(w₁)/σ_Λ(z)))`, whose limit as
`σ_Λ(z) → ∞` is `σ_Λ(w₁) / σ_Λ(w₂)`. -/
theorem areaCrossRatio_u_eq_div_sub {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ z : Plane)
    (hfw₂ : Λ.f w₂ ≠ 0) (hfz : Λ.f z ≠ 0)
    (hw₂u : Projectivization.detFinTwo w₂ d.u ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0)
    (hzu : Projectivization.detFinTwo z d.u ≠ 0)
    (hzv : Projectivization.detFinTwo z d.v ≠ 0)
    (hw₁z : sigmaLambda Λ O w₁ ≠ sigmaLambda Λ O z) :
    areaCrossRatio Λ O w₁ w₂ d.u z =
      (((sigmaLambda Λ O w₁ / sigmaLambda Λ O w₂) *
          ((1 - sigmaLambda Λ O w₂ / sigmaLambda Λ O z) /
            (1 - sigmaLambda Λ O w₁ / sigmaLambda Λ O z)) : ℝ) : OnePoint ℝ) := by
  have hσ2 : sigmaLambda Λ O w₂ ≠ 0 := by
    rw [sigmaLambda_eq Λ O w₂ hfw₂ hw₂v]
    exact mul_ne_zero (div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero) (div_ne_zero hw₂u hw₂v)
  have hσz : sigmaLambda Λ O z ≠ 0 := by
    rw [sigmaLambda_eq Λ O z hfz hzv]
    exact mul_ne_zero (div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero) (div_ne_zero hzu hzv)
  rw [areaCrossRatio_def, sigmaLambda_u_eq_zero, OnePoint.projCrossRatio_coe hw₁z hσ2]
  congr 2
  field_simp [hσ2, hσz, sub_ne_zero.mpr hw₁z]
  ring

/-- Ratio `σ_Λ(w₁) / σ_Λ(w₂)` equals `canonicalSlopeRatio d w₁ / canonicalSlopeRatio d w₂` and is
independent of `Λ`. -/
theorem sigmaLambda_div_sigmaLambda_eq_canonicalSlopeRatio {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ : Plane)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0) :
    sigmaLambda Λ O w₁ / sigmaLambda Λ O w₂ =
      canonicalSlopeRatio d w₁ / canonicalSlopeRatio d w₂ := by
  have hc : Λ.f d.v / Λ.f d.u ≠ 0 := div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero
  rw [sigmaLambda_eq Λ O w₁ hfw₁ hw₁v, sigmaLambda_eq Λ O w₂ hfw₂ hw₂v,
    ← canonicalSlopeRatio_def, ← canonicalSlopeRatio_def, mul_div_mul_left _ _ hc]

/-! ### Section 2 (cont.) & Section 3: Reality, Monotonicity, and Angle Axioms A1--A5 -/

/-- When `A - O` and `B - O` lie in the same connected component, the ratio of their canonical
slope ratios is strictly positive. -/
theorem canonicalSlopeRatio_div_pos_of_sameComponent {d : RefDirections} {O A B : Plane}
    (h : SameComponent d (A - O) (B - O)) :
    0 < canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) := by
  rw [sameComponent_iff] at h
  rcases mul_pos_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact div_pos hA hB
  · exact div_pos_of_neg_of_neg hA hB

/-- Exponential identity `exp (2 * φ_{u,v}(O; A, B)) = σ_{u,v}(A - O) / σ_{u,v}(B - O)` on the
same connected component. -/
theorem exp_two_mul_affineAngle_of_sameComponent {d : RefDirections} {O A B : Plane}
    (h : SameComponent d (A - O) (B - O)) :
    Real.exp (2 * affineAngle d O A B) =
      canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) := by
  have hpos := canonicalSlopeRatio_div_pos_of_sameComponent h
  rw [affineAngle_def]
  have h2 :
      2 * ((1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O))) =
        Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)) := by
    ring
  rw [h2, Real.exp_log hpos]

/-- When `A - O` and `B - O` lie in opposite connected components (`σ(A - O) * σ(B - O) < 0`),
their quotient is strictly negative. -/
theorem canonicalSlopeRatio_div_neg_of_oppositeComponent {d : RefDirections} {O A B : Plane}
    (h : canonicalSlopeRatio d (A - O) * canonicalSlopeRatio d (B - O) < 0) :
    canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) < 0 := by
  rcases mul_neg_iff.mp h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact div_neg_of_pos_of_neg hA hB
  · exact div_neg_of_neg_of_pos hA hB

/-- Non-reality of `(1 / 2) * log (σ(A - O) / σ(B - O))` on opposite connected components: no real
`θ : ℝ` satisfies `Real.exp (2 * θ) = σ(A - O) / σ(B - O)`. -/
theorem not_real_exp_of_oppositeComponent {d : RefDirections} {O A B : Plane}
    (h : canonicalSlopeRatio d (A - O) * canonicalSlopeRatio d (B - O) < 0) :
    ∀ θ : ℝ, Real.exp (2 * θ) ≠ canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) := by
  intro θ hexp
  have hneg := canonicalSlopeRatio_div_neg_of_oppositeComponent h
  have hpos : 0 < Real.exp (2 * θ) := Real.exp_pos (2 * θ)
  linarith

/-- Non-reality via `Complex.log` (`Prop 2.8(ii)`): on opposite connected components,
`((1 / 2 : ℂ) * Complex.log (σ(A - O) / σ(B - O))).im ≠ 0`. -/
theorem complex_affineAngle_im_ne_zero_of_oppositeComponent {d : RefDirections} {O A B : Plane}
    (h : canonicalSlopeRatio d (A - O) * canonicalSlopeRatio d (B - O) < 0) :
    ((1 / 2 : ℂ) *
        Complex.log ((canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) : ℝ) : ℂ)).im ≠
      0 := by
  have hneg := canonicalSlopeRatio_div_neg_of_oppositeComponent h
  set r := canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)
  intro him
  have him_log : (Complex.log (r : ℂ)).im = 0 := by
    have hmul :
        ((1 / 2 : ℂ) * Complex.log (r : ℂ)).im = (1 / 2 : ℝ) * (Complex.log (r : ℂ)).im := by
      simp [Complex.mul_im]
    linarith
  have hexp : Complex.exp (Complex.log (r : ℂ)) = (r : ℂ) :=
    Complex.exp_log (Complex.ofReal_ne_zero.mpr (ne_of_lt hneg))
  have hre_exp :
      (Complex.exp (Complex.log (r : ℂ))).re = Real.exp (Complex.log (r : ℂ)).re := by
    rw [Complex.exp_re, him_log, Real.cos_zero, mul_one]
  have hre : r = Real.exp (Complex.log (r : ℂ)).re := by
    have := congrArg Complex.re hexp
    rw [Complex.ofReal_re, hre_exp] at this
    exact this.symm
  have hpos : 0 < Real.exp (Complex.log (r : ℂ)).re := Real.exp_pos _
  linarith

/-- Canonical slope ratio of the ray direction `d.u + m • d.v` is `-m`. -/
@[simp] theorem canonicalSlopeRatio_u_add_smul_v (d : RefDirections) (m : ℝ) :
    canonicalSlopeRatio d (d.u + m • d.v) = -m := by
  rw [canonicalSlopeRatio_def, detFinTwo_add_left, detFinTwo_add_left,
    Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_self, Projectivization.detFinTwo_self,
    Projectivization.detFinTwo_swap d.v d.u]
  have hvud : Projectivization.detFinTwo d.v d.u ≠ 0 := by
    rw [Projectivization.detFinTwo_swap]
    exact neg_ne_zero.mpr d.det_ne_zero
  field_simp [hvud]
  ring

/-- The direction vector `d.u + m • d.v` is always nonzero. -/
theorem u_add_smul_v_ne_zero (d : RefDirections) (m : ℝ) : d.u + m • d.v ≠ 0 := by
  intro h0
  have hdet := d.det_ne_zero
  have h1 : Projectivization.detFinTwo (d.u + m • d.v) d.v = 0 := by
    rw [h0, Projectivization.detFinTwo_zero_left]
  rw [detFinTwo_add_left, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_self, mul_zero, add_zero] at h1
  exact hdet h1

/-- Strict monotonicity of `sigmaLambda Λ O` with respect to `canonicalSlopeRatio d`: strictly
increasing when `0 < Λ.f d.v / Λ.f d.u` and strictly decreasing when `Λ.f d.v / Λ.f d.u < 0`. -/
theorem sigmaLambda_lt_sigmaLambda_iff {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ : Plane)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0) :
    sigmaLambda Λ O w₁ < sigmaLambda Λ O w₂ ↔
      (0 < Λ.f d.v / Λ.f d.u ∧ canonicalSlopeRatio d w₁ < canonicalSlopeRatio d w₂) ∨
        (Λ.f d.v / Λ.f d.u < 0 ∧ canonicalSlopeRatio d w₂ < canonicalSlopeRatio d w₁) := by
  rw [sigmaLambda_eq Λ O w₁ hfw₁ hw₁v, sigmaLambda_eq Λ O w₂ hfw₂ hw₂v,
    ← canonicalSlopeRatio_def, ← canonicalSlopeRatio_def]
  have hc_ne : Λ.f d.v / Λ.f d.u ≠ 0 := div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero
  rcases lt_or_gt_of_ne hc_ne with hneg | hpos
  · constructor
    · intro hlt
      exact Or.inr ⟨hneg, lt_of_mul_lt_mul_of_nonpos_left hlt (le_of_lt hneg)⟩
    · rintro (⟨hpos', _⟩ | ⟨_, hlt⟩)
      · linarith
      · exact mul_lt_mul_of_neg_left hlt hneg
  · constructor
    · intro hlt
      exact Or.inl ⟨hpos, lt_of_mul_lt_mul_left hlt (le_of_lt hpos)⟩
    · rintro (⟨_, hlt⟩ | ⟨hneg', _⟩)
      · exact mul_lt_mul_of_pos_left hlt hpos
      · linarith

/-- Projective injectivity of `canonicalSlopeRatio d`: two directions not parallel to `d.v` have
equal canonical slope ratio if and only if they represent the same projective point. -/
theorem canonicalSlopeRatio_eq_iff_mk_eq {d : RefDirections} {w₁ w₂ : Plane}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0) :
    canonicalSlopeRatio d w₁ = canonicalSlopeRatio d w₂ ↔
      Projectivization.mk ℝ w₁ hw₁ = Projectivization.mk ℝ w₂ hw₂ := by
  rw [Projectivization.mk_eq_mk_iff_detFinTwo_eq_zero hw₁ hw₂,
    canonicalSlopeRatio_def, canonicalSlopeRatio_def, div_eq_div_iff hw₁v hw₂v,
    ← sub_eq_zero, detFinTwo_plucker, mul_eq_zero]
  simp [d.det_ne_zero]

/-- Projective injectivity of `sigmaLambda Λ O`: two non-asymptotic directions have equal
`Λ`-area ratio if and only if they represent the same point in `ℙ ℝ Plane`. -/
theorem sigmaLambda_eq_iff_mk_eq {d : RefDirections}
    (Λ : TransversalLine d) (O w₁ w₂ : Plane)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hfw₁ : Λ.f w₁ ≠ 0) (hfw₂ : Λ.f w₂ ≠ 0)
    (hw₁v : Projectivization.detFinTwo w₁ d.v ≠ 0)
    (hw₂v : Projectivization.detFinTwo w₂ d.v ≠ 0) :
    sigmaLambda Λ O w₁ = sigmaLambda Λ O w₂ ↔
      Projectivization.mk ℝ w₁ hw₁ = Projectivization.mk ℝ w₂ hw₂ := by
  have hc : Λ.f d.v / Λ.f d.u ≠ 0 := div_ne_zero Λ.fv_ne_zero Λ.fu_ne_zero
  rw [sigmaLambda_eq Λ O w₁ hfw₁ hw₁v, sigmaLambda_eq Λ O w₂ hfw₂ hw₂v,
    ← canonicalSlopeRatio_def, ← canonicalSlopeRatio_def, mul_right_inj' hc]
  exact canonicalSlopeRatio_eq_iff_mk_eq hw₁ hw₂ hw₁v hw₂v

private theorem detFinTwo_u_add_smul_v_v (d : RefDirections) (t : ℝ) :
    Projectivization.detFinTwo (d.u + t • d.v) d.v ≠ 0 := by
  rw [detFinTwo_add_left, Projectivization.detFinTwo_smul_left,
    Projectivization.detFinTwo_self, mul_zero, add_zero]
  exact d.det_ne_zero

/-- Continuity of `t ↦ sigmaLambda Λ O (d.u + t • d.v)` on `Set.Ioi 0` when `Λ.f d.u` and
`Λ.f d.v` have the same sign. -/
theorem continuousOn_sigmaLambda_Ioi {d : RefDirections} (Λ : TransversalLine d) (O : Plane)
    (huv : 0 < Λ.f d.u * Λ.f d.v) :
    ContinuousOn (fun t : ℝ ↦ sigmaLambda Λ O (d.u + t • d.v)) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun t : ℝ ↦ sigmaLambda Λ O (d.u + t • d.v))
      (fun t : ℝ ↦ (Λ.f d.v / Λ.f d.u) * (-t)) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have hft : Λ.f (d.u + t • d.v) ≠ 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      rcases mul_pos_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have htpos : 0 < t * Λ.f d.v := mul_pos ht hv
        linarith
      · have htneg : t * Λ.f d.v < 0 := mul_neg_of_pos_of_neg ht hv
        linarith
    rw [sigmaLambda_eq Λ O (d.u + t • d.v) hft (detFinTwo_u_add_smul_v_v d t),
      ← canonicalSlopeRatio_def, canonicalSlopeRatio_u_add_smul_v]
  exact (continuous_const.mul continuous_neg).continuousOn.congr heq

/-- Continuity of `t ↦ sigmaLambda Λ O (d.u + t • d.v)` on `Set.Iio 0` when `Λ.f d.u` and
`Λ.f d.v` have opposite signs. -/
theorem continuousOn_sigmaLambda_Iio {d : RefDirections} (Λ : TransversalLine d) (O : Plane)
    (huv : Λ.f d.u * Λ.f d.v < 0) :
    ContinuousOn (fun t : ℝ ↦ sigmaLambda Λ O (d.u + t • d.v)) (Set.Iio 0) := by
  have heq : Set.EqOn (fun t : ℝ ↦ sigmaLambda Λ O (d.u + t • d.v))
      (fun t : ℝ ↦ (Λ.f d.v / Λ.f d.u) * (-t)) (Set.Iio 0) := by
    intro t ht
    dsimp only
    have hft : Λ.f (d.u + t • d.v) ≠ 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have htpos : 0 < t * Λ.f d.v := mul_pos_of_neg_of_neg ht hv
        linarith
      · have htneg : t * Λ.f d.v < 0 := mul_neg_of_neg_of_pos ht hv
        linarith
    rw [sigmaLambda_eq Λ O (d.u + t • d.v) hft (detFinTwo_u_add_smul_v_v d t),
      ← canonicalSlopeRatio_def, canonicalSlopeRatio_u_add_smul_v]
  exact (continuous_const.mul continuous_neg).continuousOn.congr heq

/-- Axiom A1 (antisymmetry): on the same connected component, `(B - O)` and `(A - O)` stay in the
same component and `φ_{u,v}(O; A, B) = -φ_{u,v}(O; B, A)`. -/
theorem affineAngle_antisymm (d : RefDirections) (O A B : Plane)
    (hAB : SameComponent d (A - O) (B - O)) :
    SameComponent d (B - O) (A - O) ∧ affineAngle d O A B = -affineAngle d O B A := by
  refine ⟨hAB.symm, ?_⟩
  rw [affineAngle_def, affineAngle_def,
    ← inv_div (canonicalSlopeRatio d (B - O)) (canonicalSlopeRatio d (A - O)),
    Real.log_inv]
  ring

/-- Axiom A2 (additivity): `φ_{u,v}(O; A, C) = φ_{u,v}(O; A, B) + φ_{u,v}(O; B, C)` on the same
connected component. -/
theorem affineAngle_add (d : RefDirections) (O A B C : Plane)
    (hAB : SameComponent d (A - O) (B - O)) (hBC : SameComponent d (B - O) (C - O)) :
    affineAngle d O A C = affineAngle d O A B + affineAngle d O B C := by
  rw [sameComponent_iff] at hAB hBC
  have hA : canonicalSlopeRatio d (A - O) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hAB)
  have hB : canonicalSlopeRatio d (B - O) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hAB)
  have hC : canonicalSlopeRatio d (C - O) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hBC)
  have hdiv :
      canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (C - O) =
        (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)) *
          (canonicalSlopeRatio d (B - O) / canonicalSlopeRatio d (C - O)) := by
    field_simp [hA, hB, hC]
  rw [affineAngle_def, affineAngle_def, affineAngle_def, hdiv,
    Real.log_mul (div_ne_zero hA hB) (div_ne_zero hB hC)]
  ring

/-- Axiom A3 (vanishing): on the same connected component, `φ_{u,v}(O; A, B) = 0` if and only if
`OA` and `OB` have the same projective direction. -/
theorem affineAngle_eq_zero_iff (d : RefDirections) (O A B : Plane)
    (hA : A - O ≠ 0) (hB : B - O ≠ 0) (hAB : SameComponent d (A - O) (B - O)) :
    affineAngle d O A B = 0 ↔
      Projectivization.mk ℝ (A - O) hA = Projectivization.mk ℝ (B - O) hB := by
  have hpos := canonicalSlopeRatio_div_pos_of_sameComponent hAB
  rw [sameComponent_iff] at hAB
  have hσA : canonicalSlopeRatio d (A - O) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hAB)
  have hσB : canonicalSlopeRatio d (B - O) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hAB)
  have hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0 := by
    intro h0
    apply hσA
    rw [canonicalSlopeRatio_def, h0, div_zero]
  have hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0 := by
    intro h0
    apply hσB
    rw [canonicalSlopeRatio_def, h0, div_zero]
  rw [affineAngle_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.log_eq_zero, or_iff_right (ne_of_gt hpos), or_iff_left (by linarith),
    div_eq_one_iff_eq hσB, canonicalSlopeRatio_eq_iff_mk_eq hA hB hAv hBv]

/-- Axiom A4 (ray scaling invariance): scaling along the positive rays `A' = O + s • (A - O)`
and `B' = O + t • (B - O)` (`0 < s, 0 < t`) on the same connected component leaves
`φ_{u,v}(O; A, B)` unchanged. -/
theorem affineAngle_smul (d : RefDirections) (O A B : Plane)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hAB : SameComponent d (A - O) (B - O)) :
    SameComponent d ((O + s • (A - O)) - O) ((O + t • (B - O)) - O) ∧
      affineAngle d O (O + s • (A - O)) (O + t • (B - O)) = affineAngle d O A B := by
  rw [add_sub_cancel_left, add_sub_cancel_left,
    sameComponent_iff, canonicalSlopeRatio_smul d (ne_of_gt hs),
    canonicalSlopeRatio_smul d (ne_of_gt ht), ← sameComponent_iff]
  refine ⟨hAB, ?_⟩
  rw [affineAngle_def, affineAngle_def, add_sub_cancel_left, add_sub_cancel_left,
    canonicalSlopeRatio_smul d (ne_of_gt hs), canonicalSlopeRatio_smul d (ne_of_gt ht)]

/-- Line-level scaling invariance of `affineAngle` for all nonzero `s, t ≠ 0`. -/
theorem affineAngle_smul_nonzero (d : RefDirections) (O A B : Plane)
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    affineAngle d O (O + s • (A - O)) (O + t • (B - O)) = affineAngle d O A B := by
  rw [affineAngle_def, affineAngle_def, add_sub_cancel_left, add_sub_cancel_left,
    canonicalSlopeRatio_smul d hs, canonicalSlopeRatio_smul d ht]

/-- Explicit midpoint direction vector bisecting the affine angle between `r` and `s` in the same
connected component. -/
def midpointDirection (d : RefDirections) (r s : Plane) : Plane :=
  let sgn : ℝ := if 0 < canonicalSlopeRatio d r then 1 else -1
  d.u + (-(sgn * Real.sqrt (canonicalSlopeRatio d r * canonicalSlopeRatio d s))) • d.v

/-- Defining formula for `midpointDirection`. -/
theorem midpointDirection_def (d : RefDirections) (r s : Plane) :
    midpointDirection d r s =
      let sgn : ℝ := if 0 < canonicalSlopeRatio d r then 1 else -1
      d.u + (-(sgn * Real.sqrt (canonicalSlopeRatio d r * canonicalSlopeRatio d s))) • d.v := by
  delta midpointDirection
  rfl

private theorem canonicalSlopeRatio_midpointDirection {d : RefDirections} {r s : Plane} :
    canonicalSlopeRatio d (midpointDirection d r s) =
      (if 0 < canonicalSlopeRatio d r then (1 : ℝ) else -1) *
        Real.sqrt (canonicalSlopeRatio d r * canonicalSlopeRatio d s) := by
  rw [midpointDirection_def]
  dsimp only
  rw [canonicalSlopeRatio_u_add_smul_v, neg_neg]

/-- Axiom A5(i) (explicit midpoint subdivision): for `r, s` in the same connected component,
`t = midpointDirection d r s` lies in the same component and bisects `φ_{u,v}(O; O + r, O + s)`. -/
theorem affineAngle_midpointDirection (d : RefDirections) (O r s : Plane)
    (hrs : SameComponent d r s) :
    let t := midpointDirection d r s
    t ≠ 0 ∧ SameComponent d r t ∧ SameComponent d t s ∧
      affineAngle d O (O + r) (O + t) = affineAngle d O (O + t) (O + s) ∧
      affineAngle d O (O + r) (O + t) = (1 / 2 : ℝ) * affineAngle d O (O + r) (O + s) := by
  intro t
  have ht_ne : t ≠ 0 := by
    dsimp only [t]
    rw [midpointDirection_def]
    exact u_add_smul_v_ne_zero d _
  have hprod : 0 < canonicalSlopeRatio d r * canonicalSlopeRatio d s := by
    rw [sameComponent_iff] at hrs; exact hrs
  have hsqrt_pos : 0 < Real.sqrt (canonicalSlopeRatio d r * canonicalSlopeRatio d s) :=
    Real.sqrt_pos.mpr hprod
  have hσt :
      canonicalSlopeRatio d t =
        (if 0 < canonicalSlopeRatio d r then (1 : ℝ) else -1) *
          Real.sqrt (canonicalSlopeRatio d r * canonicalSlopeRatio d s) :=
    canonicalSlopeRatio_midpointDirection
  have hσr_ne : canonicalSlopeRatio d r ≠ 0 := left_ne_zero_of_mul (ne_of_gt hprod)
  have hrt : SameComponent d r t := by
    rw [sameComponent_iff, hσt]
    split_ifs with hr
    · rw [one_mul]; exact mul_pos hr hsqrt_pos
    · have hrneg : canonicalSlopeRatio d r < 0 := lt_of_le_of_ne (not_lt.mp hr) hσr_ne
      have hmul : canonicalSlopeRatio d r * (-1 * Real.sqrt
          (canonicalSlopeRatio d r * canonicalSlopeRatio d s)) =
          (-canonicalSlopeRatio d r) * Real.sqrt
            (canonicalSlopeRatio d r * canonicalSlopeRatio d s) := by ring
      rw [hmul]
      exact mul_pos (neg_pos.mpr hrneg) hsqrt_pos
  have hts : SameComponent d t s := hrs.symm.trans hrt |>.symm
  have hsq : (canonicalSlopeRatio d t) ^ 2 = canonicalSlopeRatio d r * canonicalSlopeRatio d s := by
    rw [hσt, mul_pow, Real.sq_sqrt (le_of_lt hprod)]
    split_ifs <;> ring
  have hσt_ne : canonicalSlopeRatio d t ≠ 0 := by
    rw [sameComponent_iff] at hrt
    exact right_ne_zero_of_mul (ne_of_gt hrt)
  have hσs_ne : canonicalSlopeRatio d s ≠ 0 := right_ne_zero_of_mul (ne_of_gt hprod)
  have hdiv_eq :
      canonicalSlopeRatio d r / canonicalSlopeRatio d t =
        canonicalSlopeRatio d t / canonicalSlopeRatio d s := by
    rw [div_eq_div_iff hσt_ne hσs_ne]
    linear_combination -hsq
  have heq_ang : affineAngle d O (O + r) (O + t) = affineAngle d O (O + t) (O + s) := by
    rw [affineAngle_def, affineAngle_def]
    simp only [add_sub_cancel_left]
    rw [hdiv_eq]
  have hadd :
      affineAngle d O (O + r) (O + s) =
        affineAngle d O (O + r) (O + t) + affineAngle d O (O + t) (O + s) := by
    have hrt' : SameComponent d ((O + r) - O) ((O + t) - O) := by
      rwa [add_sub_cancel_left, add_sub_cancel_left]
    have hts' : SameComponent d ((O + t) - O) ((O + s) - O) := by
      rwa [add_sub_cancel_left, add_sub_cancel_left]
    exact affineAngle_add d O (O + r) (O + t) (O + s) hrt' hts'
  refine ⟨ht_ne, hrt, hts, heq_ang, ?_⟩
  linarith

/-- Axiom A5(i) (uniqueness of projective midpoint direction): there is a unique projective
direction `p : ℙ ℝ Plane` in the same component bisecting `φ_{u,v}(O; O + r, O + s)`. -/
theorem existsUnique_midpoint_projDirection (d : RefDirections) (O r s : Plane)
    (hrs : SameComponent d r s) :
    ∃! p : ℙ ℝ Plane,
      ∃ (t : Plane) (ht : t ≠ 0),
        p = Projectivization.mk ℝ t ht ∧
        SameComponent d r t ∧
        affineAngle d O (O + r) (O + t) = affineAngle d O (O + t) (O + s) := by
  obtain ⟨ht0, hrt0, _, heq0, _⟩ := affineAngle_midpointDirection d O r s hrs
  refine ⟨Projectivization.mk ℝ (midpointDirection d r s) ht0,
    ⟨midpointDirection d r s, ht0, rfl, hrt0, heq0⟩, ?_⟩
  rintro p ⟨t', ht', rfl, hrt', heq'⟩
  have hrt0' : SameComponent d ((O + r) - O) ((O + midpointDirection d r s) - O) := by
    rwa [add_sub_cancel_left, add_sub_cancel_left]
  have hrt'' : SameComponent d ((O + r) - O) ((O + t') - O) := by
    rwa [add_sub_cancel_left, add_sub_cancel_left]
  have hts'' : SameComponent d ((O + t') - O) ((O + s) - O) := by
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hrt'.symm.trans hrs
  have hts0' : SameComponent d ((O + midpointDirection d r s) - O) ((O + s) - O) := by
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hrt0.symm.trans hrs
  have hadd0 := affineAngle_add d O (O + r) (O + midpointDirection d r s) (O + s) hrt0' hts0'
  have hadd' := affineAngle_add d O (O + r) (O + t') (O + s) hrt'' hts''
  have hang_eq :
      affineAngle d O (O + t') (O + midpointDirection d r s) = 0 := by
    have hdiff :
        affineAngle d O (O + r) (O + t') =
          affineAngle d O (O + r) (O + midpointDirection d r s) := by
      linarith
    have h1 := affineAngle_add d O (O + r) (O + t') (O + midpointDirection d r s) hrt''
      (by rw [add_sub_cancel_left, add_sub_cancel_left]; exact hrt0.symm.trans hrt' |>.symm)
    linarith
  have hcomp_tt : SameComponent d ((O + t') - O) ((O + midpointDirection d r s) - O) := by
    rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hrt'.symm.trans hrt0
  have ht'_ne : (O + t') - O ≠ 0 := by rwa [add_sub_cancel_left]
  have ht0_ne : (O + midpointDirection d r s) - O ≠ 0 := by rwa [add_sub_cancel_left]
  have hmk := (affineAngle_eq_zero_iff d O (O + t') (O + midpointDirection d r s)
    ht'_ne ht0_ne hcomp_tt).mp hang_eq
  simpa [add_sub_cancel_left] using hmk

/-- Axiom A5(ii) (continuity on the negative-slope component): for fixed `r` with
`canonicalSlopeRatio d r < 0`, `m ↦ φ_{u,v}(O; O + r, O + (d.u + m • d.v))` is continuous on
`Set.Ioi 0`. -/
theorem continuousOn_affineAngle_Ioi (d : RefDirections) (O r : Plane)
    (hr : canonicalSlopeRatio d r < 0) :
    ContinuousOn (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) (Set.Ioi 0) := by
  have heq :
      (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) =
        (fun m : ℝ ↦ (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d r / (-m))) := by
    ext m
    rw [affineAngle_def, add_sub_cancel_left, add_sub_cancel_left,
      canonicalSlopeRatio_u_add_smul_v]
  rw [heq]
  refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.comp ?_ ?_)
  · refine ContinuousOn.div continuousOn_const continuous_neg.continuousOn ?_
    intro m hm
    exact neg_ne_zero.mpr (ne_of_gt hm)
  · intro m hm
    exact div_ne_zero (ne_of_lt hr) (neg_ne_zero.mpr (ne_of_gt hm))

/-- Axiom A5(ii) (continuity on the positive-slope component): for fixed `r` with
`0 < canonicalSlopeRatio d r`, `m ↦ φ_{u,v}(O; O + r, O + (d.u + m • d.v))` is continuous on
`Set.Iio 0`. -/
theorem continuousOn_affineAngle_Iio (d : RefDirections) (O r : Plane)
    (hr : 0 < canonicalSlopeRatio d r) :
    ContinuousOn (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) (Set.Iio 0) := by
  have heq :
      (fun m : ℝ ↦ affineAngle d O (O + r) (O + (d.u + m • d.v))) =
        (fun m : ℝ ↦ (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d r / (-m))) := by
    ext m
    rw [affineAngle_def, add_sub_cancel_left, add_sub_cancel_left,
      canonicalSlopeRatio_u_add_smul_v]
  rw [heq]
  refine ContinuousOn.mul continuousOn_const (Real.continuousOn_log.comp ?_ ?_)
  · refine ContinuousOn.div continuousOn_const continuous_neg.continuousOn ?_
    intro m hm
    exact neg_ne_zero.mpr (ne_of_lt hm)
  · intro m hm
    exact div_ne_zero (ne_of_gt hr) (neg_ne_zero.mpr (ne_of_lt hm))

/-- Affine invariance of the `SameComponent` relation. -/
theorem sameComponent_affineEquiv (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) (O A B : Plane) :
    SameComponent (d.mapLinear T.linear) (T A - T O) (T B - T O) ↔
      SameComponent d (A - O) (B - O) := by
  rw [sameComponent_iff, sameComponent_iff, affineEquiv_sub T A O, affineEquiv_sub T B O,
    canonicalSlopeRatio_mapLinear, canonicalSlopeRatio_mapLinear]

/-- Affine invariance of the `(u, v)`-affine angle `φ_{u,v}(O; A, B)`. -/
theorem affineAngle_affineEquiv (d : RefDirections) (T : Plane ≃ᵃ[ℝ] Plane) (O A B : Plane) :
    affineAngle (d.mapLinear T.linear) (T O) (T A) (T B) = affineAngle d O A B := by
  rw [affineAngle_def, affineAngle_def, affineEquiv_sub T A O, affineEquiv_sub T B O,
    canonicalSlopeRatio_mapLinear, canonicalSlopeRatio_mapLinear]

/-- Parabolic Cayley--Klein cross-ratio formula: on the line at infinity `ℙ ℝ Plane`, the
cross-ratio of `[A - O], [B - O]` with the degenerate absolute directions `[u], [v]` equals
the ratio of canonical slope ratios `σ_{u,v}(A - O) / σ_{u,v}(B - O)`. -/
theorem projectivization_crossRatio_uv_eq_div (d : RefDirections) (O A B : Plane)
    (hA : A - O ≠ 0) (hB : B - O ≠ 0)
    (hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0)
    (hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0)
    (hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0) :
    Projectivization.crossRatio (Projectivization.mk ℝ (A - O) hA)
        (Projectivization.mk ℝ (B - O) hB)
        (Projectivization.mk ℝ d.u d.u_ne_zero)
        (Projectivization.mk ℝ d.v d.v_ne_zero) =
      ((canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) : ℝ) : OnePoint ℝ) := by
  have hden :
      Projectivization.detFinTwo (A - O) d.v * Projectivization.detFinTwo (B - O) d.u ≠ 0 :=
    mul_ne_zero hAv hBu
  rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero hA hB d.u_ne_zero d.v_ne_zero hden]
  congr 1
  rw [canonicalSlopeRatio_def, canonicalSlopeRatio_def]
  field_simp [hAv, hBu, hBv]

/-- Identification of the `(u, v)`-affine angle `φ_{u,v}(O; A, B)` with the parabolic
Cayley--Klein angle `(1 / 2) * log cr(OA, OB; U_∞, V_∞)`. -/
theorem affineAngle_eq_half_log_cayleyKlein (d : RefDirections) (O A B : Plane)
    (hA : A - O ≠ 0) (hB : B - O ≠ 0)
    (hAB : SameComponent d (A - O) (B - O)) :
    Projectivization.crossRatio (Projectivization.mk ℝ (A - O) hA)
        (Projectivization.mk ℝ (B - O) hB)
        (Projectivization.mk ℝ d.u d.u_ne_zero)
        (Projectivization.mk ℝ d.v d.v_ne_zero) =
      ((canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O) : ℝ) : OnePoint ℝ) ∧
      (1 / 2 : ℝ) * Real.log (canonicalSlopeRatio d (A - O) / canonicalSlopeRatio d (B - O)) =
        affineAngle d O A B := by
  rw [sameComponent_iff] at hAB
  have hσA : canonicalSlopeRatio d (A - O) ≠ 0 := left_ne_zero_of_mul (ne_of_gt hAB)
  have hσB : canonicalSlopeRatio d (B - O) ≠ 0 := right_ne_zero_of_mul (ne_of_gt hAB)
  have hAv : Projectivization.detFinTwo (A - O) d.v ≠ 0 := by
    intro h0; apply hσA; rw [canonicalSlopeRatio_def, h0, div_zero]
  have hBu : Projectivization.detFinTwo (B - O) d.u ≠ 0 := by
    intro h0; apply hσB; rw [canonicalSlopeRatio_def, h0, zero_div]
  have hBv : Projectivization.detFinTwo (B - O) d.v ≠ 0 := by
    intro h0; apply hσB; rw [canonicalSlopeRatio_def, h0, div_zero]
  refine ⟨projectivization_crossRatio_uv_eq_div d O A B hA hB hAv hBu hBv, ?_⟩
  rw [affineAngle_def]

end

end Papers.arxiv_2603_22218
