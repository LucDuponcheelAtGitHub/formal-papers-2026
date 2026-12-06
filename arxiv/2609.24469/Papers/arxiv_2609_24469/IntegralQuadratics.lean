module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Grozev, Navid Safaei, "Weighted
   Generalizations of Zagier's Phenomenon", arXiv:2609.24469, https://arxiv.org/abs/2609.24469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24469.ContinuedFractionContinuity
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Binary Quadratic Forms, `PGL₂(ℤ)` Normalization, and Gauss-Reduction Orbit Finiteness

Develops the shared bridge between `TauCeti.BinaryQuadraticForm ℤ` and the `PGL(2, ℤ)` action
framework (`ActionDefs`, `ActionInvariance`, `ContinuedFractionContinuity`) used across
Section 4 (`sec:applications`: Zagier's result, Bengoechea's sums, and `x`-dependent weights) of
Grozev and Safaei, *Weighted Generalizations of Zagier's Phenomenon* (`arXiv:2609.24469`).

## Main declarations

- `quadFun`, `isTwoRoot_quadFun`, `quadFun_injective`: quadratic function `Q(x) = a x^2 + b x + c`
  with its `IsTwoRootPiecewisePoly 1` witness.
- `pglBQFAction`, `normBQF`, `pglAction_quadFun`, `normTransform_quadFun`: integer quadratic
  transforms compatible with `pglAction` and `normTransform`.
- `normTransform_normTransform`, `cosetNormTransform_injective`: functoriality of `normTransform`
  and injectivity of `cosetNormTransform` on `Γ_P \ Γ`.
- `finite_bqf_neg_pos`, `hasProp3_quadFun`: Property `(3)` / `(3')` for integral quadratics.
- `negGaussReps`, `exists_negGaussRep_bqf`: finite Gauss-reduced orbit representatives for
  nonsquare positive discriminant `D`.

## Source correspondence

`Weighted_Generalizations_Zagier_Phenomenon.tex`
(`sec:setup`, `sec:applications`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24469

open Filter Matrix Topology TauCeti
open scoped MatrixGroups

/-! ### Quadratic Polynomial Functions from `TauCeti.BinaryQuadraticForm ℤ` -/

/-- The real polynomial function `x ↦ a x^2 + b x + c` attached to an integral binary quadratic
form `Q = ⟨a, b, c⟩`. -/
noncomputable def quadFun (Q : BinaryQuadraticForm ℤ) (x : ℝ) : ℝ :=
  (Q.a : ℝ) * x ^ 2 + (Q.b : ℝ) * x + (Q.c : ℝ)

theorem quadFun_def (Q : BinaryQuadraticForm ℤ) (x : ℝ) :
    quadFun Q x = (Q.a : ℝ) * x ^ 2 + (Q.b : ℝ) * x + (Q.c : ℝ) := by rfl

@[simp]
theorem quadFun_neg (Q : BinaryQuadraticForm ℤ) (x : ℝ) :
    quadFun (-Q) x = -quadFun Q x := by
  simp only [quadFun_def, BinaryQuadraticForm.neg_a, BinaryQuadraticForm.neg_b,
    BinaryQuadraticForm.neg_c, Int.cast_neg]
  ring

theorem continuous_quadFun (Q : BinaryQuadraticForm ℤ) : Continuous (quadFun Q) := by
  have hfn : quadFun Q = fun x : ℝ ↦ (Q.a : ℝ) * x ^ 2 + (Q.b : ℝ) * x + (Q.c : ℝ) :=
    funext (quadFun_def Q)
  rw [hfn]
  exact ((continuous_const.mul (continuous_pow 2)).add
    (continuous_const.mul continuous_id)).add continuous_const

theorem quadFun_injective : Function.Injective quadFun := by
  intro Q₁ Q₂ h
  have h0 : quadFun Q₁ 0 = quadFun Q₂ 0 := congrFun h 0
  have h1 : quadFun Q₁ 1 = quadFun Q₂ 1 := congrFun h 1
  have hm1 : quadFun Q₁ (-1) = quadFun Q₂ (-1) := congrFun h (-1)
  simp only [quadFun_def, zero_pow two_ne_zero, mul_zero, zero_add, one_pow, mul_one,
    neg_sq, mul_neg_one] at h0 h1 hm1
  have hc : Q₁.c = Q₂.c := Int.cast_injective h0
  have ha : Q₁.a = Q₂.a := Int.cast_injective (by linarith : (Q₁.a : ℝ) = (Q₂.a : ℝ))
  have hb : Q₁.b = Q₂.b := Int.cast_injective (by linarith : (Q₁.b : ℝ) = (Q₂.b : ℝ))
  cases Q₁; cases Q₂; simp_all

theorem quadFun_tendsto_div_pow_atTop (Q : BinaryQuadraticForm ℤ) :
    Tendsto (fun x ↦ quadFun Q x / x ^ 2) atTop (𝓝 (Q.a : ℝ)) := by
  have hev : (fun x ↦ quadFun Q x / x ^ 2) =ᶠ[atTop]
      fun x ↦ (Q.a : ℝ) + (Q.b : ℝ) * x⁻¹ + (Q.c : ℝ) * (x ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    rw [quadFun_def]
    field_simp [hx]
  refine Tendsto.congr' hev.symm ?_
  have hpow : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).inv_tendsto_atTop
  simpa using ((tendsto_const_nhds (x := (Q.a : ℝ))).add
    ((tendsto_const_nhds (x := (Q.b : ℝ))).mul tendsto_inv_atTop_zero)).add
    ((tendsto_const_nhds (x := (Q.c : ℝ))).mul hpow)

theorem quadFun_tendsto_div_pow_atBot (Q : BinaryQuadraticForm ℤ) :
    Tendsto (fun x ↦ quadFun Q x / x ^ 2) atBot (𝓝 (Q.a : ℝ)) := by
  have hev : (fun x ↦ quadFun Q x / x ^ 2) =ᶠ[atBot]
      fun x ↦ (Q.a : ℝ) + (Q.b : ℝ) * x⁻¹ + (Q.c : ℝ) * (x ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with x hx
    rw [quadFun_def]
    field_simp [hx]
  refine Tendsto.congr' hev.symm ?_
  have hpow : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atBot (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
      have hfun : (fun x : ℝ ↦ x ^ 2) = fun x ↦ (-x) ^ 2 := funext fun x ↦ by ring
      rw [hfun]
      exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    exact ht.inv_tendsto_atTop
  simpa using ((tendsto_const_nhds (x := (Q.a : ℝ))).add
    ((tendsto_const_nhds (x := (Q.b : ℝ))).mul tendsto_inv_atBot_zero)).add
    ((tendsto_const_nhds (x := (Q.c : ℝ))).mul hpow)

private lemma irrational_sub_div_of_irrational {s : ℝ} (hs : Irrational s) (p q : ℝ)
    (hq : q ≠ 0) (hp : ∃ rq : ℚ, (rq : ℝ) = p) (hq' : ∃ rq : ℚ, (rq : ℝ) = q) :
    Irrational ((p + s) / q) := by
  rcases hp with ⟨rp, rfl⟩
  rcases hq' with ⟨rq, rfl⟩
  have hrq : rq ≠ 0 := by exact_mod_cast hq
  have h1 : Irrational ((rp : ℝ) + s) := hs.ratCast_add rp
  have h2 : ((rp : ℝ) + s) / (rq : ℝ) = (rq : ℝ)⁻¹ * ((rp : ℝ) + s) := by ring
  rw [h2]
  simpa using h1.ratCast_mul (inv_ne_zero hrq)

/-- Any integral binary quadratic form `Q` with positive nonsquare discriminant and `Q.a < 0`
satisfies `IsTwoRootPiecewisePoly 1 (quadFun Q)`. -/
theorem isTwoRoot_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) :
    IsTwoRootPiecewisePoly 1 (quadFun Q) := by
  have ha0 : (Q.a : ℝ) < 0 := by exact_mod_cast ha
  have hD0 : (0 : ℝ) < (Q.discrim : ℝ) := by exact_mod_cast hDpos
  have hD_eq : (Q.discrim : ℝ) = (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) := by
    rw [BinaryQuadraticForm.discrim_def, discrim]
    push_cast; ring
  have hsq : Real.sqrt (Q.discrim : ℝ) ^ 2 = (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) := by
    rw [Real.sq_sqrt hD0.le, hD_eq]
  have hirr_sqrt : Irrational (Real.sqrt (Q.discrim : ℝ)) :=
    irrational_sqrt_intCast_iff.mpr ⟨hDns, hDpos.le⟩
  let α : ℝ := (-(Q.b : ℝ) + Real.sqrt (Q.discrim : ℝ)) / (2 * (Q.a : ℝ))
  let β : ℝ := (-(Q.b : ℝ) - Real.sqrt (Q.discrim : ℝ)) / (2 * (Q.a : ℝ))
  have hfactor : ∀ x : ℝ, quadFun Q x = (Q.a : ℝ) * (x - α) * (x - β) := by
    intro x
    rw [quadFun_def]
    dsimp [α, β]
    field_simp [ha0.ne]
    linear_combination hsq
  have hlt : α < β := by
    dsimp [α, β]
    have hsqrt_pos : 0 < Real.sqrt (Q.discrim : ℝ) := Real.sqrt_pos.mpr hD0
    have hden_neg : 2 * (Q.a : ℝ) < 0 := by linarith
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr hden_neg)
  have hirr_α : Irrational α := by
    refine irrational_sub_div_of_irrational hirr_sqrt (-(Q.b : ℝ)) (2 * (Q.a : ℝ))
      (by linarith) ⟨-Q.b, by push_cast; rfl⟩ ⟨2 * Q.a, by push_cast; rfl⟩
  have hirr_β : Irrational β := by
    have hneg : Irrational (-Real.sqrt (Q.discrim : ℝ)) := hirr_sqrt.neg
    simpa [β, sub_eq_add_neg] using irrational_sub_div_of_irrational hneg (-(Q.b : ℝ))
      (2 * (Q.a : ℝ)) (by linarith) ⟨-Q.b, by push_cast; rfl⟩ ⟨2 * Q.a, by push_cast; rfl⟩
  have hpoly : IsPiecewisePolyDegLe (2 * 1) (quadFun Q) := by
    rw [isPiecewisePolyDegLe_def]
    let p : Polynomial ℝ :=
      Polynomial.C (Q.c : ℝ) + Polynomial.C (Q.b : ℝ) * Polynomial.X +
        Polynomial.C (Q.a : ℝ) * Polynomial.X ^ 2
    refine ⟨∅, fun I _ _ ↦ ⟨p, ?_, fun x _ ↦ ?_⟩⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · simp only [quadFun_def, p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
  refine ⟨le_rfl, continuous_quadFun Q, hpoly,
    ⟨α, β, hlt, hirr_α, hirr_β, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩,
    ⟨(Q.a : ℝ), ha0, ?_, ?_⟩⟩
  · rw [hfactor x]
    have h1 : 0 < x - α := sub_pos.mpr hx.1
    have h2 : x - β < 0 := sub_neg.mpr hx.2
    nlinarith [mul_neg_of_pos_of_neg h1 h2]
  · rw [hfactor x]
    rcases lt_or_ge x α with hxa | hxa
    · have h1 : x - α < 0 := sub_neg.mpr hxa
      have h2 : x - β < 0 := sub_neg.mpr (hxa.trans hlt)
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    · have hxb : β < x := by
        by_contra hle
        exact hx ⟨hxa, not_lt.mp hle⟩
      have h1 : 0 < x - α := sub_pos.mpr (hlt.trans hxb)
      have h2 : 0 < x - β := sub_pos.mpr hxb
      nlinarith [mul_pos h1 h2]
  · rw [hfactor α, sub_self, mul_zero, zero_mul]
  · rw [hfactor β, sub_self, mul_zero]
  · simpa using quadFun_tendsto_div_pow_atTop Q
  · simpa using quadFun_tendsto_div_pow_atBot Q

theorem asympLimit_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) :
    (isTwoRoot_quadFun hDpos hDns ha).asympLimit = (Q.a : ℝ) :=
  (isTwoRoot_quadFun hDpos hDns ha).asympLimit_eq_of_tendsto (by
    simpa using quadFun_tendsto_div_pow_atTop Q)

/-! ### `PGL₂(ℤ)` Action and Normalized Action on `BinaryQuadraticForm ℤ` -/

/-- Right action of `GL (Fin 2) ℤ` on `BinaryQuadraticForm ℤ` corresponding to `P^g`. -/
def glBQFAction (g : GL (Fin 2) ℤ) (Q : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  let a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  ⟨Q.a * a ^ 2 + Q.b * a * c + Q.c * c ^ 2,
   2 * Q.a * a * b + Q.b * (a * d + b * c) + 2 * Q.c * c * d,
   Q.a * b ^ 2 + Q.b * b * d + Q.c * d ^ 2⟩

private lemma glBQFAction_scalar (g : GL (Fin 2) ℤ) (u : ℤˣ) (Q : BinaryQuadraticForm ℤ) :
    glBQFAction (g * Matrix.GeneralLinearGroup.scalar (Fin 2) u) Q = glBQFAction g Q := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · have hc : ∀ i j : Fin 2,
        ((g * Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) : GL (Fin 2) ℤ) :
          Matrix (Fin 2) (Fin 2) ℤ) i j =
          -((g : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
      intro i j; simp [Matrix.GeneralLinearGroup.coe_scalar]
    simp only [glBQFAction, hc]
    congr 1 <;> ring

/-- Right action of `PGL₂(ℤ)` on `BinaryQuadraticForm ℤ`. -/
def pglBQFAction (γ : PGL2Z) (Q : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  Quotient.liftOn γ (fun g ↦ glBQFAction g Q) fun g₁ g₂ h ↦ by
    have hmk : Matrix.ProjGenLinGroup.mk g₁ = Matrix.ProjGenLinGroup.mk g₂ := Quotient.sound h
    obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmk
    exact (glBQFAction_scalar g₁ u Q).symm

@[simp]
theorem pglBQFAction_mk (g : GL (Fin 2) ℤ) (Q : BinaryQuadraticForm ℤ) :
    pglBQFAction (Matrix.ProjGenLinGroup.mk g) Q = glBQFAction g Q := by rfl

@[simp]
theorem pglBQFAction_one (Q : BinaryQuadraticForm ℤ) : pglBQFAction 1 Q = Q := by
  rw [← Matrix.ProjGenLinGroup.mk_one, pglBQFAction_mk]
  simp only [glBQFAction]
  cases Q; simp

theorem discrim_pglBQFAction (γ : PGL2Z) (Q : BinaryQuadraticForm ℤ) :
    (pglBQFAction γ Q).discrim = Q.discrim := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [pglBQFAction_mk]
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
    have hu : IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) := by simp
    rcases Int.isUnit_iff.mp hu with h | h <;> rw [Matrix.det_fin_two] at h <;> rw [h] <;> norm_num
  rw [BinaryQuadraticForm.discrim_def, BinaryQuadraticForm.discrim_def, discrim, discrim]
  simp only [glBQFAction]
  have hid : (2 * Q.a * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
      (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 +
      Q.b * ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 +
        (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) +
      2 * Q.c * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1) ^ 2 -
      4 * (Q.a * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 ^ 2 +
        Q.b * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
        Q.c * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ^ 2) *
        (Q.a * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ^ 2 +
          Q.b * (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 +
          Q.c * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 ^ 2) =
      ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 *
        (Q.b * Q.b - 4 * Q.a * Q.c) := by ring
  rw [hid, hdet, one_mul]
  ring

theorem pglAction_quadFun (Q : BinaryQuadraticForm ℤ) (γ : PGL2Z) (x : ℝ) :
    pglAction 1 (quadFun Q) (Q.a : ℝ) γ x = quadFun (pglBQFAction γ Q) x := by
  induction γ using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [pglBQFAction_mk]
  set a : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℝ)
  set b : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ℝ)
  set c : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℝ)
  set d : ℝ := (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℝ)
  have hcontL : Continuous (pglAction 1 (quadFun Q) (Q.a : ℝ) (Matrix.ProjGenLinGroup.mk g)) :=
    continuous_pglAction_of_tendsto 1 (continuous_quadFun Q)
      (by simpa using quadFun_tendsto_div_pow_atTop Q)
      (by simpa using quadFun_tendsto_div_pow_atBot Q)
      (Matrix.ProjGenLinGroup.mk g)
  have hcontR : Continuous (quadFun (glBQFAction g Q)) := continuous_quadFun _
  have heq_ne : ∀ y : ℝ, c * y + d ≠ 0 →
      pglAction 1 (quadFun Q) (Q.a : ℝ) (Matrix.ProjGenLinGroup.mk g) y =
        quadFun (glBQFAction g Q) y := by
    intro y hy
    rw [pglAction_mk_of_ne 1 (quadFun Q) (Q.a : ℝ) g hy, quadFun_def, quadFun_def]
    have hmul := mul_div_cancel₀ (a * y + b) hy
    have h1 : (c * y + d) ^ (2 * 1) *
        ((Q.a : ℝ) * ((a * y + b) / (c * y + d)) ^ 2 +
          (Q.b : ℝ) * ((a * y + b) / (c * y + d)) + (Q.c : ℝ)) =
        (Q.a : ℝ) * ((c * y + d) * ((a * y + b) / (c * y + d))) ^ 2 +
          (Q.b : ℝ) * ((c * y + d) * ((a * y + b) / (c * y + d))) * (c * y + d) +
          (Q.c : ℝ) * (c * y + d) ^ 2 := by ring
    change (c * y + d) ^ (2 * 1) * _ = _
    rw [h1, hmul]
    simp only [glBQFAction, a, b, c, d, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  by_cases hden : c * x + d ≠ 0
  · exact heq_ne x hden
  · have hc0 : c ≠ 0 := by
      intro hc
      have hcd : c * x + d = 0 := not_ne_iff.mp hden
      have hd : d = 0 := by linarith [show c * x = 0 by rw [hc, zero_mul]]
      have hdet : ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
          (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ^ 2 = 1 := by
        have hu : IsUnit ((g : Matrix (Fin 2) (Fin 2) ℤ).det) := by simp
        rcases Int.isUnit_iff.mp hu with h | h <;> rw [Matrix.det_fin_two] at h <;> rw [h] <;>
          norm_num
      have hcZ : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := Int.cast_eq_zero.mp hc
      have hdZ : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := Int.cast_eq_zero.mp hd
      simp [hcZ, hdZ] at hdet
    have hev : pglAction 1 (quadFun Q) (Q.a : ℝ) (Matrix.ProjGenLinGroup.mk g) =ᶠ[𝓝[≠] x]
        quadFun (glBQFAction g Q) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine heq_ne y fun h0 ↦ hy ?_
      have hcd : c * x + d = 0 := not_ne_iff.mp hden
      exact mul_left_cancel₀ hc0 (by linarith)
    exact tendsto_nhds_unique (hcontL.continuousAt.continuousWithinAt)
      ((hcontR.continuousAt.continuousWithinAt).congr' hev.symm)

theorem pglBQFAction_mul (γ σ : PGL2Z) (Q : BinaryQuadraticForm ℤ) :
    pglBQFAction (γ * σ) Q = pglBQFAction σ (pglBQFAction γ Q) := by
  apply quadFun_injective
  funext x
  rw [← pglAction_quadFun]
  have hpgl := pglAction_mul 1 (continuous_quadFun Q)
    (by simpa using quadFun_tendsto_div_pow_atTop Q)
    (by simpa using quadFun_tendsto_div_pow_atBot Q) γ σ x
  rw [← hpgl]
  have hL : pglAsymp 1 (quadFun Q) (Q.a : ℝ) γ = ((pglBQFAction γ Q).a : ℝ) := by
    have ht1 := tendsto_pglAction_div_pow_atTop 1 (continuous_quadFun Q)
      (by simpa using quadFun_tendsto_div_pow_atTop Q)
      (by simpa using quadFun_tendsto_div_pow_atBot Q) γ
    have ht2 := quadFun_tendsto_div_pow_atTop (pglBQFAction γ Q)
    have hfun : (fun y ↦ pglAction 1 (quadFun Q) (Q.a : ℝ) γ y / y ^ 2) =
        fun y ↦ quadFun (pglBQFAction γ Q) y / y ^ 2 := by
      funext y; rw [pglAction_quadFun]
    rw [hfun] at ht1
    exact tendsto_nhds_unique (by simpa using ht1) ht2
  have hfn : pglAction 1 (quadFun Q) (Q.a : ℝ) γ = quadFun (pglBQFAction γ Q) :=
    funext (pglAction_quadFun Q γ)
  rw [hfn, hL, pglAction_quadFun]

theorem pglAsymp_quadFun (Q : BinaryQuadraticForm ℤ) (γ : PGL2Z) :
    pglAsymp 1 (quadFun Q) (Q.a : ℝ) γ = ((pglBQFAction γ Q).a : ℝ) := by
  have ht1 := tendsto_pglAction_div_pow_atTop 1 (continuous_quadFun Q)
    (by simpa using quadFun_tendsto_div_pow_atTop Q)
    (by simpa using quadFun_tendsto_div_pow_atBot Q) γ
  have ht2 := quadFun_tendsto_div_pow_atTop (pglBQFAction γ Q)
  have hfun : (fun y ↦ pglAction 1 (quadFun Q) (Q.a : ℝ) γ y / y ^ 2) =
      fun y ↦ quadFun (pglBQFAction γ Q) y / y ^ 2 := by
    funext y; rw [pglAction_quadFun]
  rw [hfun] at ht1
  exact tendsto_nhds_unique (by simpa using ht1) ht2

@[simp]
theorem pglBQFAction_genV (Q : BinaryQuadraticForm ℤ) :
    pglBQFAction genV Q = ⟨Q.a, -Q.b, Q.c⟩ := by
  rw [genV_def, pglBQFAction_mk]
  simp only [glBQFAction, glOfMat_zero_zero, glOfMat_zero_one, glOfMat_one_zero, glOfMat_one_one]
  congr 1 <;> ring

theorem pglBQFAction_toPGL_inv (g : SL(2, ℤ)) (Q : BinaryQuadraticForm ℤ) :
    pglBQFAction (Matrix.SpecialLinearGroup.toPGL g⁻¹) Q = g • Q := by
  rw [Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply, pglBQFAction_mk]
  have hmat : ((Matrix.SpecialLinearGroup.toGL g⁻¹ : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := rfl
  ext
  · rw [glBQFAction, hmat]
    simp [BinaryQuadraticForm.smul_a, Matrix.SpecialLinearGroup.SL2_inv_expl]
    ring
  · rw [glBQFAction, hmat]
    simp [BinaryQuadraticForm.smul_b, Matrix.SpecialLinearGroup.SL2_inv_expl]
    ring
  · rw [glBQFAction, hmat]
    simp [BinaryQuadraticForm.smul_c, Matrix.SpecialLinearGroup.SL2_inv_expl]
    ring

/-- Normalized `PGL₂(ℤ)` action on `BinaryQuadraticForm ℤ` preserving negative leading
coefficient. -/
def normBQF (γ : PGL2Z) (Q : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  let Q' := pglBQFAction γ Q
  if Q'.a < 0 then Q' else -Q'

theorem discrim_normBQF (γ : PGL2Z) (Q : BinaryQuadraticForm ℤ) :
    (normBQF γ Q).discrim = Q.discrim := by
  dsimp only [normBQF]
  split_ifs
  · exact discrim_pglBQFAction γ Q
  · rw [BinaryQuadraticForm.discrim_def, BinaryQuadraticForm.neg_a, BinaryQuadraticForm.neg_b,
      BinaryQuadraticForm.neg_c, discrim]
    have hd := discrim_pglBQFAction γ Q
    rw [BinaryQuadraticForm.discrim_def, discrim] at hd
    linarith [show (-((pglBQFAction γ Q).b)) * (-((pglBQFAction γ Q).b)) -
        4 * (-((pglBQFAction γ Q).a)) * (-((pglBQFAction γ Q).c)) =
      (pglBQFAction γ Q).b * (pglBQFAction γ Q).b -
        4 * (pglBQFAction γ Q).a * (pglBQFAction γ Q).c by ring]

theorem normBQF_a_neg {Q : BinaryQuadraticForm ℤ} (hDns : ¬ IsSquare Q.discrim) (γ : PGL2Z) :
    (normBQF γ Q).a < 0 := by
  dsimp only [normBQF]
  have hns' : ¬ IsSquare (pglBQFAction γ Q).discrim := by rwa [discrim_pglBQFAction]
  have hne : (pglBQFAction γ Q).a ≠ 0 :=
    BinaryQuadraticForm.a_ne_zero_of_not_isSquare_discrim hns'
  split_ifs with h
  · exact h
  · simp [BinaryQuadraticForm.neg_a]; omega

theorem normTransform_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) (γ : PGL2Z) (x : ℝ) :
    normTransform 1 (quadFun Q) (isTwoRoot_quadFun hDpos hDns ha).asympLimit γ x =
      quadFun (normBQF γ Q) x := by
  rw [asympLimit_quadFun hDpos hDns ha, normTransform_def, epsSign_def, pglAsymp_quadFun,
    pglAction_quadFun, normBQF]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by exact_mod_cast h1 : (pglBQFAction γ Q).a < 0) h2
  · exact absurd (by exact_mod_cast h2 : ((pglBQFAction γ Q).a : ℝ) < 0) h1
  · simp

/-! ### General `normTransform` Composition and Coset Injectivity -/

/-- Functoriality of normalized transforms under right multiplication in `PGL₂(ℤ)`. -/
theorem normTransform_normTransform {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P)
    (γ σ : PGL2Z) (x : ℝ) :
    normTransform r (normTransform r P hP.asympLimit γ)
        (epsSign r P hP.asympLimit γ * pglAsymp r P hP.asympLimit γ) σ x =
      normTransform r P hP.asympLimit (γ * σ) x := by
  set L := hP.asympLimit
  set s := epsSign r P L γ
  set Pγ := normTransform r P L γ
  set Lγ := s * pglAsymp r P L γ
  have hcontγ : Continuous Pγ := continuous_normTransform hP γ
  have htopγ : Tendsto (fun y ↦ Pγ y / y ^ (2 * r)) atTop (𝓝 Lγ) := by
    simpa [Pγ, Lγ, normTransform_def, mul_div_assoc] using
      (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ).const_mul s
  have hbotγ : Tendsto (fun y ↦ Pγ y / y ^ (2 * r)) atBot (𝓝 Lγ) := by
    simpa [Pγ, Lγ, normTransform_def, mul_div_assoc] using
      (tendsto_pglAction_div_pow_atBot_of_isTwoRoot hP γ).const_mul s
  have hact : ∀ y : ℝ, pglAction r Pγ Lγ σ y = s * pglAction r P L (γ * σ) y := by
    intro y
    have hPγ_eq : Pγ = fun t ↦ s * pglAction r P L γ t := funext (normTransform_def r P L γ)
    have hLγ : Lγ = s * pglAsymp r P L γ := rfl
    rw [hPγ_eq, hLγ, pglAction_smul_fun, pglAction_mul_of_isTwoRoot hP γ σ y]
  have hasymp : pglAsymp r Pγ Lγ σ = s * pglAsymp r P L (γ * σ) := by
    have ht1 := tendsto_pglAction_div_pow_atTop r hcontγ htopγ hbotγ σ
    have ht2 : Tendsto (fun y ↦ s * pglAction r P L (γ * σ) y / y ^ (2 * r))
        atTop (𝓝 (s * pglAsymp r P L (γ * σ))) := by
      simpa [mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP (γ * σ)).const_mul s
    have hfn : (fun y ↦ pglAction r Pγ Lγ σ y / y ^ (2 * r)) =
        fun y ↦ s * pglAction r P L (γ * σ) y / y ^ (2 * r) := by
      funext y; rw [hact y]
    rw [hfn] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have heps : epsSign r Pγ Lγ σ * s = epsSign r P L (γ * σ) := by
    have hs1 : s = 1 ∨ s = -1 := by
      dsimp [s]; rw [epsSign_def]; split_ifs <;> simp
    have hne : pglAsymp r P L (γ * σ) ≠ 0 := pglAsymp_ne_zero hP (γ * σ)
    rw [epsSign_def, epsSign_def, hasymp]
    rcases hs1 with hs | hs <;> rw [hs] <;> split_ifs with h1 h2 <;>
      first | (norm_num; done) | linarith |
        exact absurd (by linarith : pglAsymp r P L (γ * σ) = 0) hne
  rw [normTransform_def, normTransform_def, hact x, ← mul_assoc, heps]

theorem cosetNormTransform_injective {r : ℕ} {P : ℝ → ℝ} (hP : IsTwoRootPiecewisePoly r P) :
    Function.Injective (cosetNormTransform hP) := by
  intro c₁ c₂ h
  obtain ⟨γ₁, rfl⟩ := toCoset_surjective hP c₁
  obtain ⟨γ₂, rfl⟩ := toCoset_surjective hP c₂
  rw [toCoset_eq_iff, mem_stabSubgroup_iff]
  have h1 : normTransform r P hP.asympLimit γ₁ = normTransform r P hP.asympLimit γ₂ := by
    funext x
    simpa using congrArg (· x) h
  have hL : epsSign r P hP.asympLimit γ₁ * pglAsymp r P hP.asympLimit γ₁ =
      epsSign r P hP.asympLimit γ₂ * pglAsymp r P hP.asympLimit γ₂ := by
    have ht1 : Tendsto (fun x ↦ normTransform r P hP.asympLimit γ₁ x / x ^ (2 * r))
        atTop (𝓝 (epsSign r P hP.asympLimit γ₁ * pglAsymp r P hP.asympLimit γ₁)) := by
      simpa [normTransform_def, mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ₁).const_mul _
    have ht2 : Tendsto (fun x ↦ normTransform r P hP.asympLimit γ₂ x / x ^ (2 * r))
        atTop (𝓝 (epsSign r P hP.asympLimit γ₂ * pglAsymp r P hP.asympLimit γ₂)) := by
      simpa [normTransform_def, mul_div_assoc] using
        (tendsto_pglAction_div_pow_atTop_of_isTwoRoot hP γ₂).const_mul _
    rw [h1] at ht1
    exact tendsto_nhds_unique ht1 ht2
  funext x
  have hn1 := normTransform_normTransform hP γ₁ γ₁⁻¹ x
  have hn2 := normTransform_normTransform hP γ₂ γ₁⁻¹ x
  rw [mul_inv_cancel, normTransform_one] at hn1
  rw [h1, hL, hn2] at hn1
  exact hn1

/-! ### Property `(3)` and Finite Orbit Partition for Integral Quadratics -/

/-- Finiteness of integral binary quadratic forms of fixed discriminant `D > 0` with
`a < 0 < c`. -/
theorem finite_bqf_neg_pos (D : ℤ) (hD : 0 < D) :
    {Q : BinaryQuadraticForm ℤ | Q.discrim = D ∧ Q.a < 0 ∧ 0 < Q.c}.Finite := by
  let toTriple : BinaryQuadraticForm ℤ → ℤ × ℤ × ℤ := fun Q ↦ (Q.a, Q.b, Q.c)
  have hinj : Function.Injective toTriple := by
    intro Q₁ Q₂ h
    rcases Q₁ with ⟨a₁, b₁, c₁⟩
    rcases Q₂ with ⟨a₂, b₂, c₂⟩
    simp only [toTriple, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-D) 0 ×ˢ (Finset.Icc (-D) D ×ˢ Finset.Icc 0 D)
  have hsub : {Q : BinaryQuadraticForm ℤ | Q.discrim = D ∧ Q.a < 0 ∧ 0 < Q.c} ⊆
      toTriple ⁻¹' (B : Set (ℤ × ℤ × ℤ)) := by
    rintro Q ⟨hdisc, ha, hc⟩
    rw [BinaryQuadraticForm.discrim_def, discrim] at hdisc
    have hac : 1 ≤ -Q.a * Q.c := by nlinarith
    have hb2 : Q.b ^ 2 ≤ D := by nlinarith
    have h4ac : 4 * (-Q.a) * Q.c ≤ D := by nlinarith [sq_nonneg Q.b]
    have ha_ge : -D ≤ Q.a := by nlinarith
    have hc_le : Q.c ≤ D := by nlinarith
    have hb_le : |Q.b| ≤ D := by
      rcases le_or_gt 0 Q.b with hb0 | hb0
      · rw [abs_of_nonneg hb0]; nlinarith
      · rw [abs_of_neg hb0]; nlinarith
    have hb_mem : Q.b ∈ Finset.Icc (-D) D :=
      Finset.mem_Icc.mpr ⟨by linarith [abs_le.mp hb_le], by linarith [abs_le.mp hb_le]⟩
    simp only [Set.mem_preimage, Finset.mem_coe, B, Finset.mem_product, Finset.mem_Icc,
      toTriple]
    exact ⟨⟨ha_ge, ha.le⟩, Finset.mem_Icc.mp hb_mem, hc.le, hc_le⟩
  exact (B.finite_toSet.preimage hinj.injOn).subset hsub

/-- Property `(3)` / `(3')` holds for every integral quadratic `Q` of positive nonsquare
discriminant with `Q.a < 0`. -/
theorem hasProp3_quadFun {Q : BinaryQuadraticForm ℤ} (hDpos : 0 < Q.discrim)
    (hDns : ¬ IsSquare Q.discrim) (ha : Q.a < 0) :
    HasProp3 (isTwoRoot_quadFun hDpos hDns ha) := by
  let hP := isTwoRoot_quadFun hDpos hDns ha
  rw [hasProp3_def]
  let rep : RightCoset hP → PGL2Z := Function.surjInv (toCoset_surjective hP)
  have hrep : ∀ c, toCoset hP (rep c) = c := fun c ↦ Function.surjInv_eq (toCoset_surjective hP) c
  let φ : RightCoset hP → BinaryQuadraticForm ℤ := fun c ↦ normBQF (rep c) Q
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hφ
    apply cosetNormTransform_injective hP
    rw [← hrep c₁, ← hrep c₂]
    funext x
    rw [cosetNormTransform_toCoset, cosetNormTransform_toCoset,
      normTransform_quadFun hDpos hDns ha, normTransform_quadFun hDpos hDns ha]
    exact congrArg (fun q ↦ quadFun q x) hφ
  have hsub : {c : RightCoset hP | 0 < cosetNormTransform hP c 0} ⊆
      φ ⁻¹' {R : BinaryQuadraticForm ℤ | R.discrim = Q.discrim ∧ R.a < 0 ∧ 0 < R.c} := by
    intro c hc
    change 0 < cosetNormTransform hP c 0 at hc
    rw [← hrep c, cosetNormTransform_toCoset,
      normTransform_quadFun hDpos hDns ha, quadFun_def] at hc
    simp only [zero_pow two_ne_zero, mul_zero, zero_add] at hc
    exact ⟨discrim_normBQF (rep c) Q, normBQF_a_neg hDns (rep c), by exact_mod_cast hc⟩
  exact ((finite_bqf_neg_pos Q.discrim hDpos).preimage hinj.injOn).subset hsub

/-- Finite set of Gauss-reduced representatives of discriminant `D` oriented to have negative
leading coefficient. -/
noncomputable def negGaussReps (D : ℤ) : Finset (BinaryQuadraticForm ℤ) :=
  (BinaryQuadraticForm.gaussReducedForms D).image
    fun f ↦ if f.a < 0 then f else ModularGroup.S • f

theorem exists_negGaussRep_bqf {D : ℤ} (hDpos : 0 < D) (hDns : ¬ IsSquare D)
    {Q : BinaryQuadraticForm ℤ} (hdisc : Q.discrim = D) (ha : Q.a < 0) :
    ∃ q ∈ negGaussReps D, ∃ γ : PGL2Z, normBQF γ q = Q := by
  have hQpos : 0 < Q.discrim := hdisc ▸ hDpos
  have hQns : ¬ IsSquare Q.discrim := hdisc ▸ hDns
  obtain ⟨g, hg⟩ := BinaryQuadraticForm.exists_smul_mem_gaussReducedForms Q hQpos hQns
  rw [hdisc] at hg
  obtain ⟨_, hred⟩ := BinaryQuadraticForm.mem_gaussReducedForms.mp hg
  have hac : (g • Q).a * (g • Q).c < 0 :=
    (BinaryQuadraticForm.isGaussReduced_iff.mp hred).1
  by_cases hga : (g • Q).a < 0
  · refine ⟨g • Q, Finset.mem_image.mpr ⟨g • Q, hg, ?_⟩,
      Matrix.SpecialLinearGroup.toPGL g, ?_⟩
    · simp only [hga, ↓reduceIte]
    · have hact : pglBQFAction (Matrix.SpecialLinearGroup.toPGL g) (g • Q) = Q := by
        rw [← inv_inv g, pglBQFAction_toPGL_inv, inv_inv, inv_smul_smul]
      rw [normBQF, hact]
      simp only [ha, ↓reduceIte]
  · have hgc : (g • Q).c < 0 := by nlinarith
    refine ⟨ModularGroup.S • (g • Q),
      Finset.mem_image.mpr ⟨g • Q, hg, ?_⟩,
      Matrix.SpecialLinearGroup.toPGL (ModularGroup.S * g), ?_⟩
    · simp only [hga, ↓reduceIte]
    · have hact : pglBQFAction (Matrix.SpecialLinearGroup.toPGL (ModularGroup.S * g))
          (ModularGroup.S • (g • Q)) = Q := by
        rw [← inv_inv (ModularGroup.S * g), pglBQFAction_toPGL_inv, ← mul_smul, ← mul_smul,
          mul_assoc, inv_mul_cancel, one_smul]
      rw [normBQF, hact]
      simp only [ha, ↓reduceIte]

end Papers.arxiv_2609_24469
