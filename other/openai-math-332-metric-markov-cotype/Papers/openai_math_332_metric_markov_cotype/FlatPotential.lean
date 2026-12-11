module

public import Papers.openai_math_332_metric_markov_cotype.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Monoid

/-!
# A Flat Cubic Map and a Quartic Potential

Formalization of Section 3 (Lemma 3.1 and Corollary 3.2, Eqs. (3.1)–(3.4), `main.tex:270-373`) of
OpenAI, *"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026).

## Main definitions

- `WeightedCutSpace`: the finite-dimensional real Hilbert space `ℝ^ℬ` equipped with the weighted
  inner product `⟨u, v⟩_H = ∑ b, w b * u b * v b` and squared norm `‖u‖_H² = ∑ b, w b * u b²`
  for positive weights `w` (`main.tex:209-211`, `221`, `278-281`).

## Main results

- `cubicFlatMap_weightedL1Norm_le`: Eq. (3.2) (`main.tex:312-315`).
- `quarticPotential_remainder_eq`: exact quartic remainder identity Eq. (3.3) (`main.tex:319-322`).
- `cubicFlatMap_sq_weightedL1Norm_le`: Lemma 3.1, Eq. (3.1) (`main.tex:290-298`).
- `martingale_cubicFlatMap_energy_le`: Corollary 3.2, Eq. (3.4) (`main.tex:345-358`), together with
  integrability of the infinite jump sum (`integrable_tsum_cubicFlatMap_sq`).
-/

open scoped BigOperators
open Filter MeasureTheory Topology

namespace Papers.openai_math_332_metric_markov_cotype

private lemma abs_cubicFlat_sub_le_zero {u u' : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu' : u' ∈ Set.Icc (0 : ℝ) 1) :
    |cubicFlat u' - cubicFlat u| ≤ 6 * |u| * |u' - u| + 3 * (u' - u) ^ 2 := by
  rcases hu with ⟨hu0, hu1⟩
  rcases hu' with ⟨hu'0, hu'1⟩
  have hfac : cubicFlat u' - cubicFlat u =
      (u' - u) * (3 * (u' + u) - 2 * (u' ^ 2 + u' * u + u ^ 2)) := by
    simp only [cubicFlat_eq]
    ring
  have hmid_nn : 0 ≤ 3 * (u' + u) - 2 * (u' ^ 2 + u' * u + u ^ 2) := by
    nlinarith [sq_nonneg (u' - u)]
  rw [hfac, abs_mul, abs_of_nonneg hmid_nn, abs_of_nonneg hu0]
  rcases le_total u u' with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    have hbd : 3 * (u' + u) - 2 * (u' ^ 2 + u' * u + u ^ 2) ≤ 6 * u + 3 * (u' - u) := by
      nlinarith [sq_nonneg u, sq_nonneg u']
    nlinarith [sub_nonneg.2 hle]
  · rw [abs_of_nonpos (sub_nonpos.2 hle)]
    have hbd : 3 * (u' + u) - 2 * (u' ^ 2 + u' * u + u ^ 2) ≤ 6 * u + 3 * (u - u') := by
      nlinarith [sq_nonneg u, sq_nonneg u']
    nlinarith [sub_nonneg.2 hle]

private lemma abs_cubicFlat_sub_le {u u' d : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (hd : d = 0 ∨ d = 1) :
    |cubicFlat u' - cubicFlat u| ≤ 6 * |u - d| * |u' - u| + 3 * (u' - u) ^ 2 := by
  rcases hd with rfl | rfl
  · simpa using abs_cubicFlat_sub_le_zero hu hu'
  · have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.right], by linarith [hu.left]⟩
    have h1u' : 1 - u' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu'.right], by linarith [hu'.left]⟩
    have hsym : |cubicFlat u' - cubicFlat u| = |cubicFlat (1 - u') - cubicFlat (1 - u)| := by
      rw [cubicFlat_one_sub, cubicFlat_one_sub]
      rw [show (1 - cubicFlat u') - (1 - cubicFlat u) = -(cubicFlat u' - cubicFlat u) by ring,
        abs_neg]
    rw [hsym]
    have h := abs_cubicFlat_sub_le_zero h1u h1u'
    have heq1 : |1 - u| = |u - 1| := abs_sub_comm 1 u
    have heq2 : |(1 - u') - (1 - u)| = |u' - u| := by
      have : (1 - u') - (1 - u) = -(u' - u) := by ring
      rw [this, abs_neg]
    have heq3 : ((1 - u') - (1 - u)) ^ 2 = (u' - u) ^ 2 := by ring
    rwa [heq1, heq2, heq3] at h

private lemma weighted_cauchy_schwarz {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) (a δ : β → ℝ) :
    (∑ b, w b * |a b| * |δ b|) ^ 2 ≤ weightedHilbertSq w a * weightedHilbertSq w δ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset β)
    (fun b ↦ Real.sqrt (w b) * |a b|) (fun b ↦ Real.sqrt (w b) * |δ b|)
  have hlhs : ∑ b, (Real.sqrt (w b) * |a b|) * (Real.sqrt (w b) * |δ b|) =
      ∑ b, w b * |a b| * |δ b| := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc (Real.sqrt (w b) * |a b|) * (Real.sqrt (w b) * |δ b|)
        = (Real.sqrt (w b) * Real.sqrt (w b)) * |a b| * |δ b| := by ring
      _ = w b * |a b| * |δ b| := by rw [Real.mul_self_sqrt (hw b)]
  have hr1 : ∑ b, (Real.sqrt (w b) * |a b|) ^ 2 = weightedHilbertSq w a := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw b), sq_abs]
  have hr2 : ∑ b, (Real.sqrt (w b) * |δ b|) ^ 2 = weightedHilbertSq w δ := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw b), sq_abs]
  rwa [hlhs, hr1, hr2] at h

private lemma weightedInner_sq_le {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) (a δ : β → ℝ) :
    weightedInner w a δ ^ 2 ≤ weightedHilbertSq w a * weightedHilbertSq w δ := by
  have habs : |weightedInner w a δ| ≤ ∑ b, w b * |a b| * |δ b| := by
    calc |∑ b, w b * a b * δ b|
        ≤ ∑ b, |w b * a b * δ b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b, w b * |a b| * |δ b| := Finset.sum_congr rfl fun b _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hw b)]
  calc weightedInner w a δ ^ 2
      = |weightedInner w a δ| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ b, w b * |a b| * |δ b|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ weightedHilbertSq w a * weightedHilbertSq w δ := weighted_cauchy_schwarz hw a δ

public section

/-- Weighted-`ℓ₁` increment bound Eq. (3.2) (`main.tex:312-315`):
`‖Φ(u') - Φ(u)‖_{1,w} ≤ 6 √(‖a‖_H² · ‖δ‖_H²) + 3 ‖δ‖_H²`. -/
theorem cubicFlatMap_weightedL1Norm_le {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) {u u' e : β → ℝ}
    (hu : ∀ b, u b ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ b, u' b ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ b, e b = 0 ∨ e b = 1) :
    weightedL1Norm w (cubicFlatMap u' - cubicFlatMap u) ≤
      6 * Real.sqrt (weightedHilbertSq w (u - e)) * Real.sqrt (weightedHilbertSq w (u' - u)) +
        3 * weightedHilbertSq w (u' - u) := by
  set a : β → ℝ := u - e
  set δ : β → ℝ := u' - u
  have hsum : weightedL1Norm w (cubicFlatMap u' - cubicFlatMap u) ≤
      6 * ∑ b, w b * |a b| * |δ b| + 3 * weightedHilbertSq w δ := by
    calc ∑ b, w b * |cubicFlat (u' b) - cubicFlat (u b)|
        ≤ ∑ b, w b * (6 * |a b| * |δ b| + 3 * δ b ^ 2) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (abs_cubicFlat_sub_le (hu b) (hu' b) (he b)) (hw b)
      _ = 6 * ∑ b, w b * |a b| * |δ b| + 3 * weightedHilbertSq w δ := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, weightedHilbertSq_eq]
          congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hcs : ∑ b, w b * |a b| * |δ b| ≤
      Real.sqrt (weightedHilbertSq w a) * Real.sqrt (weightedHilbertSq w δ) := by
    rw [← Real.sqrt_mul (weightedHilbertSq_nonneg hw a)]
    exact Real.le_sqrt_of_sq_le (weighted_cauchy_schwarz hw a δ)
  linarith

/-- Exact quartic remainder identity Eq. (3.3) (`main.tex:319-322`). -/
theorem quarticPotential_remainder_eq {β : Type*} [Fintype β] (w u u' e : β → ℝ) :
    quarticPotential w e u' - quarticPotential w e u -
        4 * weightedHilbertSq w (u - e) * weightedInner w (u - e) (u' - u) =
      2 * weightedHilbertSq w (u - e) * weightedHilbertSq w (u' - u) +
        (2 * weightedInner w (u - e) (u' - u) + weightedHilbertSq w (u' - u)) ^ 2 := by
  have hexp : weightedHilbertSq w (u' - e) =
      weightedHilbertSq w (u - e) + 2 * weightedInner w (u - e) (u' - u) +
        weightedHilbertSq w (u' - u) := by
    simp only [weightedHilbertSq_eq, weightedInner_eq, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp only [quarticPotential_eq, hexp]
  ring

/-- **Lemma 3.1** (Eq. (3.1), `main.tex:290-298`): Squared weighted-`ℓ₁` increment of `Φ` is
controlled by `108` times the quartic convexity remainder of `F_e`. -/
theorem cubicFlatMap_sq_weightedL1Norm_le {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 ≤ w b) {u u' e : β → ℝ}
    (hu : ∀ b, u b ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ b, u' b ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ b, e b = 0 ∨ e b = 1) :
    weightedL1Norm w (cubicFlatMap u' - cubicFlatMap u) ^ 2 ≤
      108 * (quarticPotential w e u' - quarticPotential w e u -
        4 * weightedHilbertSq w (u - e) * weightedInner w (u - e) (u' - u)) := by
  set a : β → ℝ := u - e
  set δ : β → ℝ := u' - u
  set A : ℝ := weightedHilbertSq w a
  set D : ℝ := weightedHilbertSq w δ
  set I : ℝ := weightedInner w a δ
  set R : ℝ := quarticPotential w e u' - quarticPotential w e u - 4 * A * I
  have hA : 0 ≤ A := weightedHilbertSq_nonneg hw a
  have hD : 0 ≤ D := weightedHilbertSq_nonneg hw δ
  have hR : R = 2 * A * D + (2 * I + D) ^ 2 := quarticPotential_remainder_eq w u u' e
  have hinc := cubicFlatMap_weightedL1Norm_le hw hu hu' he
  have hsq : weightedL1Norm w (cubicFlatMap u' - cubicFlatMap u) ^ 2 ≤
      72 * A * D + 18 * D ^ 2 := by
    have h1 := pow_le_pow_left₀ (weightedL1Norm_nonneg hw _) hinc 2
    have h2 : (6 * Real.sqrt A * Real.sqrt D + 3 * D) ^ 2 ≤
        2 * (6 * Real.sqrt A * Real.sqrt D) ^ 2 + 2 * (3 * D) ^ 2 := by
      nlinarith [sq_nonneg (6 * Real.sqrt A * Real.sqrt D - 3 * D)]
    have h3 : (6 * Real.sqrt A * Real.sqrt D) ^ 2 = 36 * A * D := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hD]
      ring
    linarith
  have hcs : I ^ 2 ≤ A * D := weightedInner_sq_le hw a δ
  have hD2 : D ^ 2 ≤ 4 * R := by
    nlinarith [sq_nonneg ((2 * I + D) + 2 * I), sq_nonneg (2 * I + D)]
  nlinarith [sq_nonneg (2 * I + D)]

/-! ### Weighted finite-dimensional Hilbert space and martingale energy bound -/

/-- The finite-dimensional vector space `β → ℝ` equipped with the weighted Hilbert norm
`‖u‖² = ∑ b, w b * u b²` for strictly positive weights `w` (`main.tex:221`, `278-281`). -/
@[ext]
structure WeightedCutSpace {β : Type*} [Fintype β] (w : β → ℝ) (hw : ∀ b, 0 < w b) where
  /-- Underlying coordinate map `β → ℝ`. -/
  toFun : β → ℝ

section WeightedCutSpaceInstances

variable {β : Type*} [Fintype β] {w : β → ℝ} {hw : ∀ b, 0 < w b}

instance instZeroWeightedCutSpace : Zero (WeightedCutSpace w hw) :=
  ⟨⟨0⟩⟩

instance instAddWeightedCutSpace : Add (WeightedCutSpace w hw) :=
  ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩

instance instNegWeightedCutSpace : Neg (WeightedCutSpace w hw) :=
  ⟨fun u ↦ ⟨-u.toFun⟩⟩

instance instSubWeightedCutSpace : Sub (WeightedCutSpace w hw) :=
  ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩

instance instSMulWeightedCutSpace : SMul ℝ (WeightedCutSpace w hw) :=
  ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp]
theorem WeightedCutSpace.zero_toFun : (0 : WeightedCutSpace w hw).toFun = 0 := rfl

@[simp]
theorem WeightedCutSpace.add_toFun (u v : WeightedCutSpace w hw) :
    (u + v).toFun = u.toFun + v.toFun := rfl

@[simp]
theorem WeightedCutSpace.neg_toFun (u : WeightedCutSpace w hw) :
    (-u).toFun = -u.toFun := rfl

@[simp]
theorem WeightedCutSpace.sub_toFun (u v : WeightedCutSpace w hw) :
    (u - v).toFun = u.toFun - v.toFun := rfl

@[simp]
theorem WeightedCutSpace.smul_toFun (c : ℝ) (u : WeightedCutSpace w hw) :
    (c • u).toFun = c • u.toFun := rfl

instance instAddCommGroupWeightedCutSpace : AddCommGroup (WeightedCutSpace w hw) where
  add_assoc a b c := by ext x; exact add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
  zero_add a := by ext x; exact zero_add (a.toFun x)
  add_zero a := by ext x; exact add_zero (a.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.toFun x)
  add_comm a b := by ext x; exact add_comm (a.toFun x) (b.toFun x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a.toFun x) (b.toFun x)

instance instModuleWeightedCutSpace : Module ℝ (WeightedCutSpace w hw) where
  one_smul a := by ext x; exact one_mul (a.toFun x)
  mul_smul r s a := by ext x; exact mul_assoc r s (a.toFun x)
  smul_zero r := by ext x; exact mul_zero r
  smul_add r a b := by ext x; exact mul_add r (a.toFun x) (b.toFun x)
  add_smul r s a := by ext x; exact add_mul r s (a.toFun x)
  zero_smul a := by ext x; exact zero_mul (a.toFun x)

instance instInnerWeightedCutSpace : Inner ℝ (WeightedCutSpace w hw) :=
  ⟨fun u v ↦ weightedInner w u.toFun v.toFun⟩

/-- Inner product core inducing the weighted Hilbert norm on `WeightedCutSpace w hw`. -/
abbrev weightedCutCore (w : β → ℝ) (hw : ∀ b, 0 < w b) :
    InnerProductSpace.Core ℝ (WeightedCutSpace w hw) where
  inner u v := weightedInner w u.toFun v.toFun
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial, weightedInner_eq]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  re_inner_nonneg u := Finset.sum_nonneg fun b _ ↦ by
    have : 0 ≤ u.toFun b * u.toFun b := mul_self_nonneg _
    nlinarith [hw b]
  add_left u v z := by
    simp only [weightedInner_eq, WeightedCutSpace.add_toFun, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  smul_left u v r := by
    simp only [weightedInner_eq, WeightedCutSpace.smul_toFun, Pi.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  definite u hu := by
    ext b
    have hnn : ∀ c ∈ (Finset.univ : Finset β), 0 ≤ w c * u.toFun c * u.toFun c := fun c _ ↦ by
      nlinarith [hw c, mul_self_nonneg (u.toFun c)]
    have hb : w b * u.toFun b * u.toFun b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hu b (Finset.mem_univ b)
    have hwb : w b ≠ 0 := (hw b).ne'
    have hsq : u.toFun b * u.toFun b = 0 := by
      rw [mul_assoc] at hb
      exact (mul_eq_zero.1 hb).resolve_left hwb
    exact mul_self_eq_zero.1 hsq

noncomputable instance instNormedAddCommGroupWeightedCutSpace :
    NormedAddCommGroup (WeightedCutSpace w hw) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedCutSpace w hw) _ _ _
    (weightedCutCore w hw)

noncomputable instance instInnerProductSpaceWeightedCutSpace :
    InnerProductSpace ℝ (WeightedCutSpace w hw) :=
  InnerProductSpace.ofCore (weightedCutCore w hw).toCore

/-- Linear coordinate functional `u ↦ u_b` on `WeightedCutSpace w hw`. -/
def WeightedCutSpace.coordLinear (b : β) : WeightedCutSpace w hw →ₗ[ℝ] ℝ where
  toFun u := u.toFun b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem WeightedCutSpace.inner_eq (u v : WeightedCutSpace w hw) :
    inner ℝ u v = weightedInner w u.toFun v.toFun := by
  rfl

theorem WeightedCutSpace.norm_sq_eq (u : WeightedCutSpace w hw) :
    ‖u‖ ^ 2 = weightedHilbertSq w u.toFun := by
  rw [← @real_inner_self_eq_norm_sq (WeightedCutSpace w hw) _
    instInnerProductSpaceWeightedCutSpace u]
  change weightedInner w u.toFun u.toFun = weightedHilbertSq w u.toFun
  refine Finset.sum_congr rfl fun b _ ↦ by ring

theorem WeightedCutSpace.norm_pow_four_eq (u e : WeightedCutSpace w hw) :
    ‖u - e‖ ^ 4 = quarticPotential w e.toFun u.toFun := by
  have : ‖u - e‖ ^ 4 = (‖u - e‖ ^ 2) ^ 2 := by ring
  rw [this, WeightedCutSpace.norm_sq_eq]
  rfl

/-- Continuous coordinate functional `u ↦ u_b` on `WeightedCutSpace w hw`. -/
noncomputable def WeightedCutSpace.coordCLM (b : β) : WeightedCutSpace w hw →L[ℝ] ℝ :=
  (WeightedCutSpace.coordLinear b).mkContinuous (1 / Real.sqrt (w b)) fun u ↦ by
    have hwb : 0 < w b := hw b
    have hsqrt_pos : 0 < Real.sqrt (w b) := Real.sqrt_pos.2 hwb
    have hsingle : w b * u.toFun b ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [WeightedCutSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun c _ ↦ mul_nonneg (hw c).le (sq_nonneg _))
        (Finset.mem_univ b)
    have hmul : (Real.sqrt (w b) * |u.toFun b|) ^ 2 ≤ ‖u‖ ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hwb.le, sq_abs]
    have hle : Real.sqrt (w b) * |u.toFun b| ≤ ‖u‖ :=
      le_of_sq_le_sq hmul (norm_nonneg u)
    simpa [WeightedCutSpace.coordLinear, Real.norm_eq_abs, one_div, inv_mul_eq_div] using
      (le_div_iff₀' hsqrt_pos).2 hle

@[simp]
theorem WeightedCutSpace.coordCLM_apply (b : β) (u : WeightedCutSpace w hw) :
    WeightedCutSpace.coordCLM b u = u.toFun b := by
  rfl

end WeightedCutSpaceInstances

private lemma weightedCutSpace_finiteDimensional {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 < w b) : FiniteDimensional ℝ (WeightedCutSpace w hw) := by
  let e : WeightedCutSpace w hw ≃ₗ[ℝ] (β → ℝ) :=
    { toFun := WeightedCutSpace.toFun
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨f⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact e.symm.finiteDimensional

private lemma continuous_toFun_weightedCutSpace {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 < w b) : Continuous (WeightedCutSpace.toFun (w := w) (hw := hw)) :=
  continuous_pi fun b ↦ (WeightedCutSpace.coordCLM (w := w) (hw := hw) b).continuous

private lemma continuous_weightedL1Norm_cubicFlatMap {β : Type*} [Fintype β] {w : β → ℝ}
    (hw : ∀ b, 0 < w b) :
    Continuous fun p : WeightedCutSpace w hw × WeightedCutSpace w hw ↦
      weightedL1Norm w (cubicFlatMap p.fst.toFun - cubicFlatMap p.snd.toFun) ^ 2 := by
  have hc : ∀ b : β, Continuous fun p : WeightedCutSpace w hw × WeightedCutSpace w hw ↦
      w b * |cubicFlat (p.fst.toFun b) - cubicFlat (p.snd.toFun b)| := by
    intro b
    have h1 : Continuous fun p : WeightedCutSpace w hw × WeightedCutSpace w hw ↦ p.fst.toFun b :=
      (WeightedCutSpace.coordCLM (w := w) (hw := hw) b).continuous.comp continuous_fst
    have h2 : Continuous fun p : WeightedCutSpace w hw × WeightedCutSpace w hw ↦ p.snd.toFun b :=
      (WeightedCutSpace.coordCLM (w := w) (hw := hw) b).continuous.comp continuous_snd
    have hphi : Continuous cubicFlat := by
      simp_rw [funext cubicFlat_eq]
      fun_prop
    exact continuous_const.mul ((hphi.comp h1).sub (hphi.comp h2)).abs
  exact (by fun_prop : Continuous fun p : WeightedCutSpace w hw × WeightedCutSpace w hw ↦
    ∑ b : β, w b * |cubicFlat (p.fst.toFun b) - cubicFlat (p.snd.toFun b)|).pow 2

private lemma norm_sub_le_sqrt_sum_of_mem_Icc {β : Type*} [Fintype β] {w : β → ℝ}
    {hw : ∀ b, 0 < w b} {u e : WeightedCutSpace w hw}
    (hu : ∀ b, u.toFun b ∈ Set.Icc (0 : ℝ) 1) (he : ∀ b, e.toFun b = 0 ∨ e.toFun b = 1) :
    ‖u - e‖ ^ 2 ≤ ∑ b, w b := by
  rw [WeightedCutSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hsq : (u.toFun b - e.toFun b) ^ 2 ≤ 1 := by
    rcases hu b with ⟨h0, h1⟩
    rcases he b with hb | hb <;> rw [hb] <;> nlinarith
  rw [WeightedCutSpace.sub_toFun, Pi.sub_apply]
  nlinarith [hw b]

private lemma jump_sq_le_bound {β : Type*} [Fintype β] {w : β → ℝ} {hw : ∀ b, 0 < w b}
    {u u' : WeightedCutSpace w hw}
    (hu : ∀ b, u.toFun b ∈ Set.Icc (0 : ℝ) 1) (hu' : ∀ b, u'.toFun b ∈ Set.Icc (0 : ℝ) 1) :
    weightedL1Norm w (cubicFlatMap u'.toFun - cubicFlatMap u.toFun) ^ 2 ≤ (∑ b, w b) ^ 2 := by
  refine pow_le_pow_left₀ (weightedL1Norm_nonneg (fun b ↦ (hw b).le) _) ?_ 2
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have h1 := cubicFlat_mem_Icc (hu b)
  have h2 := cubicFlat_mem_Icc (hu' b)
  have habs : |cubicFlat (u'.toFun b) - cubicFlat (u.toFun b)| ≤ 1 :=
    abs_le.2 ⟨by linarith [h1.right, h2.left], by linarith [h1.left, h2.right]⟩
  change w b * |cubicFlat (u'.toFun b) - cubicFlat (u.toFun b)| ≤ w b
  exact mul_le_of_le_one_right (hw b).le habs

private lemma integral_martingale_linear_term_eq_zero
    {β Ω : Type*} [Fintype β] {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : β → ℝ} {hw : ∀ b, 0 < w b} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → WeightedCutSpace w hw} (hM : Martingale M ℱ μ)
    (hQ : ∀ m ω b, (M m ω).toFun b ∈ Set.Icc (0 : ℝ) 1)
    {e : Ω → WeightedCutSpace w hw} (he_meas : StronglyMeasurable[ℱ 0] e)
    (he_bin : ∀ ω b, (e ω).toFun b = 0 ∨ (e ω).toFun b = 1) (m : ℕ) :
    ∫ ω, weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) *
      weightedInner w ((M m ω).toFun - (e ω).toFun) ((M (m + 1) ω).toFun - (M m ω).toFun) ∂μ =
      0 := by
  have : CompleteSpace (WeightedCutSpace w hw) := by
    have := weightedCutSpace_finiteDimensional hw
    exact FiniteDimensional.completeSpace ℝ (WeightedCutSpace w hw)
  set W : ℝ := ∑ b, w b
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ ↦ (hw b).le
  have hrew : ∀ ω, weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) *
      weightedInner w ((M m ω).toFun - (e ω).toFun) ((M (m + 1) ω).toFun - (M m ω).toFun) =
      ∑ b : β, w b * ‖M m ω - e ω‖ ^ 2 * ((M m ω).toFun b - (e ω).toFun b) *
        ((M (m + 1) ω).toFun b - (M m ω).toFun b) := by
    intro ω
    rw [WeightedCutSpace.norm_sq_eq, WeightedCutSpace.sub_toFun, weightedInner_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.sub_apply]; ring
  simp_rw [hrew]
  have hterm_int : ∀ b : β, Integrable (fun ω ↦
      w b * ‖M m ω - e ω‖ ^ 2 * ((M m ω).toFun b - (e ω).toFun b) *
        ((M (m + 1) ω).toFun b - (M m ω).toFun b)) μ := by
    intro b
    have hMm : StronglyMeasurable (M m) := (hM.stronglyAdapted m).mono (ℱ.le m)
    have hMm1 : StronglyMeasurable (M (m + 1)) := (hM.stronglyAdapted (m + 1)).mono (ℱ.le (m + 1))
    have he0 : StronglyMeasurable e := he_meas.mono (ℱ.le 0)
    have hcb := (WeightedCutSpace.coordCLM (w := w) (hw := hw) b).continuous
    refine Integrable.of_bound ?_ (w b * W) (Eventually.of_forall fun ω ↦ ?_)
    · exact (((continuous_const.mul (continuous_norm.pow 2)).comp_stronglyMeasurable
        (hMm.sub he0)).mul
        ((hcb.comp_stronglyMeasurable hMm).sub (hcb.comp_stronglyMeasurable he0))).mul
        ((hcb.comp_stronglyMeasurable hMm1).sub (hcb.comp_stronglyMeasurable hMm))
        |>.aestronglyMeasurable
    · have h1 : ‖M m ω - e ω‖ ^ 2 ≤ W :=
        norm_sub_le_sqrt_sum_of_mem_Icc (hQ m ω) (he_bin ω)
      have h2 : |(M m ω).toFun b - (e ω).toFun b| ≤ 1 := by
        rcases hQ m ω b with ⟨a0, a1⟩
        rcases he_bin ω b with eb | eb <;> rw [eb] <;> exact abs_le.2 ⟨by linarith, by linarith⟩
      have h3 : |(M (m + 1) ω).toFun b - (M m ω).toFun b| ≤ 1 := by
        rcases hQ (m + 1) ω b with ⟨a0, a1⟩
        rcases hQ m ω b with ⟨b0, b1⟩
        exact abs_le.2 ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw b).le,
        abs_of_nonneg (sq_nonneg _)]
      have hm1 : w b * ‖M m ω - e ω‖ ^ 2 ≤ w b * W :=
        mul_le_mul_of_nonneg_left h1 (hw b).le
      have hm2 : w b * ‖M m ω - e ω‖ ^ 2 * |(M m ω).toFun b - (e ω).toFun b| ≤ w b * W :=
        (mul_le_of_le_one_right (mul_nonneg (hw b).le (sq_nonneg _)) h2).trans hm1
      exact (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (hw b).le (sq_nonneg _)) (abs_nonneg _)) h3).trans hm2
  have hsum_int_eq : ∀ (s : Finset β) (g : β → Ω → ℝ), (∀ b ∈ s, Integrable (g b) μ) →
      Integrable (fun ω ↦ ∑ b ∈ s, g b ω) μ ∧
      ∫ ω, ∑ b ∈ s, g b ω ∂μ = ∑ b ∈ s, ∫ ω, g b ω ∂μ := by
    classical
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
        have hih := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
        have ha := hg a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert has]
        exact ⟨ha.add hih.left, (integral_add ha hih.left).trans (by rw [hih.right])⟩
  rw [(hsum_int_eq Finset.univ _ fun b _ ↦ hterm_int b).right]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  set φ : Ω → ℝ := fun ω ↦ w b * ‖M m ω - e ω‖ ^ 2 * ((M m ω).toFun b - (e ω).toFun b)
  set ψ : Ω → ℝ := fun ω ↦ (M (m + 1) ω).toFun b - (M m ω).toFun b
  let hcb : WeightedCutSpace w hw →L[ℝ] ℝ := WeightedCutSpace.coordCLM b
  have hφ_meas : StronglyMeasurable[ℱ m] φ := by
    have he_m : StronglyMeasurable[ℱ m] e := he_meas.mono (ℱ.mono (Nat.zero_le m))
    have hm_sub : StronglyMeasurable[ℱ m] fun ω ↦ M m ω - e ω := (hM.stronglyAdapted m).sub he_m
    have hnorm_sm : StronglyMeasurable[ℱ m] fun ω ↦ ‖M m ω - e ω‖ ^ 2 :=
      (continuous_norm.pow 2).comp_stronglyMeasurable hm_sub
    have hcoord_sm : StronglyMeasurable[ℱ m] fun ω ↦ (M m ω).toFun b - (e ω).toFun b := by
      have h1 : StronglyMeasurable[ℱ m] fun ω ↦
          WeightedCutSpace.coordCLM b (M m ω) - WeightedCutSpace.coordCLM b (e ω) :=
        (hcb.continuous.comp_stronglyMeasurable (hM.stronglyAdapted m)).sub
          (hcb.continuous.comp_stronglyMeasurable he_m)
      exact (funext fun ω ↦ by simp only [WeightedCutSpace.coordCLM_apply] :
        (fun ω ↦ WeightedCutSpace.coordCLM b (M m ω) - WeightedCutSpace.coordCLM b (e ω)) =
          fun ω ↦ (M m ω).toFun b - (e ω).toFun b) ▸ h1
    exact (hnorm_sm.const_mul (w b)).mul hcoord_sm
  have hψ_eq : ψ = (fun ω ↦ hcb (M (m + 1) ω)) - fun ω ↦ hcb (M m ω) := by
    funext ω
    dsimp only [ψ, Pi.sub_apply, hcb]
    simp only [WeightedCutSpace.coordCLM_apply]
  have hψ_int : Integrable ψ μ :=
    hψ_eq ▸ (hcb.integrable_comp (hM.integrable (m + 1))).sub
      (hcb.integrable_comp (hM.integrable m))
  have hcond_M : μ[M (m + 1) | ℱ m] =ᵐ[μ] M m := hM.condExp_ae_eq (Nat.le_succ m)
  have hcond_coord : μ[fun ω ↦ hcb (M (m + 1) ω) | ℱ m] =ᵐ[μ] fun ω ↦ hcb (M m ω) := by
    have hcomm := hcb.comp_condExp_comm (m := ℱ m) (hM.integrable (m + 1))
    exact hcomm.symm.trans (hcond_M.mono fun ω hω ↦ congrArg hcb hω)
  have hcond_ψ : μ[ψ | ℱ m] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hcb.integrable_comp (hM.integrable (m + 1)))
      (hcb.integrable_comp (hM.integrable m)) (ℱ m)
    have hself := condExp_of_stronglyMeasurable (ℱ.le m)
      (hcb.continuous.comp_stronglyMeasurable (hM.stronglyAdapted m))
      (hcb.integrable_comp (hM.integrable m))
    rw [hψ_eq]
    filter_upwards [hsub, hcond_coord] with ω hω1 hω2
    simp only [hω1, Pi.sub_apply, hω2, hself, sub_self, Pi.zero_apply]
  have hpull := condExp_mul_of_stronglyMeasurable_left hφ_meas (hterm_int b) hψ_int
  calc ∫ ω, φ ω * ψ ω ∂μ
      = ∫ ω, (μ[fun ω ↦ φ ω * ψ ω | ℱ m]) ω ∂μ := (integral_condExp (ℱ.le m)).symm
    _ = ∫ ω, φ ω * (μ[ψ | ℱ m]) ω ∂μ := integral_congr_ae hpull
    _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae (hcond_ψ.mono fun ω hω ↦ by simp [hω])
    _ = 0 := integral_zero _ _

/-- **Corollary 3.2** (Eq. (3.4), `main.tex:345-358`): For any `WeightedCutSpace`-valued martingale
`(M_m)_{m ≥ 0}` taking values in `[0, 1]^ℬ` and converging almost surely to `M_inf`, and any
`ℱ 0`-measurable binary vector `e`, the total squared weighted-`ℓ₁` jump energy of `Φ(M_m)` is
integrable and bounded by `108 * (𝔼 ‖M_inf - e‖_H⁴ - 𝔼 ‖M_0 - e‖_H⁴) ≤ 108 * 𝔼 ‖M_inf - e‖_H⁴`. -/
theorem martingale_cubicFlatMap_energy_le
    {β Ω : Type*} [Fintype β] {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : β → ℝ} {hw : ∀ b, 0 < w b} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → WeightedCutSpace w hw} (hM : Martingale M ℱ μ)
    (hQ : ∀ m ω b, (M m ω).toFun b ∈ Set.Icc (0 : ℝ) 1)
    {MInf : Ω → WeightedCutSpace w hw}
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ M m ω) atTop (𝓝 (MInf ω)))
    {e : Ω → WeightedCutSpace w hw} (heMeas : StronglyMeasurable[ℱ 0] e)
    (heBin : ∀ ω b, (e ω).toFun b = 0 ∨ (e ω).toFun b = 1) :
    Integrable (fun ω ↦ ∑' m : ℕ,
        weightedL1Norm w (cubicFlatMap (M (m + 1) ω).toFun - cubicFlatMap (M m ω).toFun) ^ 2) μ ∧
      (∫ ω, ∑' m : ℕ,
          weightedL1Norm w (cubicFlatMap (M (m + 1) ω).toFun - cubicFlatMap (M m ω).toFun) ^ 2 ∂μ ≤
        108 * (∫ ω, ‖MInf ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ)) ∧
      108 * (∫ ω, ‖MInf ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ) ≤
        108 * ∫ ω, ‖MInf ω - e ω‖ ^ 4 ∂μ := by
  have : CompleteSpace (WeightedCutSpace w hw) := by
    have := weightedCutSpace_finiteDimensional hw
    exact FiniteDimensional.completeSpace ℝ (WeightedCutSpace w hw)
  set W : ℝ := ∑ b, w b
  have hW : 0 ≤ W := Finset.sum_nonneg fun b _ ↦ (hw b).le
  set jump : ℕ → Ω → ℝ := fun m ω ↦
    weightedL1Norm w (cubicFlatMap (M (m + 1) ω).toFun - cubicFlatMap (M m ω).toFun) ^ 2
  have hjump_nn : ∀ m ω, 0 ≤ jump m ω := fun m ω ↦ sq_nonneg _
  have hjump_meas : ∀ m, AEMeasurable (jump m) μ := fun m ↦
    ((continuous_weightedL1Norm_cubicFlatMap hw).comp_stronglyMeasurable
      (((hM.stronglyAdapted (m + 1)).mono (ℱ.le (m + 1))).prodMk
        ((hM.stronglyAdapted m).mono (ℱ.le m)))).aemeasurable
  have hjump_int : ∀ m, Integrable (jump m) μ := fun m ↦
    Integrable.of_bound (hjump_meas m).aestronglyMeasurable (W ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hjump_nn m ω)]
        exact jump_sq_le_bound (hQ m ω) (hQ (m + 1) ω))
  have hpot_int : ∀ m, Integrable (fun ω ↦ ‖M m ω - e ω‖ ^ 4) μ := fun m ↦ by
    refine Integrable.of_bound ?_ (W ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    · exact ((continuous_norm.pow 4).comp_stronglyMeasurable
        (((hM.stronglyAdapted m).mono (ℱ.le m)).sub (heMeas.mono (ℱ.le 0)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      have hsq : ‖M m ω - e ω‖ ^ 2 ≤ W := norm_sub_le_sqrt_sum_of_mem_Icc (hQ m ω) (heBin ω)
      nlinarith [sq_nonneg ‖M m ω - e ω‖]
  have hstep : ∀ m, ∫ ω, jump m ω ∂μ ≤
      108 * (∫ ω, ‖M (m + 1) ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M m ω - e ω‖ ^ 4 ∂μ) := by
    intro m
    set lin : Ω → ℝ := fun ω ↦
      4 * weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) *
        weightedInner w ((M m ω).toFun - (e ω).toFun) ((M (m + 1) ω).toFun - (M m ω).toFun)
    have hlin_int : Integrable lin μ := by
      have hcb := fun b ↦ (WeightedCutSpace.coordCLM (w := w) (hw := hw) b).continuous
      have hMm : StronglyMeasurable (M m) := (hM.stronglyAdapted m).mono (ℱ.le m)
      have hMm1 : StronglyMeasurable (M (m + 1)) := (hM.stronglyAdapted (m + 1)).mono (ℱ.le (m + 1))
      have he0 : StronglyMeasurable e := heMeas.mono (ℱ.le 0)
      have hlin_sm : StronglyMeasurable lin := by
        simp_rw [lin, weightedInner_eq]
        have hs : StronglyMeasurable fun ω ↦
            ∑ b, w b * ((M m ω).toFun b - (e ω).toFun b) *
              ((M (m + 1) ω).toFun b - (M m ω).toFun b) := by
          have hterm_sm : ∀ b : β, StronglyMeasurable fun ω ↦
              w b * (WeightedCutSpace.coordCLM b (M m ω) - WeightedCutSpace.coordCLM b (e ω)) *
                (WeightedCutSpace.coordCLM b (M (m + 1) ω) -
                  WeightedCutSpace.coordCLM b (M m ω)) := fun b ↦
            (((hcb b).comp_stronglyMeasurable hMm |>.sub
              ((hcb b).comp_stronglyMeasurable he0)).const_mul (w b)).mul
              ((hcb b).comp_stronglyMeasurable hMm1 |>.sub ((hcb b).comp_stronglyMeasurable hMm))
          let termFn : β → Ω → ℝ := fun b ω ↦
            w b * (WeightedCutSpace.coordCLM b (M m ω) - WeightedCutSpace.coordCLM b (e ω)) *
              (WeightedCutSpace.coordCLM b (M (m + 1) ω) - WeightedCutSpace.coordCLM b (M m ω))
          have h1 : StronglyMeasurable fun ω ↦ ∑ b : β, termFn b ω :=
            (funext fun ω ↦ Finset.sum_apply ω Finset.univ termFn) ▸
              Finset.stronglyMeasurable_sum Finset.univ fun b _ ↦ hterm_sm b
          exact (funext fun ω ↦ by simp only [WeightedCutSpace.coordCLM_apply] :
            (fun ω ↦ ∑ b : β, w b * (WeightedCutSpace.coordCLM b (M m ω) -
              WeightedCutSpace.coordCLM b (e ω)) *
              (WeightedCutSpace.coordCLM b (M (m + 1) ω) -
                WeightedCutSpace.coordCLM b (M m ω))) =
            fun ω ↦ ∑ b, w b * ((M m ω).toFun b - (e ω).toFun b) *
              ((M (m + 1) ω).toFun b - (M m ω).toFun b)) ▸ h1
        have hwsq : StronglyMeasurable fun ω ↦
            weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) := by
          have h : StronglyMeasurable fun ω ↦ ‖M m ω - e ω‖ ^ 2 :=
            (hMm.sub he0).norm.pow 2
          have heq : (fun ω ↦ weightedHilbertSq w ((M m ω).toFun - (e ω).toFun)) =
              fun ω ↦ ‖M m ω - e ω‖ ^ 2 :=
            funext fun ω ↦ (WeightedCutSpace.norm_sq_eq (M m ω - e ω)).symm
          exact heq ▸ h
        exact (hwsq.const_mul 4).mul hs
      refine Integrable.of_bound hlin_sm.aestronglyMeasurable (4 * W ^ 2)
        (Eventually.of_forall fun ω ↦ ?_)
      have h1 : ‖M m ω - e ω‖ ^ 2 ≤ W := norm_sub_le_sqrt_sum_of_mem_Icc (hQ m ω) (heBin ω)
      have h2 : |weightedInner w ((M m ω).toFun - (e ω).toFun)
          ((M (m + 1) ω).toFun - (M m ω).toFun)| ≤ W := by
        calc |∑ b, w b * ((M m ω).toFun b - (e ω).toFun b) *
                ((M (m + 1) ω).toFun b - (M m ω).toFun b)|
            ≤ ∑ b, |w b * ((M m ω).toFun b - (e ω).toFun b) *
                ((M (m + 1) ω).toFun b - (M m ω).toFun b)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b, w b := Finset.sum_le_sum fun b _ ↦ by
              rcases hQ m ω b with ⟨a0, a1⟩
              rcases hQ (m + 1) ω b with ⟨c0, c1⟩
              have ha : |(M m ω).toFun b - (e ω).toFun b| ≤ 1 := by
                rcases heBin ω b with eb | eb <;> rw [eb] <;>
                  exact abs_le.2 ⟨by linarith, by linarith⟩
              have hc : |(M (m + 1) ω).toFun b - (M m ω).toFun b| ≤ 1 :=
                abs_le.2 ⟨by linarith, by linarith⟩
              rw [abs_mul, abs_mul, abs_of_nonneg (hw b).le]
              exact (mul_le_of_le_one_right (mul_nonneg (hw b).le (abs_nonneg _)) hc).trans
                (mul_le_of_le_one_right (hw b).le ha)
      rw [Real.norm_eq_abs]
      dsimp only [lin]
      have hsq_eq : weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) = ‖M m ω - e ω‖ ^ 2 :=
        (WeightedCutSpace.norm_sq_eq (M m ω - e ω)).symm
      rw [hsq_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul h1 h2 (abs_nonneg _) hW
      linarith
    have hpt : ∀ ω, jump m ω ≤ 108 * (‖M (m + 1) ω - e ω‖ ^ 4 - ‖M m ω - e ω‖ ^ 4 - lin ω) :=
      fun ω ↦ by
        simpa only [jump, lin, WeightedCutSpace.norm_pow_four_eq] using
          cubicFlatMap_sq_weightedL1Norm_le (fun b ↦ (hw b).le) (hQ m ω) (hQ (m + 1) ω) (heBin ω)
    have hint := integral_mono (hjump_int m)
      (Integrable.const_mul (Integrable.sub (Integrable.sub (hpot_int (m + 1)) (hpot_int m))
        hlin_int) 108) hpt
    have hlin0 : ∫ ω, lin ω ∂μ = 0 := by
      have : lin = fun ω ↦ 4 * (weightedHilbertSq w ((M m ω).toFun - (e ω).toFun) *
          weightedInner w ((M m ω).toFun - (e ω).toFun) ((M (m + 1) ω).toFun - (M m ω).toFun)) :=
        funext fun ω ↦ mul_assoc _ _ _
      rw [this, integral_const_mul,
        integral_martingale_linear_term_eq_zero hM hQ heMeas heBin m, mul_zero]
    rw [integral_const_mul] at hint
    change ∫ ω, jump m ω ∂μ ≤ 108 * ∫ ω,
      ((‖M (m + 1) ω - e ω‖ ^ 4 - ‖M m ω - e ω‖ ^ 4) - lin ω) ∂μ at hint
    have hint_sub : ∫ ω, ((‖M (m + 1) ω - e ω‖ ^ 4 - ‖M m ω - e ω‖ ^ 4) - lin ω) ∂μ =
        ∫ ω, ‖M (m + 1) ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M m ω - e ω‖ ^ 4 ∂μ - ∫ ω, lin ω ∂μ := by
      have h1 := integral_sub ((hpot_int (m + 1)).sub (hpot_int m)) hlin_int
      have h2 := integral_sub (hpot_int (m + 1)) (hpot_int m)
      simpa only [Pi.sub_apply] using h1.trans (congrArg (· - ∫ ω, lin ω ∂μ) h2)
    rw [hint_sub, hlin0, sub_zero] at hint
    exact hint
  have hpart : ∀ L : ℕ, ∑ m ∈ Finset.range L, ∫ ω, jump m ω ∂μ ≤
      108 * (∫ ω, ‖M L ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ) := by
    intro L
    calc ∑ m ∈ Finset.range L, ∫ ω, jump m ω ∂μ
        ≤ ∑ m ∈ Finset.range L,
            108 * (∫ ω, ‖M (m + 1) ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M m ω - e ω‖ ^ 4 ∂μ) :=
          Finset.sum_le_sum fun m _ ↦ hstep m
      _ = 108 * ∑ m ∈ Finset.range L,
            (∫ ω, ‖M (m + 1) ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M m ω - e ω‖ ^ 4 ∂μ) :=
          (Finset.mul_sum _ _ _).symm
      _ = 108 * (∫ ω, ‖M L ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ) := by
          rw [Finset.sum_range_sub (fun m ↦ ∫ ω, ‖M m ω - e ω‖ ^ 4 ∂μ) L]
  have htend_pot : Tendsto (fun L ↦ ∫ ω, ‖M L ω - e ω‖ ^ 4 ∂μ) atTop
      (𝓝 (∫ ω, ‖MInf ω - e ω‖ ^ 4 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ W ^ 2)
      (fun L ↦ (hpot_int L).aestronglyMeasurable) (integrable_const (W ^ 2))
      (fun L ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
      have hsq : ‖M L ω - e ω‖ ^ 2 ≤ W := norm_sub_le_sqrt_sum_of_mem_Icc (hQ L ω) (heBin ω)
      nlinarith [sq_nonneg ‖M L ω - e ω‖]
    · exact hlim.mono fun ω hω ↦ ((hω.sub tendsto_const_nhds).norm).pow 4
  have hsum_int : Summable (fun m ↦ ∫ ω, jump m ω ∂μ) := by
    refine summable_of_sum_range_le (fun m ↦ integral_nonneg (hjump_nn m)) (c := 108 * W ^ 2)
      fun L ↦ ?_
    refine (hpart L).trans ?_
    have h0_nn : 0 ≤ ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ :=
      integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) 4
    have hL_le : ∫ ω, ‖M L ω - e ω‖ ^ 4 ∂μ ≤ W ^ 2 := by
      calc ∫ ω, ‖M L ω - e ω‖ ^ 4 ∂μ
          ≤ ∫ _ : Ω, W ^ 2 ∂μ := integral_mono (hpot_int L) (integrable_const _) fun ω ↦ by
            have hsq : ‖M L ω - e ω‖ ^ 2 ≤ W := norm_sub_le_sqrt_sum_of_mem_Icc (hQ L ω) (heBin ω)
            nlinarith [sq_nonneg ‖M L ω - e ω‖]
        _ = W ^ 2 := by simp
    linarith
  have htsum_le : ∑' m, ∫ ω, jump m ω ∂μ ≤
      108 * (∫ ω, ‖MInf ω - e ω‖ ^ 4 ∂μ - ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ) :=
    le_of_tendsto_of_tendsto hsum_int.hasSum.tendsto_sum_nat
      ((htend_pot.sub tendsto_const_nhds).const_mul 108) (Eventually.of_forall hpart)
  have hint_norm : Summable (fun m ↦ ∫ ω, ‖jump m ω‖ ∂μ) :=
    hsum_int.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hjump_nn m ω)])
  have htsum_int : Integrable (fun ω ↦ ∑' m, jump m ω) μ := by
    refine ⟨(AEMeasurable.tsum hjump_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ tsum_nonneg fun m ↦ hjump_nn m ω)]
    have hle : ∀ ω, ENNReal.ofReal (∑' m, jump m ω) ≤ ∑' m, ENNReal.ofReal (jump m ω) := by
      intro ω
      by_cases hs : Summable fun m ↦ jump m ω
      · rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hjump_nn m ω) hs]
      · simp [tsum_eq_zero_of_not_summable hs]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_tsum fun m ↦ (hjump_meas m).ennreal_ofReal]
    have hterm : ∀ m, ∫⁻ ω, ENNReal.ofReal (jump m ω) ∂μ = ENNReal.ofReal (∫ ω, jump m ω ∂μ) :=
      fun m ↦ (ofReal_integral_eq_lintegral_ofReal (hjump_int m)
        (Eventually.of_forall (hjump_nn m))).symm
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg (hjump_nn m)) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hswap : ∫ ω, ∑' m, jump m ω ∂μ = ∑' m, ∫ ω, jump m ω ∂μ :=
    (integral_tsum_of_summable_integral_norm hjump_int hint_norm).symm
  refine ⟨htsum_int, hswap.le.trans htsum_le, ?_⟩
  have h0_nn : 0 ≤ ∫ ω, ‖M 0 ω - e ω‖ ^ 4 ∂μ := integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) 4
  linarith

end

end Papers.openai_math_332_metric_markov_cotype
