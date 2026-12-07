module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damilola Fasiku, Wentao Tang, "A
   Decomposition-Based Data-Driven Branch-and-Bound Approach for Black-Box Global Optimization",
   arXiv:2610.20539, https://arxiv.org/abs/2610.20539. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2610_20539.Defs
public import Papers.arxiv_2610_20539.DomainRefinement
public import Papers.arxiv_2610_20539.LowerBounding
public import Papers.arxiv_2610_20539.ProbabilisticValidity
public import Papers.arxiv_2610_20539.ResidualBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Benchmark Examples and Joint Non-Vacuity Witnesses

Formalizes the Section 3.1 three-block illustrative example, the four CUTEst scalable benchmark
problems (`ARWHEAD`, `LIARWHD`, `NONDIA`, `EG2`), the Section 5.2 NLME--ODE and kinetic ODE
parameter-estimation structures, and concrete non-degenerate joint non-vacuity witnesses for
`arXiv:2610.20539` under standard Lean axioms.

## Main declarations

* `threeBlockExample`, `threeBlockExample_eval`, `threeBlockExample_totalDim`: Section 3.1
  three-block decomposition reducing branching dimension from 8 to 2.
* `arwheadObj`, `arwheadBlock_convexOn`, `liarwhdObj`, `liarwhdObj_min_at_ones`, `nondiaObj`,
  `nondiaObj_min_at_ones`, `eg2Obj`: CUTEst scalable star-decomposed benchmarks.
* `nlmeCompartmentSol`, `hasDerivAt_nlmeCompartmentSol_fst`, `hasDerivAt_nlmeCompartmentSol_snd`,
  `nlmeObj`: exact two-compartment NLME--ODE solution and 12-dimensional objective.
* `kineticOdeRHS`, `kineticObj`, `kineticObj_totalDim`: 18-dimensional kinetic ODE objective.
* `witness_sample_gradient_bound`, `witness_sampled_residual_bound`,
  `witness_reduced_lb_validity`, `witness_geomAccepted`,
  `witness_probabilistic_formulation_two_validity`: concrete non-degenerate joint non-vacuity
  witnesses.

## Source correspondence

* `main.tex` (`arXiv:2610.20539`):
  Section 3.1, Section 5.1,
  Appendix C (Table 2),
  Section 5.2.1, Section 5.2.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20539

/-! ### 1. Three-Block Illustrative Example -/

section ThreeBlockExample

/-- Three-block partially separable objective
`f(x) = f_1(x_1, x_2, s_1) + f_2(s_1, x_3, s_2) + f_3(s_2, x_4, x_5, x_6)` reducing the
branching dimension from `8` to `2`. -/
@[expose] def threeBlockExample
    (f1 : ℝ → ℝ → ℝ → ℝ) (f2 : ℝ → ℝ → ℝ → ℝ) (f3 : ℝ → ℝ → ℝ → ℝ → ℝ) :
    PartiallySeparableObj 2 3 where
  dsk | 0 => 1 | 1 => 2 | 2 => 1
  couplingIdx
    | 0 => ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    | 1 => Function.Embedding.refl (Fin 2)
    | 2 => ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  dk | 0 => 2 | 1 => 1 | 2 => 3
  blockFun
    | 0 => fun z ↦ f1 (z (Sum.inr 0)) (z (Sum.inr 1)) (z (Sum.inl 0))
    | 1 => fun z ↦ f2 (z (Sum.inl 0)) (z (Sum.inr 0)) (z (Sum.inl 1))
    | 2 => fun z ↦ f3 (z (Sum.inl 0)) (z (Sum.inr 0)) (z (Sum.inr 1)) (z (Sum.inr 2))

/-- Exact evaluation formula for the three-block illustrative example. -/
theorem threeBlockExample_eval
    (f1 : ℝ → ℝ → ℝ → ℝ) (f2 : ℝ → ℝ → ℝ → ℝ) (f3 : ℝ → ℝ → ℝ → ℝ → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (x0 : EuclideanSpace ℝ (Fin 2))
    (x1 : EuclideanSpace ℝ (Fin 1)) (x2 : EuclideanSpace ℝ (Fin 3)) :
    (threeBlockExample f1 f2 f3).eval s (fun k ↦ match k with | 0 => x0 | 1 => x1 | 2 => x2) =
      f1 (x0 0) (x0 1) (s 0) + f2 (s 0) (x1 0) (s 1) + f3 (s 1) (x2 0) (x2 1) (x2 2) := by
  rw [PartiallySeparableObj.eval_def, Fin.sum_univ_three]
  simp only [threeBlockExample, PartiallySeparableObj.couplingProj_apply, pairSum_inl,
    pairSum_inr, Function.Embedding.refl_apply]; rfl

/-- Total decision-variable dimension `2 + (2 + 1 + 3) = 8` of the three-block example. -/
theorem threeBlockExample_totalDim
    (f1 : ℝ → ℝ → ℝ → ℝ) (f2 : ℝ → ℝ → ℝ → ℝ) (f3 : ℝ → ℝ → ℝ → ℝ → ℝ) :
    2 + ∑ k : Fin 3, (threeBlockExample f1 f2 f3).dk k = 8 := by rw [Fin.sum_univ_three]; rfl

end ThreeBlockExample

/-! ### 2. CUTEst Scalable Star-Decomposed Benchmarks -/

section CUTEstBenchmarks

private theorem sq_convex_comb {u₁ u₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u₁ + b * u₂) ^ 2 ≤ a * u₁ ^ 2 + b * u₂ ^ 2 := by
  have hid : a * u₁ ^ 2 + b * u₂ ^ 2 - (a * u₁ + b * u₂) ^ 2 = a * b * (u₁ - u₂) ^ 2 := by
    linear_combination -(a * u₁ ^ 2 + b * u₂ ^ 2) * hab
  nlinarith [mul_nonneg ha hb, sq_nonneg (u₁ - u₂)]

/-- Block component `(x_i^2 + x_n^2)^2 - 4 x_i + 3` of the `ARWHEAD` benchmark. -/
def arwheadBlock (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  ((z (Sum.inr 0)) ^ 2 + (z (Sum.inl 0)) ^ 2) ^ 2 - 4 * z (Sum.inr 0) + 3
theorem arwheadBlock_def : arwheadBlock = fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
    ((z (Sum.inr 0)) ^ 2 + (z (Sum.inl 0)) ^ 2) ^ 2 - 4 * z (Sum.inr 0) + 3 := by rfl
@[simp] theorem arwheadBlock_apply (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : arwheadBlock z =
    ((z (Sum.inr 0)) ^ 2 + (z (Sum.inl 0)) ^ 2) ^ 2 - 4 * z (Sum.inr 0) + 3 := by rfl

/-- `ARWHEAD` benchmark with `n = K + 1`, coupling `s = x_n`, and `K` private blocks `x_i`. -/
@[expose] def arwheadObj (K : ℕ) : PartiallySeparableObj 1 K where
  dsk := fun _ ↦ 1; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 1)
  dk := fun _ ↦ 1; blockFun := fun _ ↦ arwheadBlock

/-- Exact evaluation formula for `ARWHEAD`. -/
theorem arwheadObj_eval (K : ℕ) (s : EuclideanSpace ℝ (Fin 1))
    (x : Fin K → EuclideanSpace ℝ (Fin 1)) :
    (arwheadObj K).eval s x = ∑ k : Fin K, (((x k 0) ^ 2 + (s 0) ^ 2) ^ 2 - 4 * x k 0 + 3) := by
  rw [PartiallySeparableObj.eval_def (arwheadObj K) s x]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [arwheadObj, arwheadBlock_apply]

/-- Convexity of each `ARWHEAD` block component on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem arwheadBlock_convexOn : ConvexOn ℝ Set.univ arwheadBlock := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, arwheadBlock_apply, PiLp.add_apply, PiLp.smul_apply]
  set u₁ := z₁ (Sum.inr 0); set v₁ := z₁ (Sum.inl 0)
  set u₂ := z₂ (Sum.inr 0); set v₂ := z₂ (Sum.inl 0)
  set r₁ := u₁ ^ 2 + v₁ ^ 2; set r₂ := u₂ ^ 2 + v₂ ^ 2
  set rm := (a * u₁ + b * u₂) ^ 2 + (a * v₁ + b * v₂) ^ 2
  have hrm_le : rm ≤ a * r₁ + b * r₂ := by
    have := sq_convex_comb (u₁ := u₁) (u₂ := u₂) ha hb hab
    have := sq_convex_comb (u₁ := v₁) (u₂ := v₂) ha hb hab; dsimp [rm, r₁, r₂]; linarith
  have hsq_mono : rm ^ 2 ≤ (a * r₁ + b * r₂) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ rm by positivity, hrm_le]
  have hsq_conv := sq_convex_comb (u₁ := r₁) (u₂ := r₂) ha hb hab
  have hlin : -4 * (a * u₁ + b * u₂) + 3 = a * (-4 * u₁ + 3) + b * (-4 * u₂ + 3) := by
    rw [show -4 * (a * u₁ + b * u₂) + 3 = -4 * (a * u₁ + b * u₂) + 3 * (a + b) by
      rw [hab, mul_one]]; ring
  linarith [hsq_mono, hsq_conv, hlin]

/-- Global convexity of the full `ARWHEAD` objective in `(s, x)`. -/
theorem arwheadObj_convex (K : ℕ) (s₁ s₂ : EuclideanSpace ℝ (Fin 1))
    (x₁ x₂ : Fin K → EuclideanSpace ℝ (Fin 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (arwheadObj K).eval (a • s₁ + b • s₂) (fun k ↦ a • x₁ k + b • x₂ k) ≤
      a * (arwheadObj K).eval s₁ x₁ + b * (arwheadObj K).eval s₂ x₂ := by
  rw [arwheadObj_eval, arwheadObj_eval, arwheadObj_eval, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa [arwheadBlock_apply, smul_eq_mul] using arwheadBlock_convexOn.2
      (Set.mem_univ (pairSum s₁ (x₁ k))) (Set.mem_univ (pairSum s₂ (x₂ k))) ha hb hab

/-- `LIARWHD` benchmark with `n = K + 1`, coupling `s = x_1`, and private variables `x_i`. -/
@[expose] def liarwhdObj (K : ℕ) : PartiallySeparableObj 1 K where
  dsk := fun _ ↦ 1; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 1); dk := fun _ ↦ 1
  blockFun k z := (if k.val = 0 then
      4 * ((z (Sum.inl 0)) ^ 2 - z (Sum.inl 0)) ^ 2 + (z (Sum.inl 0) - 1) ^ 2 else 0) +
    4 * ((z (Sum.inr 0)) ^ 2 - z (Sum.inl 0)) ^ 2 + (z (Sum.inr 0) - 1) ^ 2

/-- Exact match between `liarwhdObj K` and `4 ∑ (x_i^2 - x_1)^2 + ∑ (x_i - 1)^2` for `0 < K`. -/
theorem liarwhdObj_eval (K : ℕ) [NeZero K] (s : EuclideanSpace ℝ (Fin 1))
    (x : Fin K → EuclideanSpace ℝ (Fin 1)) :
    let v : Fin (K + 1) → ℝ := Fin.cons (s 0) (fun k ↦ x k 0)
    (liarwhdObj K).eval s x =
      4 * (∑ i : Fin (K + 1), (v i ^ 2 - v 0) ^ 2) + ∑ i : Fin (K + 1), (v i - 1) ^ 2 := by
  intro v; rw [PartiallySeparableObj.eval_def (liarwhdObj K) s x]
  have hzero : ∀ k : Fin K, k.val = 0 ↔ k = 0 := fun k ↦ by rw [Fin.ext_iff, Fin.val_zero]
  have hsum_k : (∑ k : Fin K, (liarwhdObj K).blockFun k
        (pairSum ((liarwhdObj K).couplingProj k s) (x k))) =
      4 * ((s 0 ^ 2 - s 0) ^ 2 + ∑ k : Fin K, ((x k 0) ^ 2 - s 0) ^ 2) +
        ((s 0 - 1) ^ 2 + ∑ k : Fin K, (x k 0 - 1) ^ 2) := by
    simp only [liarwhdObj, PartiallySeparableObj.couplingProj_apply, pairSum_inl, pairSum_inr,
      Function.Embedding.refl_apply, hzero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]; ring
  rw [hsum_k, Fin.sum_univ_succ, Fin.sum_univ_succ]; simp [v]

/-- Global nonnegativity of `LIARWHD` and attainment of `0` at the all-ones vector. -/
theorem liarwhdObj_min_at_ones (K : ℕ) :
    (∀ s (x : Fin K → EuclideanSpace ℝ (Fin 1)), 0 ≤ (liarwhdObj K).eval s x) ∧
      (liarwhdObj K).eval (WithLp.toLp 2 (fun _ ↦ 1)) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
  refine ⟨fun s x ↦ ?_, ?_⟩
  · rw [PartiallySeparableObj.eval_def (liarwhdObj K) s x]
    exact Finset.sum_nonneg fun k _ ↦ by dsimp [liarwhdObj]; split_ifs <;> positivity
  · rw [PartiallySeparableObj.eval_def (liarwhdObj K) _ _]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [liarwhdObj, PartiallySeparableObj.couplingProj_apply, pairSum_inl, pairSum_inr]
      split_ifs <;> norm_num

/-- `NONDIA` benchmark with `n = K + 1`, coupling `s = x_1`, and private variables `x_i`. -/
@[expose] def nondiaObj (K : ℕ) : PartiallySeparableObj 1 K where
  dsk := fun _ ↦ 1; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 1); dk := fun _ ↦ 1
  blockFun _ z := 100 * (z (Sum.inl 0) - (z (Sum.inr 0)) ^ 2) ^ 2 + (1 - z (Sum.inr 0)) ^ 2

/-- Exact evaluation formula for `NONDIA`. -/
theorem nondiaObj_eval (K : ℕ) (s : EuclideanSpace ℝ (Fin 1))
    (x : Fin K → EuclideanSpace ℝ (Fin 1)) :
    (nondiaObj K).eval s x = ∑ k : Fin K, (100 * (s 0 - (x k 0) ^ 2) ^ 2 + (1 - x k 0) ^ 2) := by
  rw [PartiallySeparableObj.eval_def (nondiaObj K) s x]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [nondiaObj]

/-- Global nonnegativity of `NONDIA` and attainment of `0` at the all-ones vector. -/
theorem nondiaObj_min_at_ones (K : ℕ) :
    (∀ s (x : Fin K → EuclideanSpace ℝ (Fin 1)), 0 ≤ (nondiaObj K).eval s x) ∧
      (nondiaObj K).eval (WithLp.toLp 2 (fun _ ↦ 1)) (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
  refine ⟨fun s x ↦ ?_, ?_⟩
  · rw [nondiaObj_eval]; exact Finset.sum_nonneg fun k _ ↦ by positivity
  · rw [PartiallySeparableObj.eval_def (nondiaObj K) _ _]
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [nondiaObj, PartiallySeparableObj.couplingProj_apply, pairSum_inl, pairSum_inr]
      norm_num

/-- `EG2` benchmark with `n = K + 1 ≥ 2`, coupling `s = x_1`, and private variables `x_i`. -/
@[expose] def eg2Obj (K : ℕ) : PartiallySeparableObj 1 K where
  dsk := fun _ ↦ 1; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 1); dk := fun _ ↦ 1
  blockFun k z :=
    (if k.val = 0 then Real.sin (z (Sum.inl 0) + (z (Sum.inl 0)) ^ 2 - 1) else 0) +
      (if k.val + 1 = K then (1 / 2 : ℝ) * Real.sin ((z (Sum.inr 0)) ^ 2)
       else Real.sin (z (Sum.inl 0) + (z (Sum.inr 0)) ^ 2 - 1))

/-- Exact match between `eg2Obj K` and `∑_{i=1}^{n-1} sin(x_1 + x_i^2 - 1) + (1/2) sin(x_n^2)`
for `n = K + 1` with `[NeZero K]`. -/
theorem eg2Obj_eval (K : ℕ) [NeZero K] (s : EuclideanSpace ℝ (Fin 1))
    (x : Fin K → EuclideanSpace ℝ (Fin 1)) :
    let v : Fin (K + 1) → ℝ := Fin.cons (s 0) (fun k ↦ x k 0)
    (eg2Obj K).eval s x =
      (∑ i : Fin K, Real.sin (v 0 + v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ^ 2 - 1)) +
        (1 / 2 : ℝ) * Real.sin (v (Fin.last K) ^ 2) := by
  intro v; rw [PartiallySeparableObj.eval_def (eg2Obj K) s x]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K); subst hm
  have h0 : ∀ k : Fin (m + 1), k.val = 0 ↔ k = 0 := fun k ↦ by rw [Fin.ext_iff, Fin.val_zero]
  have hlast : ∀ k : Fin (m + 1), k.val = m ↔ k = Fin.last m :=
    fun k ↦ by rw [Fin.ext_iff, Fin.val_last]
  have hblock : ∀ k : Fin (m + 1),
      (eg2Obj (m + 1)).blockFun k (pairSum ((eg2Obj (m + 1)).couplingProj k s) (x k)) =
        (if k = 0 then Real.sin (s 0 + s 0 ^ 2 - 1) else 0) +
          (if k = Fin.last m then (1 / 2 : ℝ) * Real.sin ((x k 0) ^ 2)
            else Real.sin (s 0 + (x k 0) ^ 2 - 1)) := fun k ↦ by simp [eg2Obj, h0, hlast]
  simp only [hblock, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hcast : ∀ j : Fin m, (if (Fin.castSucc j : Fin (m + 1)) = Fin.last m then
      (1 / 2 : ℝ) * Real.sin ((x (Fin.castSucc j) 0) ^ 2) else
      Real.sin (s 0 + (x (Fin.castSucc j) 0) ^ 2 - 1)) =
      Real.sin (s 0 + (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ 0) ^ 2 - 1) := fun j ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last j)]; rfl
  have hvlast : v (Fin.last (m + 1)) = x (Fin.last m) 0 := by simp [v]
  have hcons : ∀ j : Fin m, v ⟨(Fin.succ j).val, Nat.lt_succ_of_lt (Fin.succ j).isLt⟩ =
      x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ 0 := fun _ ↦ rfl
  simp_rw [hcast, Fin.sum_univ_succ, hcons, hvlast]; simp [v]; ring

end CUTEstBenchmarks

/-! ### 3. ODE-Constrained Parameter-Estimation Problems -/

section ODEBenchmarks

/-- Closed-form solution `(X_1(t), X_2(t))` of the two-compartment linear subject ODE
`X_1' = φ_2 X_2 - φ_1 X_1`, `X_2' = -φ_2 X_2` with initial state `(x10, x20)`. -/
def nlmeCompartmentSol (x10 x20 φ1 φ2 t : ℝ) : ℝ × ℝ :=
  (if φ1 = φ2 then (x10 + φ2 * x20 * t) * Real.exp (-φ2 * t) else x10 * Real.exp (-φ1 * t) +
    (φ2 * x20 / (φ1 - φ2)) * (Real.exp (-φ2 * t) - Real.exp (-φ1 * t)), x20 * Real.exp (-φ2 * t))
theorem nlmeCompartmentSol_def (x10 x20 φ1 φ2 t : ℝ) : nlmeCompartmentSol x10 x20 φ1 φ2 t =
    (if φ1 = φ2 then (x10 + φ2 * x20 * t) * Real.exp (-φ2 * t) else x10 * Real.exp (-φ1 * t) +
      (φ2 * x20 / (φ1 - φ2)) * (Real.exp (-φ2 * t) - Real.exp (-φ1 * t)),
     x20 * Real.exp (-φ2 * t)) := by rfl
theorem nlmeCompartmentSol_zero (x10 x20 φ1 φ2 : ℝ) :
    nlmeCompartmentSol x10 x20 φ1 φ2 0 = (x10, x20) := by
  rw [nlmeCompartmentSol_def]; split_ifs <;> simp

private theorem hasDerivAt_neg_mul_exp (φ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-φ * τ)) (-φ * Real.exp (-φ * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-φ)).exp

/-- Exact derivative `dX_2/dt = -φ_2 X_2` for the second compartment. -/
theorem hasDerivAt_nlmeCompartmentSol_snd (x10 x20 φ1 φ2 t : ℝ) :
    HasDerivAt (fun τ ↦ (nlmeCompartmentSol x10 x20 φ1 φ2 τ).2)
      (-φ2 * (nlmeCompartmentSol x10 x20 φ1 φ2 t).2) t := by
  convert (hasDerivAt_neg_mul_exp φ2 t).const_mul x20 using 1
  · ext τ; simp [nlmeCompartmentSol_def]
  · rw [nlmeCompartmentSol_def]; dsimp; ring

/-- Exact derivative `dX_1/dt = φ_2 X_2 - φ_1 X_1` for the first compartment. -/
theorem hasDerivAt_nlmeCompartmentSol_fst (x10 x20 φ1 φ2 t : ℝ) :
    HasDerivAt (fun τ ↦ (nlmeCompartmentSol x10 x20 φ1 φ2 τ).1)
      (φ2 * (nlmeCompartmentSol x10 x20 φ1 φ2 t).2 -
        φ1 * (nlmeCompartmentSol x10 x20 φ1 φ2 t).1) t := by
  have hexp1 := hasDerivAt_neg_mul_exp φ1 t; have hexp2 := hasDerivAt_neg_mul_exp φ2 t
  by_cases hEq : φ1 = φ2
  · subst hEq
    have hlin : HasDerivAt (fun τ : ℝ ↦ x10 + φ1 * x20 * τ) (φ1 * x20) t := by
      simpa using ((hasDerivAt_id t).const_mul (φ1 * x20)).const_add x10
    convert hlin.mul hexp2 using 1
    · ext τ; simp [nlmeCompartmentSol_def]
    · simp only [nlmeCompartmentSol_def, ↓reduceIte]; ring
  · convert (hexp1.const_mul x10).add ((hexp2.sub hexp1).const_mul (φ2 * x20 / (φ1 - φ2)))
      using 1
    · ext τ; simp [nlmeCompartmentSol_def, hEq]
    · simp only [nlmeCompartmentSol_def, hEq, ↓reduceIte]
      have hne : φ1 - φ2 ≠ 0 := sub_ne_zero.mpr hEq; field_simp [hne]; ring

/-- Twelve-dimensional star-structured NLME--ODE objective (`2` coupling, `10` private). -/
@[expose] def nlmeObj (x10 x20 : Fin 10 → ℝ) (t : Fin 11 → ℝ) (y : Fin 10 → Fin 11 → ℝ)
    (σ σb : ℝ) : PartiallySeparableObj 2 10 where
  dsk := fun _ ↦ 2; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 2); dk := fun _ ↦ 1
  blockFun k z := (∑ j : Fin 11, (y k j - (nlmeCompartmentSol (x10 k) (x20 k)
    (Real.exp (z (Sum.inl 0) + z (Sum.inr 0))) (Real.exp (z (Sum.inl 1))) (t j)).1) ^ 2) +
    (σ ^ 2 / σb ^ 2) * (z (Sum.inr 0)) ^ 2

/-- Exact evaluation formula for the NLME--ODE parameter-estimation objective. -/
theorem nlmeObj_eval (x10 x20 : Fin 10 → ℝ) (t : Fin 11 → ℝ) (y : Fin 10 → Fin 11 → ℝ)
    (σ σb : ℝ) (s : EuclideanSpace ℝ (Fin 2)) (b : Fin 10 → EuclideanSpace ℝ (Fin 1)) :
    (nlmeObj x10 x20 t y σ σb).eval s b = ∑ k : Fin 10, ((∑ j : Fin 11, (y k j -
      (nlmeCompartmentSol (x10 k) (x20 k) (Real.exp (s 0 + b k 0)) (Real.exp (s 1))
        (t j)).1) ^ 2) + (σ ^ 2 / σb ^ 2) * (b k 0) ^ 2) := by
  rw [PartiallySeparableObj.eval_def (nlmeObj x10 x20 t y σ σb) s b]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [nlmeObj]

/-- NLME--ODE coupling parameter box `[log 0.1, log 2] × [log 0.05, log 1]`. -/
def nlmeCouplingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxSet ![Real.log 0.1, Real.log 0.05] ![Real.log 2, Real.log 1]
theorem nlmeCouplingBox_def : nlmeCouplingBox =
    boxSet ![Real.log 0.1, Real.log 0.05] ![Real.log 2, Real.log 1] := by rfl
/-- NLME--ODE private random-effect box `[-2, 2]`. -/
def nlmePrivateBox : Set (EuclideanSpace ℝ (Fin 1)) := boxSet (fun _ ↦ -2) (fun _ ↦ 2)
theorem nlmePrivateBox_def : nlmePrivateBox = boxSet (fun _ ↦ -2) (fun _ ↦ 2) := by rfl
theorem nlmeCouplingBox_nonempty : nlmeCouplingBox.Nonempty := by
  rw [nlmeCouplingBox_def, boxSet_nonempty_iff]; intro i
  fin_cases i <;> exact Real.log_le_log (by norm_num) (by norm_num)
theorem nlmePrivateBox_nonempty : nlmePrivateBox.Nonempty := by
  rw [nlmePrivateBox_def, boxSet_nonempty_iff]; intro _; norm_num

/-- Equilibrium constant `K_{2,T} = 46 exp(6500 / T - 18)` in the kinetic ODE system. -/
def kineticK2 (T : ℝ) : ℝ := 46 * Real.exp (6500 / T - 18)
theorem kineticK2_def (T : ℝ) : kineticK2 T = 46 * Real.exp (6500 / T - 18) := by rfl
/-- Equilibrium constant `K_{3,T} = 2 K_{2,T}` in the kinetic ODE system. -/
def kineticK3 (T : ℝ) : ℝ := 2 * kineticK2 T
theorem kineticK3_def (T : ℝ) : kineticK3 T = 2 * kineticK2 T := by rfl
/-- Temperature grid `𝒯 = {273, 280, 290, 298, 300, 310, 320, 323}` (in Kelvin). -/
def kineticTemps : Fin 8 → ℝ := ![273, 280, 290, 298, 300, 310, 320, 323]
theorem kineticTemps_def : kineticTemps = ![273, 280, 290, 298, 300, 310, 320, 323] := by rfl

/-- Right-hand side of the five-species kinetic ODE system `(x_A, x_Z, x_Y, x_D, x_B)`. -/
def kineticOdeRHS (T xO2 k4' k1 k5 k2f' k3f' : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => k1 * x 1 * x 2 - (Real.exp k2f' + Real.exp k3f') * x 0 * xO2 +
      (Real.exp k2f' / kineticK2 T) * x 3 + (Real.exp k3f' / kineticK3 T) * x 4 - k5 * x 0 ^ 2
  | 1 => -k1 * x 1 * x 2
  | 2 => -k1 * x 1 * x 2
  | 3 => Real.exp k2f' * x 0 * xO2 - (Real.exp k2f' / kineticK2 T) * x 3
  | 4 => Real.exp k3f' * x 0 * xO2 - (Real.exp k3f' / kineticK3 T + Real.exp k4') * x 4
theorem kineticOdeRHS_def (T xO2 k4' k1 k5 k2f' k3f' : ℝ) (x : Fin 5 → ℝ) :
    kineticOdeRHS T xO2 k4' k1 k5 k2f' k3f' x = ![
      k1 * x 1 * x 2 - (Real.exp k2f' + Real.exp k3f') * x 0 * xO2 +
        (Real.exp k2f' / kineticK2 T) * x 3 + (Real.exp k3f' / kineticK3 T) * x 4 - k5 * x 0 ^ 2,
      -k1 * x 1 * x 2, -k1 * x 1 * x 2,
      Real.exp k2f' * x 0 * xO2 - (Real.exp k2f' / kineticK2 T) * x 3,
      Real.exp k3f' * x 0 * xO2 - (Real.exp k3f' / kineticK3 T + Real.exp k4') * x 4] := by
  funext j; fin_cases j <;> rfl

/-- Predicted optical density `I_M = 2100 x_A + 200 (x_B + x_D)`. -/
def kineticOptDensity (xA xB xD : ℝ) : ℝ := 2100 * xA + 200 * (xB + xD)
theorem kineticOptDensity_def (xA xB xD : ℝ) :
    kineticOptDensity xA xB xD = 2100 * xA + 200 * (xB + xD) := by rfl

/-- Trajectory predicate stating that `x(·)` solves the kinetic ODE system. -/
def IsKineticOdeSol (T xO2 xZ0 xY0 k4' k1 k5 k2f' k3f' : ℝ) (x : ℝ → Fin 5 → ℝ) : Prop :=
  x 0 0 = 0 ∧ x 0 1 = xZ0 ∧ x 0 2 = xY0 ∧ x 0 3 = 0 ∧ x 0 4 = 0 ∧ ∀ t : ℝ, ∀ j : Fin 5,
    HasDerivAt (fun τ ↦ x τ j) (kineticOdeRHS T xO2 k4' k1 k5 k2f' k3f' (x t) j) t
theorem IsKineticOdeSol_def (T xO2 xZ0 xY0 k4' k1 k5 k2f' k3f' : ℝ) (x : ℝ → Fin 5 → ℝ) :
    IsKineticOdeSol T xO2 xZ0 xY0 k4' k1 k5 k2f' k3f' x = (x 0 0 = 0 ∧ x 0 1 = xZ0 ∧
      x 0 2 = xY0 ∧ x 0 3 = 0 ∧ x 0 4 = 0 ∧ ∀ t : ℝ, ∀ j : Fin 5,
        HasDerivAt (fun τ ↦ x τ j) (kineticOdeRHS T xO2 k4' k1 k5 k2f' k3f' (x t) j) t) := by rfl

/-- Eighteen-dimensional star-structured kinetic ODE parameter-estimation objective (`2` global
coupling parameters and `8 × 2 = 16` temperature-private parameters). -/
@[expose] def kineticObj (N : Fin 8 → ℕ) (t : (k : Fin 8) → Fin (N k) → ℝ)
    (measOD : (k : Fin 8) → Fin (N k) → ℝ)
    (state : Fin 8 → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 5 → ℝ) : PartiallySeparableObj 2 8 where
  dsk := fun _ ↦ 2; couplingIdx := fun _ ↦ Function.Embedding.refl (Fin 2); dk := fun _ ↦ 2
  blockFun k z := ∑ j : Fin (N k), (measOD k j - kineticOptDensity
    (state k (z (Sum.inl 0)) (z (Sum.inl 1)) (z (Sum.inr 0)) (z (Sum.inr 1)) (t k j) 0)
    (state k (z (Sum.inl 0)) (z (Sum.inl 1)) (z (Sum.inr 0)) (z (Sum.inr 1)) (t k j) 4)
    (state k (z (Sum.inl 0)) (z (Sum.inl 1)) (z (Sum.inr 0)) (z (Sum.inr 1)) (t k j) 3)) ^ 2

theorem kineticObj_eval (N : Fin 8 → ℕ) (t : (k : Fin 8) → Fin (N k) → ℝ)
    (measOD : (k : Fin 8) → Fin (N k) → ℝ)
    (state : Fin 8 → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 5 → ℝ)
    (s : EuclideanSpace ℝ (Fin 2)) (z : Fin 8 → EuclideanSpace ℝ (Fin 2)) :
    (kineticObj N t measOD state).eval s z = ∑ k : Fin 8, ∑ j : Fin (N k), (measOD k j -
      kineticOptDensity (state k (s 0) (s 1) (z k 0) (z k 1) (t k j) 0)
        (state k (s 0) (s 1) (z k 0) (z k 1) (t k j) 4)
        (state k (s 0) (s 1) (z k 0) (z k 1) (t k j) 3)) ^ 2 := by
  rw [PartiallySeparableObj.eval_def (kineticObj N t measOD state) s z]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [kineticObj]

/-- Total decision-variable dimension `2 + 8 × 2 = 18` of the kinetic problem. -/
theorem kineticObj_totalDim (N : Fin 8 → ℕ) (t : (k : Fin 8) → Fin (N k) → ℝ)
    (measOD : (k : Fin 8) → Fin (N k) → ℝ)
    (state : Fin 8 → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 5 → ℝ) :
    2 + ∑ k : Fin 8, (kineticObj N t measOD state).dk k = 18 := by simp [kineticObj]

/-- Kinetic coupling parameter box `[log 20, log 250] × [log 100, log 2500]`. -/
def kineticCouplingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxSet ![Real.log 20, Real.log 100] ![Real.log 250, Real.log 2500]
theorem kineticCouplingBox_def : kineticCouplingBox =
    boxSet ![Real.log 20, Real.log 100] ![Real.log 250, Real.log 2500] := by rfl
/-- Kinetic private parameter box `[2.303, 7.090]^2`. -/
def kineticPrivateBox : Set (EuclideanSpace ℝ (Fin 2)) := boxSet (fun _ ↦ 2.303) (fun _ ↦ 7.090)
theorem kineticPrivateBox_def : kineticPrivateBox = boxSet (fun _ ↦ 2.303) (fun _ ↦ 7.090) := by rfl
theorem kineticCouplingBox_nonempty : kineticCouplingBox.Nonempty := by
  rw [kineticCouplingBox_def, boxSet_nonempty_iff]; intro i
  fin_cases i <;> exact Real.log_le_log (by norm_num) (by norm_num)
theorem kineticPrivateBox_nonempty : kineticPrivateBox.Nonempty := by
  rw [kineticPrivateBox_def, boxSet_nonempty_iff]; intro _; norm_num

end ODEBenchmarks

/-! ### 4. Joint Non-Vacuity Witnesses for Main Theorems -/

section NonVacuityWitnesses

/-- Non-quadratic smooth test objective `f(s, x) = (1/6) s^3 + x^2`. -/
def witnessObj (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  (1 / 6 : ℝ) * (z (Sum.inl 0)) ^ 3 + (z (Sum.inr 0)) ^ 2
theorem witnessObj_def : witnessObj = fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
    (1 / 6 : ℝ) * (z (Sum.inl 0)) ^ 3 + (z (Sum.inr 0)) ^ 2 := by rfl
@[simp] theorem witnessObj_apply (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : witnessObj z =
    (1 / 6 : ℝ) * (z (Sum.inl 0)) ^ 3 + (z (Sum.inr 0)) ^ 2 := by rfl

/-- Exact gradient `∇f(s, x) = ((1/2) s^2, 2 x)` of `witnessObj`. -/
def witnessGrad (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2) (fun _ ↦ 2 * z (Sum.inr 0)))
theorem witnessGrad_def (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : witnessGrad z = WithLp.toLp 2
    (Sum.elim (fun _ ↦ (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2) (fun _ ↦ 2 * z (Sum.inr 0))) := by rfl
@[simp] theorem witnessGrad_inl (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : Fin 1) :
    witnessGrad z (Sum.inl i) = (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 := by rfl
@[simp] theorem witnessGrad_inr (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (j : Fin 1) :
    witnessGrad z (Sum.inr j) = 2 * z (Sum.inr 0) := by rfl

/-- Local `2`-Lipschitz gradient certificate for `witnessObj` on `[0, 1] × [0, 1]`. -/
theorem witnessObj_hasLipschitzGradOn :
    HasLipschitzGradOn 2 witnessObj witnessGrad (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) := by
  rw [hasLipschitzGradOn_iff]; refine ⟨by norm_num, fun z _ ↦ ?_, fun z hz y hy ↦ ?_⟩
  · have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0))
        (EuclideanSpace.proj (Sum.inl 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (Sum.inl 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inr 0))
        (EuclideanSpace.proj (Sum.inr 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (Sum.inr 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have h_inl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (1 / 6 : ℝ) * (w (Sum.inl 0)) ^ 3) (((1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2) •
          (EuclideanSpace.proj (Sum.inl 0) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ)) z := by
      convert (hp0.pow 3).const_mul (1 / 6 : ℝ) using 1; ext v; simp; ring
    have h_inr : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (w (Sum.inr 0)) ^ 2)
        ((2 * z (Sum.inr 0)) • (EuclideanSpace.proj (Sum.inr 0) :
          EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ)) z := by simpa [mul_comm] using hp1.pow 2
    refine HasFDerivAt.hasFDerivWithinAt ?_; rw [witnessObj_def]; convert h_inl.add h_inr using 1
    ext v; change ⟪witnessGrad z, v⟫ = _
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]; simp [mul_comm]
  · rw [boxProd_unitBox, mem_unitBox] at hz hy
    have hz0 := hz (Sum.inl 0); have hy0 := hy (Sum.inl 0)
    have h0_le : |(1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 - (1 / 2 : ℝ) * (y (Sum.inl 0)) ^ 2| ≤
        2 * |z (Sum.inl 0) - y (Sum.inl 0)| := by
      rw [show (1 / 2 : ℝ) * (z (Sum.inl 0)) ^ 2 - (1 / 2 : ℝ) * (y (Sum.inl 0)) ^ 2 =
          ((1 / 2 : ℝ) * (z (Sum.inl 0) + y (Sum.inl 0))) * (z (Sum.inl 0) - y (Sum.inl 0))
        by ring, abs_mul, abs_of_nonneg (by linarith [hz0.1, hy0.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hz0.2, hy0.2]) (abs_nonneg _)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsq : ∑ c : Fin 1 ⊕ Fin 1, ‖witnessGrad z c - witnessGrad y c‖ ^ 2 ≤
        ∑ c : Fin 1 ⊕ Fin 1, (2 * ‖z c - y c‖) ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one]; simp only [witnessGrad_inl, witnessGrad_inr,
        Real.norm_eq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) h0_le 2
      have hsq1 : |2 * z (Sum.inr 0) - 2 * y (Sum.inr 0)| ^ 2 =
          (2 * |z (Sum.inr 0) - y (Sum.inr 0)|) ^ 2 := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by
      rw [show ∑ c, (2 * ‖z c - y c‖) ^ 2 = 2 ^ 2 * ∑ c, ‖z c - y c‖ ^ 2 by
          simp [mul_pow]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; simp)

/-- Non-trivial separable convex quadratic underestimator `m(s, x) = (1/2) x^2`. -/
def witnessQuadModel : SeparableQuadModel (Fin 1 ⊕ Fin 1) where
  a | Sum.inl _ => 0 | Sum.inr _ => 1 / 2
  b := fun _ ↦ 0; c := 0; ha | Sum.inl _ => le_rfl | Sum.inr _ => by norm_num
theorem witnessQuadModel_def : witnessQuadModel =
    ⟨fun c ↦ match c with | Sum.inl _ => 0 | Sum.inr _ => 1 / 2, fun _ ↦ 0, 0,
      fun c ↦ match c with | Sum.inl _ => le_rfl | Sum.inr _ => by norm_num⟩ := by rfl

theorem witnessQuadModel_eval (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    witnessQuadModel.eval z = (1 / 2 : ℝ) * (z (Sum.inr 0)) ^ 2 := by
  rw [SeparableQuadModel.eval_def, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [witnessQuadModel]

theorem witnessQuadModel_hessianOpNorm_le : witnessQuadModel.hessianOpNorm ≤ 1 := by
  rw [← witnessQuadModel.opNorm_hessianCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [SeparableQuadModel.hessianCLM_apply, witnessQuadModel]; norm_num; positivity

theorem witnessQuadModel_underestimatesOn (Zfit : Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)))
    (hZfit : (Zfit : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) ⊆
      boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) :
    UnderestimatesOn witnessQuadModel.eval witnessObj Zfit := by
  rw [underestimatesOn_iff]; intro z hz
  have hz_box := hZfit hz; rw [boxProd_unitBox, mem_unitBox] at hz_box
  rw [witnessQuadModel_eval, witnessObj_apply]
  have h1 : 0 ≤ (1 / 6 : ℝ) * (z (Sum.inl 0)) ^ 3 :=
    mul_nonneg (by norm_num) (pow_nonneg (hz_box (Sum.inl 0)).1 3)
  nlinarith [sq_nonneg (z (Sum.inr 0))]

private def unitVec1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private def unitInl : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := pairSum unitVec1 0
private def unitInr : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := pairSum 0 unitVec1
private theorem norm_unitInl : ‖unitInl‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [unitInl, unitVec1]
private theorem norm_unitInr : ‖unitInr‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [unitInr, unitVec1]
private def stepInl (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  if zi (Sum.inl 0) ≤ 1 / 2 then zi + (1 / 2 : ℝ) • unitInl else zi - (1 / 2 : ℝ) • unitInl
private def stepInr (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  if zi (Sum.inr 0) ≤ 1 / 2 then zi + (1 / 2 : ℝ) • unitInr else zi - (1 / 2 : ℝ) • unitInr

/-- Orthogonal spanning neighbor selector inside `[0, 1] × [0, 1]` at every point `zi`. -/
def witnessNeighbors (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := {stepInl zi, stepInr zi}
private theorem witnessNeighbors_def (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    witnessNeighbors zi = {stepInl zi, stepInr zi} := by rfl
theorem witnessNeighbors_nonempty (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (witnessNeighbors zi).Nonempty := ⟨stepInl zi, by simp [witnessNeighbors]⟩

theorem witnessNeighbors_mem {zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hzi : zi ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) :
    ∀ zj ∈ witnessNeighbors zi, zj ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)) ∧ zj ≠ zi := by
  rw [boxProd_unitBox, mem_unitBox] at hzi; intro zj hzj
  simp only [witnessNeighbors_def, Finset.mem_insert, Finset.mem_singleton] at hzj
  rcases hzj with rfl | rfl <;> refine ⟨?_, fun heq ↦ ?_⟩
  · rw [boxProd_unitBox, mem_unitBox]; rintro (i | j) <;> [fin_cases i; fin_cases j]
    · dsimp [stepInl, unitInl, unitVec1]; split_ifs <;> simp only [PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, pairSum_inl, smul_eq_mul, mul_one, mem_Icc] <;>
        exact ⟨by linarith [(hzi (Sum.inl 0)).1], by linarith [(hzi (Sum.inl 0)).2]⟩
    · dsimp [stepInl, unitInl, unitVec1]; split_ifs <;>
        simp [(hzi (Sum.inr 0)).1, (hzi (Sum.inr 0)).2]
  · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0)) heq
    dsimp [stepInl, unitInl, unitVec1] at h0; split_ifs at h0 <;> simp at h0
  · rw [boxProd_unitBox, mem_unitBox]; rintro (i | j) <;> [fin_cases i; fin_cases j]
    · dsimp [stepInr, unitInr, unitVec1]; split_ifs <;>
        simp [(hzi (Sum.inl 0)).1, (hzi (Sum.inl 0)).2]
    · dsimp [stepInr, unitInr, unitVec1]; split_ifs <;> simp only [PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, pairSum_inr, smul_eq_mul, mul_one, mem_Icc] <;>
        exact ⟨by linarith [(hzi (Sum.inr 0)).1], by linarith [(hzi (Sum.inr 0)).2]⟩
  · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inr 0)) heq
    dsimp [stepInr, unitInr, unitVec1] at h0; split_ifs at h0 <;> simp at h0

private theorem neighborDir_half_step {u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (c : ℝ) :
    neighborDir v (if c ≤ 1 / 2 then v + (1 / 2 : ℝ) • u else v - (1 / 2 : ℝ) • u) = u ∨
    neighborDir v (if c ≤ 1 / 2 then v + (1 / 2 : ℝ) • u else v - (1 / 2 : ℝ) • u) = -u := by
  rw [neighborDir_def]; split_ifs
  · left; rw [show v + (1 / 2 : ℝ) • u - v = (1 / 2 : ℝ) • u by abel, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu, mul_one, smul_smul]; norm_num
  · right; rw [show v - (1 / 2 : ℝ) • u - v = (-1 / 2 : ℝ) • u by simp [neg_div], norm_smul,
      Real.norm_of_nonpos (by norm_num), hu, mul_one, smul_smul]; norm_num

theorem witnessNeighbors_spanning (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    NeighborSpanning zi (witnessNeighbors zi) := by
  rw [neighborSpanning_def, eq_top_iff]; intro v _
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
    Submodule.span ℝ ((fun zj ↦ neighborDir zi zj) '' (witnessNeighbors zi : Set _))
  have hinl : unitInl ∈ S := by
    have hm : neighborDir zi (stepInl zi) ∈ S :=
      Submodule.subset_span (Set.mem_image_of_mem _ (by simp [witnessNeighbors]))
    rcases neighborDir_half_step norm_unitInl zi (zi (Sum.inl 0)) with h | h <;>
      [exact h ▸ hm; exact neg_neg unitInl ▸ S.neg_mem (h ▸ hm)]
  have hinr : unitInr ∈ S := by
    have hm : neighborDir zi (stepInr zi) ∈ S :=
      Submodule.subset_span (Set.mem_image_of_mem _ (by simp [witnessNeighbors]))
    rcases neighborDir_half_step norm_unitInr zi (zi (Sum.inr 0)) with h | h <;>
      [exact h ▸ hm; exact neg_neg unitInr ▸ S.neg_mem (h ▸ hm)]
  rw [show v = (v (Sum.inl 0)) • unitInl + (v (Sum.inr 0)) • unitInr by
    ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [unitInl, unitInr, unitVec1]]
  exact S.add_mem (S.smul_mem _ hinl) (S.smul_mem _ hinr)

/-- Pointwise directional amplification bound `κ_i ≤ √2 ≤ 2` for `witnessNeighbors`. -/
theorem dirAmplification_witnessNeighbors_le (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    dirAmplification zi (witnessNeighbors zi) ≤ 2 := by
  have hN := witnessNeighbors_nonempty zi
  have hα : 1 / Real.sqrt 2 ≤ dirAlignment zi (witnessNeighbors zi) := by
    rw [dirAlignment_def, dite_eq_left_of_eq_true (eq_true hN)]
    refine le_csInf ⟨_, ⟨unitInl, by simp [norm_unitInl], rfl⟩⟩ ?_; rintro _ ⟨v, hv, rfl⟩
    have hsq : (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (by simpa using hv : ‖v‖ = 1)
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h
      simpa using h
    have hinl_eq : |⟪v, neighborDir zi (stepInl zi)⟫| = |v (Sum.inl 0)| := by
      have hi : ⟪v, unitInl⟫ = v (Sum.inl 0) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [unitInl, unitVec1]
      dsimp only [stepInl]; rcases neighborDir_half_step norm_unitInl zi (zi (Sum.inl 0))
        with h | h <;> rw [h] <;> simp [hi]
    have hinr_eq : |⟪v, neighborDir zi (stepInr zi)⟫| = |v (Sum.inr 0)| := by
      have hi : ⟪v, unitInr⟫ = v (Sum.inr 0) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
        simp [unitInr, unitVec1]
      dsimp only [stepInr]; rcases neighborDir_half_step norm_unitInr zi (zi (Sum.inr 0))
        with h | h <;> rw [h] <;> simp [hi]
    have half_sq_le : ∀ a : ℝ, 1 / 2 ≤ a ^ 2 → 1 / Real.sqrt 2 ≤ |a| := fun a ha ↦
      le_of_sq_le_sq (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs]; exact ha)
        (abs_nonneg a)
    rcases le_or_gt (1 / 2 : ℝ) ((v (Sum.inl 0)) ^ 2) with h1 | h1
    · exact (half_sq_le _ h1).trans (hinl_eq.symm.trans_le
        (Finset.le_sup' (fun zj ↦ |⟪v, neighborDir zi zj⟫|) (by simp [witnessNeighbors])))
    · exact (half_sq_le _ (by linarith)).trans (hinr_eq.symm.trans_le
        (Finset.le_sup' (fun zj ↦ |⟪v, neighborDir zi zj⟫|) (by simp [witnessNeighbors])))
  rw [dirAmplification_def]
  exact (by simpa using inv_anti₀ (by positivity) hα :
    (dirAlignment zi (witnessNeighbors zi))⁻¹ ≤ Real.sqrt 2).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- Explicit 3-point fitting grid `{0, 1/2, 1}` on `[0, 1]`. -/
def witnessGrid1 : Finset (EuclideanSpace ℝ (Fin 1)) := {0, (1 / 2 : ℝ) • unitVec1, unitVec1}
theorem witnessGrid1_def : witnessGrid1 = {0, (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ 1),
    WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)} := by rfl
theorem witnessGrid1_nonempty : witnessGrid1.Nonempty := ⟨0, by simp [witnessGrid1]⟩
theorem witnessGrid1_subset_unitBox :
    (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) ⊆ unitBox (Fin 1) := by
  intro s hs; rw [mem_unitBox]; intro i; fin_cases i
  simp only [witnessGrid1_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl; exacts [by simp, by simp; norm_num, by simp]

/-- Exact fill distance `h_X = 1 / 4` of the 3-point grid `{0, 1/2, 1}` in `[0, 1]`. -/
theorem fillDistance_witnessGrid1 :
    Metric.fillDistance (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) (unitBox (Fin 1)) =
      1 / 4 := by
  have hdist_pt : ∀ x c : EuclideanSpace ℝ (Fin 1), dist x c = |x 0 - c 0| := fun x c ↦ by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply,
      Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  refine le_antisymm ?_ ?_
  · refine (Metric.fillDistance_le_iff (unitBox_nonempty (Fin 1)) isBounded_unitBox).mpr
      fun x hx ↦ ?_
    rw [mem_unitBox] at hx; have hx0 := hx 0
    rcases le_total (x 0) (1 / 4 : ℝ) with h1 | h1
    · refine (Metric.infDist_le_dist_of_mem (by simp [witnessGrid1] :
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ (witnessGrid1 : Set _))).trans ?_
      rw [hdist_pt, PiLp.zero_apply, sub_zero, abs_of_nonneg hx0.1]; exact h1
    · rcases le_total (x 0) (3 / 4 : ℝ) with h2 | h2
      · refine (Metric.infDist_le_dist_of_mem (by simp [witnessGrid1] :
          (1 / 2 : ℝ) • unitVec1 ∈ (witnessGrid1 : Set _))).trans ?_
        rw [hdist_pt, PiLp.smul_apply, smul_eq_mul]; dsimp [unitVec1]
        rw [mul_one, abs_sub_le_iff]; constructor <;> linarith
      · refine (Metric.infDist_le_dist_of_mem (by simp [witnessGrid1] :
          unitVec1 ∈ (witnessGrid1 : Set _))).trans ?_
        rw [hdist_pt]; dsimp [unitVec1]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hx0.2])]; linarith
  · let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • unitVec1
    have hx₀_mem : x₀ ∈ unitBox (Fin 1) := by
      rw [mem_unitBox]; intro i; fin_cases i; dsimp [x₀, unitVec1]; norm_num
    refine le_trans ?_ (Metric.le_fillDistance_of_mem isBounded_unitBox hx₀_mem)
    refine (Metric.le_infDist witnessGrid1_nonempty).mpr fun y hy ↦ ?_
    rw [hdist_pt]; simp only [x₀, unitVec1, PiLp.smul_apply, smul_eq_mul, mul_one]
    simp only [witnessGrid1_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl <;> simp <;> norm_num

private theorem prodFinset_witnessGrid1_subset :
    ((prodFinset witnessGrid1 witnessGrid1 : Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) : Set _) ⊆
      boxProd (unitBox (Fin 1)) (unitBox (Fin 1)) := fun z hz ↦ by
  rw [coe_prodFinset, mem_boxProd] at hz
  exact mem_boxProd.mpr ⟨witnessGrid1_subset_unitBox hz.1, witnessGrid1_subset_unitBox hz.2⟩

/-- Joint non-vacuity witness for `sample_gradient_bound`. -/
theorem witness_sample_gradient_bound :
    let Zfit := prodFinset witnessGrid1 witnessGrid1
    let g_e := fun z ↦ witnessGrad z - witnessQuadModel.grad z
    ∀ zi ∈ Zfit, ‖g_e zi‖ ≤ maxDirAmplification Zfit witnessNeighbors *
        (rawResidualSlope (residual witnessObj witnessQuadModel.eval) Zfit witnessNeighbors +
          ((2 + witnessQuadModel.hessianOpNorm) / 2) * maxNeighborDist Zfit witnessNeighbors) := by
  intro Zfit g_e zi hzi
  exact sample_gradient_bound (convex_boxProd convex_unitBox convex_unitBox)
    (residual_hasLipschitzGradOn witnessObj_hasLipschitzGradOn witnessQuadModel)
    prodFinset_witnessGrid1_subset (fun z _ ↦ witnessNeighbors_nonempty z)
    (fun z hz zj hzj ↦ witnessNeighbors_mem (prodFinset_witnessGrid1_subset hz) zj hzj)
    (fun z _ ↦ witnessNeighbors_spanning z) hzi

/-- Joint non-vacuity witness for the global residual bound (`sampled_residual_bound`). -/
theorem witness_sampled_residual_bound :
    let Z := boxProd (unitBox (Fin 1)) (unitBox (Fin 1))
    let Zfit := prodFinset witnessGrid1 witnessGrid1
    let H := 2 + witnessQuadModel.hessianOpNorm
    ∀ z ∈ Z, residual witnessObj witnessQuadModel.eval z ≥
        -(maxDirAmplification Zfit witnessNeighbors *
            rawResidualSlope (residual witnessObj witnessQuadModel.eval) Zfit witnessNeighbors +
          (H / 2) * (maxDirAmplification Zfit witnessNeighbors *
            maxNeighborDist Zfit witnessNeighbors + Metric.fillDistance Zfit Z)) *
          Metric.fillDistance Zfit Z := by
  intro Z Zfit H z hz
  have hZfit_ne : Zfit.Nonempty := ⟨pairSum 0 0, Finset.mem_coe.mp <| by
    rw [coe_prodFinset]
    exact pairSum_mem_boxProd.mpr ⟨by simp [witnessGrid1], by simp [witnessGrid1]⟩⟩
  exact sampled_residual_bound (convex_boxProd convex_unitBox convex_unitBox)
    (isBounded_boxProd isBounded_unitBox isBounded_unitBox)
    (residual_hasLipschitzGradOn witnessObj_hasLipschitzGradOn witnessQuadModel)
    hZfit_ne prodFinset_witnessGrid1_subset
    (witnessQuadModel_underestimatesOn Zfit prodFinset_witnessGrid1_subset)
    (fun w _ ↦ witnessNeighbors_nonempty w)
    (fun w hw zj hzj ↦ witnessNeighbors_mem (prodFinset_witnessGrid1_subset hw) zj hzj)
    (fun w _ ↦ witnessNeighbors_spanning w) hz

/-- Joint non-vacuity witness for `reduced_lb_validity_quad` on `arwheadObj 2`. -/
theorem witness_reduced_lb_validity :
    let A : (k : Fin 2) → Finset (Fin 2) := fun _ ↦ Finset.univ
    let m0 : SeparableQuadModel (Fin 1 ⊕ Fin 1) :=
      ⟨fun _ ↦ 0, Sum.elim (fun _ ↦ 0) (fun _ ↦ -4), 3, fun _ ↦ le_rfl⟩
    let m1 : SeparableQuadModel (Fin 1 ⊕ Fin 1) :=
      ⟨fun _ ↦ 1 / 2, Sum.elim (fun _ ↦ 0) (fun _ ↦ -4), 47 / 16, fun _ ↦ by norm_num⟩
    let m : (k : Fin 2) → Fin 2 → SeparableQuadModel (Fin 1 ⊕ Fin 1) :=
      fun _ r ↦ if r = 0 then m0 else m1
    let lxpart : (k : Fin 2) → Fin 2 → Fin 1 → ℝ :=
      fun _ r ↦ (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 (fun _ ↦ r)).1
    let uxpart : (k : Fin 2) → Fin 2 → Fin 1 → ℝ :=
      fun _ r ↦ (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 (fun _ ↦ r)).2
    let corr : (k : Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 1 / 100
    ∀ s ∈ boxSet (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1), ∀ x : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ k, x k ∈ boxSet (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1)) → nodeLowerBound (arwheadObj 2)
        (fun k r ↦ (reducedModel (m k r) (lxpart k r) (uxpart k r) (corr k r)).eval)
        A (fun _ ↦ 0) (fun _ ↦ 1) ≤ (arwheadObj 2).eval s x := by
  intro A m0 m1 m lxpart uxpart corr s hs x hx
  have hlx : ∀ k, ∀ r ∈ A k, ∀ j : Fin 1, lxpart k r j ≤ uxpart k r j := fun k r _ j ↦
    uniformSubbox_le (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ r) j
  have hcov : ∀ k : Fin 2, boxSet (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) ⊆
      ⋃ r ∈ A k, boxSet (lxpart k r) (uxpart k r) := by
    intro k y hy
    have hunion := iUnion_uniformSubbox_eq (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
      (M := 2) (by norm_num) (fun _ ↦ zero_le_one)
    rw [← hunion, Set.mem_iUnion] at hy; obtain ⟨rf, hrf⟩ := hy
    refine Set.mem_iUnion₂.mpr ⟨rf 0, Finset.mem_univ _, ?_⟩
    have hrf_eq : (fun _ : Fin 1 ↦ rf 0) = rf := funext fun j ↦ congrArg rf (Subsingleton.elim 0 j)
    rwa [show lxpart k (rf 0) = (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 rf).1 from
        congrArg (fun r ↦ (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 r).1) hrf_eq,
      show uxpart k (rf 0) = (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 rf).2 from
        congrArg (fun r ↦ (uniformSubbox (fun _ ↦ 0) (fun _ ↦ 1) 2 r).2) hrf_eq]
  have hvalid : ∀ k : Fin 2, ∀ r ∈ A k,
      ∀ z ∈ boxProd ((arwheadObj 2).blockCouplingBox k (fun _ ↦ 0) (fun _ ↦ 1))
        (boxSet (lxpart k r) (uxpart k r)),
      (m k r).eval z - corr k r ≤ (arwheadObj 2).blockFun k z := by
    intro k r _ z hz; rw [mem_boxProd, PartiallySeparableObj.mem_blockCouplingBox, mem_boxSet] at hz
    have hzx := hz.2 0; simp only [lxpart, uxpart, uniformSubbox_fst_apply,
      uniformSubbox_snd_apply, mem_Icc, sndSum_apply] at hzx
    let z' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := z
    change (m k r).eval z' - 1 / 100 ≤ arwheadBlock z'
    rw [arwheadBlock_apply z', SeparableQuadModel.eval_def (m k r) z', Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    have hr : r = 0 ∨ r = 1 := by rcases r with ⟨_ | _ | n, hn⟩ <;> [left; right; omega] <;> rfl
    rcases hr with rfl | rfl
    · simp only [m, ↓reduceIte, m0, Sum.elim_inl, Sum.elim_inr]
      nlinarith [sq_nonneg ((z' (Sum.inr 0)) ^ 2 + (z' (Sum.inl 0)) ^ 2)]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [m, h10, ↓reduceIte, m1, Sum.elim_inl, Sum.elim_inr]
      have hge_q : (1 / 4 : ℝ) ≤ (z' (Sum.inr 0)) ^ 2 + (z' (Sum.inl 0)) ^ 2 := by
        have h' : (0 : ℝ) + ((1 : Fin 2) : ℝ) * ((1 - 0) / (2 : ℕ)) ≤ z' (Sum.inr 0) := hzx.1
        norm_num at h'; nlinarith [sq_nonneg (z' (Sum.inl 0))]
      nlinarith [sq_nonneg ((z' (Sum.inr 0)) ^ 2 + (z' (Sum.inl 0)) ^ 2 - 1 / 4)]
  exact reduced_lb_validity_quad (arwheadObj 2) m A lxpart uxpart corr
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) hs hx hlx hcov hvalid

/-- Coordinatewise projection of `EuclideanSpace ℝ (Fin 1)` onto `unitBox (Fin 1)`. -/
def clampUnitBox1 (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun i ↦ (Set.projIcc 0 1 zero_le_one (s i) : ℝ))
theorem clampUnitBox1_def (s : EuclideanSpace ℝ (Fin 1)) : clampUnitBox1 s =
    WithLp.toLp 2 (fun i ↦ (Set.projIcc 0 1 zero_le_one (s i) : ℝ)) := by rfl
@[simp] theorem clampUnitBox1_apply (s : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    clampUnitBox1 s i = (Set.projIcc 0 1 zero_le_one (s i) : ℝ) := by rfl
theorem clampUnitBox1_mem (s : EuclideanSpace ℝ (Fin 1)) : clampUnitBox1 s ∈ unitBox (Fin 1) := by
  rw [mem_unitBox]; exact fun i ↦ (Set.projIcc 0 1 zero_le_one (s i)).2

private theorem continuous_clampUnitBox1 : Continuous clampUnitBox1 := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)
  rw [show clampUnitBox1 = fun s ↦ e.symm (fun i ↦ (Set.projIcc 0 1 zero_le_one (e s i) : ℝ))
    from funext fun s ↦ by ext i; rfl]
  exact e.symm.continuous.comp (continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_projIcc.comp ((continuous_apply i).comp e.continuous)))

private theorem hasLaw_clampUnitBox1_pi :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitBox (Fin 1))
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi (fun _ ↦ μ₀)
    ∀ r : Fin 2, ProbabilityTheory.HasLaw (fun ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦
      clampUnitBox1 (ξ r)) μ₀ P := by
  intro μ₀ P r; have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, volume_unitBox]⟩
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) r
  have hmeas : Measurable clampUnitBox1 := continuous_clampUnitBox1.measurable
  refine ⟨hmeas.aemeasurable.comp_measurable hmp.measurable, ?_⟩
  rw [show (fun ξ : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ clampUnitBox1 (ξ r)) =
      clampUnitBox1 ∘ Function.eval r from rfl, ← Measure.map_map hmeas hmp.measurable, hmp.map_eq]
  have hae : clampUnitBox1 =ᵐ[μ₀] id := by
    filter_upwards [ae_restrict_mem isCompact_unitBox.isClosed.measurableSet] with s hs
    ext i; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ((mem_unitBox.mp hs) i))
  rw [Measure.map_congr hae, Measure.map_id]

private theorem norm_stepInl_sub (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖stepInl zi - zi‖ = 1 / 2 := by
  dsimp [stepInl]
  split_ifs
  · rw [show zi + (1 / 2 : ℝ) • unitInl - zi = (1 / 2 : ℝ) • unitInl by abel,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitInl, mul_one]
  · rw [show zi - (1 / 2 : ℝ) • unitInl - zi = -((1 / 2 : ℝ) • unitInl) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitInl, mul_one]

private theorem norm_stepInr_sub (zi : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖stepInr zi - zi‖ = 1 / 2 := by
  dsimp [stepInr]
  split_ifs
  · rw [show zi + (1 / 2 : ℝ) • unitInr - zi = (1 / 2 : ℝ) • unitInr by abel,
      norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitInr, mul_one]
  · rw [show zi - (1 / 2 : ℝ) • unitInr - zi = -((1 / 2 : ℝ) • unitInr) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitInr, mul_one]

/-- Pointwise geometric acceptance certificate `GeomAccepted 2 h` for every sample realization
`ξ` of the product fitting grid `Zfit = {clampUnitBox1 (ξ 0), clampUnitBox1 (ξ 1)} × witnessGrid1`
with `witnessNeighbors`. -/
theorem witness_geomAccepted (ξ : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    let Sfit : Finset (EuclideanSpace ℝ (Fin 1)) :=
      {clampUnitBox1 (ξ 0), clampUnitBox1 (ξ 1)}
    let Zfit : Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
      prodFinset Sfit witnessGrid1
    GeomAccepted 2 (Metric.fillDistance (Zfit : Set _)
      (boxProd (unitBox (Fin 1)) (unitBox (Fin 1)))) Zfit witnessNeighbors := by
  intro Sfit Zfit
  have hSfit_ne : (Sfit : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    ⟨clampUnitBox1 (ξ 0), by simp [Sfit]⟩
  have hSfit_sub : (Sfit : Set (EuclideanSpace ℝ (Fin 1))) ⊆ unitBox (Fin 1) := by
    intro s hs
    simp only [Sfit, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> exact clampUnitBox1_mem _
  have hZfit_sub : (Zfit : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) ⊆
      boxProd (unitBox (Fin 1)) (unitBox (Fin 1)) := fun z hz ↦ by
    rw [coe_prodFinset, mem_boxProd] at hz
    exact mem_boxProd.mpr ⟨hSfit_sub hz.1, witnessGrid1_subset_unitBox hz.2⟩
  have hdN_le : maxNeighborDist Zfit witnessNeighbors ≤ 1 / 2 := by
    refine maxNeighborDist_le (by norm_num) fun zi _ zj hzj ↦ ?_
    simp only [witnessNeighbors_def, Finset.mem_insert, Finset.mem_singleton] at hzj
    rcases hzj with rfl | rfl
    · exact (norm_stepInl_sub zi).le
    · exact (norm_stepInr_sub zi).le
  have hZfit_eq : (Zfit : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) =
      boxProd (Sfit : Set (EuclideanSpace ℝ (Fin 1)))
        (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    coe_prodFinset Sfit witnessGrid1
  have h_sq : Metric.fillDistance (Zfit : Set _)
      (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) ^ 2 =
      Metric.fillDistance (Sfit : Set _) (unitBox (Fin 1)) ^ 2 +
        Metric.fillDistance (witnessGrid1 : Set _) (unitBox (Fin 1)) ^ 2 := by
    rw [hZfit_eq]
    exact fillDistance_boxProd_sq hSfit_ne witnessGrid1_nonempty (unitBox_nonempty (Fin 1))
      isBounded_unitBox (unitBox_nonempty (Fin 1)) isBounded_unitBox
  have h_ge : (1 / 4 : ℝ) ≤ Metric.fillDistance (Zfit : Set _)
      (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) := by
    have hsq_le : (1 / 4 : ℝ) ^ 2 ≤ Metric.fillDistance (Zfit : Set _)
        (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) ^ 2 := by
      rw [h_sq, fillDistance_witnessGrid1]
      linarith [sq_nonneg (Metric.fillDistance (Sfit : Set _) (unitBox (Fin 1)))]
    exact le_of_sq_le_sq hsq_le (Metric.fillDistance_nonneg _ _)
  refine ⟨by norm_num, fun zi _ ↦ witnessNeighbors_nonempty zi,
    fun zi hzi zj hzj ↦ (witnessNeighbors_mem (hZfit_sub hzi) zj hzj).2,
    fun zi _ ↦ witnessNeighbors_spanning zi,
    maxDirAmplification_le (by norm_num) fun zi _ ↦ dirAmplification_witnessNeighbors_le zi, ?_⟩
  linarith

/-- Joint non-vacuity witness for `probabilistic_formulation_two_validity` on the genuine
product probability space `Fin 2 → EuclideanSpace ℝ (Fin 1)` of `volume.restrict (unitBox (Fin 1))`,
showing `GeomAccepted` holds with probability `1` and the raw failure event has probability
at most `deltaBound = 1 / 2 < 1`. -/
theorem witness_probabilistic_formulation_two_validity :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (unitBox (Fin 1))
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi (fun _ ↦ μ₀)
    let S_iid : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun r ξ ↦ clampUnitBox1 (ξ r)
    let Sfit : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → Finset (EuclideanSpace ℝ (Fin 1)) :=
      fun ξ ↦ {S_iid 0 ξ, S_iid 1 ξ}
    let Zfit : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
        Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := fun ξ ↦ prodFinset (Sfit ξ) witnessGrid1
    let m : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → SeparableQuadModel (Fin 1 ⊕ Fin 1) :=
      fun _ ↦ witnessQuadModel
    let neighbors : (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Finset (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :=
      fun _ zi ↦ witnessNeighbors zi
    P.real {ξ | GeomAccepted 2 (Metric.fillDistance (Zfit ξ : Set _) (boxProd (unitBox (Fin 1))
        (unitBox (Fin 1)))) (Zfit ξ) (neighbors ξ) ∧
      ∃ z ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)), formulationTwoLB (m ξ)
        (safetyFactor 2 (rawResidualSlope (residual witnessObj (m ξ).eval) (Zfit ξ)
          (neighbors ξ)) 6) (Zfit ξ) (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) z >
        witnessObj z} ≤ deltaBound 1 2 (hOmega 3 2 6)
        (Metric.fillDistance (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) (unitBox (Fin 1))) ∧
    deltaBound 1 2 (hOmega 3 2 6)
      (Metric.fillDistance (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) (unitBox (Fin 1))) =
      1 / 2 ∧
    P.real {ξ | GeomAccepted 2 (Metric.fillDistance (Zfit ξ : Set _) (boxProd (unitBox (Fin 1))
        (unitBox (Fin 1)))) (Zfit ξ) (neighbors ξ)} = 1 ∧
    P.real {ξ | ∃ z ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)), formulationTwoLB (m ξ)
        (safetyFactor 2 (rawResidualSlope (residual witnessObj (m ξ).eval) (Zfit ξ)
          (neighbors ξ)) 6) (Zfit ξ) (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) z >
        witnessObj z} ≤ 1 / 2 := by
  intro μ₀ P S_iid Sfit Zfit m neighbors
  have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, volume_unitBox]⟩
  have hind : ProbabilityTheory.iIndepFun S_iid P := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin 2 ↦ μ₀) (fun _ ↦ continuous_clampUnitBox1.measurable.aemeasurable)
  have hZfit : ∀ ξ, (Zfit ξ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) =
      boxProd (Sfit ξ : Set (EuclideanSpace ℝ (Fin 1)))
        (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    fun ξ ↦ coe_prodFinset (Sfit ξ) witnessGrid1
  have h_iid_mem : ∀ ξ, Set.range (fun r ↦ S_iid r ξ) ⊆
      (Sfit ξ : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro ξ _ ⟨r, rfl⟩; fin_cases r <;> simp [Sfit]
  have hSfit_sub : ∀ ξ, (Sfit ξ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ unitBox (Fin 1) := by
    intro ξ s hs; simp only [Sfit, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs; rcases hs with rfl | rfl <;> exact clampUnitBox1_mem _
  have hZfit_sub : ∀ ξ, (Zfit ξ : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) ⊆
      boxProd (unitBox (Fin 1)) (unitBox (Fin 1)) := fun ξ z hz ↦ by
    rw [hZfit ξ, mem_boxProd] at hz
    exact mem_boxProd.mpr ⟨hSfit_sub ξ hz.1, witnessGrid1_subset_unitBox hz.2⟩
  have hω_val : hOmega 3 2 6 = 4 / 5 := by rw [hOmega_def]; norm_num
  have hhX : Metric.fillDistance (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1)))
      (unitBox (Fin 1)) < hOmega 3 2 6 := by rw [fillDistance_witnessGrid1, hω_val]; norm_num
  have hprob := probabilistic_formulation_two_validity (ds := 1) (Ns := 2)
    (by norm_num : (0 : ℝ) < 2) convex_unitBox isBounded_unitBox (unitBox_nonempty (Fin 1))
    witnessGrid1_nonempty witnessGrid1_subset_unitBox witnessObj_hasLipschitzGradOn
    hind hasLaw_clampUnitBox1_pi Sfit Zfit hZfit m neighbors h_iid_mem hSfit_sub
    (fun _ ↦ by linarith [witnessQuadModel_hessianOpNorm_le])
    (fun ξ ↦ witnessQuadModel_underestimatesOn (Zfit ξ) (hZfit_sub ξ))
    (fun ξ zi hzi zj hzj ↦ (witnessNeighbors_mem (hZfit_sub ξ hzi) zj hzj).1) (le_refl 2) hhX
  have hdelta : deltaBound 1 2 (hOmega 3 2 6)
      (Metric.fillDistance (witnessGrid1 : Set (EuclideanSpace ℝ (Fin 1))) (unitBox (Fin 1))) =
      1 / 2 := by
    rw [fillDistance_witnessGrid1, hω_val, deltaBound_def]
    have hj_eq : jOmega 1 (4 / 5 : ℝ) (1 / 4 : ℝ) = 2 := by
      rw [jOmega_def, show (4 / 5 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 = 231 / 400 by norm_num,
        Nat.cast_one, Real.sqrt_one]
      have hsqrt_gt : (3 / 4 : ℝ) < Real.sqrt (231 / 400) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hsqrt_le : Real.sqrt (231 / 400) ≤ (4 / 5 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast
          (div_le_iff₀ (by linarith [hsqrt_gt])).mpr (by linarith)))
        (Nat.lt_ceil.mpr (by exact_mod_cast
          (one_lt_div (by linarith [hsqrt_gt])).mpr (hsqrt_le.trans_lt (by norm_num))))
    rw [hj_eq]; norm_num
  have hgeom_univ : {ξ | GeomAccepted 2 (Metric.fillDistance (Zfit ξ : Set _)
      (boxProd (unitBox (Fin 1)) (unitBox (Fin 1)))) (Zfit ξ) (neighbors ξ)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr witness_geomAccepted
  have hgeom_prob : P.real {ξ | GeomAccepted 2 (Metric.fillDistance (Zfit ξ : Set _)
      (boxProd (unitBox (Fin 1)) (unitBox (Fin 1)))) (Zfit ξ) (neighbors ξ)} = 1 := by
    rw [hgeom_univ]; simp [measureReal_def]
  have hraw_eq : {ξ | ∃ z ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)),
      formulationTwoLB (m ξ) (safetyFactor 2 (rawResidualSlope (residual witnessObj (m ξ).eval)
        (Zfit ξ) (neighbors ξ)) 6) (Zfit ξ) (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) z >
        witnessObj z} =
      {ξ | GeomAccepted 2 (Metric.fillDistance (Zfit ξ : Set _) (boxProd (unitBox (Fin 1))
          (unitBox (Fin 1)))) (Zfit ξ) (neighbors ξ) ∧
        ∃ z ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)), formulationTwoLB (m ξ)
          (safetyFactor 2 (rawResidualSlope (residual witnessObj (m ξ).eval) (Zfit ξ)
            (neighbors ξ)) 6) (Zfit ξ) (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) z >
          witnessObj z} :=
    Set.ext fun ξ ↦ ⟨fun h ↦ ⟨witness_geomAccepted ξ, h⟩, fun h ↦ h.2⟩
  have hraw_prob : P.real {ξ | ∃ z ∈ boxProd (unitBox (Fin 1)) (unitBox (Fin 1)),
      formulationTwoLB (m ξ) (safetyFactor 2 (rawResidualSlope (residual witnessObj (m ξ).eval)
        (Zfit ξ) (neighbors ξ)) 6) (Zfit ξ) (boxProd (unitBox (Fin 1)) (unitBox (Fin 1))) z >
        witnessObj z} ≤ 1 / 2 := by
    rw [hraw_eq]; exact hprob.trans_eq hdelta
  exact ⟨hprob, hdelta, hgeom_prob, hraw_prob⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_20539

end
