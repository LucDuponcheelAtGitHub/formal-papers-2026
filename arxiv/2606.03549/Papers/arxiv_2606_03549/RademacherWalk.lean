module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Rademacher Product Space and Symmetric Random Walk Moments

This module constructs the countable product space `((ℕ → ℝ), rademacherProduct)` over
`TauCeti.Probability.rademacherMeasure` and the partial-sum random walk
`rademacherWalk n ω = ∑ k ∈ Finset.range n, ω k`, together with exact moment identities, fourth
moment bounds, exact expected absolute value `𝔼[|W_{2N}|] = (1 / 4)^N * (2N * centralBinom N)`,
and Stirling's asymptotic equivalence `centralBinom N / 4^N ~ 1 / √(π * N)`.

## Main declarations

- `Papers.«arxiv-2606.03549».rademacherProduct`: infinite product probability measure of
  `TauCeti.Probability.rademacherMeasure` on `ℕ → ℝ`.
- `Papers.«arxiv-2606.03549».rademacherWalk`: partial sum `W_n(ω) = ∑_{k < n} ω(k)` of the first
  `n` Rademacher coordinates.
- `Papers.«arxiv-2606.03549».integral_rademacherWalk`,
  `Papers.«arxiv-2606.03549».integral_rademacherWalk_sq`,
  `Papers.«arxiv-2606.03549».integral_rademacherWalk_pow_four_le`: mean `0`, second moment `n`, and
  fourth moment bound `𝔼[W_n⁴] ≤ 3 * n²`.
- `Papers.«arxiv-2606.03549».integral_abs_rademacherWalk_two_mul`: exact formula
  `𝔼[|W_{2N}|] = (1 / 4)^N * (2 * N * Nat.centralBinom N)`.
- `Papers.«arxiv-2606.03549».centralBinom_div_four_pow_isEquivalent`: Stirling's asymptotic
  equivalence `Nat.centralBinom N / 4^N ~ 1 / √(π * N)` as `N → ∞`.
- `Papers.«arxiv-2606.03549».rademacherProduct_pi_ite`,
  `Papers.«arxiv-2606.03549».measurePreserving_pi_rademacherProduct`: cylinder-set probabilities
  and coordinatewise measure-preserving transformations on `rademacherProduct`.

## Source correspondence

- `main.tex`:
  - Auxiliary probability space and moment estimates supporting Section 3.3
    (`\label{prop:delta_asymptotic}`, `\label{prop:absolute_variance}`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_03549

open TauCeti.Probability (rademacherMeasure rademacherMeasure_eq rademacherMeasure_map_neg
  integral_rademacherMeasure integrable_rademacherMeasure rademacherMeasure_singleton)

/-- Infinite product probability measure `⨂_{t ∈ ℕ} rademacherMeasure` on `ℕ → ℝ`. -/
def rademacherProduct : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)

/-- Unfolding formula for `rademacherProduct`. -/
theorem rademacherProduct_def :
    rademacherProduct = Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure) :=
  rfl

/-- `rademacherProduct` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureRademacherProduct : IsProbabilityMeasure rademacherProduct := by
  rw [rademacherProduct_def]
  infer_instance

/-- Partial sum `W_n(ω) = ∑_{k < n} ω(k)` of the first `n` Rademacher coordinates. -/
def rademacherWalk (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ω k

/-- Unfolding formula for `rademacherWalk`. -/
theorem rademacherWalk_def (n : ℕ) (ω : ℕ → ℝ) :
    rademacherWalk n ω = ∑ k ∈ Finset.range n, ω k :=
  rfl

/-- At `n = 0`, `rademacherWalk 0 ω = 0`. -/
@[simp, grind =]
theorem rademacherWalk_zero (ω : ℕ → ℝ) : rademacherWalk 0 ω = 0 := by
  simp [rademacherWalk_def]

/-- Helper: `rademacherWalk n` is measurable on `ℕ → ℝ`. -/
private theorem measurable_rademacherWalk (n : ℕ) : Measurable (rademacherWalk n) := by
  have heq : rademacherWalk n = fun ω ↦ ∑ k ∈ Finset.range n, ω k := rfl
  rw [heq]
  exact Finset.measurable_sum (Finset.range n) fun k _ ↦ measurable_pi_apply k

/-- Under `rademacherMeasure`, the singleton `{1}` has probability `1 / 2`. -/
theorem rademacherMeasure_singleton_one : rademacherMeasure {(1 : ℝ)} = 1 / 2 := by
  rw [rademacherMeasure_singleton]
  norm_num

/-- Under `rademacherMeasure`, the singleton `{-1}` has probability `1 / 2`. -/
theorem rademacherMeasure_singleton_neg_one : rademacherMeasure {(-1 : ℝ)} = 1 / 2 := by
  rw [rademacherMeasure_singleton]
  norm_num

/-- Helper: `rademacherMeasure {1, -1}ᶜ = 0`. -/
private theorem rademacherMeasure_compl_pair :
    rademacherMeasure ({(1 : ℝ), -1}ᶜ) = 0 := by
  let S : Set ℝ := insert (1 : ℝ) ({(-1 : ℝ)} : Set ℝ)
  have hS : ({(1 : ℝ), -1} : Set ℝ) = S := rfl
  have hmeas : MeasurableSet Sᶜ :=
    ((MeasurableSet.singleton (-1 : ℝ)).insert (1 : ℝ)).compl
  have h1 : (1 : ℝ) ∉ Sᶜ := by simp [S]
  have h2 : (-1 : ℝ) ∉ Sᶜ := by simp [S]
  simp only [hS, rademacherMeasure_eq, add_apply, smul_apply,
    Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem h2, Set.indicator_of_notMem h1,
    smul_zero, add_zero]

/-- Cylinder-set probability on `(ℕ → ℝ)` for `{1, -1}`-valued finite coordinate slices. -/
theorem rademacherProduct_pi_ite (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    rademacherProduct ((s : Set ℕ).pi fun k ↦ {if p k then (1 : ℝ) else -1}) =
      (1 / 2 : ℝ≥0∞) ^ s.card := by
  rw [rademacherProduct_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton _]
  calc
    ∏ k ∈ s, rademacherMeasure {if p k then (1 : ℝ) else -1}
      = ∏ _ ∈ s, (1 / 2 : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs
        · exact rademacherMeasure_singleton_one
        · exact rademacherMeasure_singleton_neg_one
    _ = (1 / 2 : ℝ≥0∞) ^ s.card := by simp

/-- Negation `x ↦ -x` preserves `rademacherMeasure`. -/
theorem measurePreserving_neg_rademacherMeasure :
    MeasurePreserving Neg.neg rademacherMeasure rademacherMeasure where
  measurable := measurable_neg
  map_eq := rademacherMeasure_map_neg

/-- Coordinatewise measurable maps preserving `rademacherMeasure` induce a measure-preserving
transformation on `rademacherProduct`. -/
theorem measurePreserving_pi_rademacherProduct (f : ℕ → ℝ → ℝ)
    (hf_meas : ∀ t, Measurable (f t))
    (hf_mp : ∀ t, MeasurePreserving (f t) rademacherMeasure rademacherMeasure) :
    MeasurePreserving (fun (ω : ℕ → ℝ) t ↦ f t (ω t)) rademacherProduct rademacherProduct where
  measurable := measurable_pi_iff.mpr fun t ↦ (hf_meas t).comp (measurable_pi_apply t)
  map_eq := by
    have hfun : (fun t ↦ rademacherMeasure.map (f t)) = fun _ ↦ rademacherMeasure :=
      funext fun t ↦ (hf_mp t).map_eq
    rw [rademacherProduct_def,
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ rademacherMeasure) hf_meas, hfun]

/-- Each coordinate projection `ω ↦ ω k` under `rademacherProduct` has law
`rademacherMeasure`. -/
theorem hasLaw_eval_rademacherProduct (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) rademacherMeasure rademacherProduct := by
  rw [rademacherProduct_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) k).hasLaw

/-- Coordinate projections `(fun ω k ↦ ω k)` are mutually independent under
`rademacherProduct`. -/
theorem iIndepFun_eval_rademacherProduct :
    iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) rademacherProduct := by
  rw [rademacherProduct_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeasure) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

/-- For every `n : ℕ`, `rademacherWalk n` and the next coordinate `ω ↦ ω n` are independent under
`rademacherProduct`. -/
private theorem indepFun_rademacherWalk_eval (n : ℕ) :
    IndepFun (rademacherWalk n) (fun ω : ℕ → ℝ ↦ ω n) rademacherProduct := by
  have hsum : (∑ j ∈ Finset.range n, fun ω : ℕ → ℝ ↦ ω j) = rademacherWalk n := by
    ext ω
    simp [rademacherWalk_def]
  rw [← hsum]
  exact iIndepFun_eval_rademacherProduct.indepFun_sum_range_succ (fun _ ↦ measurable_pi_apply _) n

/-- Almost surely under `rademacherProduct`, every coordinate `ω k` equals `1` or `-1`. -/
theorem ae_eq_one_or_neg_one_rademacherProduct :
    ∀ᵐ ω ∂rademacherProduct, ∀ k : ℕ, ω k = 1 ∨ ω k = -1 := by
  rw [ae_all_iff]
  intro k
  have hmeas : MeasurableSet ({(1 : ℝ), -1} : Set ℝ) :=
    (MeasurableSet.singleton (-1 : ℝ)).insert (1 : ℝ)
  have hnull : rademacherProduct {ω : ℕ → ℝ | ¬ (ω k = 1 ∨ ω k = -1)} = 0 := by
    have hset : {ω : ℕ → ℝ | ¬ (ω k = 1 ∨ ω k = -1)} =
        (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' ({(1 : ℝ), -1}ᶜ) := by
      ext ω
      simp [Set.mem_compl_iff]
    rw [hset, ← Measure.map_apply (measurable_pi_apply k) hmeas.compl,
      (hasLaw_eval_rademacherProduct k).map_eq, rademacherMeasure_compl_pair]
  exact ae_iff.mpr hnull

/-- Integrating any function `f : ℝ → ℝ` of a single coordinate `ω k` under `rademacherProduct`
averages its values at `1` and `-1`. -/
theorem integral_comp_rademacher (k : ℕ) (f : ℝ → ℝ) :
    rademacherProduct[fun ω : ℕ → ℝ ↦ f (ω k)] = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  have hfm : AEStronglyMeasurable f rademacherMeasure :=
    (integrable_rademacherMeasure f).aestronglyMeasurable
  have hmap : rademacherProduct[fun ω : ℕ → ℝ ↦ f (ω k)] =
      ∫ y : ℝ, f y ∂(rademacherProduct.map (fun ω : ℕ → ℝ ↦ ω k)) := by
    rw [← (hasLaw_eval_rademacherProduct k).map_eq] at hfm
    exact (integral_map (measurable_pi_apply k).aemeasurable hfm).symm
  rw [hmap, (hasLaw_eval_rademacherProduct k).map_eq, integral_rademacherMeasure]
  simp only [smul_eq_mul]
  ring

/-- Every coordinate `ω ↦ ω k` belongs to `Lᵖ(rademacherProduct)` for every `p : ℝ≥0`. -/
theorem memLp_eval_rademacherProduct (k : ℕ) (p : ℝ≥0) :
    MemLp (fun ω : ℕ → ℝ ↦ ω k) p rademacherProduct := by
  refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  rcases hω k with hk | hk <;> simp [hk]

/-- Every coordinate `ω ↦ ω k` has mean `0` under `rademacherProduct`. -/
theorem integral_rademacherProduct_eval (k : ℕ) :
    rademacherProduct[fun ω : ℕ → ℝ ↦ ω k] = 0 := by
  have h := integral_comp_rademacher k id
  norm_num at h
  exact h

/-- Every coordinate `ω ↦ ω k` has second moment `1` under `rademacherProduct`. -/
theorem integral_rademacherProduct_eval_sq (k : ℕ) :
    rademacherProduct[fun ω : ℕ → ℝ ↦ ω k ^ 2] = 1 := by
  rw [integral_comp_rademacher k (fun x ↦ x ^ 2)]
  norm_num

/-- Every coordinate `ω ↦ ω k` has fourth moment `1` under `rademacherProduct`. -/
private theorem integral_rademacherProduct_eval_pow_four (k : ℕ) :
    rademacherProduct[fun ω : ℕ → ℝ ↦ ω k ^ 4] = 1 := by
  rw [integral_comp_rademacher k (fun x ↦ x ^ 4)]
  norm_num

/-- Every coordinate `ω ↦ ω k` has variance `1` under `rademacherProduct`. -/
theorem variance_rademacherProduct_eval (k : ℕ) :
    Var[fun ω : ℕ → ℝ ↦ ω k; rademacherProduct] = 1 := by
  rw [variance_eq_sub (memLp_eval_rademacherProduct k 2)]
  simp only [Pi.pow_apply, integral_rademacherProduct_eval_sq, integral_rademacherProduct_eval]
  norm_num

/-- Every `rademacherWalk n` belongs to `Lᵖ(rademacherProduct)` for all `p : ℝ≥0`. -/
theorem memLp_rademacherWalk (n : ℕ) (p : ℝ≥0) :
    MemLp (rademacherWalk n) p rademacherProduct := by
  refine MemLp.of_bound (measurable_rademacherWalk n).aestronglyMeasurable (n : ℝ) ?_
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  rw [Real.norm_eq_abs, rademacherWalk_def]
  calc
    |∑ k ∈ Finset.range n, ω k| ≤ ∑ k ∈ Finset.range n, |ω k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _ ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hω k with hk | hk <;> simp [hk]
    _ = (n : ℝ) := by simp

/-- Helper: any monomial `rademacherWalk n ω ^ a * ω n ^ b` is bounded a.e. by `n ^ a`, hence
integrable on `rademacherProduct`. -/
private theorem integrable_rademacherWalk_pow_mul_eval_pow (n a b : ℕ) :
    Integrable (fun ω ↦ rademacherWalk n ω ^ a * ω n ^ b) rademacherProduct := by
  have hm : Measurable (fun ω : ℕ → ℝ ↦ rademacherWalk n ω ^ a * ω n ^ b) :=
    ((measurable_rademacherWalk n).pow_const a).mul ((measurable_pi_apply n).pow_const b)
  refine Integrable.of_bound hm.aestronglyMeasurable ((n : ℝ) ^ a) ?_
  filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
  have hW_le : |rademacherWalk n ω| ≤ (n : ℝ) := by
    rw [rademacherWalk_def]
    calc
      |∑ k ∈ Finset.range n, ω k| ≤ ∑ k ∈ Finset.range n, |ω k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _ ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by rcases hω k with hk | hk <;> simp [hk]
      _ = (n : ℝ) := by simp
  have hX_eq : |ω n| = 1 := by
    rcases hω n with hn | hn <;> simp [hn]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, hX_eq, one_pow, mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) hW_le a

/-- Mean of the symmetric Rademacher walk: `𝔼[W_n] = 0`. -/
theorem integral_rademacherWalk (n : ℕ) :
    rademacherProduct[rademacherWalk n] = 0 := by
  have heq : rademacherWalk n = fun ω ↦ ∑ k ∈ Finset.range n, ω k := rfl
  rw [heq, integral_finsetSum _ fun k _ ↦ (memLp_eval_rademacherProduct k 2).integrable one_le_two]
  simp [integral_rademacherProduct_eval]

/-- Second moment of the symmetric Rademacher walk: `𝔼[W_n²] = n`. -/
theorem integral_rademacherWalk_sq (n : ℕ) :
    rademacherProduct[fun ω ↦ rademacherWalk n ω ^ 2] = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hW2 : MemLp (rademacherWalk n) 2 rademacherProduct := memLp_rademacherWalk n 2
    have hX2 : MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 rademacherProduct :=
      memLp_eval_rademacherProduct n 2
    have hstep : ∀ ω, rademacherWalk (n + 1) ω = rademacherWalk n ω + ω n := fun ω ↦ by
      simp [rademacherWalk_def, Finset.sum_range_succ]
    have hexp : (fun ω ↦ rademacherWalk (n + 1) ω ^ 2) =
        fun ω ↦ rademacherWalk n ω ^ 2 + 2 * (rademacherWalk n ω * ω n) + ω n ^ 2 := by
      ext ω
      rw [hstep ω]
      ring
    have hcross : rademacherProduct[fun ω ↦ rademacherWalk n ω * ω n] = 0 := by
      rw [(indepFun_rademacherWalk_eval n).integral_fun_mul_eq_mul_integral
          hW2.aestronglyMeasurable hX2.aestronglyMeasurable,
        integral_rademacherProduct_eval n, mul_zero]
    have hIntW2 : Integrable (fun ω ↦ rademacherWalk n ω ^ 2) rademacherProduct := hW2.integrable_sq
    have hIntCross : Integrable (fun ω ↦ 2 * (rademacherWalk n ω * ω n)) rademacherProduct :=
      (hW2.integrable_mul hX2).const_mul 2
    have hIntW2Cross :
        Integrable (fun ω ↦ rademacherWalk n ω ^ 2 + 2 * (rademacherWalk n ω * ω n))
          rademacherProduct :=
      hIntW2.add hIntCross
    have hIntX2 : Integrable (fun ω ↦ ω n ^ 2) rademacherProduct := hX2.integrable_sq
    rw [hexp, integral_add hIntW2Cross hIntX2, integral_add hIntW2 hIntCross,
      integral_const_mul, ih, hcross, integral_rademacherProduct_eval_sq n]
    push_cast
    ring

/-- Fourth moment bound for the symmetric Rademacher walk: `𝔼[W_n⁴] ≤ 3 * n²`. -/
theorem integral_rademacherWalk_pow_four_le (n : ℕ) :
    rademacherProduct[fun ω ↦ rademacherWalk n ω ^ 4] ≤ 3 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hW4_int : Integrable (fun ω ↦ rademacherWalk n ω ^ 4) rademacherProduct := by
      simpa using integrable_rademacherWalk_pow_mul_eval_pow n 4 0
    have hX4_int : Integrable (fun ω ↦ ω n ^ 4) rademacherProduct := by
      simpa using integrable_rademacherWalk_pow_mul_eval_pow n 0 4
    have hW3X1_int : Integrable (fun ω ↦ rademacherWalk n ω ^ 3 * ω n) rademacherProduct := by
      simpa using integrable_rademacherWalk_pow_mul_eval_pow n 3 1
    have hW2X2_int : Integrable (fun ω ↦ rademacherWalk n ω ^ 2 * ω n ^ 2) rademacherProduct :=
      integrable_rademacherWalk_pow_mul_eval_pow n 2 2
    have hW1X3_int : Integrable (fun ω ↦ rademacherWalk n ω * ω n ^ 3) rademacherProduct := by
      simpa using integrable_rademacherWalk_pow_mul_eval_pow n 1 3
    have hind := indepFun_rademacherWalk_eval n
    have hmW : Measurable (rademacherWalk n) := measurable_rademacherWalk n
    have hmX : Measurable (fun ω : ℕ → ℝ ↦ ω n) := measurable_pi_apply n
    have hc31 : rademacherProduct[fun ω ↦ rademacherWalk n ω ^ 3 * ω n] = 0 := by
      have h := hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ 3) (g := id)
        hmW.aemeasurable hmX.aemeasurable (by fun_prop) (by fun_prop)
      simp only [id_eq] at h
      rw [h, integral_rademacherProduct_eval n, mul_zero]
    have hc22 : rademacherProduct[fun ω ↦ rademacherWalk n ω ^ 2 * ω n ^ 2] = (n : ℝ) := by
      have h := hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ y ^ 2)
        hmW.aemeasurable hmX.aemeasurable (by fun_prop) (by fun_prop)
      rw [h, integral_rademacherWalk_sq n, integral_rademacherProduct_eval_sq n, mul_one]
    have hc13 : rademacherProduct[fun ω ↦ rademacherWalk n ω * ω n ^ 3] = 0 := by
      have h := hind.integral_fun_comp_mul_comp (f := id) (g := fun y : ℝ ↦ y ^ 3)
        hmW.aemeasurable hmX.aemeasurable (by fun_prop) (by fun_prop)
      simp only [id_eq] at h
      have hX3_zero : rademacherProduct[fun ω : ℕ → ℝ ↦ ω n ^ 3] = 0 := by
        rw [integral_comp_rademacher n (fun y ↦ y ^ 3)]
        norm_num
      rw [h, hX3_zero, mul_zero]
    have hstep : ∀ ω, rademacherWalk (n + 1) ω = rademacherWalk n ω + ω n := fun ω ↦ by
      simp [rademacherWalk_def, Finset.sum_range_succ]
    have hexp : (fun ω ↦ rademacherWalk (n + 1) ω ^ 4) =
        fun ω ↦ rademacherWalk n ω ^ 4 + 4 * (rademacherWalk n ω ^ 3 * ω n) +
          6 * (rademacherWalk n ω ^ 2 * ω n ^ 2) + 4 * (rademacherWalk n ω * ω n ^ 3) +
          ω n ^ 4 := by
      ext ω
      rw [hstep ω]
      ring
    have hInt31c : Integrable (fun ω ↦ 4 * (rademacherWalk n ω ^ 3 * ω n)) rademacherProduct :=
      hW3X1_int.const_mul 4
    have hInt22c : Integrable (fun ω ↦ 6 * (rademacherWalk n ω ^ 2 * ω n ^ 2)) rademacherProduct :=
      hW2X2_int.const_mul 6
    have hInt13c : Integrable (fun ω ↦ 4 * (rademacherWalk n ω * ω n ^ 3)) rademacherProduct :=
      hW1X3_int.const_mul 4
    have hInt431 :
        Integrable (fun ω ↦ rademacherWalk n ω ^ 4 + 4 * (rademacherWalk n ω ^ 3 * ω n))
          rademacherProduct :=
      hW4_int.add hInt31c
    have hInt43122 :
        Integrable
          (fun ω ↦ rademacherWalk n ω ^ 4 + 4 * (rademacherWalk n ω ^ 3 * ω n) +
            6 * (rademacherWalk n ω ^ 2 * ω n ^ 2))
          rademacherProduct :=
      hInt431.add hInt22c
    have hInt4312213 :
        Integrable
          (fun ω ↦ rademacherWalk n ω ^ 4 + 4 * (rademacherWalk n ω ^ 3 * ω n) +
            6 * (rademacherWalk n ω ^ 2 * ω n ^ 2) + 4 * (rademacherWalk n ω * ω n ^ 3))
          rademacherProduct :=
      hInt43122.add hInt13c
    rw [hexp, integral_add hInt4312213 hX4_int, integral_add hInt43122 hInt13c,
      integral_add hInt431 hInt22c, integral_add hW4_int hInt31c,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hc31, hc22, hc13, integral_rademacherProduct_eval_pow_four n]
    have h_next : rademacherProduct[fun ω ↦ rademacherWalk n ω ^ 4] + 6 * (n : ℝ) + 1 ≤
        3 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      linarith
    linarith

/-- Helper: integer identity
`((1 / 2) * |z + 1| + (1 / 2) * |z - 1|) = |z| + (if z = 0 then 1 else 0)` for `z : ℤ`. -/
private theorem half_abs_add_one_add_abs_sub_one_int (z : ℤ) :
    (1 / 2 : ℝ) * |(z : ℝ) + 1| + (1 / 2 : ℝ) * |(z : ℝ) - 1| =
      |(z : ℝ)| + if (z : ℝ) = 0 then (1 : ℝ) else 0 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hz_le : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hz
    have hne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz.ne
    simp only [hne, ↓reduceIte]
    rw [abs_of_neg (Int.cast_lt_zero.mpr hz),
      abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
    ring
  · norm_num
  · have hz_ge : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
    have hne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz.ne'
    simp only [hne, ↓reduceIte]
    rw [abs_of_pos (Int.cast_pos.mpr hz),
      abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- Helper: for any `ω` taking values in `{1, -1}` on `Finset.range n`,
`rademacherWalk n ω = 2 * ((Finset.range n).filter (fun k ↦ ω k = 1)).card - n`. -/
private theorem rademacherWalk_eq_two_mul_card_sub {n : ℕ} {ω : ℕ → ℝ}
    (hω : ∀ k ∈ Finset.range n, ω k = 1 ∨ ω k = -1) :
    rademacherWalk n ω =
      2 * (((Finset.range n).filter (fun k ↦ ω k = 1)).card : ℝ) - (n : ℝ) := by
  let s := Finset.range n
  let A := s.filter (fun k ↦ ω k = 1)
  have hA_sub : A ⊆ s := Finset.filter_subset _ _
  have hsplit : ∑ k ∈ s, ω k = ∑ k ∈ A, ω k + ∑ k ∈ s \ A, ω k :=
    (Finset.sum_sdiff hA_sub).symm.trans (add_comm _ _)
  have h1 : ∑ k ∈ A, ω k = (A.card : ℝ) := by
    calc
      ∑ k ∈ A, ω k = ∑ _ ∈ A, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
      _ = (A.card : ℝ) := by simp
  have h2 : ∑ k ∈ s \ A, ω k = -((s \ A).card : ℝ) := by
    calc
      ∑ k ∈ s \ A, ω k = ∑ _ ∈ s \ A, (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_sdiff.mp hk with ⟨hks, hkA⟩
        have hne : ω k ≠ 1 := fun h ↦ hkA (Finset.mem_filter.mpr ⟨hks, h⟩)
        rcases hω k hks with h | h
        · exact absurd h hne
        · exact h
      _ = -((s \ A).card : ℝ) := by simp
  have hcard : A.card + (s \ A).card = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hA_sub, Finset.card_range]
  have hcardR : (A.card : ℝ) + ((s \ A).card : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  rw [rademacherWalk_def, hsplit, h1, h2]
  linarith

/-- One-step absolute expectation recurrence for the symmetric Rademacher walk:
`𝔼[|W_{n+1}|] = 𝔼[|W_n|] + P({W_n = 0})`. -/
private theorem integral_abs_rademacherWalk_succ (n : ℕ) :
    rademacherProduct[fun ω ↦ |rademacherWalk (n + 1) ω|] =
      rademacherProduct[fun ω ↦ |rademacherWalk n ω|] +
        rademacherProduct.real {ω | rademacherWalk n ω = 0} := by
  have hstep : ∀ ω, rademacherWalk (n + 1) ω = rademacherWalk n ω + ω n := fun ω ↦ by
    simp [rademacherWalk_def, Finset.sum_range_succ]
  have hmW : Measurable (rademacherWalk n) := measurable_rademacherWalk n
  have hmX : Measurable (fun ω : ℕ → ℝ ↦ ω n) := measurable_pi_apply n
  have hind := indepFun_rademacherWalk_eval n
  have hprod_map : rademacherProduct.map (fun ω ↦ (rademacherWalk n ω, ω n)) =
      (rademacherProduct.map (rademacherWalk n)).prod rademacherMeasure := by
    rw [hind.map_prod_eq_prod_map_map hmW.aemeasurable hmX.aemeasurable,
      (hasLaw_eval_rademacherProduct n).map_eq]
  have hIntProd : Integrable (fun p : ℝ × ℝ ↦ |p.1 + p.2|)
      ((rademacherProduct.map (rademacherWalk n)).prod rademacherMeasure) := by
    rw [← hprod_map, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact ((memLp_rademacherWalk n 2).add (memLp_eval_rademacherProduct n 2)).abs.integrable
      one_le_two
  have hFubini : rademacherProduct[fun ω ↦ |rademacherWalk (n + 1) ω|] =
      ∫ x : ℝ, (∫ y : ℝ, |x + y| ∂rademacherMeasure)
        ∂(rademacherProduct.map (rademacherWalk n)) := by
    have hcomp : (fun ω ↦ |rademacherWalk (n + 1) ω|) =
        (fun p : ℝ × ℝ ↦ |p.1 + p.2|) ∘ (fun ω ↦ (rademacherWalk n ω, ω n)) := by
      ext ω
      simp [hstep ω]
    have hmap : rademacherProduct[fun ω ↦ |rademacherWalk (n + 1) ω|] =
        ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(rademacherProduct.map (fun ω ↦ (rademacherWalk n ω, ω n))) := by
      have hm_pair : Measurable (fun ω : ℕ → ℝ ↦ (rademacherWalk n ω, ω n)) :=
        hmW.prodMk hmX
      have hm_abs : Measurable (fun p : ℝ × ℝ ↦ |p.1 + p.2|) := by fun_prop
      rw [hcomp]
      exact (integral_map hm_pair.aemeasurable hm_abs.aestronglyMeasurable).symm
    rw [hmap, hprod_map, integral_prod _ hIntProd]
  have hInner : ∀ x : ℝ, (∫ y : ℝ, |x + y| ∂rademacherMeasure) =
      (1 / 2 : ℝ) * |x + 1| + (1 / 2 : ℝ) * |x - 1| := fun x ↦ by
    rw [integral_rademacherMeasure]
    simp only [smul_eq_mul, ← sub_eq_add_neg]
    ring
  have hPullback :
      (∫ x : ℝ, ((1 / 2 : ℝ) * |x + 1| + (1 / 2 : ℝ) * |x - 1|)
        ∂(rademacherProduct.map (rademacherWalk n))) =
      rademacherProduct[fun ω ↦ (1 / 2 : ℝ) * |rademacherWalk n ω + 1| +
        (1 / 2 : ℝ) * |rademacherWalk n ω - 1|] := by
    have hm_integrand : Measurable (fun x : ℝ ↦ (1 / 2 : ℝ) * |x + 1| + (1 / 2 : ℝ) * |x - 1|) := by
      fun_prop
    rw [integral_map hmW.aemeasurable hm_integrand.aestronglyMeasurable]
  have hae_int : ∀ᵐ ω ∂rademacherProduct,
      (1 / 2 : ℝ) * |rademacherWalk n ω + 1| + (1 / 2 : ℝ) * |rademacherWalk n ω - 1| =
        |rademacherWalk n ω| +
          Set.indicator {ω | rademacherWalk n ω = 0} (1 : (ℕ → ℝ) → ℝ) ω := by
    filter_upwards [ae_eq_one_or_neg_one_rademacherProduct] with ω hω
    have hz : ∃ z : ℤ, rademacherWalk n ω = (z : ℝ) := by
      rw [rademacherWalk_def]
      induction Finset.range n using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨z, hz⟩ := ih
        rw [Finset.sum_insert ha, hz]
        rcases hω a with ha1 | ha1
        · exact ⟨1 + z, by push_cast; rw [ha1]⟩
        · exact ⟨-1 + z, by push_cast; rw [ha1]⟩
    obtain ⟨z, hz⟩ := hz
    rw [hz, half_abs_add_one_add_abs_sub_one_int z]
    by_cases h0 : (z : ℝ) = 0
    · have hmem : ω ∈ {ω | rademacherWalk n ω = 0} := by simp [hz, h0]
      simp [h0, Set.indicator_of_mem hmem]
    · have hmem : ω ∉ {ω | rademacherWalk n ω = 0} := by simp [hz, h0]
      simp [h0, Set.indicator_of_notMem hmem]
  have hMeasZero : MeasurableSet {ω | rademacherWalk n ω = 0} := hmW (MeasurableSet.singleton 0)
  have hIndInt : Integrable (Set.indicator {ω | rademacherWalk n ω = 0} (1 : (ℕ → ℝ) → ℝ))
      rademacherProduct :=
    (integrable_const (1 : ℝ)).indicator hMeasZero
  have hAbsInt : Integrable (fun ω ↦ |rademacherWalk n ω|) rademacherProduct :=
    (memLp_rademacherWalk n 2).abs.integrable one_le_two
  rw [hFubini]
  simp_rw [hInner]
  rw [hPullback, integral_congr_ae hae_int, integral_add hAbsInt hIndInt,
    integral_indicator_one hMeasZero]

/-- Helper: return probability to `0` at odd steps is `0`. -/
private theorem measureReal_rademacherWalk_odd_eq_zero (m : ℕ) :
    rademacherProduct.real {ω | rademacherWalk (2 * m + 1) ω = 0} = 0 := by
  have hnull : rademacherProduct {ω | rademacherWalk (2 * m + 1) ω = 0} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp ae_eq_one_or_neg_one_rademacherProduct)
    intro hall
    change rademacherWalk (2 * m + 1) ω = 0 at hω
    rw [rademacherWalk_eq_two_mul_card_sub (fun k _ ↦ hall k)] at hω
    set c := ((Finset.range (2 * m + 1)).filter (fun k ↦ ω k = 1)).card
    have hnat : 2 * c = 2 * m + 1 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (c : ℝ) = ((2 * m + 1 : ℕ) : ℝ))
    omega
  simp [measureReal_def, hnull]

/-- Helper: return probability to `0` at even step `2 * m` equals `Nat.centralBinom m / 4 ^ m`. -/
private theorem measureReal_rademacherWalk_even_eq (m : ℕ) :
    rademacherProduct.real {ω | rademacherWalk (2 * m) ω = 0} =
      (Nat.centralBinom m : ℝ) / 4 ^ m := by
  let s : Finset ℕ := Finset.range (2 * m)
  let cyl : Finset ℕ → Set (ℕ → ℝ) := fun A ↦
    (s : Set ℕ).pi (fun k ↦ {if k ∈ A then (1 : ℝ) else -1})
  let E : Set (ℕ → ℝ) := ⋃ A ∈ s.powersetCard m, cyl A
  have hae : {ω | rademacherWalk (2 * m) ω = 0} =ᵐ[rademacherProduct] E := by
    refine ae_iff.mpr (measure_mono_null (fun ω hne ↦ ?_)
      (ae_iff.mp ae_eq_one_or_neg_one_rademacherProduct))
    intro hω
    apply hne
    simp only [Set.mem_ofPred_eq, E, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
    constructor
    · intro hz
      rw [rademacherWalk_eq_two_mul_card_sub (fun k _ ↦ hω k)] at hz
      let A := s.filter (fun k ↦ ω k = 1)
      have hcard : A.card = m := by
        have hnat : 2 * A.card = 2 * m := by
          exact_mod_cast (by linarith : (2 : ℝ) * (A.card : ℝ) = ((2 * m : ℕ) : ℝ))
        omega
      refine ⟨A, ⟨Finset.filter_subset _ _, hcard⟩, fun k hk ↦ ?_⟩
      simp only [Set.mem_singleton_iff]
      by_cases hkA : k ∈ A
      · simp only [hkA, ↓reduceIte]
        exact (Finset.mem_filter.mp hkA).2
      · simp only [hkA, ↓reduceIte]
        have hne : ω k ≠ 1 := fun h ↦ hkA (Finset.mem_filter.mpr ⟨hk, h⟩)
        rcases hω k with h | h
        · exact absurd h hne
        · exact h
    · rintro ⟨A, ⟨hAs, hcard⟩, hmem⟩
      have hωs : ∀ k ∈ s, ω k = 1 ∨ ω k = -1 := fun k hk ↦ by
        have hk' := hmem k hk
        simp only [Set.mem_singleton_iff] at hk'
        split_ifs at hk' <;> [exact Or.inl hk'; exact Or.inr hk']
      rw [rademacherWalk_eq_two_mul_card_sub hωs]
      have hA_eq : s.filter (fun k ↦ ω k = 1) = A := by
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hks, hk1⟩
          have hk' := hmem k hks
          simp only [Set.mem_singleton_iff] at hk'
          by_contra hkA
          simp only [hkA, ↓reduceIte] at hk'
          linarith
        · intro hkA
          have hks := hAs hkA
          have hk' := hmem k hks
          simp only [Set.mem_singleton_iff, hkA, ↓reduceIte] at hk'
          exact ⟨hks, hk'⟩
      rw [hA_eq, hcard]
      push_cast
      ring
  have hcyl_meas : ∀ A : Finset ℕ, MeasurableSet (cyl A) := fun A ↦
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.singleton _
  have hcyl_disj : Set.PairwiseDisjoint (s.powersetCard m : Set (Finset ℕ)) cyl := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA₁ hA₂
    change Disjoint (cyl A₁) (cyl A₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨k, hk⟩ : ∃ k, (k ∈ A₁ ∧ k ∉ A₂) ∨ (k ∈ A₂ ∧ k ∉ A₁) := by
      by_contra! hall
      exact hne (Finset.ext fun k ↦ ⟨fun hk1 ↦ (hall k).1 hk1, fun hk2 ↦ (hall k).2 hk2⟩)
    rcases hk with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
    · have hks : k ∈ s := hA₁.1 hk1
      have hw1 := h1 k hks
      have hw2 := h2 k hks
      simp only [Set.mem_singleton_iff, hk1, hk2, ↓reduceIte] at hw1 hw2
      linarith
    · have hks : k ∈ s := hA₂.1 hk2
      have hw1 := h1 k hks
      have hw2 := h2 k hks
      simp only [Set.mem_singleton_iff, hk1, hk2, ↓reduceIte] at hw1 hw2
      linarith
  have hcyl_val : ∀ A : Finset ℕ, rademacherProduct (cyl A) = (1 / 2 : ℝ≥0∞) ^ (2 * m) := fun A ↦ by
    simpa [s, cyl] using rademacherProduct_pi_ite s (fun k ↦ k ∈ A)
  have hPE : rademacherProduct E = (Nat.centralBinom m : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 * m) := by
    rw [measure_biUnion_finset hcyl_disj (fun A _ ↦ hcyl_meas A)]
    simp_rw [hcyl_val]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
      ← Nat.centralBinom_eq_two_mul_choose, nsmul_eq_mul]
  rw [measureReal_congr hae, measureReal_def, hPE, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow]
  have hpow : ((1 / 2 : ℝ≥0∞).toReal) ^ (2 * m) = (1 / 4 : ℝ) ^ m := by
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hhalf, pow_mul]
    norm_num
  rw [hpow, one_div, inv_pow, div_eq_mul_inv]

/-- Closed-form algebraic identity for the partial sum of central binomial coefficients:
`∑_{k < N} centralBinom k / 4 ^ k = (1 / 4) ^ N * (2 * N * centralBinom N)`. -/
private theorem sum_centralBinom_div_four_pow (N : ℕ) :
    ∑ k ∈ Finset.range N, (Nat.centralBinom k : ℝ) / 4 ^ k =
      (1 / 4 : ℝ) ^ N * (2 * (N : ℝ) * (Nat.centralBinom N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hcb : ((N + 1 : ℕ) : ℝ) * (Nat.centralBinom (N + 1) : ℝ) =
        2 * (2 * (N : ℝ) + 1) * (Nat.centralBinom N : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ N
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hcb_eq : (Nat.centralBinom (N + 1) : ℝ) =
        (2 * (2 * (N : ℝ) + 1) * (Nat.centralBinom N : ℝ)) / ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN1]
      linarith
    have hinv4 : (1 / 4 : ℝ) ^ N = ((4 : ℝ) ^ N)⁻¹ := by
      rw [one_div, inv_pow]
    have h4pow : (4 : ℝ) ^ N ≠ 0 := by positivity
    rw [hcb_eq, pow_succ, hinv4]
    push_cast
    field_simp [hN1, h4pow]
    ring

/-- Exact expected absolute value of the `2N`-step symmetric Rademacher walk:
`𝔼[|W_{2N}|] = (1 / 4) ^ N * (2 * N * Nat.centralBinom N)`. -/
theorem integral_abs_rademacherWalk_two_mul (N : ℕ) :
    rademacherProduct[fun ω ↦ |rademacherWalk (2 * N) ω|] =
      (1 / 4 : ℝ) ^ N * (2 * (N : ℝ) * (Nat.centralBinom N : ℝ)) := by
  have hstep : ∀ k : ℕ, rademacherProduct[fun ω ↦ |rademacherWalk (2 * (k + 1)) ω|] =
      rademacherProduct[fun ω ↦ |rademacherWalk (2 * k) ω|] +
        (Nat.centralBinom k : ℝ) / 4 ^ k := fun k ↦ by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, integral_abs_rademacherWalk_succ (2 * k + 1),
      measureReal_rademacherWalk_odd_eq_zero k, add_zero, integral_abs_rademacherWalk_succ (2 * k),
      measureReal_rademacherWalk_even_eq k]
  have hsum : rademacherProduct[fun ω ↦ |rademacherWalk (2 * N) ω|] =
      ∑ k ∈ Finset.range N, (Nat.centralBinom k : ℝ) / 4 ^ k := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← ih, hstep N]
  exact hsum.trans (sum_centralBinom_div_four_pow N)

/-- Stirling's asymptotic equivalence for normalized central binomial coefficients:
`Nat.centralBinom N / 4 ^ N ~ 1 / √(π * N)` as `N → ∞`. -/
theorem centralBinom_div_four_pow_isEquivalent :
    (fun N : ℕ ↦ (Nat.centralBinom N : ℝ) / 4 ^ N) ~[atTop]
      (fun N : ℕ ↦ 1 / √(π * (N : ℝ))) := by
  have h2N_atTop : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h2N : (fun N : ℕ ↦ (Nat.factorial (2 * N) : ℝ)) ~[atTop]
      (fun N : ℕ ↦ √(2 * ((2 * N : ℕ) : ℝ) * π) * (((2 * N : ℕ) : ℝ) / exp 1) ^ (2 * N)) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto h2N_atTop
  have hN : (fun N : ℕ ↦ (Nat.factorial N : ℝ)) ~[atTop]
      (fun N : ℕ ↦ √(2 * (N : ℝ) * π) * ((N : ℝ) / exp 1) ^ N) :=
    Stirling.factorial_isEquivalent_stirling
  have hdiv : (fun N : ℕ ↦ (Nat.factorial (2 * N) : ℝ) /
        ((Nat.factorial N : ℝ) * (Nat.factorial N : ℝ))) ~[atTop]
      (fun N : ℕ ↦
        (√(2 * ((2 * N : ℕ) : ℝ) * π) * (((2 * N : ℕ) : ℝ) / exp 1) ^ (2 * N)) /
          ((√(2 * (N : ℝ) * π) * ((N : ℝ) / exp 1) ^ N) *
            (√(2 * (N : ℝ) * π) * ((N : ℝ) / exp 1) ^ N))) :=
    h2N.div (hN.mul hN)
  have hcb_eq : (fun N : ℕ ↦ (Nat.centralBinom N : ℝ) / 4 ^ N) =
      fun N : ℕ ↦ ((Nat.factorial (2 * N) : ℝ) /
        ((Nat.factorial N : ℝ) * (Nat.factorial N : ℝ))) / 4 ^ N := by
    ext N
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hmul : (Nat.factorial N : ℝ) * (Nat.factorial N : ℝ) * ((2 * N).choose N : ℝ) =
        (Nat.factorial (2 * N) : ℝ) := by
      have h := Nat.add_choose_mul_factorial_mul_factorial N N
      rw [← two_mul] at h
      exact_mod_cast (by linarith : Nat.factorial N * Nat.factorial N * (2 * N).choose N =
        Nat.factorial (2 * N))
    have hfac_ne : (Nat.factorial N : ℝ) * (Nat.factorial N : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
    congr 1
    rw [eq_div_iff hfac_ne, mul_comm]
    exact hmul
  have hstirl_eq : (fun N : ℕ ↦
      ((√(2 * ((2 * N : ℕ) : ℝ) * π) * (((2 * N : ℕ) : ℝ) / exp 1) ^ (2 * N)) /
        ((√(2 * (N : ℝ) * π) * ((N : ℝ) / exp 1) ^ N) *
          (√(2 * (N : ℝ) * π) * ((N : ℝ) / exp 1) ^ N))) / 4 ^ N) =ᶠ[atTop]
      fun N : ℕ ↦ 1 / √(π * (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hexp_ne : (exp 1 : ℝ) ≠ 0 := (Real.exp_pos 1).ne'
    have hsqrt_piN : 0 < √(π * (N : ℝ)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hN_pos)
    have hr1 : √(2 * ((2 * N : ℕ) : ℝ) * π) = 2 * √(π * (N : ℝ)) := by
      rw [show 2 * ((2 * N : ℕ) : ℝ) * π = 2 ^ 2 * (π * (N : ℝ)) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hr2 : √(2 * (N : ℝ) * π) = √2 * √(π * (N : ℝ)) := by
      rw [show 2 * (N : ℝ) * π = 2 * (π * (N : ℝ)) by ring, Real.sqrt_mul (by positivity)]
    have hp2N : (((2 * N : ℕ) : ℝ) / exp 1) ^ (2 * N) =
        4 ^ N * ((N : ℝ) / exp 1) ^ N * ((N : ℝ) / exp 1) ^ N := by
      push_cast
      rw [mul_div_assoc, mul_pow, show (2 : ℝ) ^ (2 * N) = 4 ^ N by rw [pow_mul]; norm_num,
        two_mul, pow_add]
      ring
    rw [hr1, hr2, hp2N]
    have h4_ne : (4 : ℝ) ^ N ≠ 0 := by positivity
    have hpow_ne : ((N : ℝ) / exp 1) ^ N ≠ 0 := by positivity
    have h2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
    calc
      (2 * √(π * (N : ℝ)) * (4 ^ N * ((N : ℝ) / exp 1) ^ N * ((N : ℝ) / exp 1) ^ N) /
          (√2 * √(π * (N : ℝ)) * ((N : ℝ) / exp 1) ^ N *
            (√2 * √(π * (N : ℝ)) * ((N : ℝ) / exp 1) ^ N))) / 4 ^ N
        = (2 * √(π * (N : ℝ))) /
            ((√2 * √2) * (√(π * (N : ℝ)) * √(π * (N : ℝ)))) := by
          field_simp [h4_ne, hpow_ne, hsqrt_piN.ne', Real.sqrt_ne_zero'.mpr two_pos]
      _ = (2 * √(π * (N : ℝ))) / (2 * (√(π * (N : ℝ)) * √(π * (N : ℝ)))) := by rw [h2_sq]
      _ = 1 / √(π * (N : ℝ)) := by
          field_simp [hsqrt_piN.ne']
  rw [hcb_eq]
  exact (hdiv.div (IsEquivalent.refl (u := fun N : ℕ ↦ (4 : ℝ) ^ N))).congr_right hstirl_eq

end Papers.arxiv_2606_03549
