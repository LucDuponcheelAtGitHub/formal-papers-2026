module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spin-System Probability Primitives on `V → Fin q`

Pinning masses, conditional spin distributions, marginal distributions, expectation, variance,
entropy, block heat-bath operators, conditional entropy (`ENT_μ^S`), conditional variance, the
entropy chain rule, monotonicity of conditional entropy, and the variance-entropy comparison
`Var_μ(√f) ≤ Ent_μ(f)` for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.pinMass`, `Papers.arxiv_2610_25391.condSpinDist`,
  `Papers.arxiv_2610_25391.marginalSpinDist`, `Papers.arxiv_2610_25391.singleSiteMarginal`,
  `Papers.arxiv_2610_25391.spinExpect`, `Papers.arxiv_2610_25391.spinVar`,
  `Papers.arxiv_2610_25391.spinEnt`, `Papers.arxiv_2610_25391.blockHeatBath`,
  `Papers.arxiv_2610_25391.condSpinEnt`, `Papers.arxiv_2610_25391.condSpinVar`.
* `Papers.arxiv_2610_25391.spinEnt_nonneg`, `Papers.arxiv_2610_25391.spinEnt_chain_rule`,
  `Papers.arxiv_2610_25391.condSpinEnt_mono`,
  `Papers.arxiv_2610_25391.spinVar_sqrt_le_spinEnt`.

## Source correspondence

`section/notation.tex` and `section/rapid-mixing.tex`
(`arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset ProbabilityTheory

namespace Papers.arxiv_2610_25391

/-! ### Spin-system probability primitives on `V → Fin q` -/

section SpinPrimitives

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- Total probability mass of configurations agreeing with a partial assignment `τ` on `Λ`. -/
def pinMass (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) : ℝ :=
  ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : Λ, x v.1 = τ v), μ x

lemma pinMass_def (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) :
    pinMass μ Λ τ = ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : Λ, x v.1 = τ v), μ x := rfl

/-- Conditional distribution of `μ` given the partial assignment `τ` on `Λ`. -/
noncomputable def condSpinDist (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) :
    (V → Fin q) → ℝ :=
  fun x ↦ if ∀ v : Λ, x v.1 = τ v then μ x / pinMass μ Λ τ else 0

lemma condSpinDist_def (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q) :
    condSpinDist μ Λ τ =
      fun x ↦ if ∀ v : Λ, x v.1 = τ v then μ x / pinMass μ Λ τ else 0 := rfl

/-- Marginal distribution of `μ` on the coordinate subset `S`. -/
def marginalSpinDist (μ : (V → Fin q) → ℝ) (S : Finset V) (σ : S → Fin q) : ℝ :=
  pinMass μ S σ

lemma marginalSpinDist_def (μ : (V → Fin q) → ℝ) (S : Finset V) (σ : S → Fin q) :
    marginalSpinDist μ S σ = pinMass μ S σ := rfl

/-- Single-site marginal probability `μ(v ← c)` at vertex `v` and spin `c`. -/
def singleSiteMarginal (μ : (V → Fin q) → ℝ) (v : V) (c : Fin q) : ℝ :=
  ∑ x ∈ univ.filter (fun x : V → Fin q ↦ x v = c), μ x

lemma singleSiteMarginal_def (μ : (V → Fin q) → ℝ) (v : V) (c : Fin q) :
    singleSiteMarginal μ v c = ∑ x ∈ univ.filter (fun x : V → Fin q ↦ x v = c), μ x := rfl

/-- Expectation `E_μ[f]` of an observable `f : (V → Fin q) → ℝ`. -/
def spinExpect (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) : ℝ :=
  ∑ x : V → Fin q, μ x * f x

lemma spinExpect_def (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) :
    spinExpect μ f = ∑ x : V → Fin q, μ x * f x := rfl

/-- Variance `Var_μ(f) = E_μ[f²] - (E_μ[f])²` of an observable `f`. -/
def spinVar (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) : ℝ :=
  spinExpect μ (fun x ↦ (f x) ^ 2) - (spinExpect μ f) ^ 2

lemma spinVar_def (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) :
    spinVar μ f = spinExpect μ (fun x ↦ (f x) ^ 2) - (spinExpect μ f) ^ 2 := rfl

/-- Entropy functional `Ent_μ(f) = E_μ[f log f] - E_μ[f] log E_μ[f]` (with `0 log 0 = 0`). -/
noncomputable def spinEnt (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) : ℝ :=
  (∑ x : V → Fin q, μ x * (f x * Real.log (f x))) -
    spinExpect μ f * Real.log (spinExpect μ f)

lemma spinEnt_def (μ : (V → Fin q) → ℝ) (f : (V → Fin q) → ℝ) :
    spinEnt μ f =
      (∑ x : V → Fin q, μ x * (f x * Real.log (f x))) -
        spinExpect μ f * Real.log (spinExpect μ f) := rfl

/-- Block heat-bath operator `(K_S f)(x) = E_μ[f(X) | X(V \ S) = x(V \ S)]`. -/
noncomputable def blockHeatBath (μ : (V → Fin q) → ℝ) (S : Finset V)
    (f : (V → Fin q) → ℝ) (x : V → Fin q) : ℝ :=
  spinExpect (condSpinDist μ Sᶜ (fun v ↦ x v.1)) f

lemma blockHeatBath_def (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ)
    (x : V → Fin q) :
    blockHeatBath μ S f x = spinExpect (condSpinDist μ Sᶜ (fun v ↦ x v.1)) f := rfl

/-- Conditional entropy `ENT_μ^S(f) = E_{τ ~ μ_{V \ S}}[Ent_{μ^τ}(f)]`. -/
noncomputable def condSpinEnt (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ) : ℝ :=
  ∑ τ : (Sᶜ : Finset V) → Fin q, marginalSpinDist μ Sᶜ τ * spinEnt (condSpinDist μ Sᶜ τ) f

lemma condSpinEnt_def (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinEnt μ S f =
      ∑ τ : (Sᶜ : Finset V) → Fin q, marginalSpinDist μ Sᶜ τ * spinEnt (condSpinDist μ Sᶜ τ) f :=
  rfl

/-- Conditional variance `E_{τ ~ μ_{V \ S}}[Var_{μ^τ}(f)]`. -/
noncomputable def condSpinVar (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ) : ℝ :=
  ∑ τ : (Sᶜ : Finset V) → Fin q, marginalSpinDist μ Sᶜ τ * spinVar (condSpinDist μ Sᶜ τ) f

lemma condSpinVar_def (μ : (V → Fin q) → ℝ) (S : Finset V) (f : (V → Fin q) → ℝ) :
    condSpinVar μ S f =
      ∑ τ : (Sᶜ : Finset V) → Fin q, marginalSpinDist μ Sᶜ τ * spinVar (condSpinDist μ Sᶜ τ) f :=
  rfl

lemma pinMass_nonneg {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (τ : Λ → Fin q) :
    0 ≤ pinMass μ Λ τ :=
  sum_nonneg fun x _ ↦ hμ x

lemma sum_fiberwise_pin (f : (V → Fin q) → ℝ) (Λ : Finset V) :
    ∑ τ : Λ → Fin q, ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : Λ, x v.1 = τ v), f x =
      ∑ x : V → Fin q, f x := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (V → Fin q)))
    (t := (univ : Finset (Λ → Fin q))) (g := fun x (v : Λ) ↦ x v.1) (fun _ _ ↦ mem_univ _) f
  refine Eq.trans ?_ h
  refine sum_congr rfl fun τ _ ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp [funext_iff]

lemma isProbDist_marginalSpinDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V) :
    IsProbDist (marginalSpinDist μ S) :=
  ⟨fun τ ↦ pinMass_nonneg hμ.nonneg S τ, by
    simpa [marginalSpinDist, pinMass] using (sum_fiberwise_pin μ S).trans hμ.sum_eq_one⟩

lemma isProbDist_condSpinDist {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {Λ : Finset V}
    {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ) : IsProbDist (condSpinDist μ Λ τ) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · unfold condSpinDist; split_ifs
    · exact div_nonneg (hμ.nonneg x) hτ.le
    · exact le_rfl
  · simp only [condSpinDist, sum_ite, sum_const_zero, add_zero, ← sum_div]
    exact div_self hτ.ne'

lemma isProbDist_singleSiteMarginal {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (v : V) :
    IsProbDist (singleSiteMarginal μ v) :=
  ⟨fun _ ↦ sum_nonneg fun x _ ↦ hμ.nonneg x, (Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (V → Fin q))) (t := (univ : Finset (Fin q)))
    (g := fun x ↦ x v) (fun _ _ ↦ mem_univ _) μ).trans hμ.sum_eq_one⟩

lemma eq_zero_of_pinMass_eq_zero {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset V}
    {τ : Λ → Fin q} (h0 : pinMass μ Λ τ = 0) {x : V → Fin q} (hx : ∀ v : Λ, x v.1 = τ v) :
    μ x = 0 :=
  (sum_eq_zero_iff_of_nonneg fun y _ ↦ hμ y).mp h0 x (mem_filter.mpr ⟨mem_univ x, hx⟩)

lemma pinMass_pos_of_pos {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset V}
    {x : V → Fin q} (hx : 0 < μ x) : 0 < pinMass μ Λ (fun v ↦ x v.1) :=
  lt_of_lt_of_le hx (single_le_sum (fun y _ ↦ hμ y) (mem_filter.mpr ⟨mem_univ x, fun _ ↦ rfl⟩))

lemma spinExpect_nonneg {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {f : (V → Fin q) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ spinExpect μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hf x)

lemma spinExpect_const {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (c : ℝ) :
    spinExpect μ (fun _ ↦ c) = c := by
  rw [spinExpect, ← sum_mul, hμ.sum_eq_one, one_mul]

lemma spinExpect_add (μ f g : (V → Fin q) → ℝ) :
    spinExpect μ (fun x ↦ f x + g x) = spinExpect μ f + spinExpect μ g := by
  simp only [spinExpect, mul_add, sum_add_distrib]

lemma spinExpect_smul (μ : (V → Fin q) → ℝ) (c : ℝ) (f : (V → Fin q) → ℝ) :
    spinExpect μ (fun x ↦ c * f x) = c * spinExpect μ f := by
  simp only [spinExpect, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

lemma spinExpect_condSpinDist_eq_div (μ : (V → Fin q) → ℝ) (Λ : Finset V) (τ : Λ → Fin q)
    (f : (V → Fin q) → ℝ) :
    spinExpect (condSpinDist μ Λ τ) f =
      (∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : Λ, x v.1 = τ v), μ x * f x) /
        pinMass μ Λ τ := by
  simp only [spinExpect, condSpinDist, ite_mul, zero_mul, sum_ite, sum_const_zero, add_zero,
    div_mul_eq_mul_div, ← sum_div]

lemma spinVar_eq_expect_sub_sq {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    spinVar μ f = spinExpect μ (fun x ↦ (f x - spinExpect μ f) ^ 2) := by
  set m := spinExpect μ f
  have h1 : ∀ x, μ x * (f x - m) ^ 2 = μ x * (f x) ^ 2 - 2 * m * (μ x * f x) + m ^ 2 * μ x :=
    fun _ ↦ by ring
  simp only [spinExpect, h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ.sum_eq_one, mul_one]
  simp only [spinVar, spinExpect, m]; ring

lemma spinVar_nonneg {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    0 ≤ spinVar μ f := by
  rw [spinVar_eq_expect_sub_sq hμ]; exact spinExpect_nonneg hμ.nonneg fun _ ↦ sq_nonneg _

lemma spinVar_le_expect_sub_sq {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ)
    (f : (V → Fin q) → ℝ) (c : ℝ) :
    spinVar μ f ≤ spinExpect μ (fun x ↦ (f x - c) ^ 2) := by
  set m := spinExpect μ f
  have h : spinExpect μ (fun x ↦ (f x - c) ^ 2) = spinVar μ f + (m - c) ^ 2 := by
    rw [spinVar_eq_expect_sub_sq hμ]
    have hdiff : ∀ x, (f x - c) ^ 2 = (f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hdiff, spinExpect_add, spinExpect_const hμ, spinExpect_smul]
    have hzero : spinExpect μ (fun x ↦ f x - m) = 0 := by
      simp only [spinExpect, mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul, m]
      exact sub_self _
    rw [hzero, mul_zero, add_zero]
  linarith [sq_nonneg (m - c)]

lemma spinVar_eq_half_double_sum {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (f : (V → Fin q) → ℝ) :
    spinVar μ f = (1 / 2 : ℝ) * ∑ x, ∑ y, μ x * μ y * (f x - f y) ^ 2 := by
  have h1 : ∀ x y, μ x * μ y * (f x - f y) ^ 2 =
      μ x * (f x) ^ 2 * μ y + μ x * (μ y * (f y) ^ 2) - 2 * ((μ x * f x) * (μ y * f y)) :=
    fun _ _ ↦ by ring
  simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hμ.sum_eq_one, mul_one,
    one_mul]
  simp only [spinVar, spinExpect]; ring

lemma spinExpect_blockHeatBath {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V)
    (f : (V → Fin q) → ℝ) :
    spinExpect μ (blockHeatBath μ S f) = spinExpect μ f := by
  rw [spinExpect, ← sum_fiberwise_pin (fun x ↦ μ x * blockHeatBath μ S f x) Sᶜ]
  rw [spinExpect, ← sum_fiberwise_pin (fun x ↦ μ x * f x) Sᶜ]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · have hzero : ∀ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        μ x = 0 := fun x hx ↦ eq_zero_of_pinMass_eq_zero hμ.nonneg h0 (mem_filter.mp hx).2
    rw [sum_eq_zero (fun x hx ↦ by rw [hzero x hx, zero_mul]),
      sum_eq_zero (fun x hx ↦ by rw [hzero x hx, zero_mul])]
  · have hconst : ∀ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        blockHeatBath μ S f x = spinExpect (condSpinDist μ Sᶜ τ) f := fun x hx ↦ by
      simp only [blockHeatBath, show (fun v : (Sᶜ : Finset V) ↦ x v.1) = τ from
        funext (mem_filter.mp hx).2]
    rw [sum_congr rfl fun x hx ↦ by rw [hconst x hx], ← sum_mul,
      show (∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v), μ x) =
        pinMass μ Sᶜ τ from rfl, spinExpect_condSpinDist_eq_div, mul_div_cancel₀ _ h0]

lemma mul_log_sub_mul_log_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log a - a * Real.log b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    rw [Real.log_div hb.ne' ha_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul; linarith

/-- Nonnegativity of spin-system entropy: `Ent_μ(f) ≥ 0` for any `f ≥ 0`. -/
theorem spinEnt_nonneg {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {f : (V → Fin q) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ spinEnt μ f := by
  set E := spinExpect μ f
  have hE : 0 ≤ E := spinExpect_nonneg hμ.nonneg hf
  rcases eq_or_lt_of_le hE with hE0 | hE_pos
  · have hzero : ∀ x, μ x * f x = 0 := fun x ↦
      (sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hμ.nonneg y) (hf y)).mp
        hE0.symm x (mem_univ x)
    rw [spinEnt, show spinExpect μ f = 0 from hE0.symm, zero_mul, sub_zero]
    exact le_of_eq (sum_eq_zero fun x _ ↦ by rw [← mul_assoc, hzero x, zero_mul]).symm
  · have hstep : ∑ x, μ x * (f x - E) ≤
        ∑ x, μ x * (f x * Real.log (f x) - f x * Real.log E) :=
      sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (mul_log_sub_mul_log_ge (hf x) hE_pos) (hμ.nonneg x)
    have hlhs : ∑ x, μ x * (f x - E) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ.sum_eq_one, one_mul, E, spinExpect]
      exact sub_self _
    have hrhs : ∑ x, μ x * (f x * Real.log (f x) - f x * Real.log E) = spinEnt μ f := by
      simp only [mul_sub, sum_sub_distrib, spinEnt, E, spinExpect, sum_mul]
      congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    linarith

lemma condSpinEnt_nonneg {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V)
    {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ condSpinEnt μ S f := by
  refine sum_nonneg fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · simp [marginalSpinDist, h0]
  · exact mul_nonneg (pinMass_nonneg hμ.nonneg Sᶜ τ)
      (spinEnt_nonneg (isProbDist_condSpinDist hμ
        (lt_of_le_of_ne (pinMass_nonneg hμ.nonneg Sᶜ τ) (Ne.symm h0))) hf)

/-- Chain rule for entropy: `Ent_μ(f) = ENT_μ^S(f) + Ent_μ(K_S f)`. -/
theorem spinEnt_chain_rule {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (S : Finset V)
    (f : (V → Fin q) → ℝ) :
    spinEnt μ f = condSpinEnt μ S f + spinEnt μ (blockHeatBath μ S f) := by
  rw [spinEnt, spinEnt, spinExpect_blockHeatBath hμ S f, condSpinEnt]
  suffices h : ∑ x, μ x * (f x * Real.log (f x)) =
      (∑ τ : (Sᶜ : Finset V) → Fin q,
        marginalSpinDist μ Sᶜ τ * spinEnt (condSpinDist μ Sᶜ τ) f) +
      ∑ x, μ x * (blockHeatBath μ S f x * Real.log (blockHeatBath μ S f x)) by linarith
  rw [← sum_fiberwise_pin (fun x ↦ μ x * (f x * Real.log (f x))) Sᶜ,
    ← sum_fiberwise_pin (fun x ↦ μ x * (blockHeatBath μ S f x *
      Real.log (blockHeatBath μ S f x))) Sᶜ, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  by_cases h0 : pinMass μ Sᶜ τ = 0
  · have hzero : ∀ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        μ x = 0 := fun x hx ↦ eq_zero_of_pinMass_eq_zero hμ.nonneg h0 (mem_filter.mp hx).2
    simp only [marginalSpinDist, h0, zero_mul, zero_add]
    rw [sum_eq_zero (fun x hx ↦ by rw [hzero x hx, zero_mul]),
      sum_eq_zero (fun x hx ↦ by rw [hzero x hx, zero_mul])]
  · have hconst : ∀ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        blockHeatBath μ S f x = spinExpect (condSpinDist μ Sᶜ τ) f := fun x hx ↦ by
      simp only [blockHeatBath, show (fun v : (Sᶜ : Finset V) ↦ x v.1) = τ from
        funext (mem_filter.mp hx).2]
    have hterm2 : ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
        μ x * (blockHeatBath μ S f x * Real.log (blockHeatBath μ S f x)) =
        pinMass μ Sᶜ τ * (spinExpect (condSpinDist μ Sᶜ τ) f *
          Real.log (spinExpect (condSpinDist μ Sᶜ τ) f)) := by
      rw [sum_congr rfl fun x hx ↦ by rw [hconst x hx], ← sum_mul]; rfl
    have hterm1 : pinMass μ Sᶜ τ *
        (∑ x, condSpinDist μ Sᶜ τ x * (f x * Real.log (f x))) =
        ∑ x ∈ univ.filter (fun x : V → Fin q ↦ ∀ v : (Sᶜ : Finset V), x v.1 = τ v),
          μ x * (f x * Real.log (f x)) := by
      simp only [condSpinDist, ite_mul, zero_mul, sum_ite, sum_const_zero, add_zero,
        div_mul_eq_mul_div, ← sum_div, mul_div_cancel₀ _ h0]
    rw [hterm2, marginalSpinDist, spinEnt, mul_sub, hterm1]; ring

lemma blockHeatBath_comp_of_subset {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) (f : (V → Fin q) → ℝ) {x : V → Fin q} :
    blockHeatBath μ S₂ (blockHeatBath μ S₁ f) x = blockHeatBath μ S₂ f x := by
  simp only [blockHeatBath, spinExpect_condSpinDist_eq_div]
  congr 1
  set τ₂ : (S₂ᶜ : Finset V) → Fin q := fun v ↦ x v.1
  have hsub : S₂ᶜ ⊆ S₁ᶜ := Finset.compl_subset_compl.mpr hS
  have hsplit (g : (V → Fin q) → ℝ) :
      ∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v), μ y * g y =
      ∑ τ₁ ∈ univ.filter (fun τ₁ : (S₁ᶜ : Finset V) → Fin q ↦
          ∀ v : (S₂ᶜ : Finset V), τ₁ ⟨v.1, hsub v.2⟩ = τ₂ v),
        ∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), y v.1 = τ₁ v),
          μ y * g y := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v))
      (t := univ.filter (fun τ₁ : (S₁ᶜ : Finset V) → Fin q ↦
          ∀ v : (S₂ᶜ : Finset V), τ₁ ⟨v.1, hsub v.2⟩ = τ₂ v))
      (g := fun y (v : (S₁ᶜ : Finset V)) ↦ y v.1)
      (fun y hy ↦ mem_filter.mpr ⟨mem_univ _, fun v ↦ (mem_filter.mp hy).2 v⟩) (fun y ↦ μ y * g y)
    refine h.symm.trans (sum_congr rfl fun τ₁ hτ₁ ↦ sum_congr ?_ fun _ _ ↦ rfl)
    ext y; simp only [mem_filter, mem_univ, true_and, funext_iff]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨fun v ↦ (h2 ⟨v.1, hsub v.2⟩).trans
      ((mem_filter.mp hτ₁).2 v), h2⟩⟩
  change (∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v),
      μ y * ((∑ z ∈ univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = y v.1),
        μ z * f z) / pinMass μ S₁ᶜ (fun v ↦ y v.1))) =
    ∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v), μ y * f y
  set B : (V → Fin q) → ℝ := fun y ↦
    (∑ z ∈ univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = y v.1),
      μ z * f z) / pinMass μ S₁ᶜ (fun v ↦ y v.1)
  change (∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v), μ y * B y) =
    ∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₂ᶜ : Finset V), y v.1 = τ₂ v), μ y * f y
  rw [hsplit B, hsplit f]
  refine sum_congr rfl fun τ₁ _ ↦ ?_
  by_cases h0 : pinMass μ S₁ᶜ τ₁ = 0
  · have hzero : ∀ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), y v.1 = τ₁ v),
        μ y = 0 := fun y hy ↦ eq_zero_of_pinMass_eq_zero hμ.nonneg h0 (mem_filter.mp hy).2
    rw [sum_eq_zero (fun y hy ↦ by rw [hzero y hy, zero_mul]),
      sum_eq_zero (fun y hy ↦ by rw [hzero y hy, zero_mul])]
  · have hconst : ∀ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), y v.1 = τ₁ v),
        B y = (∑ z ∈ univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = τ₁ v),
          μ z * f z) / pinMass μ S₁ᶜ τ₁ := fun y hy ↦ by
      have heq : (fun v : (S₁ᶜ : Finset V) ↦ y v.1) = τ₁ := funext (mem_filter.mp hy).2
      dsimp only [B]
      have hfilt : univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = y v.1) =
          univ.filter (fun z : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), z v.1 = τ₁ v) := by
        ext z; simp only [mem_filter, mem_univ, true_and]
        exact forall_congr' fun v ↦ by rw [congrFun heq v]
      rw [hfilt, heq]
    rw [sum_congr rfl fun y hy ↦ by rw [hconst y hy], ← sum_mul,
      show (∑ y ∈ univ.filter (fun y : V → Fin q ↦ ∀ v : (S₁ᶜ : Finset V), y v.1 = τ₁ v), μ y) =
        pinMass μ S₁ᶜ τ₁ from rfl, mul_div_cancel₀ _ h0]

lemma spinEnt_congr_support {μ : (V → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {f g : (V → Fin q) → ℝ}
    (hfg : ∀ x, 0 < μ x → f x = g x) : spinEnt μ f = spinEnt μ g := by
  have heq_mul (h : ℝ → ℝ) : ∑ x, μ x * h (f x) = ∑ x, μ x * h (g x) :=
    sum_congr rfl fun x _ ↦ by
      rcases eq_or_lt_of_le (hμ x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [hfg x hpos]
  simp only [spinEnt, spinExpect]
  rw [heq_mul (fun t ↦ t * Real.log t), heq_mul (fun t ↦ t)]

/-- Monotonicity of conditional entropy: `S₁ ⊆ S₂` implies `ENT_μ^{S₁}(f) ≤ ENT_μ^{S₂}(f)`. -/
theorem condSpinEnt_mono {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) {f : (V → Fin q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    condSpinEnt μ S₁ f ≤ condSpinEnt μ S₂ f := by
  have hnonneg : ∀ x, 0 ≤ blockHeatBath μ S₁ f x := fun x ↦ by
    unfold blockHeatBath
    by_cases h0 : pinMass μ S₁ᶜ (fun v ↦ x v.1) = 0
    · simp [spinExpect_condSpinDist_eq_div, h0]
    · exact spinExpect_nonneg (isProbDist_condSpinDist hμ
        (lt_of_le_of_ne (pinMass_nonneg hμ.nonneg _ _) (Ne.symm h0))).nonneg hf
  have h1 := spinEnt_chain_rule hμ S₁ f
  have h2 := spinEnt_chain_rule hμ S₂ f
  have h3 := spinEnt_chain_rule hμ S₂ (blockHeatBath μ S₁ f)
  have h4 : spinEnt μ (blockHeatBath μ S₂ (blockHeatBath μ S₁ f)) =
      spinEnt μ (blockHeatBath μ S₂ f) :=
    spinEnt_congr_support hμ.nonneg fun x _ ↦ blockHeatBath_comp_of_subset hμ hS f
  linarith [condSpinEnt_nonneg hμ S₂ hnonneg]

/-- Variance-entropy comparison: `Var_μ(√f) ≤ Ent_μ(f)` for every `f ≥ 0`. -/
theorem spinVar_sqrt_le_spinEnt {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) {f : (V → Fin q) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : spinVar μ (fun x ↦ √(f x)) ≤ spinEnt μ f := by
  set E := spinExpect μ f
  have hE : 0 ≤ E := spinExpect_nonneg hμ.nonneg hf
  rcases eq_or_lt_of_le hE with hE0 | hE_pos
  · have hvar0 : spinVar μ (fun x ↦ √(f x)) ≤ 0 := by
      rw [spinVar, show spinExpect μ (fun x ↦ (√(f x)) ^ 2) = 0 from by
        simp_rw [spinExpect, Real.sq_sqrt (hf _)]; exact hE0.symm]
      linarith [sq_nonneg (spinExpect μ (fun x ↦ √(f x)))]
    exact hvar0.trans (spinEnt_nonneg hμ hf)
  · set u := √E
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hE_pos
    have hu_sq : u ^ 2 = E := Real.sq_sqrt hE_pos.le
    have hpt (x : V → Fin q) :
        (√(f x) - u) ^ 2 ≤ f x * Real.log (f x) - f x * Real.log E - (f x - E) := by
      set s := √(f x)
      have hs_sq : s ^ 2 = f x := Real.sq_sqrt (hf x)
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (f x)) with hs0 | hs_pos
      · have hs0' : s = 0 := hs0.symm
        have hfx0 : f x = 0 := by rw [← hs_sq, hs0']; norm_num
        change (s - u) ^ 2 ≤ f x * Real.log (f x) - f x * Real.log E - (f x - E)
        rw [hs0', hfx0]; simp [hu_sq]
      · have hfx_pos : 0 < f x := by rw [← hs_sq]; positivity
        have hlog_eq : Real.log (f x) - Real.log E = 2 * Real.log (s / u) := by
          rw [← Real.log_div hfx_pos.ne' hE_pos.ne', ← hs_sq, ← hu_sq, ← div_pow, Real.log_pow]
          ring
        have hineq := mul_log_sub_mul_log_ge (div_pos hs_pos hu_pos).le zero_lt_one
        rw [Real.log_one, mul_zero, sub_zero] at hineq
        have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 * s * u)
        have hlhs : 2 * s * u * (s / u - 1) = 2 * s ^ 2 - 2 * s * u := by
          field_simp [hu_pos.ne']
        have hrhs : 2 * s * u * (s / u * Real.log (s / u)) = 2 * s ^ 2 * Real.log (s / u) := by
          field_simp [hu_pos.ne']
        rw [hlhs, hrhs] at hmul
        have hcomb : f x * Real.log (f x) - f x * Real.log E - (f x - E) - (s - u) ^ 2 =
            2 * s ^ 2 * Real.log (s / u) - (2 * s ^ 2 - 2 * s * u) := by
          rw [← hs_sq, ← hu_sq] at hlog_eq ⊢
          calc s ^ 2 * Real.log (s ^ 2) - s ^ 2 * Real.log (u ^ 2) - (s ^ 2 - u ^ 2) - (s - u) ^ 2
              = s ^ 2 * (Real.log (s ^ 2) - Real.log (u ^ 2)) - (s ^ 2 - u ^ 2) - (s - u) ^ 2 :=
                by ring
            _ = 2 * s ^ 2 * Real.log (s / u) - (2 * s ^ 2 - 2 * s * u) := by
                rw [hlog_eq]; ring
        linarith
    have h1 : spinExpect μ (fun x ↦ (√(f x) - u) ^ 2) ≤
        ∑ x, μ x * (f x * Real.log (f x) - f x * Real.log E - (f x - E)) :=
      sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hμ.nonneg x)
    have h2 : ∑ x, μ x * (f x * Real.log (f x) - f x * Real.log E - (f x - E)) =
        spinEnt μ f := by
      have hterm : ∀ x, μ x * (f x * Real.log (f x) - f x * Real.log E - (f x - E)) =
          μ x * (f x * Real.log (f x)) - (μ x * f x) * Real.log E - (μ x * f x - E * μ x) :=
        fun _ ↦ by ring
      simp_rw [hterm, sum_sub_distrib, ← sum_mul, ← mul_sum, hμ.sum_eq_one, mul_one, spinEnt, E,
        spinExpect]
      ring
    exact (spinVar_le_expect_sub_sq hμ (fun x ↦ √(f x)) u).trans (h1.trans_eq h2)

end SpinPrimitives

end Papers.arxiv_2610_25391
