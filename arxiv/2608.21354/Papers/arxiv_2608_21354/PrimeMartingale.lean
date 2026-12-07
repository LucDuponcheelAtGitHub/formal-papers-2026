module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.CriticalChaos
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Probability.BorelCantelli

/-!
# Macroblock Scales, Largest-Prime Decomposition, and Subgaussian Tail (Section 3.1)

This module formalizes Section 3.1 (up to equation `(3.5)`) of William Verreault, *"Almost sure
upper bound for sums of random multiplicative functions and critical chaos"* (`arXiv:2608.21354v2`),
under standard Lean axioms:

* Macroblock and prime-layer scales `macroLambda` (`Λ_ℓ = ⌈e^ℓ⌉`), `macroEndpoint`
  (`X_ℓ = exp(exp(Λ_ℓ))`), `macroTau0` (`τ_0 = Λ_ℓ - 2ℓ`), `macroJ`
  (`J = Λ_{ℓ+1} - Λ_ℓ + 2ℓ`), `layerTau` (`τ_j = τ_0 + j`), `layerCutoff` (`y_j = exp(exp(τ_j))`),
  and test-point index sets `macroGridIndices` with cardinality bound `(3.1)`;
* Lemma 3.1 (`lemma_largest_prime`): largest-prime decomposition
  `M_f(x) = Ψ_f(x, y_0) + 𝓜_ℓ(x) + 𝓡_ℓ(x)` (`𝓡_ℓ = 0` in the Rademacher model) and `L²` bound
  `𝔼‖𝓡_ℓ(x)‖² ≪ x / y_0`;
* Lemma 3.2 (`lemma_negligible`): almost-sure negligibility of `(‖Ψ_f(x_i, y_0)‖ + ‖𝓡_ℓ(x_i)‖)/√x_i`
  across all sparse-grid points in macroblock `ℓ`;
* Stopped subgaussian tail `measureReal_primeMartingale_gt_and_clock_le` (`eq:main-subgaussian`):
  `ℙ(‖𝓜_ℓ(x)‖ > t ∧ V_ℓ(x) ≤ v) ≤ 2 exp(-t² / (10 v))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Macroblock and prime-layer parameters -/

/-- Macroblock scale `Λ_ℓ = ⌈e^ℓ⌉₊`. -/
def macroLambda (ℓ : ℕ) : ℕ :=
  ⌈Real.exp (ℓ : ℝ)⌉₊

/-- Unapplied definitional equation for `macroLambda`. -/
theorem macroLambda_def : macroLambda = fun ℓ : ℕ ↦ ⌈Real.exp (ℓ : ℝ)⌉₊ := by rfl

/-- Evaluation of `macroLambda`. -/
@[simp]
theorem macroLambda_apply (ℓ : ℕ) : macroLambda ℓ = ⌈Real.exp (ℓ : ℝ)⌉₊ := by rfl

/-- Macroblock endpoint `X_ℓ = exp(exp(Λ_ℓ))`. -/
def macroEndpoint (ℓ : ℕ) : ℝ :=
  Real.exp (Real.exp (macroLambda ℓ : ℝ))

/-- Unapplied definitional equation for `macroEndpoint`. -/
theorem macroEndpoint_def :
    macroEndpoint = fun ℓ : ℕ ↦ Real.exp (Real.exp (macroLambda ℓ : ℝ)) := by rfl

/-- Evaluation of `macroEndpoint`. -/
@[simp]
theorem macroEndpoint_apply (ℓ : ℕ) :
    macroEndpoint ℓ = Real.exp (Real.exp (macroLambda ℓ : ℝ)) := by rfl

/-- Strict domination `2 * ℓ + 1 ≤ Λ_ℓ` for every `ℓ : ℕ`. -/
theorem two_mul_add_one_le_macroLambda (ℓ : ℕ) : 2 * ℓ + 1 ≤ macroLambda ℓ := by
  rw [macroLambda_apply, Nat.add_one_le_iff]
  refine Nat.lt_ceil.mpr ?_
  set x : ℝ := (ℓ : ℝ)
  have hx_nn : 0 ≤ x := Nat.cast_nonneg ℓ
  have h1 : 1 + x / 3 ≤ Real.exp (x / 3) := by linarith [Real.add_one_le_exp (x / 3)]
  have hcube : (1 + x / 3) ^ 3 ≤ Real.exp x := by
    calc (1 + x / 3) ^ 3 ≤ (Real.exp (x / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = Real.exp x := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
  have hpoly : 2 * x < (1 + x / 3) ^ 3 := by
    nlinarith [sq_nonneg (x - 3 / 2), pow_nonneg hx_nn 3]
  have hcast : ((2 * ℓ : ℕ) : ℝ) = 2 * x := by dsimp [x]; push_cast; ring
  rw [hcast]
  exact hpoly.trans_le hcube

/-- Monotonicity of `macroLambda`. -/
theorem macroLambda_mono : Monotone macroLambda := fun a b hab ↦ by
  rw [macroLambda_apply, macroLambda_apply]
  exact Nat.ceil_mono (Real.exp_le_exp.mpr (Nat.cast_le.mpr hab))

/-- Bounds `e^ℓ ≤ Λ_ℓ` and `Λ_ℓ ≤ e^ℓ + 1` on `(macroLambda ℓ : ℝ)`. -/
theorem exp_le_macroLambda_and_le (ℓ : ℕ) :
    Real.exp (ℓ : ℝ) ≤ (macroLambda ℓ : ℝ) ∧ (macroLambda ℓ : ℝ) ≤ Real.exp (ℓ : ℝ) + 1 := by
  rw [macroLambda_apply]
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt : (⌈Real.exp (ℓ : ℝ)⌉₊ : ℝ) < Real.exp (ℓ : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  exact hlt.le

/-- Initial prime-layer log-log time `τ_0 = Λ_ℓ - 2ℓ` (`≥ 1` for all `ℓ`). -/
def macroTau0 (ℓ : ℕ) : ℕ :=
  macroLambda ℓ - 2 * ℓ

/-- Definitional equation for `macroTau0`. -/
theorem macroTau0_apply (ℓ : ℕ) : macroTau0 ℓ = macroLambda ℓ - 2 * ℓ := by rfl

/-- Number of prime layers `J_ℓ = Λ_{ℓ+1} - Λ_ℓ + 2ℓ` in macroblock `ℓ`. -/
def macroJ (ℓ : ℕ) : ℕ :=
  macroLambda (ℓ + 1) - macroLambda ℓ + 2 * ℓ

/-- Definitional equation for `macroJ`. -/
theorem macroJ_apply (ℓ : ℕ) : macroJ ℓ = macroLambda (ℓ + 1) - macroLambda ℓ + 2 * ℓ := by rfl

/-- Layer log-log time `τ_j = τ_0 + j`. -/
def layerTau (ℓ j : ℕ) : ℕ :=
  macroTau0 ℓ + j

/-- Definitional equation for `layerTau`. -/
theorem layerTau_apply (ℓ j : ℕ) : layerTau ℓ j = macroTau0 ℓ + j := by rfl

/-- Layer prime cutoff `y_j = exp(exp(τ_j))`. -/
def layerCutoff (ℓ j : ℕ) : ℝ :=
  Real.exp (Real.exp (layerTau ℓ j : ℝ))

/-- Definitional equation for `layerCutoff`. -/
theorem layerCutoff_apply (ℓ j : ℕ) :
    layerCutoff ℓ j = Real.exp (Real.exp (layerTau ℓ j : ℝ)) := by rfl

/-- Positivity `1 ≤ τ_0` for all `ℓ : ℕ`. -/
theorem one_le_macroTau0 (ℓ : ℕ) : 1 ≤ macroTau0 ℓ := by
  have := two_mul_add_one_le_macroLambda ℓ
  dsimp [macroTau0]
  omega

/-- Exact identity `τ_0 + J_ℓ = Λ_{ℓ+1}`. -/
theorem macroTau0_add_macroJ (ℓ : ℕ) : macroTau0 ℓ + macroJ ℓ = macroLambda (ℓ + 1) := by
  have h1 := two_mul_add_one_le_macroLambda ℓ
  have h2 : macroLambda ℓ ≤ macroLambda (ℓ + 1) := macroLambda_mono (Nat.le_succ ℓ)
  dsimp [macroTau0, macroJ]
  omega

/-- Positivity `1 ≤ J_ℓ` for all `ℓ : ℕ`. -/
theorem one_le_macroJ (ℓ : ℕ) : 1 ≤ macroJ ℓ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · dsimp [macroJ]
    have h0 : macroLambda 0 = 1 := by simp [macroLambda]
    have h1 := two_mul_add_one_le_macroLambda 1
    omega
  · have hle : macroLambda ℓ ≤ macroLambda (ℓ + 1) := macroLambda_mono (Nat.le_succ ℓ)
    dsimp [macroJ]
    omega

/-- Terminal layer cutoff equals next macroblock endpoint: `y_{J_ℓ} = X_{ℓ+1}`. -/
theorem layerCutoff_macroJ (ℓ : ℕ) : layerCutoff ℓ (macroJ ℓ) = macroEndpoint (ℓ + 1) := by
  simp only [layerCutoff, layerTau, macroTau0_add_macroJ, macroEndpoint_apply]

/-- Layer step identity `log y_{j+1} = e · log y_j`. -/
theorem log_layerCutoff_succ (ℓ j : ℕ) :
    Real.log (layerCutoff ℓ (j + 1)) = Real.exp 1 * Real.log (layerCutoff ℓ j) := by
  simp only [layerCutoff, Real.log_exp, layerTau]
  rw [show ((macroTau0 ℓ + (j + 1) : ℕ) : ℝ) = 1 + ((macroTau0 ℓ + j : ℕ) : ℝ) by push_cast; ring,
    Real.exp_add]

/-- Iterated logarithm identity `log₂ y_j = τ_j`. -/
theorem log2_layerCutoff (ℓ j : ℕ) : log2 (layerCutoff ℓ j) = (layerTau ℓ j : ℝ) := by
  simp [layerCutoff, log2_apply]

/-- Strict monotonicity of `j ↦ layerCutoff ℓ j`. -/
theorem layerCutoff_strictMono (ℓ : ℕ) : StrictMono (layerCutoff ℓ) := fun i j hij ↦ by
  dsimp [layerCutoff, layerTau]
  exact Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by exact_mod_cast Nat.add_lt_add_left hij _))

/-- Lower bound `3 ≤ y_j` for all `ℓ, j : ℕ`. -/
theorem three_le_layerCutoff (ℓ j : ℕ) : 3 ≤ layerCutoff ℓ j := by
  dsimp [layerCutoff, layerTau]
  have htau1 : (1 : ℝ) ≤ ((macroTau0 ℓ + j : ℕ) : ℝ) := by
    have := one_le_macroTau0 ℓ
    exact_mod_cast (show 1 ≤ macroTau0 ℓ + j by omega)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 2
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((macroTau0 ℓ + j : ℕ) : ℝ) :=
    h2.trans (Real.exp_le_exp.mpr htau1)
  exact (by norm_num : (3 : ℝ) ≤ 4).trans (h4.trans (Real.exp_le_exp.mpr hexp_ge2))

/-- Lower bound `3 ≤ X_ℓ` for all `ℓ : ℕ`. -/
theorem three_le_macroEndpoint (ℓ : ℕ) : 3 ≤ macroEndpoint ℓ := by
  rw [macroEndpoint_apply]
  have h1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have := two_mul_add_one_le_macroLambda ℓ
    exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 2
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  exact (by norm_num : (3 : ℝ) ≤ 4).trans
    (h4.trans (Real.exp_le_exp.mpr (h2.trans (Real.exp_le_exp.mpr h1))))

/-- Finite set of sparse-grid indices `i` whose test point `x_i = ⌊exp(i^{c₀})⌋₊` falls in the
macroblock `(X_ℓ, X_{ℓ+1}]`. -/
def macroGridIndices (c₀ : ℝ) (ℓ : ℕ) : Finset ℕ :=
  (Finset.range (⌊(2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀)⌋₊ + 1)).filter
    fun i ↦ macroEndpoint ℓ < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ∧
      (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤ macroEndpoint (ℓ + 1)

/-- Exact membership characterization of `macroGridIndices c₀ ℓ` for `c₀ > 0`. -/
theorem mem_macroGridIndices_iff {c₀ : ℝ} (hc₀ : 0 < c₀) {ℓ i : ℕ} :
    i ∈ macroGridIndices c₀ ℓ ↔
      macroEndpoint ℓ < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ∧
        (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤ macroEndpoint (ℓ + 1) := by
  rw [macroGridIndices, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, hle⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · exact Nat.zero_lt_succ _
  · have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
    have hX3 : 3 ≤ macroEndpoint (ℓ + 1) := three_le_macroEndpoint (ℓ + 1)
    have hexp_lt :
        Real.exp ((i : ℝ) ^ c₀) < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) + 1 := by
      rw [RandomMultiplicative.sparseGridPoint_def]
      exact Nat.lt_floor_add_one _
    have hsq_ub : macroEndpoint (ℓ + 1) + 1 ≤ (macroEndpoint (ℓ + 1)) ^ 2 := by nlinarith
    have hexp_le_sq : Real.exp ((i : ℝ) ^ c₀) ≤ (macroEndpoint (ℓ + 1)) ^ 2 := by linarith
    have hlog_le : (i : ℝ) ^ c₀ ≤ 2 * Real.log (macroEndpoint (ℓ + 1)) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_sq
      rw [Real.log_exp, Real.log_pow] at h
      push_cast at h
      exact h
    have hi_le : (i : ℝ) ≤ (2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀) := by
      calc (i : ℝ) = ((i : ℝ) ^ c₀) ^ (1 / c₀) := by
            rw [← Real.rpow_mul hi_pos.le, mul_one_div_cancel hc₀.ne', Real.rpow_one]
        _ ≤ (2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hi_pos.le _) hlog_le (by positivity)
    exact Nat.lt_succ_of_le (Nat.le_floor hi_le)

/-- Grid cardinality bound `(3.1)`: the number of test points in `(X_ℓ, X_{ℓ+1}]` is at most
`2 * (2 * log X_{ℓ+1})^{1/c₀}`. -/
theorem card_macroGridIndices_le {c₀ : ℝ} (hc₀ : 0 < c₀) (ℓ : ℕ) :
    ((macroGridIndices c₀ ℓ).card : ℝ) ≤
      2 * (2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀) := by
  set U : ℝ := (2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀)
  have hX3 : 3 ≤ macroEndpoint (ℓ + 1) := three_le_macroEndpoint (ℓ + 1)
  have hlog_ge1 : 1 ≤ Real.log (macroEndpoint (ℓ + 1)) := by
    rw [macroEndpoint_apply, Real.log_exp]
    exact (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _))
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) (by positivity)
  have hcard_nat : (macroGridIndices c₀ ℓ).card ≤ ⌊U⌋₊ + 1 := by
    calc (macroGridIndices c₀ ℓ).card
        ≤ (Finset.range (⌊U⌋₊ + 1)).card := Finset.card_filter_le _ _
      _ = ⌊U⌋₊ + 1 := Finset.card_range _
  have hcard_r : ((macroGridIndices c₀ ℓ).card : ℝ) ≤ (⌊U⌋₊ : ℝ) + 1 := by
    exact_mod_cast hcard_nat
  have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by positivity)
  linarith

/-- Exponential form of `(3.1)`: `#(macroGridIndices c₀ ℓ) ≤ exp(((4 + log 2) / c₀ + 1) Λ_ℓ)`. -/
theorem card_macroGridIndices_le_exp_macroLambda {c₀ : ℝ} (hc₀ : 0 < c₀) (ℓ : ℕ) :
    ((macroGridIndices c₀ ℓ).card : ℝ) ≤
      Real.exp (((4 + Real.log 2) / c₀ + 1) * (macroLambda ℓ : ℝ)) := by
  have hcard := card_macroGridIndices_le hc₀ ℓ
  have hlam_ge1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have := two_mul_add_one_le_macroLambda ℓ
    exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
  have hlam_succ : (macroLambda (ℓ + 1) : ℝ) ≤ 4 * (macroLambda ℓ : ℝ) := by
    have hb0 := (exp_le_macroLambda_and_le ℓ).1
    have hb1 := (exp_le_macroLambda_and_le (ℓ + 1)).2
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hexp_succ : Real.exp ((ℓ + 1 : ℕ) : ℝ) ≤ 3 * (macroLambda ℓ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
      nlinarith [Real.exp_pos (ℓ : ℝ)]
    linarith
  have hlogX : Real.log (macroEndpoint (ℓ + 1)) = Real.exp (macroLambda (ℓ + 1) : ℝ) := by
    rw [macroEndpoint_apply, Real.log_exp]
  have h2log_pos : 0 < 2 * Real.log (macroEndpoint (ℓ + 1)) := by
    rw [hlogX]; positivity
  have hlog2_gt : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc ((macroGridIndices c₀ ℓ).card : ℝ)
      ≤ 2 * (2 * Real.log (macroEndpoint (ℓ + 1))) ^ (1 / c₀) := hcard
    _ = Real.exp (Real.log 2 + (Real.log 2 + (macroLambda (ℓ + 1) : ℝ)) / c₀) := by
        rw [hlogX, Real.rpow_def_of_pos (by positivity), Real.log_mul two_ne_zero
          (Real.exp_pos _).ne', Real.log_exp, Real.exp_add, Real.exp_log zero_lt_two]
        congr 2; ring
    _ ≤ Real.exp (((4 + Real.log 2) / c₀ + 1) * (macroLambda ℓ : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hnum : Real.log 2 + (macroLambda (ℓ + 1) : ℝ) ≤
            (4 + Real.log 2) * (macroLambda ℓ : ℝ) := by nlinarith
        have hdiv : (Real.log 2 + (macroLambda (ℓ + 1) : ℝ)) / c₀ ≤
            ((4 + Real.log 2) / c₀) * (macroLambda ℓ : ℝ) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hnum hc₀.le
        linarith

/-! ### Section 3.1: Largest prime reduction (Lemmas 3.1–3.2 and Subgaussian Tail) -/

/-- Primes in `(y_0, y_{J_ℓ}]`. -/
def macroPrimes (ℓ : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊).filter (fun p : ℕ ↦ layerCutoff ℓ 0 < (p : ℝ))

/-- Definitional equation for `macroPrimes`. -/
theorem macroPrimes_apply (ℓ : ℕ) :
    macroPrimes ℓ =
      (Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊).filter
        (fun p : ℕ ↦ layerCutoff ℓ 0 < (p : ℝ)) := by rfl

/-- Prime martingale main term `𝓜_ℓ(x) = ∑_{y_0 < p ≤ y_J} f(p) Ψ_f'(x/p, p)`. -/
def primeMartingale {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ : ℕ) (x : ℝ) (ω : Ω) : ℂ :=
  ∑ p ∈ macroPrimes ℓ, f p ω * RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω

/-- Definitional equation for `primeMartingale`. -/
theorem primeMartingale_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ : ℕ) (x : ℝ) (ω : Ω) :
    primeMartingale f ℓ x ω =
      ∑ p ∈ macroPrimes ℓ,
        f p ω * RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω := by rfl

/-- Repeated-prime remainder `𝓡_ℓ(x)`: equals `∑_{y_0 < p ≤ y_J} ∑_{k ≥ 2, p^k ≤ x} f(p)^k
Ψ_f'(x/p^k, p)` in the Steinhaus model and `0` identically in the Rademacher model. -/
def primeRemainder {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ : ℕ) (x : ℝ) (ω : Ω) : ℂ :=
  ∑ p ∈ macroPrimes ℓ, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
    if ((p ^ k : ℕ) : ℝ) ≤ x then
      f (p ^ k) ω * RandomMultiplicative.strictSmoothSum f (x / ((p ^ k : ℕ) : ℝ)) (p : ℝ) ω
    else 0

/-- Predictable quadratic variation (clock) `V_ℓ(x) = ∑_{y_0 < p ≤ y_J} ‖Ψ_f'(x/p, p)‖²`. -/
def primeQuadraticClock {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  ∑ p ∈ macroPrimes ℓ, ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2

/-- Definitional equation for `primeQuadraticClock`. -/
theorem primeQuadraticClock_apply {Ω : Type*} (f : ℕ → Ω → ℂ) (ℓ : ℕ) (x : ℝ) (ω : Ω) :
    primeQuadraticClock f ℓ x ω =
      ∑ p ∈ macroPrimes ℓ,
        ‖RandomMultiplicative.strictSmoothSum f (x / (p : ℝ)) (p : ℝ) ω‖ ^ 2 := by rfl

/-- In the Rademacher model, `primeRemainder` vanishes identically (`main.tex:782`). -/
theorem primeRemainder_eq_zero_of_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRademacherRandomMult μ f)
    (ℓ : ℕ) (x : ℝ) (ω : Ω) :
    primeRemainder f ℓ x ω = 0 := by
  dsimp [primeRemainder]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hnot_sq : ¬ Squarefree (p ^ k) := fun hsq ↦
    hp_prime.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [sq] using pow_dvd_pow p hk2)))
  simp [hf.apply_of_not_squarefree hnot_sq ω]

/-- In the Steinhaus model, `primeRemainder` uses `f(p)^k` (`main.tex:776-780`). -/
theorem primeRemainder_eq_of_steinhaus {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsSteinhausRandomMult μ f)
    (ℓ : ℕ) (x : ℝ) (ω : Ω) :
    primeRemainder f ℓ x ω =
      ∑ p ∈ macroPrimes ℓ, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
        if ((p ^ k : ℕ) : ℝ) ≤ x then
          f p ω ^ k * RandomMultiplicative.strictSmoothSum f (x / ((p ^ k : ℕ) : ℝ)) (p : ℝ) ω
        else 0 := by
  dsimp [primeRemainder]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [hf.map_pow p k ω]

/-- Unique factorization recovery for `p ^ k * m` when `P(m) < p` and `k, m ≥ 1`. -/
theorem largestPrimeFactor_pow_mul_of_lt {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hm1 : 1 ≤ m) (hmp : (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ)) :
    RandomMultiplicative.largestPrimeFactor (p ^ k * m) = p ∧
      (p ^ k * m).factorization p = k ∧
      (p ^ k * m) / p ^ k = m ∧
      Nat.Coprime (p ^ k) m := by
  have hm0 : m ≠ 0 := by omega
  have hmp_nat : RandomMultiplicative.largestPrimeFactor m < p := Nat.cast_lt.mp hmp
  have hp_ndvd_m : ¬ p ∣ m := fun hdvd ↦ by
    have := RandomMultiplicative.prime_le_largestPrimeFactor hp hm0 hdvd
    omega
  have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left k
  have hprod_ge2 : 2 ≤ p ^ k * m := by
    have hp2 : 2 ≤ p ^ k := ( hp.two_le ).trans (Nat.le_self_pow (by omega) p)
    nlinarith
  have hprod0 : p ^ k * m ≠ 0 := by omega
  have hp_dvd_prod : p ∣ p ^ k * m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  have hp_le_P : p ≤ RandomMultiplicative.largestPrimeFactor (p ^ k * m) :=
    RandomMultiplicative.prime_le_largestPrimeFactor hp hprod0 hp_dvd_prod
  have hP_le_p : RandomMultiplicative.largestPrimeFactor (p ^ k * m) ≤ p := by
    have hP_prime := RandomMultiplicative.prime_largestPrimeFactor hprod_ge2
    have hP_dvd := RandomMultiplicative.largestPrimeFactor_dvd (p ^ k * m)
    rcases hP_prime.dvd_mul.mp hP_dvd with hd1 | hd2
    · exact ((Nat.prime_dvd_prime_iff_eq hP_prime hp).mp (hP_prime.dvd_of_dvd_pow hd1)).le
    · exact (RandomMultiplicative.prime_le_largestPrimeFactor hP_prime hm0 hd2).trans hmp_nat.le
  have hfac_m : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m
  have hfac : (p ^ k * m).factorization p = k := by
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, hfac_m, add_zero]
  exact ⟨by omega, hfac, Nat.mul_div_right m (pow_pos hp.pos k), hcop⟩

private lemma two_le_of_layerCutoff_lt_largestPrimeFactor {ℓ n : ℕ} (hn1 : 1 ≤ n)
    (hgt : layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ)) : 2 ≤ n := by
  by_contra hlt2
  have hn_eq1 : n = 1 := by omega
  subst hn_eq1
  have hy0_ge3 : 3 ≤ layerCutoff ℓ 0 := three_le_layerCutoff ℓ 0
  simp only [RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one] at hgt
  linarith

private lemma primeMartingale_eq_sum_filter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {ℓ : ℕ} {x : ℝ} (hx : x ≤ macroEndpoint (ℓ + 1)) (ω : Ω) :
    primeMartingale f ℓ x ω =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
          n.factorization (RandomMultiplicative.largestPrimeFactor n) = 1), f n ω := by
  by_cases hx1 : x < 1
  · have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hfl0, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
    dsimp [primeMartingale]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
    have hdiv_lt1 : x / (p : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [RandomMultiplicative.strictSmoothSum_def, Nat.floor_eq_zero.mpr hdiv_lt1]
    simp
  · push Not at hx1
    have hx0 : 0 ≤ x := by linarith
    rw [← layerCutoff_macroJ ℓ] at hx
    dsimp [primeMartingale]
    simp_rw [RandomMultiplicative.strictSmoothSum_def, Finset.mul_sum]
    rw [← Finset.sum_sigma (s := macroPrimes ℓ)
      (t := fun p ↦ (Finset.Icc 1 ⌊x / (p : ℝ)⌋₊).filter
        (fun m ↦ (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ)))
      (f := fun pm ↦ f pm.1 ω * f pm.2 ω)]
    refine Finset.sum_bij (fun pm _ ↦ pm.1 * pm.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, m⟩ hpm
      rcases Finset.mem_sigma.mp hpm with ⟨hp_mem, hm_mem⟩
      dsimp only at hp_mem hm_mem ⊢
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_le, hp_gt0⟩
      rcases Finset.mem_filter.mp hm_mem with ⟨hm_Icc, hm_lt⟩
      rcases Finset.mem_Icc.mp hm_Icc with ⟨hm1, hm_fl⟩
      have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
      have hm_le_div : (m : ℝ) ≤ x / (p : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hx0 hp_pos.le)).mp hm_fl
      have hpm_le_x : ((p * m : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ hp_pos).mp hm_le_div
      have hpm_Icc : p * m ∈ Finset.Icc 1 ⌊x⌋₊ :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_p.pos hm1, (Nat.le_floor_iff hx0).mpr hpm_le_x⟩
      have hdec := largestPrimeFactor_pow_mul_of_lt hp_p le_rfl hm1 hm_lt
      rw [pow_one] at hdec
      refine Finset.mem_filter.mpr ⟨hpm_Icc, ?_, ?_⟩
      · rw [hdec.1]; exact hp_gt0
      · rw [hdec.1]; exact hdec.2.1
    · rintro ⟨p₁, m₁⟩ h1 ⟨p₂, m₂⟩ h2 heq
      rcases Finset.mem_sigma.mp h1 with ⟨hp1, hm1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hp2, hm2⟩
      dsimp only at heq hp1 hm1 hp2 hm2
      have hp1_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp1).1
      have hp2_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp2).1
      have hd1 := largestPrimeFactor_pow_mul_of_lt hp1_p le_rfl
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1 (Finset.mem_filter.mp hm1).2
      have hd2 := largestPrimeFactor_pow_mul_of_lt hp2_p le_rfl
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1 (Finset.mem_filter.mp hm2).2
      rw [pow_one] at hd1 hd2
      have hp_eq : p₁ = p₂ := by rw [← hd1.1, heq, hd2.1]
      subst hp_eq
      have hm_eq : m₁ = m₂ := by rw [← hd1.2.2.1, heq, hd2.2.2.1]
      subst hm_eq; rfl
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hp_gt0, hfac1⟩
      rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hn_fl⟩
      set p := RandomMultiplicative.largestPrimeFactor n
      have hy0_ge3 : 3 ≤ layerCutoff ℓ 0 := three_le_layerCutoff ℓ 0
      have hn2 : 2 ≤ n := two_le_of_layerCutoff_lt_largestPrimeFactor hn1 hp_gt0
      have hp_p : p.Prime := RandomMultiplicative.prime_largestPrimeFactor hn2
      have hp_le_n : p ≤ n :=
        Nat.le_of_dvd hn1 (RandomMultiplicative.largestPrimeFactor_dvd n)
      have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn_fl
      have hp_le_yJ : p ≤ ⌊layerCutoff ℓ (macroJ ℓ)⌋₊ :=
        (Nat.le_floor_iff (by linarith)).mpr
          (((Nat.cast_le.mpr hp_le_n).trans hn_le_x).trans hx)
      have hp_mem : p ∈ macroPrimes ℓ :=
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_yJ, hp_p⟩, hp_gt0⟩
      set m := n / p
      have hmul : p * m = n := by
        have h := Nat.ordProj_mul_ordCompl_eq_self n p
        rwa [hfac1, pow_one] at h
      have hm0 : m ≠ 0 := fun h ↦ (by omega : n ≠ 0) (by simp [← hmul, h])
      have hp_ndvd_m : ¬ p ∣ m := by
        have h := Nat.not_dvd_ordCompl hp_p (by omega : n ≠ 0)
        rwa [hfac1, pow_one] at h
      have hm_lt : (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ) := by
        by_cases hm2 : 2 ≤ m
        · have hq_p := RandomMultiplicative.prime_largestPrimeFactor hm2
          have hq_dvd_m := RandomMultiplicative.largestPrimeFactor_dvd m
          have hq_le : RandomMultiplicative.largestPrimeFactor m ≤ p :=
            RandomMultiplicative.prime_le_largestPrimeFactor hq_p (by omega)
              (hq_dvd_m.trans ⟨p, by rw [← hmul, mul_comm]⟩)
          have hne : RandomMultiplicative.largestPrimeFactor m ≠ p :=
            fun he ↦ hp_ndvd_m (he ▸ hq_dvd_m)
          exact_mod_cast lt_of_le_of_ne hq_le hne
        · have hm_eq1 : m = 1 := by have := Nat.pos_of_ne_zero hm0; omega
          rw [hm_eq1, RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one]
          exact_mod_cast hp_p.one_lt
      have hm_le_fl : m ≤ ⌊x / (p : ℝ)⌋₊ := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
        refine (Nat.le_floor_iff (div_nonneg hx0 hp_pos.le)).mpr ?_
        rw [le_div_iff₀ hp_pos, mul_comm, ← Nat.cast_mul, hmul]
        exact hn_le_x
      exact ⟨⟨p, m⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm_le_fl⟩, hm_lt⟩⟩, hmul⟩
    · rintro ⟨p, m⟩ hpm
      rcases Finset.mem_sigma.mp hpm with ⟨hp_mem, hm_mem⟩
      dsimp only at hp_mem hm_mem ⊢
      have hp_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp_mem).1
      have hdec := largestPrimeFactor_pow_mul_of_lt hp_p le_rfl
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1 (Finset.mem_filter.mp hm_mem).2
      rw [pow_one] at hdec
      exact (hf.map_mul_of_coprime hdec.2.2.2 ω).symm

private lemma primeRemainder_eq_sum_filter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {ℓ : ℕ} {x : ℝ} (hx : x ≤ macroEndpoint (ℓ + 1)) (ω : Ω) :
    primeRemainder f ℓ x ω =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
          2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n)), f n ω := by
  by_cases hx1 : x < 1
  · have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    rw [primeRemainder, hfl0]
    simp
  · push Not at hx1
    have hx0 : 0 ≤ x := by linarith
    rw [← layerCutoff_macroJ ℓ] at hx
    have hdrop_ite : primeRemainder f ℓ x ω =
        ∑ p ∈ macroPrimes ℓ, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
          ∑ m ∈ (Finset.Icc 1 ⌊x / ((p ^ k : ℕ) : ℝ)⌋₊).filter
              (fun m ↦ (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ)),
            f (p ^ k) ω * f m ω := by
      dsimp [primeRemainder]
      refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hpk
      · rw [RandomMultiplicative.strictSmoothSum_def, Finset.mul_sum]
      · push Not at hpk
        have hp_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
        have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_p.pos k
        have hlt1 : x / ((p ^ k : ℕ) : ℝ) < 1 := (div_lt_one hpk_pos).mpr hpk
        rw [Nat.floor_eq_zero.mpr hlt1]
        simp
    rw [hdrop_ite]
    let innerM : ℕ → ℕ → Finset ℕ := fun p k ↦
      (Finset.Icc 1 ⌊x / ((p ^ k : ℕ) : ℝ)⌋₊).filter
        (fun m ↦ (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ))
    have hsig1 : (∑ p ∈ macroPrimes ℓ, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
          ∑ m ∈ innerM p k, f (p ^ k) ω * f m ω) =
        ∑ p ∈ macroPrimes ℓ,
          ∑ km ∈ (Finset.Icc 2 ⌊x⌋₊).sigma (innerM p), f (p ^ km.1) ω * f km.2 ω :=
      Finset.sum_congr rfl fun p _ ↦
        (Finset.sum_sigma (Finset.Icc 2 ⌊x⌋₊) (innerM p)
          (fun km ↦ f (p ^ km.1) ω * f km.2 ω)).symm
    have hsig2 : (∑ p ∈ macroPrimes ℓ,
          ∑ km ∈ (Finset.Icc 2 ⌊x⌋₊).sigma (innerM p), f (p ^ km.1) ω * f km.2 ω) =
        ∑ pkm ∈ (macroPrimes ℓ).sigma (fun p ↦ (Finset.Icc 2 ⌊x⌋₊).sigma (innerM p)),
          f (pkm.1 ^ pkm.2.1) ω * f pkm.2.2 ω :=
      (Finset.sum_sigma (macroPrimes ℓ) (fun p ↦ (Finset.Icc 2 ⌊x⌋₊).sigma (innerM p))
        (fun pkm ↦ f (pkm.1 ^ pkm.2.1) ω * f pkm.2.2 ω)).symm
    change (∑ p ∈ macroPrimes ℓ, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
      ∑ m ∈ innerM p k, f (p ^ k) ω * f m ω) = _
    rw [hsig1, hsig2]
    refine Finset.sum_bij (fun pkm _ ↦ pkm.1 ^ pkm.2.1 * pkm.2.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, ⟨k, m⟩⟩ hpkm
      rcases Finset.mem_sigma.mp hpkm with ⟨hp_mem, hkm_mem⟩
      rcases Finset.mem_sigma.mp hkm_mem with ⟨hk_Icc, hm_mem⟩
      dsimp only at hp_mem hk_Icc hm_mem ⊢
      rcases Finset.mem_filter.mp hp_mem with ⟨hp_le, hp_gt0⟩
      rcases Finset.mem_Icc.mp hk_Icc with ⟨hk2, _⟩
      rcases Finset.mem_filter.mp hm_mem with ⟨hm_Icc, hm_lt⟩
      rcases Finset.mem_Icc.mp hm_Icc with ⟨hm1, hm_fl⟩
      have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le
      have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_p.pos k
      have hm_le_div : (m : ℝ) ≤ x / ((p ^ k : ℕ) : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hx0 hpk_pos.le)).mp hm_fl
      have hprod_le_x : ((p ^ k * m : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul, mul_comm]
        exact (le_div_iff₀ hpk_pos).mp hm_le_div
      have hIcc : p ^ k * m ∈ Finset.Icc 1 ⌊x⌋₊ :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hp_p.pos k) hm1,
          (Nat.le_floor_iff hx0).mpr hprod_le_x⟩
      have hdec := largestPrimeFactor_pow_mul_of_lt (k := k) hp_p (by omega) hm1 hm_lt
      refine Finset.mem_filter.mpr ⟨hIcc, ?_, ?_⟩
      · rw [hdec.1]; exact hp_gt0
      · rw [hdec.1, hdec.2.1]; exact hk2
    · rintro ⟨p₁, ⟨k₁, m₁⟩⟩ h1 ⟨p₂, ⟨k₂, m₂⟩⟩ h2 heq
      rcases Finset.mem_sigma.mp h1 with ⟨hp1, hkm1⟩
      rcases Finset.mem_sigma.mp hkm1 with ⟨hk1, hm1⟩
      rcases Finset.mem_sigma.mp h2 with ⟨hp2, hkm2⟩
      rcases Finset.mem_sigma.mp hkm2 with ⟨hk2, hm2⟩
      dsimp only at heq hp1 hk1 hm1 hp2 hk2 hm2
      have hp1_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp1).1
      have hp2_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp2).1
      have hk1_ge := (Finset.mem_Icc.mp hk1).1
      have hk2_ge := (Finset.mem_Icc.mp hk2).1
      have hd1 := largestPrimeFactor_pow_mul_of_lt (k := k₁) hp1_p (by omega)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1 (Finset.mem_filter.mp hm1).2
      have hd2 := largestPrimeFactor_pow_mul_of_lt (k := k₂) hp2_p (by omega)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1 (Finset.mem_filter.mp hm2).2
      have hp_eq : p₁ = p₂ := by rw [← hd1.1, heq, hd2.1]
      subst hp_eq
      have hk_eq : k₁ = k₂ := by rw [← hd1.2.1, heq, hd2.2.1]
      subst hk_eq
      have hm_eq : m₁ = m₂ := by rw [← hd1.2.2.1, heq, hd2.2.2.1]
      subst hm_eq; rfl
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hp_gt0, hk2⟩
      rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hn_fl⟩
      set p := RandomMultiplicative.largestPrimeFactor n
      have hy0_ge3 : 3 ≤ layerCutoff ℓ 0 := three_le_layerCutoff ℓ 0
      have hn2 : 2 ≤ n := two_le_of_layerCutoff_lt_largestPrimeFactor hn1 hp_gt0
      have hp_p : p.Prime := RandomMultiplicative.prime_largestPrimeFactor hn2
      have hp_le_n : p ≤ n :=
        Nat.le_of_dvd hn1 (RandomMultiplicative.largestPrimeFactor_dvd n)
      have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn_fl
      have hp_le_yJ : p ≤ ⌊layerCutoff ℓ (macroJ ℓ)⌋₊ :=
        (Nat.le_floor_iff (by linarith)).mpr
          (((Nat.cast_le.mpr hp_le_n).trans hn_le_x).trans hx)
      have hp_mem : p ∈ macroPrimes ℓ :=
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le_yJ, hp_p⟩, hp_gt0⟩
      set k := n.factorization p
      have hk2' : 2 ≤ k := hk2
      set m := n / p ^ k
      have hmul : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm0 : m ≠ 0 := fun h ↦ (by omega : n ≠ 0) (by simp [← hmul, h])
      have hk_le_fl : k ≤ ⌊x⌋₊ := by
        have hk_lt : k < 2 ^ k := Nat.lt_pow_self one_lt_two
        have h2_le_p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_p.two_le k
        have hpk_le_n : p ^ k ≤ n := Nat.le_of_dvd hn1 ⟨m, hmul.symm⟩
        omega
      have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_p (by omega)
      have hm_lt : (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ) := by
        by_cases hm2 : 2 ≤ m
        · have hq_p := RandomMultiplicative.prime_largestPrimeFactor hm2
          have hq_dvd_m := RandomMultiplicative.largestPrimeFactor_dvd m
          have hq_le : RandomMultiplicative.largestPrimeFactor m ≤ p :=
            RandomMultiplicative.prime_le_largestPrimeFactor hq_p (by omega)
              (hq_dvd_m.trans ⟨p ^ k, by rw [← hmul, mul_comm]⟩)
          have hne : RandomMultiplicative.largestPrimeFactor m ≠ p :=
            fun he ↦ hp_ndvd_m (he ▸ hq_dvd_m)
          exact_mod_cast lt_of_le_of_ne hq_le hne
        · have hm_eq1 : m = 1 := by have := Nat.pos_of_ne_zero hm0; omega
          rw [hm_eq1, RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one]
          exact_mod_cast hp_p.one_lt
      have hm_le_fl : m ≤ ⌊x / ((p ^ k : ℕ) : ℝ)⌋₊ := by
        have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_p.pos k
        refine (Nat.le_floor_iff (div_nonneg hx0 hpk_pos.le)).mpr ?_
        rw [le_div_iff₀ hpk_pos, mul_comm, ← Nat.cast_mul, hmul]
        exact hn_le_x
      exact ⟨⟨p, ⟨k, m⟩⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk2', hk_le_fl⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, hm_le_fl⟩, hm_lt⟩⟩⟩, hmul⟩
    · rintro ⟨p, ⟨k, m⟩⟩ hpkm
      rcases Finset.mem_sigma.mp hpkm with ⟨hp_mem, hkm_mem⟩
      rcases Finset.mem_sigma.mp hkm_mem with ⟨hk_Icc, hm_mem⟩
      dsimp only at hp_mem hk_Icc hm_mem ⊢
      have hp_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp_mem).1
      have hk2 := (Finset.mem_Icc.mp hk_Icc).1
      have hdec := largestPrimeFactor_pow_mul_of_lt (k := k) hp_p (by omega)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1 (Finset.mem_filter.mp hm_mem).2
      exact (hf.map_mul_of_coprime hdec.2.2.2 ω).symm

private lemma sum_Icc_inv_sq_tail_le (M K : ℕ) (hM : 1 ≤ M) :
    (∑ p ∈ Finset.Icc (M + 1) K, (1 / (p : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
  by_cases hMK : K < M + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · obtain ⟨d, rfl⟩ : ∃ d, K = M + d := ⟨K - M, by omega⟩
    clear hMK
    have htel : (∑ p ∈ Finset.Icc (M + 1) (M + d), (1 / (p : ℝ) ^ 2)) ≤
        1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ) := by
      induction d with
      | zero =>
        rw [Nat.add_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        simp
      | succ d ih =>
        have hsplit : Finset.Icc (M + 1) (M + (d + 1)) =
            insert (M + d + 1) (Finset.Icc (M + 1) (M + d)) := by
          ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + d + 1 ∉ Finset.Icc (M + 1) (M + d) := by simp [Finset.mem_Icc]
        rw [hsplit, Finset.sum_insert hnot]
        set a := M + d
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
        have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((a + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) := by
          have hsub : 1 / (a : ℝ) - 1 / ((a + 1 : ℕ) : ℝ) =
              1 / ((a : ℝ) * ((a + 1 : ℕ) : ℝ)) := by
            field_simp [ha_pos.ne', ha1_pos.ne']; push_cast; ring
          rw [hsub]
          refine one_div_le_one_div_of_le (mul_pos ha_pos ha1_pos) ?_
          push_cast; nlinarith
        have hcast : ((M + (d + 1) : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) := rfl
        rw [hcast]
        linarith
    have hnn : (0 : ℝ) ≤ 1 / ((M + d : ℕ) : ℝ) := by positivity
    linarith

/-- **Largest prime decomposition and remainder second moment (Lemma 3.1).** There exists an
absolute constant `C > 0` (`C = 2`) such that for any Steinhaus or Rademacher RMF `f`, every
`ℓ : ℕ`, and every `x ≤ X_{ℓ+1}`:
1. `M_f(x) = Ψ_f(x, y_0) + 𝓜_ℓ(x) + 𝓡_ℓ(x)` pointwise;
2. If `0 ≤ x`, `∫ ω, ‖𝓡_ℓ(x)(ω)‖² dμ ≤ C * x / y_0`. -/
theorem lemma_largest_prime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f) :
    ∃ C > (0 : ℝ), ∀ (ℓ : ℕ) ⦃x : ℝ⦄, x ≤ macroEndpoint (ℓ + 1) →
      (∀ ω : Ω, RandomMultiplicative.partialSum f x ω =
        RandomMultiplicative.smoothSum f x (layerCutoff ℓ 0) ω +
          primeMartingale f ℓ x ω + primeRemainder f ℓ x ω) ∧
      (0 ≤ x → ∫ ω, ‖primeRemainder f ℓ x ω‖ ^ 2 ∂μ ≤ C * x / layerCutoff ℓ 0) := by
  refine ⟨2, zero_lt_two, fun ℓ x hx ↦ ⟨?_, ?_⟩⟩
  · intro ω
    rw [primeMartingale_eq_sum_filter hf hx ω, primeRemainder_eq_sum_filter hf hx ω,
      RandomMultiplicative.partialSum_def, RandomMultiplicative.smoothSum_def]
    set S := Finset.Icc 1 ⌊x⌋₊
    set P0 : ℕ → Prop := fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ layerCutoff ℓ 0
    set P1 : ℕ → Prop := fun n ↦
      layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
        n.factorization (RandomMultiplicative.largestPrimeFactor n) = 1
    set P2 : ℕ → Prop := fun n ↦
      layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
        2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n)
    have hdisj12 : Disjoint (S.filter P1) (S.filter P2) := by
      rw [Finset.disjoint_filter]
      intro n _ h1 h2; omega
    have hdisj0 : Disjoint (S.filter P0) (S.filter P1 ∪ S.filter P2) := by
      rw [Finset.disjoint_left]
      intro n h0 h12
      have hle := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · linarith [(Finset.mem_filter.mp h1).2.1]
      · linarith [(Finset.mem_filter.mp h2).2.1]
    have hunion : S = S.filter P0 ∪ (S.filter P1 ∪ S.filter P2) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hn ↦ ?_, fun h ↦ by rcases h with ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ <;> exact hn⟩
      by_cases hle : P0 n
      · exact Or.inl ⟨hn, hle⟩
      · have hgt : layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) :=
          not_le.mp hle
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn2 : 2 ≤ n := two_le_of_layerCutoff_lt_largestPrimeFactor hn1 hgt
        have hp_p := RandomMultiplicative.prime_largestPrimeFactor hn2
        have hdvd := RandomMultiplicative.largestPrimeFactor_dvd n
        have hk1 : 1 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n) :=
          hp_p.factorization_pos_of_dvd (by omega) hdvd
        by_cases hk_eq1 : n.factorization (RandomMultiplicative.largestPrimeFactor n) = 1
        · exact Or.inr (Or.inl ⟨hn, hgt, hk_eq1⟩)
        · exact Or.inr (Or.inr ⟨hn, hgt, by omega⟩)
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj0, Finset.sum_union hdisj12, add_assoc]
  · intro hx0
    have heq_fn : (fun ω ↦ ‖primeRemainder f ℓ x ω‖ ^ 2) =
        fun ω ↦ ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
            2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n)), f n ω‖ ^ 2 :=
      funext fun ω ↦ by rw [primeRemainder_eq_sum_filter hf hx ω]
    rw [heq_fn]
    set S2 := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
        2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n))
    have hl2 := hf.integral_norm_sum_sq_le S2
    set M := ⌊layerCutoff ℓ 0⌋₊
    have hy0_ge3 : 3 ≤ layerCutoff ℓ 0 := three_le_layerCutoff ℓ 0
    have hM_ge3 : 3 ≤ M := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hy0_ge3)
    let T := (Finset.Icc (M + 1) ⌊x⌋₊).sigma fun p ↦ Finset.Icc 1 (⌊x⌋₊ / p ^ 2)
    have hcard_le : S2.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun n ↦ ⟨RandomMultiplicative.largestPrimeFactor n,
          n / (RandomMultiplicative.largestPrimeFactor n) ^ 2⟩)
        (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hn ⊢
        rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hp_gt0, hk2⟩
        rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hn_fl⟩
        set p := RandomMultiplicative.largestPrimeFactor n
        have hn2 : 2 ≤ n := two_le_of_layerCutoff_lt_largestPrimeFactor hn1 hp_gt0
        have hp_p := RandomMultiplicative.prime_largestPrimeFactor hn2
        have hp_gt_M : M < p := by
          have hM_le_y0 : (M : ℝ) ≤ layerCutoff ℓ 0 := Nat.floor_le (by linarith)
          exact_mod_cast (hM_le_y0.trans_lt hp_gt0)
        have hp_le_n : p ≤ n := Nat.le_of_dvd hn1 (RandomMultiplicative.largestPrimeFactor_dvd n)
        have hp2_dvd : p ^ 2 ∣ n := (hp_p.pow_dvd_iff_le_factorization (by omega)).mpr hk2
        have hq_pos : 1 ≤ n / p ^ 2 := Nat.div_pos (Nat.le_of_dvd hn1 hp2_dvd) (pow_pos hp_p.pos 2)
        have hq_le : n / p ^ 2 ≤ ⌊x⌋₊ / p ^ 2 := Nat.div_le_div_right hn_fl
        exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hp_gt_M, hp_le_n.trans hn_fl⟩,
          Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
      · rw [Finset.mem_coe] at hn₁ hn₂
        rcases Finset.mem_filter.mp hn₁ with ⟨hn1_Icc, hp1_gt0, hk1⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨hn2_Icc, hp2_gt0, hk2⟩
        have hn1_1 := (Finset.mem_Icc.mp hn1_Icc).1
        have hn2_1 := (Finset.mem_Icc.mp hn2_Icc).1
        have hn1_2 : 2 ≤ n₁ := by
          rcases eq_or_lt_of_le hn1_1 with rfl | hgt
          · simp only [RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one] at hp1_gt0
            linarith
          · omega
        have hn2_2 : 2 ≤ n₂ := by
          rcases eq_or_lt_of_le hn2_1 with rfl | hgt
          · simp only [RandomMultiplicative.largestPrimeFactor_one, Nat.cast_one] at hp2_gt0
            linarith
          · omega
        have hp1_p := RandomMultiplicative.prime_largestPrimeFactor hn1_2
        have hp2_p := RandomMultiplicative.prime_largestPrimeFactor hn2_2
        have hd1 : (RandomMultiplicative.largestPrimeFactor n₁) ^ 2 ∣ n₁ :=
          (hp1_p.pow_dvd_iff_le_factorization (by omega)).mpr hk1
        have hd2 : (RandomMultiplicative.largestPrimeFactor n₂) ^ 2 ∣ n₂ :=
          (hp2_p.pow_dvd_iff_le_factorization (by omega)).mpr hk2
        dsimp only at heq
        have hp_eq : RandomMultiplicative.largestPrimeFactor n₁ =
            RandomMultiplicative.largestPrimeFactor n₂ := (Sigma.mk.inj_iff.mp heq).1
        have hq_eq : n₁ / (RandomMultiplicative.largestPrimeFactor n₁) ^ 2 =
            n₂ / (RandomMultiplicative.largestPrimeFactor n₂) ^ 2 :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        calc n₁ = (RandomMultiplicative.largestPrimeFactor n₁) ^ 2 *
              (n₁ / (RandomMultiplicative.largestPrimeFactor n₁) ^ 2) :=
              (Nat.mul_div_cancel' hd1).symm
          _ = (RandomMultiplicative.largestPrimeFactor n₂) ^ 2 *
              (n₂ / (RandomMultiplicative.largestPrimeFactor n₂) ^ 2) := by
              rw [hq_eq, hp_eq]
          _ = n₂ := Nat.mul_div_cancel' hd2
    have hT_card_r : (T.card : ℝ) ≤ x / (M : ℝ) := by
      have hT_eq : T.card = ∑ p ∈ Finset.Icc (M + 1) ⌊x⌋₊, (⌊x⌋₊ / p ^ 2) := by
        simp [T, Finset.card_sigma, Nat.card_Icc]
      rw [hT_eq, Nat.cast_sum]
      calc ∑ p ∈ Finset.Icc (M + 1) ⌊x⌋₊, ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ)
          ≤ ∑ p ∈ Finset.Icc (M + 1) ⌊x⌋₊, x * (1 / (p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
            have hp_r_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
            have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_r_pos
            have h1 : ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ (p ^ 2)
            have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
            rw [mul_one_div, le_div_iff₀ hp_pos]
            linarith
        _ = x * ∑ p ∈ Finset.Icc (M + 1) ⌊x⌋₊, (1 / (p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ x * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le M ⌊x⌋₊ (by omega)) hx0
        _ = x / (M : ℝ) := mul_one_div x (M : ℝ)
    have hM_half : layerCutoff ℓ 0 / 2 ≤ (M : ℝ) := by
      have := Nat.lt_floor_add_one (layerCutoff ℓ 0)
      linarith
    calc ∫ ω, ‖∑ n ∈ S2, f n ω‖ ^ 2 ∂μ
        ≤ (S2.card : ℝ) := hl2
      _ ≤ (T.card : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ x / (M : ℝ) := hT_card_r
      _ ≤ x / (layerCutoff ℓ 0 / 2) :=
          div_le_div_of_nonneg_left hx0 (by linarith) hM_half
      _ = 2 * x / layerCutoff ℓ 0 := by ring

/-! ### Lemma 3.2: Negligibility of smooth and repeated-prime parts -/

private lemma measureReal_gt_le_integral_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℂ} (hX : Measurable X)
    (hint : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < ‖X ω‖} ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) / t ^ 2 := by
  let E : Set Ω := {ω | t < ‖X ω‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hX.norm
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  calc μ.real E * t ^ 2
      = ∫ _ω in E, t ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in E, ‖X ω‖ ^ 2 ∂μ := by
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hint.integrableOn hE
          fun ω hω ↦ ?_
        have hlt : t < ‖X ω‖ := hω
        nlinarith
    _ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Summability of `exp(A * Λ_ℓ - c * Λ_ℓ²)` over `ℓ : ℕ` for any `A : ℝ` and `c > 0`. -/
theorem summable_exp_linear_sub_quad (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun ℓ : ℕ ↦ Real.exp (A * (macroLambda ℓ : ℝ) - c * (macroLambda ℓ : ℝ) ^ 2)) := by
  have hp2 : Summable (fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded_eventually_nat hp2 ?_
  set L₀ : ℕ := ⌈(|A| + 2) / c⌉₊ + 1
  filter_upwards [Filter.Ici_mem_atTop L₀] with ℓ (hℓ : L₀ ≤ ℓ)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlam_ge_exp := (exp_le_macroLambda_and_le ℓ).1
  have hℓ_le_lam : (ℓ : ℝ) + 1 ≤ (macroLambda ℓ : ℝ) := by
    linarith [Real.add_one_le_exp (ℓ : ℝ)]
  have hlam_ge_L₀ : ((L₀ : ℕ) : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have : (L₀ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hL₀_gt : (|A| + 2) / c < (macroLambda ℓ : ℝ) := by
    have : (|A| + 2) / c < (L₀ : ℝ) := by
      dsimp [L₀]; push_cast
      linarith [Nat.le_ceil ((|A| + 2) / c)]
    linarith
  have hc_lam : |A| + 2 ≤ c * (macroLambda ℓ : ℝ) := by
    have := (div_lt_iff₀ hc).mp hL₀_gt
    linarith
  have hexp_arg : A * (macroLambda ℓ : ℝ) - c * (macroLambda ℓ : ℝ) ^ 2 ≤
      -2 * (macroLambda ℓ : ℝ) := by
    have habs : A ≤ |A| := le_abs_self A
    have hlam_nn : 0 ≤ (macroLambda ℓ : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc Real.exp (A * (macroLambda ℓ : ℝ) - c * (macroLambda ℓ : ℝ) ^ 2)
      ≤ Real.exp (-2 * (macroLambda ℓ : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ ≤ Real.exp (-2 * ((ℓ + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        push_cast; linarith
    _ ≤ ((ℓ + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        have hpos : (0 : ℝ) < ((ℓ + 1 : ℕ) : ℝ) := by positivity
        rw [Real.rpow_def_of_pos hpos]
        refine Real.exp_le_exp.mpr ?_
        have hlog_le : Real.log ((ℓ + 1 : ℕ) : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hpos]
        nlinarith

/-- **Negligibility of smooth and repeated-prime parts on sparse-grid points (Lemma 3.2).**
For any `c₀ ∈ (0, 1)` and any Steinhaus or Rademacher RMF `f`, there exists `C > 0` (`C = 2`) such
that almost surely, for all sufficiently large `ℓ` and every `i ∈ macroGridIndices c₀ ℓ`,
`(‖Ψ_f(x_i, y_0)‖ + ‖𝓡_ℓ(x_i)‖) / √x_i ≤ C / Λ_ℓ`. -/
theorem lemma_negligible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > (0 : ℝ), ∀ᵐ ω ∂μ, ∀ᶠ ℓ : ℕ in atTop,
      ∀ i ∈ macroGridIndices c₀ ℓ,
        (‖RandomMultiplicative.smoothSum f
              (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) (layerCutoff ℓ 0) ω‖ +
            ‖primeRemainder f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖) /
          Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
          C / (macroLambda ℓ : ℝ) := by
  have := hf.isProbabilityMeasure
  obtain ⟨C_rem, hC_rem_pos, hrem⟩ := lemma_largest_prime hf
  obtain ⟨C_rk, hC_rk_pos, C₀_rk, hC₀_rk_pos, hrankin⟩ := lemma_arithmetic_smooth_count
  refine ⟨2, zero_lt_two, ?_⟩
  let E : ℕ → Set Ω := fun ℓ ↦
    ⋃ i ∈ macroGridIndices c₀ ℓ,
      ({ω | Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
          ‖RandomMultiplicative.smoothSum f
            (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) (layerCutoff ℓ 0) ω‖} ∪
       {ω | Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
          ‖primeRemainder f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖})
  set A_grid : ℝ := (4 + Real.log 2) / c₀ + 1
  have hE_bound : ∀ᶠ ℓ : ℕ in atTop,
      μ.real (E ℓ) ≤
        (C₀_rk + C_rem) *
          Real.exp ((A_grid + C_rk + 2) * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
    filter_upwards [Filter.Ici_mem_atTop 4] with ℓ (hℓ4 : 4 ≤ ℓ)
    have hlam_ge1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      have := two_mul_add_one_le_macroLambda ℓ
      exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
    have hlam_pos : (0 : ℝ) < (macroLambda ℓ : ℝ) := by positivity
    have hterm_le : ∀ i ∈ macroGridIndices c₀ ℓ,
        μ.real ({ω | Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
              (macroLambda ℓ : ℝ) <
            ‖RandomMultiplicative.smoothSum f
              (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) (layerCutoff ℓ 0) ω‖} ∪
          {ω | Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
            ‖primeRemainder f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖}) ≤
          (C₀_rk + C_rem) *
            Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
      intro i hi
      obtain ⟨hx_gt, hx_le⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
      set xi : ℝ := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
      have hX_ge3 : 3 ≤ macroEndpoint ℓ := three_le_macroEndpoint ℓ
      have hxi_gt3 : 3 < xi := hX_ge3.trans_lt hx_gt
      have hxi_pos : 0 < xi := by linarith
      set t := Real.sqrt xi / (macroLambda ℓ : ℝ)
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hxi_pos) hlam_pos
      have ht_sq : t ^ 2 = xi / (macroLambda ℓ : ℝ) ^ 2 := by
        dsimp [t]; rw [div_pow, Real.sq_sqrt hxi_pos.le]
      -- 1. Smooth part via Rankin + Markov
      have hsm_meas : Measurable (RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0)) :=
        (hf.measurable_smoothSum_primeSigma xi (layerCutoff ℓ 0)).mono
          (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl
      have hsm_int : Integrable (fun ω ↦
          ‖RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω‖ ^ 2) μ := by
        refine Integrable.of_bound (hsm_meas.norm.pow_const 2).aestronglyMeasurable (xi ^ 2)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), RandomMultiplicative.smoothSum_def]
        have hle : ‖∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter
            (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ layerCutoff ℓ 0),
            f n ω‖ ≤ xi := by
          calc _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter _, ‖f n ω‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊xi⌋₊, (1 : ℝ) :=
                (Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ ↦ zero_le_one)
            _ = (⌊xi⌋₊ : ℝ) := by simp [Nat.card_Icc]
            _ ≤ xi := Nat.floor_le hxi_pos.le
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hsm_l2 : ∫ ω, ‖RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω‖ ^ 2 ∂μ ≤
          C₀_rk * xi * (Real.log (layerCutoff ℓ 0)) ^ C_rk *
            Real.exp (-(Real.log xi) / (2 * Real.log (layerCutoff ℓ 0))) := by
        have heq_sm : (fun ω ↦ ‖RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω‖ ^ 2) =
            fun ω ↦ ‖∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter
              (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ layerCutoff ℓ 0),
              f n ω‖ ^ 2 :=
          funext fun ω ↦ by rw [RandomMultiplicative.smoothSum_def]
        rw [heq_sm]
        have hl2 := hf.integral_norm_sum_sq_le
          ((Finset.Icc 1 ⌊xi⌋₊).filter
            (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ layerCutoff ℓ 0))
        have hy0_ge3 : 3 ≤ layerCutoff ℓ 0 := three_le_layerCutoff ℓ 0
        exact hl2.trans (hrankin xi (by linarith) (layerCutoff ℓ 0) (by linarith))
      have hsep : (macroLambda ℓ : ℝ) ^ 2 / 4 ≤
          Real.log xi / Real.log (layerCutoff ℓ 0) := by
        have hlog_xi : Real.exp (macroLambda ℓ : ℝ) ≤ Real.log xi := by
          have h := Real.log_le_log (Real.exp_pos _) hx_gt.le
          simpa only [macroEndpoint_apply, Real.log_exp] using h
        have hlog_y0 : Real.log (layerCutoff ℓ 0) = Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
          simp [layerCutoff, layerTau]
        rw [hlog_y0]
        have htau_eq : (macroLambda ℓ : ℝ) - ((macroTau0 ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by
          have hle := two_mul_add_one_le_macroLambda ℓ
          dsimp [macroTau0]
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          ring
        have hquot : Real.exp (2 * (ℓ : ℝ)) ≤
            Real.exp (macroLambda ℓ : ℝ) / Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
          rw [← Real.exp_sub, htau_eq]
        have hlam_le_2exp : (macroLambda ℓ : ℝ) ≤ 2 * Real.exp (ℓ : ℝ) := by
          have hb := (exp_le_macroLambda_and_le ℓ).2
          have he1 : (1 : ℝ) ≤ Real.exp (ℓ : ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg ℓ)
          linarith
        have hsq_exp : (macroLambda ℓ : ℝ) ^ 2 / 4 ≤ Real.exp (2 * (ℓ : ℝ)) := by
          have h1 : (macroLambda ℓ : ℝ) ^ 2 ≤ 4 * (Real.exp (ℓ : ℝ)) ^ 2 := by
            nlinarith [Real.exp_pos (ℓ : ℝ)]
          have h2 : (Real.exp (ℓ : ℝ)) ^ 2 = Real.exp (2 * (ℓ : ℝ)) := by
            rw [← Real.exp_nat_mul]; push_cast; rfl
          linarith
        exact (hsq_exp.trans hquot).trans
          (div_le_div_of_nonneg_right hlog_xi (Real.exp_pos _).le)
      have hsm_prob : μ.real {ω | t <
          ‖RandomMultiplicative.smoothSum f xi (layerCutoff ℓ 0) ω‖} ≤
          C₀_rk * Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
        have hmk := (measureReal_gt_le_integral_div_sq hsm_meas hsm_int ht_pos).trans
          (div_le_div_of_nonneg_right hsm_l2 (sq_pos_of_pos ht_pos).le)
        rw [ht_sq] at hmk
        have hsimp : C₀_rk * xi * (Real.log (layerCutoff ℓ 0)) ^ C_rk *
            Real.exp (-(Real.log xi) / (2 * Real.log (layerCutoff ℓ 0))) /
            (xi / (macroLambda ℓ : ℝ) ^ 2) =
            C₀_rk * ((macroLambda ℓ : ℝ) ^ 2 * (Real.log (layerCutoff ℓ 0)) ^ C_rk *
              Real.exp (-(Real.log xi / Real.log (layerCutoff ℓ 0)) / 2)) := by
          field_simp [hxi_pos.ne', hlam_pos.ne']
        rw [hsimp] at hmk
        refine hmk.trans (mul_le_mul_of_nonneg_left ?_ hC₀_rk_pos.le)
        have hlam_sq_exp : (macroLambda ℓ : ℝ) ^ 2 ≤ Real.exp (2 * (macroLambda ℓ : ℝ)) := by
          have h1 : (macroLambda ℓ : ℝ) ≤ Real.exp (macroLambda ℓ : ℝ) := by
            linarith [Real.add_one_le_exp (macroLambda ℓ : ℝ)]
          calc (macroLambda ℓ : ℝ) ^ 2 ≤ (Real.exp (macroLambda ℓ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hlam_pos.le h1 2
            _ = Real.exp (2 * (macroLambda ℓ : ℝ)) := by
                rw [← Real.exp_nat_mul]; push_cast; rfl
        have hlog_y0 : Real.log (layerCutoff ℓ 0) = Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
          simp [layerCutoff, layerTau]
        have hlogy0_pow : (Real.log (layerCutoff ℓ 0)) ^ C_rk ≤
            Real.exp (C_rk * (macroLambda ℓ : ℝ)) := by
          rw [hlog_y0, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC_rk_pos.le)
          have hle : macroTau0 ℓ ≤ macroLambda ℓ := Nat.sub_le _ _
          exact_mod_cast hle
        have hlogy0_pow_nn : 0 ≤ (Real.log (layerCutoff ℓ 0)) ^ C_rk :=
          Real.rpow_nonneg (by rw [hlog_y0]; positivity) _
        have hexp_decay : Real.exp (-(Real.log xi / Real.log (layerCutoff ℓ 0)) / 2) ≤
            Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        calc (macroLambda ℓ : ℝ) ^ 2 * (Real.log (layerCutoff ℓ 0)) ^ C_rk *
              Real.exp (-(Real.log xi / Real.log (layerCutoff ℓ 0)) / 2)
            ≤ Real.exp (2 * (macroLambda ℓ : ℝ)) * Real.exp (C_rk * (macroLambda ℓ : ℝ)) *
                Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
              refine mul_le_mul (mul_le_mul hlam_sq_exp hlogy0_pow hlogy0_pow_nn (by positivity))
                hexp_decay (Real.exp_pos _).le (by positivity)
          _ = Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      -- 2. Remainder part via Lemma 3.1 + Markov
      have hrem_meas : Measurable (primeRemainder f ℓ xi) := by
        have heq : primeRemainder f ℓ xi =
            fun ω ↦ ∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter
              (fun n ↦ layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
                2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n)), f n ω :=
          funext (primeRemainder_eq_sum_filter hf hx_le)
        rw [heq]
        exact Finset.measurable_sum _ fun n _ ↦ hf.measurable n
      have hrem_int : Integrable (fun ω ↦ ‖primeRemainder f ℓ xi ω‖ ^ 2) μ := by
        set P_rem : ℕ → Prop := fun n ↦
          layerCutoff ℓ 0 < (RandomMultiplicative.largestPrimeFactor n : ℝ) ∧
            2 ≤ n.factorization (RandomMultiplicative.largestPrimeFactor n)
        refine Integrable.of_bound (hrem_meas.norm.pow_const 2).aestronglyMeasurable (xi ^ 2)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), primeRemainder_eq_sum_filter hf hx_le ω]
        have hle : ‖∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter P_rem, f n ω‖ ≤ xi := by
          calc _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊xi⌋₊).filter P_rem, ‖f n ω‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊xi⌋₊, (1 : ℝ) :=
                (Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun _ _ _ ↦ zero_le_one)
            _ = (⌊xi⌋₊ : ℝ) := by simp [Nat.card_Icc]
            _ ≤ xi := Nat.floor_le hxi_pos.le
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hrem_prob : μ.real {ω | t < ‖primeRemainder f ℓ xi ω‖} ≤
          C_rem * Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
        have hmk := (measureReal_gt_le_integral_div_sq hrem_meas hrem_int ht_pos).trans
          (div_le_div_of_nonneg_right ((hrem ℓ hx_le).2 hxi_pos.le) (sq_pos_of_pos ht_pos).le)
        rw [ht_sq] at hmk
        have hy0_pos : 0 < layerCutoff ℓ 0 := by linarith [three_le_layerCutoff ℓ 0]
        have hsimp : (C_rem * xi / layerCutoff ℓ 0) / (xi / (macroLambda ℓ : ℝ) ^ 2) =
            C_rem * ((macroLambda ℓ : ℝ) ^ 2 / layerCutoff ℓ 0) := by
          field_simp [hxi_pos.ne', hlam_pos.ne', hy0_pos.ne']
        rw [hsimp] at hmk
        refine hmk.trans (mul_le_mul_of_nonneg_left ?_ hC_rem_pos.le)
        have htau0_half : (macroLambda ℓ : ℝ) / 2 ≤ ((macroTau0 ℓ : ℕ) : ℝ) := by
          have hb := (exp_le_macroLambda_and_le ℓ).1
          set xℓ : ℝ := (ℓ : ℝ)
          have hx4 : 4 ≤ xℓ := by dsimp [xℓ]; exact_mod_cast hℓ4
          have h1 : 1 + xℓ / 4 ≤ Real.exp (xℓ / 4) := by linarith [Real.add_one_le_exp (xℓ / 4)]
          have h4pow : (1 + xℓ / 4) ^ 4 ≤ Real.exp xℓ := by
            calc (1 + xℓ / 4) ^ 4 ≤ (Real.exp (xℓ / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
              _ = Real.exp xℓ := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hgt4x : 4 * xℓ ≤ (1 + xℓ / 4) ^ 4 := by
            have hd0 : 0 ≤ xℓ - 4 := by linarith
            nlinarith [sq_nonneg (xℓ - 4), pow_nonneg hd0 3, pow_nonneg hd0 4]
          have hle_nat := two_mul_add_one_le_macroLambda ℓ
          dsimp [macroTau0]
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
          linarith
        have hexp_tau0 : (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤
            Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
          set u := (macroLambda ℓ : ℝ) / 2
          have hlam_ge27 : (27 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
            have he_gt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
              calc (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he_gt 4
                _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            have h53 : (27 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
            have hexp_ge4 : Real.exp 4 ≤ Real.exp (ℓ : ℝ) :=
              Real.exp_le_exp.mpr (by exact_mod_cast hℓ4)
            linarith [(exp_le_macroLambda_and_le ℓ).1]
          have hu_ge : 13 ≤ u := by dsimp [u]; linarith
          have h1 : 1 + u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
          have hcube : (1 + u / 3) ^ 3 ≤ Real.exp u := by
            calc (1 + u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
              _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hquad : (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤ (1 + u / 3) ^ 3 := by
            have hrel : (macroLambda ℓ : ℝ) = 2 * u := by dsimp [u]; ring
            rw [hrel]
            have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
            nlinarith
          exact hquad.trans (hcube.trans (Real.exp_le_exp.mpr htau0_half))
        have hy0_ge_exp : Real.exp ((1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) ≤ layerCutoff ℓ 0 := by
          dsimp [layerCutoff, layerTau]
          exact Real.exp_le_exp.mpr hexp_tau0
        have hlam_sq_exp : (macroLambda ℓ : ℝ) ^ 2 ≤ Real.exp (2 * (macroLambda ℓ : ℝ)) := by
          have h1 : (macroLambda ℓ : ℝ) ≤ Real.exp (macroLambda ℓ : ℝ) := by
            linarith [Real.add_one_le_exp (macroLambda ℓ : ℝ)]
          calc (macroLambda ℓ : ℝ) ^ 2 ≤ (Real.exp (macroLambda ℓ : ℝ)) ^ 2 :=
                pow_le_pow_left₀ hlam_pos.le h1 2
            _ = Real.exp (2 * (macroLambda ℓ : ℝ)) := by
                rw [← Real.exp_nat_mul]; push_cast; rfl
        calc (macroLambda ℓ : ℝ) ^ 2 / layerCutoff ℓ 0
            ≤ Real.exp (2 * (macroLambda ℓ : ℝ)) /
                Real.exp ((1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) :=
              div_le_div₀ (Real.exp_pos _).le hlam_sq_exp (Real.exp_pos _) hy0_ge_exp
          _ = Real.exp (2 * (macroLambda ℓ : ℝ) - (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) :=
              (Real.exp_sub _ _).symm
          _ ≤ Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith)
      exact (measureReal_union_le _ _).trans (by linarith)
    have hbiUnion_le : ∀ (s : Finset ℕ) (B : ℕ → Set Ω),
        μ.real (⋃ i ∈ s, B i) ≤ ∑ i ∈ s, μ.real (B i) := by
      intro s B
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    have hcard_exp := card_macroGridIndices_le_exp_macroLambda hc₀.1 ℓ
    calc μ.real (E ℓ)
        ≤ ∑ i ∈ macroGridIndices c₀ ℓ,
            ((C₀_rk + C_rem) *
              Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) :=
          (hbiUnion_le _ _).trans (Finset.sum_le_sum hterm_le)
      _ = ((macroGridIndices c₀ ℓ).card : ℝ) *
            ((C₀_rk + C_rem) *
              Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
            ((C₀_rk + C_rem) *
              Real.exp ((C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_exp (by positivity)
      _ = (C₀_rk + C_rem) *
            Real.exp ((A_grid + C_rk + 2) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hsumm : Summable (fun ℓ : ℕ ↦ μ.real (E ℓ)) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_exp_linear_sub_quad (A_grid + C_rk + 2) (by norm_num : (0 : ℝ) < 1 / 8)).mul_left
        (C₀_rk + C_rem)) ?_
    filter_upwards [hE_bound] with ℓ hℓ
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have htsum_ne_top : (∑' ℓ : ℕ, μ (E ℓ)) ≠ ∞ := by
    have heq : (fun ℓ : ℕ ↦ μ (E ℓ)) = fun ℓ : ℕ ↦ ENNReal.ofReal (μ.real (E ℓ)) :=
      funext fun ℓ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (E ℓ))]
    rw [heq]
    exact hsumm.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω] with ℓ hℓ i hi
  have hnot_i : ¬ (Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) /
        (macroLambda ℓ : ℝ) <
      ‖RandomMultiplicative.smoothSum f
        (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) (layerCutoff ℓ 0) ω‖ ∨
    Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
      ‖primeRemainder f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω‖) :=
    fun hor ↦ hℓ (Set.mem_biUnion hi hor)
  push Not at hnot_i
  obtain ⟨hx_gt, _⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
  have hxi_pos : (0 : ℝ) < (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) :=
    lt_of_lt_of_le (by linarith [three_le_macroEndpoint ℓ]) hx_gt.le
  have hsqrt_pos : 0 < Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) :=
    Real.sqrt_pos.mpr hxi_pos
  rw [div_le_iff₀ hsqrt_pos]
  have hsum_le := add_le_add hnot_i.1 hnot_i.2
  linarith [show 2 / (macroLambda ℓ : ℝ) *
      Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) =
    Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) +
      Real.sqrt (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) by ring]

/-! ### Stopped Subgaussian Concentration for the Prime Martingale (`eq:main-subgaussian`) -/

private lemma condSign_or_unitCircle_prime_strictPrimeSigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {p : ℕ} (hp : p.Prime) :
    IsCondSymmetricSign (RandomMultiplicative.strictPrimeSigma f p) (f p) μ ∨
      IsCondUniformUnitCircle (RandomMultiplicative.strictPrimeSigma f p) (f p) μ := by
  have := hf.isProbabilityMeasure
  have hind_eq : ∀ {s : Set Ω}, MeasurableSet[RandomMultiplicative.strictPrimeSigma f p] s →
      ∀ {B : Set ℂ}, MeasurableSet B → μ (s ∩ f p ⁻¹' B) = μ s * μ (f p ⁻¹' B) := by
    intro s hs B hB
    let g : ℂ → ℝ := B.indicator fun _ ↦ (1 : ℝ)
    have hg_sm : StronglyMeasurable g := stronglyMeasurable_const.indicator hB
    have hcomp : (fun ω ↦ g (f p ω)) = (f p ⁻¹' B).indicator fun _ ↦ (1 : ℝ) := rfl
    have hB_meas : MeasurableSet (f p ⁻¹' B) := (hf.measurable p) hB
    have hs_meas : MeasurableSet s :=
      RandomMultiplicative.strictPrimeSigma_le hf.measurable p s hs
    have hint_g : Integrable (fun ω ↦ g (f p ω)) μ := by
      rw [hcomp]; exact (integrable_const (1 : ℝ)).indicator hB_meas
    have hce := hf.condExp_comp_prime_strictPrimeSigma hp hg_sm
    have hset_eq : ∫ ω in s, g (f p ω) ∂μ = ∫ _ω in s, (∫ ω', g (f p ω') ∂μ) ∂μ := by
      rw [← setIntegral_condExp (RandomMultiplicative.strictPrimeSigma_le hf.measurable p)
        hint_g hs]
      exact setIntegral_congr_ae hs_meas (hce.mono fun _ h _ ↦ h)
    have hlhs : ∫ ω in s, g (f p ω) ∂μ = μ.real (s ∩ f p ⁻¹' B) := by
      rw [hcomp, setIntegral_indicator hB_meas, Set.inter_comm, setIntegral_const, smul_eq_mul,
        mul_one]
    have hrhs : (∫ _ω in s, (∫ ω', g (f p ω') ∂μ) ∂μ) = μ.real s * μ.real (f p ⁻¹' B) := by
      rw [setIntegral_const, smul_eq_mul, hcomp, integral_indicator hB_meas,
        setIntegral_const, smul_eq_mul, mul_one]
    have hreal : μ.real (s ∩ f p ⁻¹' B) = μ.real s * μ.real (f p ⁻¹' B) := by linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (s ∩ f p ⁻¹' B)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ s),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (f p ⁻¹' B)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact congrArg ENNReal.ofReal hreal
  rcases RandomMultiplicative.isRandomMultiplicative_iff.mp hf with hS | hR
  · refine Or.inr ⟨Eventually.of_forall (hS.norm_prime hp), fun u hu s hs B hB ↦ ?_⟩
    let u₀ : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    have hu₀_coe : (u₀ : ℂ) = u := rfl
    have hpre : (fun ω ↦ u * f p ω) ⁻¹' B = f p ⁻¹' ((fun z : ℂ ↦ u * z) ⁻¹' B) := rfl
    rw [hpre, hind_eq hs ((measurable_const_mul u) hB), hind_eq hs hB]
    congr 1
    have hmap : Measure.map (f p) μ =
        Measure.map (fun w : Circle ↦ (w : ℂ)) (TauCeti.haarProb Circle) := hS.map_prime hp
    have hm1 : μ (f p ⁻¹' ((fun z : ℂ ↦ u * z) ⁻¹' B)) =
        (TauCeti.haarProb Circle) ((fun w : Circle ↦ u₀ * w) ⁻¹'
          ((fun w : Circle ↦ (w : ℂ)) ⁻¹' B)) := by
      have h1 : μ (f p ⁻¹' ((fun z : ℂ ↦ u * z) ⁻¹' B)) =
          (Measure.map (f p) μ) ((fun z : ℂ ↦ u * z) ⁻¹' B) :=
        (Measure.map_apply (hS.measurable p) ((measurable_const_mul u) hB)).symm
      rw [h1, hmap, Measure.map_apply Circle.measurable_coe ((measurable_const_mul u) hB)]
      rfl
    have hm2 : μ (f p ⁻¹' B) =
        (TauCeti.haarProb Circle) ((fun w : Circle ↦ (w : ℂ)) ⁻¹' B) := by
      have h1 : μ (f p ⁻¹' B) = (Measure.map (f p) μ) B :=
        (Measure.map_apply (hS.measurable p) hB).symm
      rw [h1, hmap, Measure.map_apply Circle.measurable_coe hB]
    rw [hm1, hm2, measure_preimage_mul]
  · refine Or.inl ⟨Eventually.of_forall (hR.prime_eq_one_or_neg_one hp), fun s hs ↦ ?_⟩
    have hp1 : {ω | f p ω = 1} = f p ⁻¹' {(1 : ℂ)} := rfl
    have hp2 : {ω | f p ω = -1} = f p ⁻¹' {(-1 : ℂ)} := rfl
    rw [hp1, hp2, hind_eq hs (measurableSet_singleton 1),
      hind_eq hs (measurableSet_singleton (-1))]
    congr 1
    exact (hR.measure_prime_eq_one hp).trans (hR.measure_prime_eq_neg_one hp).symm

/-- **Stopped subgaussian concentration for `primeMartingale` (`eq:main-subgaussian`).**
For any Steinhaus or Rademacher RMF `f`, every `ℓ : ℕ`, every `x : ℝ`, and all `t, v > 0`,
`μ.real {ω | t < ‖𝓜_ℓ(x)(ω)‖ ∧ V_ℓ(x)(ω) ≤ v} ≤ 2 exp(-t² / (10 v))`. -/
theorem measureReal_primeMartingale_gt_and_clock_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (ℓ : ℕ) (x : ℝ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    μ.real {ω | t < ‖primeMartingale f ℓ x ω‖ ∧ primeQuadraticClock f ℓ x ω ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (10 * v)) := by
  have := hf.isProbabilityMeasure
  set N := (macroPrimes ℓ).card
  rcases eq_or_lt_of_le (Nat.zero_le N) with hN0 | hN_pos
  · have hemp : macroPrimes ℓ = ∅ := Finset.card_eq_zero.mp hN0.symm
    have hM0 : ∀ ω, primeMartingale f ℓ x ω = 0 := fun ω ↦ by simp [primeMartingale, hemp]
    have hset_emp : {ω | t < ‖primeMartingale f ℓ x ω‖ ∧ primeQuadraticClock f ℓ x ω ≤ v} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hlt
      rw [hM0 ω, norm_zero] at hlt
      linarith
    rw [hset_emp, measureReal_empty]
    positivity
  · let emb : Fin N ↪o ℕ := (macroPrimes ℓ).orderEmbOfFin rfl
    have hrange_emb : Set.range emb = (macroPrimes ℓ : Set ℕ) :=
      Finset.range_orderEmbOfFin (macroPrimes ℓ) rfl
    have hemb_prime : ∀ i : Fin N, (emb i).Prime := fun i ↦
      Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ((macroPrimes ℓ).orderEmbOfFin_mem rfl i)).1
    let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
    let Gseq : ℕ → MeasurableSpace Ω := fun k ↦
      if hk : k < N then RandomMultiplicative.strictPrimeSigma f (emb ⟨k, hk⟩)
      else RandomMultiplicative.primeSigma f (emb lastIdx : ℝ)
    let 𝒢 : Filtration ℕ mΩ :=
      { seq := Gseq
        mono' := fun i j hij ↦ by
          dsimp only [Gseq]
          split_ifs with hi hj hj
          · have hle_p : emb ⟨i, hi⟩ ≤ emb ⟨j, hj⟩ := emb.monotone hij
            rw [RandomMultiplicative.strictPrimeSigma_eq_primeSigma_pred f (hemb_prime _).one_le,
              RandomMultiplicative.strictPrimeSigma_eq_primeSigma_pred f (hemb_prime _).one_le]
            exact RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr (by omega))
          · have hle_p : emb ⟨i, hi⟩ ≤ emb lastIdx :=
              emb.monotone (show (⟨i, hi⟩ : Fin N) ≤ lastIdx from Nat.le_sub_one_of_lt hi)
            rw [RandomMultiplicative.strictPrimeSigma_eq_primeSigma_pred f (hemb_prime _).one_le]
            exact RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr (by omega))
          · omega
          · exact le_rfl
        le' := fun k ↦ by
          dsimp only [Gseq]
          split_ifs with hk
          · exact RandomMultiplicative.strictPrimeSigma_le hf.measurable _
          · exact RandomMultiplicative.primeSigma_le hf.measurable _ }
    have h𝒢_apply : ∀ k, 𝒢 k = Gseq k := fun _ ↦ rfl
    let ξ : ℕ → Ω → ℂ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ N then
        f (emb ⟨k - 1, by omega⟩)
      else 0
    let a : ℕ → Ω → ℂ := fun k ↦
      if hk : 1 ≤ k ∧ k ≤ N then
        RandomMultiplicative.strictSmoothSum f
          (x / (emb ⟨k - 1, by omega⟩ : ℝ)) (emb ⟨k - 1, by omega⟩ : ℝ)
      else 0
    have hξ_eq : ∀ k (hk : 1 ≤ k ∧ k ≤ N), ξ k = f (emb ⟨k - 1, by omega⟩) :=
      fun k hk ↦ by simp only [ξ, hk, and_self, ↓reduceDIte]
    have ha_eq : ∀ k (hk : 1 ≤ k ∧ k ≤ N), a k = RandomMultiplicative.strictSmoothSum f
        (x / (emb ⟨k - 1, by omega⟩ : ℝ)) (emb ⟨k - 1, by omega⟩ : ℝ) :=
      fun k hk ↦ by simp only [a, hk, and_self, ↓reduceDIte]
    have h𝒢_pred : ∀ k (hk : 1 ≤ k ∧ k ≤ N),
        𝒢 (k - 1) = RandomMultiplicative.strictPrimeSigma f (emb ⟨k - 1, by omega⟩) := by
      intro k hk
      rw [h𝒢_apply]
      dsimp only [Gseq]
      have hlt : k - 1 < N := by omega
      simp only [hlt, ↓reduceDIte]
    have hξ_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 k] (ξ k) := by
      intro k hk
      have hhk : 1 ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
      rw [hξ_eq k hhk]
      by_cases hlt : k < N
      · have h𝒢k : 𝒢 k = RandomMultiplicative.strictPrimeSigma f (emb ⟨k, hlt⟩) := by
          rw [h𝒢_apply]; dsimp only [Gseq]; simp only [hlt, ↓reduceDIte]
        rw [h𝒢k]
        have hp_lt : emb ⟨k - 1, by omega⟩ < emb ⟨k, hlt⟩ :=
          emb.strictMono (show (⟨k - 1, by omega⟩ : Fin N) < ⟨k, hlt⟩ by change k - 1 < k; omega)
        have hP_lt : (RandomMultiplicative.largestPrimeFactor (emb ⟨k - 1, by omega⟩) : ℝ) <
            (emb ⟨k, hlt⟩ : ℝ) := by
          rw [RandomMultiplicative.largestPrimeFactor_prime (hemb_prime _)]
          exact_mod_cast hp_lt
        exact (hf.measurable_strictPrimeSigma_of_largestPrimeFactor_lt hP_lt).stronglyMeasurable
      · have hk_eq : k = N := by omega
        subst hk_eq
        have h𝒢N : 𝒢 N = RandomMultiplicative.primeSigma f (emb lastIdx : ℝ) := by
          rw [h𝒢_apply]; dsimp only [Gseq]; simp only [Nat.lt_irrefl N, ↓reduceDIte]
        rw [h𝒢N]
        have hP_le : (RandomMultiplicative.largestPrimeFactor (emb lastIdx) : ℝ) ≤
            (emb lastIdx : ℝ) := by
          rw [RandomMultiplicative.largestPrimeFactor_prime (hemb_prime lastIdx)]
        exact (hf.measurable_primeSigma_of_largestPrimeFactor_le hP_le).stronglyMeasurable
    have hξ_law : ∀ k ∈ Finset.Icc 1 N,
        IsCondSymmetricSign (𝒢 (k - 1)) (ξ k) μ ∨ IsCondUniformUnitCircle (𝒢 (k - 1)) (ξ k) μ := by
      intro k hk
      have hhk : 1 ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
      rw [hξ_eq k hhk, h𝒢_pred k hhk]
      exact condSign_or_unitCircle_prime_strictPrimeSigma hf (hemb_prime ⟨k - 1, by omega⟩)
    have ha_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 (k - 1)] (a k) := by
      intro k hk
      have hhk : 1 ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
      rw [ha_eq k hhk, h𝒢_pred k hhk]
      exact (hf.measurable_strictSmoothSum_strictPrimeSigma _ _).stronglyMeasurable
    have hsum_M : ∀ ω : Ω,
        (∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω) = primeMartingale f ℓ x ω := fun ω ↦ by
      dsimp only [primeMartingale]
      refine Finset.sum_bij (fun k hk ↦ emb ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun k hk ↦ (macroPrimes ℓ).orderEmbOfFin_mem rfl _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hfin := emb.injective heq
          have hval : k₁ - 1 = k₂ - 1 := Fin.ext_iff.mp hfin
          have := Finset.mem_Icc.mp hk₁
          have := Finset.mem_Icc.mp hk₂
          omega)
        (fun p hp ↦ by
          have hp_rng : p ∈ Set.range emb := hrange_emb.symm ▸ Finset.mem_coe.mpr hp
          rcases hp_rng with ⟨i, rfl⟩
          exact ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩)
        fun k hk ↦ ?_
      have hhk : 1 ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
      rw [hξ_eq k hhk, ha_eq k hhk]
    have hsum_V : ∀ ω : Ω,
        (∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2) = primeQuadraticClock f ℓ x ω := fun ω ↦ by
      dsimp only [primeQuadraticClock]
      refine Finset.sum_bij (fun k hk ↦ emb ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun k hk ↦ (macroPrimes ℓ).orderEmbOfFin_mem rfl _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have hfin := emb.injective heq
          have hval : k₁ - 1 = k₂ - 1 := Fin.ext_iff.mp hfin
          have := Finset.mem_Icc.mp hk₁
          have := Finset.mem_Icc.mp hk₂
          omega)
        (fun p hp ↦ by
          have hp_rng : p ∈ Set.range emb := hrange_emb.symm ▸ Finset.mem_coe.mpr hp
          rcases hp_rng with ⟨i, rfl⟩
          exact ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩)
        fun k hk ↦ ?_
      have hhk : 1 ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
      rw [ha_eq k hhk]
    have hset_eq : {ω | t < ‖primeMartingale f ℓ x ω‖ ∧ primeQuadraticClock f ℓ x ω ≤ v} =
        {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧
          ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hsum_M ω, hsum_V ω]
    rw [hset_eq]
    exact lemma_subgaussian hξ_meas hξ_law ha_meas ht hv

end Papers.arxiv_2608_21354

end
