module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.BoundedPrimeGaps.PrimeProducingCompactness
public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.PairUpperSieve
public import PaperLib.NumberTheory.CongruentPrimes.SimplexConcentration
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Block Maynard Simplex Weights and One-Dimensional Step Moments

This module constructs dyadically growing block sizes `Nat.blockSize`, the block-indexed
coordinate bijection `Nat.blockCoordIndex` / `Nat.blockCoordEquiv`, one-dimensional step moments
`Nat.simplexMu1`, `Nat.simplexMu2`, `Nat.simplexMuLog` with sharp bounds
`Nat.simplex_moment_bounds`, and the multi-block Maynard simplex sieve weight
`Nat.blockSimplexWeight` over `Fin (Nat.blockDim M + 1) → ℕ` under standard Lean axioms.

## Main declarations

* `Nat.blockSize`, `Nat.blockSize_def`, `Nat.eight_le_blockSize`, `Nat.pow_two_le_log_blockSize`,
  `Nat.log_blockSize_le_pow_two`: dyadic block sizes $k_b \ge 8$ with
  $2^{b + 2} \le \log k_b \le 2^{b + 3}$.
* `Nat.factorialBlockStart_eq_sum_range`, `Nat.eight_le_factorialBlockStart_blockSize`,
  `Nat.blockDim`, `Nat.blockDim_def`, `Nat.blockDim_zero`, `Nat.seven_le_blockDim`,
  `Nat.blockDim_add_one`: cumulative dimension $K = \sum_{b < M} k_b = \mathrm{blockDim}\,M + 1$.
* `Nat.blockCoordIndex`, `Nat.blockCoordIndex_val`, `Nat.blockCoordIndex_injective`,
  `Nat.blockCoordIndex_bijective`, `Nat.blockCoordEquiv`, `Nat.blockCoordEquiv_apply`,
  `Nat.blockCoordEquiv_symm_apply`: bijective flattening of
  $(b, i) \in \Sigma_{b < M} \mathrm{Fin}\,(k_b)$ into $\mathrm{Fin}\,K$.
* `Nat.simplexMu1`, `Nat.simplexMu1_def`, `Nat.simplexMu2`, `Nat.simplexMu2_def`,
  `Nat.simplexMuLog`, `Nat.simplexMuLog_def`, `Nat.simplexStepWeight_log_ratio_le`,
  `Nat.simplexStepWeight_eq_zero_of_le`, `Nat.simplex_moment_bounds`: public one-dimensional step
  moments $\mu_1, \mu_2, \mu_{\mathrm{log}}$ and sharp logarithmic bounds.
* `Nat.blockSimplexWeight`, `Nat.blockSimplexWeight_def`, `Nat.blockSimplexWeight_zero`,
  `Nat.blockSimplexWeight_support`, `Nat.blockSimplexWeight_nonneg`,
  `Nat.blockSimplexWeight_le_one`, `Nat.blockSimplexWeight_le_prod_step`: multi-block simplex
  weight with global squarefreeness and prime-divisor reciprocal cutoff `primeInvTotientSum ≤ 1/16`.
-/

public section

namespace Nat

/-! ### 1. Dyadic block sizes and coordinate bijection -/

/-- Dyadically growing block size `k_j ≥ 8` satisfying `2 ^ (j + 2) ≤ log k_j ≤ 2 ^ (j + 3)`. -/
noncomputable def blockSize (j : ℕ) : ℕ :=
  max 8 (⌈Real.exp ((2 ^ (j + 2) : ℕ) : ℝ)⌉₊ + 1)

/-- Definitional unfolding of `Nat.blockSize`. -/
theorem blockSize_def (j : ℕ) :
    blockSize j = max 8 (⌈Real.exp ((2 ^ (j + 2) : ℕ) : ℝ)⌉₊ + 1) := by
  rfl

/-- Every block size satisfies `8 ≤ Nat.blockSize j`. -/
theorem eight_le_blockSize (j : ℕ) : 8 ≤ blockSize j :=
  le_max_left 8 _

/-- Lower logarithmic bound `2 ^ (j + 2) ≤ Real.log (Nat.blockSize j)`. -/
theorem pow_two_le_log_blockSize (j : ℕ) :
    ((2 ^ (j + 2) : ℕ) : ℝ) ≤ Real.log (blockSize j : ℝ) := by
  have hexp_le : Real.exp ((2 ^ (j + 2) : ℕ) : ℝ) ≤ (blockSize j : ℝ) := by
    have h1 : Real.exp ((2 ^ (j + 2) : ℕ) : ℝ) ≤
        ((⌈Real.exp ((2 ^ (j + 2) : ℕ) : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
      have hc := Nat.le_ceil (Real.exp ((2 ^ (j + 2) : ℕ) : ℝ))
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact h1.trans (by exact_mod_cast le_max_right 8 _)
  calc ((2 ^ (j + 2) : ℕ) : ℝ)
      = Real.log (Real.exp ((2 ^ (j + 2) : ℕ) : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log (blockSize j : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le

/-- Upper logarithmic bound `Real.log (Nat.blockSize j) ≤ 2 ^ (j + 3)`. -/
theorem log_blockSize_le_pow_two (j : ℕ) :
    Real.log (blockSize j : ℝ) ≤ ((2 ^ (j + 3) : ℕ) : ℝ) := by
  set x : ℝ := ((2 ^ (j + 2) : ℕ) : ℝ)
  have hx4 : (4 : ℝ) ≤ x := by
    have hpow : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    dsimp [x]
    exact_mod_cast (by omega : 4 ≤ 2 ^ (j + 2))
  have hexp1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hexp4 : (16 : ℝ) ≤ Real.exp x := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp1.le 4
      _ = Real.exp (4 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx4
  have hceil_ge : 8 ≤ ⌈Real.exp x⌉₊ + 1 := by
    have h8 : (8 : ℝ) ≤ ⌈Real.exp x⌉₊ := by linarith [Nat.le_ceil (Real.exp x)]
    have h8n : 8 ≤ ⌈Real.exp x⌉₊ := by exact_mod_cast h8
    omega
  have hbk : (blockSize j : ℝ) ≤ 2 * Real.exp x := by
    rw [blockSize_def, max_eq_right hceil_ge]
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
    push_cast; linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (by norm_num) hexp1.le
  calc Real.log (blockSize j : ℝ)
      ≤ Real.log (2 * Real.exp x) :=
        Real.log_le_log (Nat.cast_pos.mpr (by have := eight_le_blockSize j; omega)) hbk
    _ = Real.log 2 + x := by rw [Real.log_mul (by norm_num) (Real.exp_pos x).ne', Real.log_exp]
    _ ≤ 1 + x := by linarith [hlog2]
    _ ≤ ((2 ^ (j + 3) : ℕ) : ℝ) := by
        have hpow : 1 + 2 ^ (j + 2) ≤ 2 ^ (j + 3) := by
          have : 2 ^ (j + 3) = 2 ^ (j + 2) + 2 ^ (j + 2) := by rw [pow_succ]; ring
          have hpos : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ _ (by norm_num)
          omega
        dsimp [x]
        exact_mod_cast hpow

/-- Cumulative block start equals the finite sum of block sizes over `Fin M`. -/
theorem factorialBlockStart_eq_sum_range (k : ℕ → ℕ) (M : ℕ) :
    factorialBlockStart k M = ∑ b : Fin M, k b.1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [factorialBlockStart_succ, ih, Fin.sum_univ_castSucc]
    simp

/-- For `1 ≤ M`, `8 ≤ factorialBlockStart blockSize M`. -/
theorem eight_le_factorialBlockStart_blockSize {M : ℕ} (hM : 1 ≤ M) :
    8 ≤ factorialBlockStart blockSize M := by
  rw [factorialBlockStart_eq_sum_range]
  have h0 : (⟨0, hM⟩ : Fin M) ∈ Finset.univ := Finset.mem_univ _
  have hsingle := Finset.single_le_sum (f := fun b : Fin M ↦ blockSize b.1)
    (fun _ _ ↦ Nat.zero_le _) h0
  exact (eight_le_blockSize 0).trans hsingle

/-- Ambient Selberg sieve dimension parameter `d = ∑_{b < M} blockSize b - 1`. -/
noncomputable def blockDim (M : ℕ) : ℕ :=
  factorialBlockStart blockSize M - 1

/-- Definitional unfolding of `Nat.blockDim`. -/
theorem blockDim_def (M : ℕ) :
    blockDim M = factorialBlockStart blockSize M - 1 := by
  rfl

/-- At `M = 0`, `Nat.blockDim 0 = 0`. -/
@[simp]
theorem blockDim_zero : blockDim 0 = 0 := by
  rw [blockDim_def, factorialBlockStart_zero]

/-- For `1 ≤ M`, `7 ≤ Nat.blockDim M`. -/
theorem seven_le_blockDim {M : ℕ} (hM : 1 ≤ M) : 7 ≤ blockDim M := by
  have h8 := eight_le_factorialBlockStart_blockSize hM
  rw [blockDim_def]; omega

/-- For `1 ≤ M`, `Nat.blockDim M + 1 = factorialBlockStart blockSize M`. -/
theorem blockDim_add_one {M : ℕ} (hM : 1 ≤ M) :
    blockDim M + 1 = factorialBlockStart blockSize M := by
  have h8 := eight_le_factorialBlockStart_blockSize hM
  rw [blockDim_def]; omega

private lemma factorialBlockStart_mono (k : ℕ → ℕ) : Monotone (factorialBlockStart k) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [factorialBlockStart_succ]
  exact Nat.le_add_right _ _

/-- Flattened coordinate index in `Fin (Nat.blockDim M + 1)` for `(b, i)`. -/
noncomputable def blockCoordIndex (M : ℕ) (b : Fin M) (i : Fin (blockSize b.1)) :
    Fin (blockDim M + 1) :=
  ⟨factorialBlockStart blockSize b.1 + i.1, by
    have hM : 1 ≤ M := Nat.pos_of_ne_zero (by rintro rfl; exact b.elim0)
    have hle : factorialBlockStart blockSize (b.1 + 1) ≤ factorialBlockStart blockSize M :=
      factorialBlockStart_mono blockSize b.isLt
    rw [factorialBlockStart_succ] at hle
    rw [blockDim_add_one hM]
    omega⟩

/-- Coordinate value unfolding for `Nat.blockCoordIndex`. -/
theorem blockCoordIndex_val (M : ℕ) (b : Fin M) (i : Fin (blockSize b.1)) :
    (blockCoordIndex M b i).1 = factorialBlockStart blockSize b.1 + i.1 := by
  rfl

/-- Injectivity of `Nat.blockCoordIndex` on `Σ b : Fin M, Fin (blockSize b.1)`. -/
theorem blockCoordIndex_injective (M : ℕ) :
    Function.Injective (fun p : (Σ b : Fin M, Fin (blockSize b.1)) ↦
      blockCoordIndex M p.1 p.2) := by
  rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
  have hval : factorialBlockStart blockSize b₁.1 + i₁.1 =
      factorialBlockStart blockSize b₂.1 + i₂.1 := congrArg Fin.val heq
  have hi₁ : i₁.1 < blockSize b₁.1 := i₁.isLt
  have hi₂ : i₂.1 < blockSize b₂.1 := i₂.isLt
  rcases lt_trichotomy b₁.1 b₂.1 with hlt | heqb | hgt
  · have hle : factorialBlockStart blockSize (b₁.1 + 1) ≤ factorialBlockStart blockSize b₂.1 :=
      factorialBlockStart_mono blockSize hlt
    rw [factorialBlockStart_succ] at hle
    omega
  · obtain rfl : b₁ = b₂ := Fin.ext heqb
    obtain rfl : i₁ = i₂ := Fin.ext (by omega)
    rfl
  · have hle : factorialBlockStart blockSize (b₂.1 + 1) ≤ factorialBlockStart blockSize b₁.1 :=
      factorialBlockStart_mono blockSize hgt
    rw [factorialBlockStart_succ] at hle
    omega

/-- Bijectivity of `Nat.blockCoordIndex` whenever `1 ≤ M`. -/
theorem blockCoordIndex_bijective {M : ℕ} (hM : 1 ≤ M) :
    Function.Bijective (fun p : (Σ b : Fin M, Fin (blockSize b.1)) ↦
      blockCoordIndex M p.1 p.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨blockCoordIndex_injective M, ?_⟩
  rw [Fintype.card_sigma, Fintype.card_fin, blockDim_add_one hM,
    factorialBlockStart_eq_sum_range]
  simp

/-- Equivalence flattening `(b : Fin M, i : Fin (blockSize b.1))` to `Fin (Nat.blockDim M + 1)`. -/
noncomputable def blockCoordEquiv {M : ℕ} (hM : 1 ≤ M) :
    (Σ b : Fin M, Fin (blockSize b.1)) ≃ Fin (blockDim M + 1) :=
  Equiv.ofBijective _ (blockCoordIndex_bijective hM)

/-- Application of `Nat.blockCoordEquiv` recovers `Nat.blockCoordIndex`. -/
@[simp]
theorem blockCoordEquiv_apply {M : ℕ} (hM : 1 ≤ M)
    (p : Σ b : Fin M, Fin (blockSize b.1)) :
    blockCoordEquiv hM p = blockCoordIndex M p.1 p.2 := by
  rfl

/-- Inverse of `Nat.blockCoordEquiv` at `Nat.blockCoordIndex M b i` recovers `⟨b, i⟩`. -/
@[simp]
theorem blockCoordEquiv_symm_apply {M : ℕ} (hM : 1 ≤ M) (b : Fin M)
    (i : Fin (blockSize b.1)) :
    (blockCoordEquiv hM).symm (blockCoordIndex M b i) = ⟨b, i⟩ := by
  exact (blockCoordEquiv hM).symm_apply_apply ⟨b, i⟩

/-! ### 2. One-dimensional simplex moments and sharp logarithmic bounds -/

/-- First weighted totient moment of `Nat.simplexStepWeight k R`. -/
noncomputable def simplexMu1 (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R, simplexStepWeight k R u / (u.totient : ℝ)

/-- Definitional unfolding of `Nat.simplexMu1`. -/
theorem simplexMu1_def (W k R : ℕ) :
    simplexMu1 W k R =
      ∑ u ∈ sqfreeCoprimeFinset W R, simplexStepWeight k R u / (u.totient : ℝ) := by
  rfl

/-- Second weighted totient moment of `Nat.simplexStepWeight k R`. -/
noncomputable def simplexMu2 (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R, (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)

/-- Definitional unfolding of `Nat.simplexMu2`. -/
theorem simplexMu2_def (W k R : ℕ) :
    simplexMu2 W k R =
      ∑ u ∈ sqfreeCoprimeFinset W R, (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ) := by
  rfl

/-- Logarithmic second weighted totient moment of `Nat.simplexStepWeight k R`. -/
noncomputable def simplexMuLog (W k R : ℕ) : ℝ :=
  ∑ u ∈ sqfreeCoprimeFinset W R,
    (Real.log (u : ℝ) / Real.log (R : ℝ)) * (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)

/-- Definitional unfolding of `Nat.simplexMuLog`. -/
theorem simplexMuLog_def (W k R : ℕ) :
    simplexMuLog W k R =
      ∑ u ∈ sqfreeCoprimeFinset W R,
        (Real.log (u : ℝ) / Real.log (R : ℝ)) *
          (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ) := by
  rfl

private noncomputable def stepGridA (k : ℕ) : ℕ :=
  40 * k * ⌈Real.log (k : ℝ)⌉₊

private noncomputable def stepGridX (k R j : ℕ) : ℝ :=
  (R : ℝ) ^ ((j : ℝ) / (stepGridA k : ℝ))

private lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have hexp1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) (by nlinarith [Real.exp_pos 1])

private lemma stepGridA_bounds {k : ℕ} (hk : 8 ≤ k) :
    (2 : ℝ) < Real.log (k : ℝ) ∧ 0 < stepGridA k ∧
    40 * (k : ℝ) * Real.log (k : ℝ) ≤ (stepGridA k : ℝ) ∧
    (stepGridA k : ℝ) ≤ 80 * (k : ℝ) * Real.log (k : ℝ) := by
  have hlogk : (2 : ℝ) < Real.log (k : ℝ) :=
    two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hceil_ge : Real.log (k : ℝ) ≤ (⌈Real.log (k : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hceil_pos : 0 < ⌈Real.log (k : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hceil_lt : (⌈Real.log (k : ℝ)⌉₊ : ℝ) < Real.log (k : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hcast : (stepGridA k : ℝ) = 40 * (k : ℝ) * (⌈Real.log (k : ℝ)⌉₊ : ℝ) := by
    unfold stepGridA; push_cast; ring
  exact ⟨hlogk, by unfold stepGridA; positivity, by rw [hcast]; nlinarith,
    by rw [hcast]; nlinarith⟩

/-- On the support of `Nat.simplexStepWeight k R`, `Real.log u / Real.log R ≤ 1 / (40 * log k)`. -/
theorem simplexStepWeight_log_ratio_le {k R u : ℕ} (hk : 8 ≤ k) (hR : 2 ≤ R)
    (hne : simplexStepWeight k R u ≠ 0) :
    Real.log (u : ℝ) / Real.log (R : ℝ) ≤ 1 / (40 * Real.log (k : ℝ)) := by
  obtain ⟨hlogk, hA_pos_nat, hA_low, _⟩ := stepGridA_bounds hk
  have hA_pos : (0 : ℝ) < stepGridA k := Nat.cast_pos.mpr hA_pos_nat
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  rcases eq_or_ne u 0 with rfl | hu0
  · simp at hne
  rcases eq_or_ne u 1 with rfl | hu1
  · simp only [Nat.cast_one, Real.log_one, zero_div]; positivity
  have hu2 : 2 ≤ u := by omega
  rw [simplexStepWeight_def] at hne
  simp only [hu0, ↓reduceIte, hu1, show ¬ (k < 2 ∨ R < 2) by omega] at hne
  change (if ⌈(stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ k - 1 then _ else 0) ≠ 0
    at hne
  have hj_le : ⌈(stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ k - 1 := by
    by_contra hnot; exact hne (ite_eq_right hnot)
  have hceil_le : (stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (k : ℝ) := by
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    exact (Nat.le_ceil _).trans ((by exact_mod_cast hj_le :
      (⌈(stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ : ℝ) ≤
        ((k - 1 : ℕ) : ℝ)).trans hk_le)
  have hr1 : Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (k : ℝ) / (stepGridA k : ℝ) := by
    rw [le_div_iff₀ hA_pos]
    linarith [show (stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ) =
        Real.log (u : ℝ) / Real.log (R : ℝ) * (stepGridA k : ℝ) by ring]
  have hr2 : (k : ℝ) / (stepGridA k : ℝ) ≤ 1 / (40 * Real.log (k : ℝ)) := by
    rw [div_le_div_iff₀ hA_pos (by positivity)]
    linarith
  exact hr1.trans hr2

/-- Vanishing of `Nat.simplexStepWeight k R u` whenever `8 ≤ k`, `2 ≤ R`, and `R ≤ u`. -/
theorem simplexStepWeight_eq_zero_of_le {k R u : ℕ} (hk : 8 ≤ k) (hR : 2 ≤ R)
    (hu : R ≤ u) : simplexStepWeight k R u = 0 := by
  obtain ⟨hlogk, hA_pos_nat, hA_low, _⟩ := stepGridA_bounds hk
  have hu0 : u ≠ 0 := by omega
  have hu1 : u ≠ 1 := by omega
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hlog_ge : Real.log (R : ℝ) ≤ Real.log (u : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hu)
  have hratio : 1 ≤ Real.log (u : ℝ) / Real.log (R : ℝ) := (one_le_div hlogR).mpr hlog_ge
  have hA_le_mul : (stepGridA k : ℝ) ≤
      (stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ) := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hratio
  have hk_lt_A : k - 1 < stepGridA k := by
    have hk_lt : (k - 1 : ℝ) < (stepGridA k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by positivity
      nlinarith
    have hk1 : 1 ≤ k := by omega
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub hk1, Nat.cast_one]
    linarith
  have hnot : ¬ ⌈(stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ k - 1 := by
    intro hle
    have h1 : (stepGridA k : ℝ) ≤ (k - 1 : ℕ) :=
      hA_le_mul.trans ((Nat.le_ceil _).trans (by exact_mod_cast hle))
    have h2 : stepGridA k ≤ k - 1 := by exact_mod_cast h1
    omega
  rw [simplexStepWeight_def]
  simp only [hu0, ↓reduceIte, hu1, show ¬ (k < 2 ∨ R < 2) by omega]
  exact ite_eq_right hnot

private lemma sum_Icc_succ_inv_bounds (d : ℕ) :
    Real.log ((d + 2 : ℕ) : ℝ) - 1 ≤ ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ∧
    ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ≤ Real.log ((d + 1 : ℕ) : ℝ) := by
  induction d with
  | zero =>
    have he : Finset.Icc 1 0 = ∅ := rfl
    rw [he, Finset.sum_empty]
    simp only [Nat.zero_add, Nat.cast_ofNat, Nat.cast_one, Real.log_one]
    exact ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)], le_rfl⟩
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := ((d + 1 : ℕ) : ℝ)
    set b : ℝ := ((d + 2 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hb_eq : ((d + 1 : ℕ) : ℝ) + 1 = b := by dsimp [b]; push_cast; ring
    have hc_eq : ((d + 1 + 2 : ℕ) : ℝ) = b + 1 := by dsimp [b]; push_cast; ring
    have hlow := Real.log_le_sub_one_of_pos (_root_.div_pos (by positivity : 0 < b + 1) hb)
    rw [Real.log_div (by positivity) hb.ne',
      show (b + 1) / b - 1 = 1 / b by field_simp [hb.ne']; ring] at hlow
    have hhigh := Real.log_le_sub_one_of_pos (_root_.div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne',
      show a / b - 1 = -(1 / b) by dsimp [a, b]; field_simp [hb.ne']; push_cast; ring] at hhigh
    rw [hb_eq, hc_eq]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma half_log_le_sum_Icc_succ_inv {d : ℕ} (hd : 7 ≤ d) :
    (1 / 2 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) := by
  have hlog2 := (stepGridA_bounds (k := d + 1) (by omega)).1
  have hmon : Real.log ((d + 1 : ℕ) : ℝ) ≤ Real.log ((d + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : d + 1 ≤ d + 2))
  linarith [(sum_Icc_succ_inv_bounds d).1]

private lemma sum_Icc_succ_inv_sq_le_sub (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 - 1 / ((d : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    set a : ℝ := (d : ℝ) + 1
    set b : ℝ := ((d + 1 : ℕ) : ℝ) + 1
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hstep : 1 / b ^ 2 ≤ 1 / a - 1 / b := by
      rw [show 1 / a - 1 / b = 1 / (a * b) by field_simp [ha.ne', hb.ne']; linarith,
        div_le_div_iff₀ (_root_.pow_pos hb 2) (mul_pos ha hb)]
      nlinarith
    linarith

private lemma sum_chain_eq_add_sum_sdiff {α : Type*} [DecidableEq α] (F : ℕ → Finset α)
    (hmono : ∀ j, F j ⊆ F (j + 1)) (g : α → ℝ) (m : ℕ) :
    ∑ u ∈ F m, g u =
      (∑ u ∈ F 0, g u) + ∑ j ∈ Finset.Icc 1 m, ∑ u ∈ F j \ F (j - 1), g u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    linarith [Finset.sum_sdiff (f := g) (hmono m)]

private lemma ceil_log_ratio_le_iff {k R u j : ℕ} (hk : 8 ≤ k) (hR : 2 ≤ R) (hu : 2 ≤ u) :
    ⌈(stepGridA k : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ j ↔
      u ≤ ⌊stepGridX k R j⌋₊ := by
  have hA_pos : (0 : ℝ) < stepGridA k := Nat.cast_pos.mpr (stepGridA_bounds hk).2.1
  have hR_pos : (0 : ℝ) < R := by positivity
  have hu_pos : (0 : ℝ) < u := by positivity
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR)
  have hx_pos : 0 < stepGridX k R j := Real.rpow_pos_of_pos hR_pos _
  rw [Nat.ceil_le, div_le_iff₀ hlogR,
    show (j : ℝ) * Real.log (R : ℝ) = (stepGridA k : ℝ) * Real.log (stepGridX k R j) by
      unfold stepGridX; rw [Real.log_rpow hR_pos]; field_simp [hA_pos.ne'],
    mul_le_mul_iff_right₀ hA_pos, Real.log_le_log_iff hu_pos hx_pos, Nat.le_floor_iff hx_pos.le]

private lemma sqfreeCoprimeFinset_one_right (W : ℕ) : sqfreeCoprimeFinset W 1 = {1} := by
  ext u
  rw [mem_sqfreeCoprimeFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, h, _, _⟩ ↦ by omega,
    by rintro rfl; exact ⟨le_rfl, le_rfl, squarefree_one, Nat.coprime_one_left W⟩⟩

private lemma stepGridX_mono {k R : ℕ} (hR : 1 ≤ R) {i j : ℕ} (hij : i ≤ j) :
    stepGridX k R i ≤ stepGridX k R j :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR)
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

private lemma stepGridX_zero (k R : ℕ) : stepGridX k R 0 = 1 := by simp [stepGridX]

private lemma stepGridX_d_le_R {d R : ℕ} (hd : 7 ≤ d) (hR : 2 ≤ stepGridX (d + 1) R 1) :
    2 ≤ R ∧ ⌊stepGridX (d + 1) R d⌋₊ ≤ R := by
  have hA_pos : 0 < stepGridA (d + 1) := (stepGridA_bounds (by omega)).2.1
  have hR2 : 2 ≤ R := by
    by_contra hlt
    rcases eq_or_ne R 0 with rfl | hR0
    · unfold stepGridX at hR
      rw [Nat.cast_zero, Nat.cast_one,
        Real.zero_rpow (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hA_pos.ne'))] at hR
      linarith
    · obtain rfl : R = 1 := by omega
      unfold stepGridX at hR; simp at hR
  have hd_le_A : d ≤ stepGridA (d + 1) := by
    have hlog2 := (stepGridA_bounds (k := d + 1) (by omega)).1
    have hceil_pos : 1 ≤ ⌈Real.log ((d + 1 : ℕ) : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    unfold stepGridA; nlinarith
  have hxd_le : stepGridX (d + 1) R d ≤ (R : ℝ) := by
    have h1 := stepGridX_mono (k := d + 1) (R := R) (by omega) hd_le_A
    unfold stepGridX at h1 ⊢
    rwa [div_self (Nat.cast_ne_zero.mpr hA_pos.ne'), Real.rpow_one] at h1
  exact ⟨hR2, (Nat.floor_mono hxd_le).trans_eq (Nat.floor_natCast R)⟩

private lemma simplexStepWeight_on_sdiff {d W R j u : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) (hj : j ∈ Finset.Icc 1 d)
    (hu : u ∈ sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R j⌋₊ \
      sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R (j - 1)⌋₊) :
    simplexStepWeight (d + 1) R u = 1 / ((j : ℝ) + 1) ∧
    Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (j : ℝ) / (stepGridA (d + 1) : ℝ) := by
  have hR2 : 2 ≤ R := (stepGridX_d_le_R hd hR_grid).1
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd⟩
  rcases Finset.mem_sdiff.mp hu with ⟨hu_in, hu_not⟩
  rw [mem_sqfreeCoprimeFinset_iff] at hu_in hu_not
  rcases hu_in with ⟨hu1, hu_le_j, hsq, hcop⟩
  have hu_gt_prev : ¬ u ≤ ⌊stepGridX (d + 1) R (j - 1)⌋₊ := fun hle ↦ hu_not ⟨hu1, hle, hsq, hcop⟩
  have hx0_le : 1 ≤ ⌊stepGridX (d + 1) R (j - 1)⌋₊ := by
    have h1 : (1 : ℝ) ≤ stepGridX (d + 1) R (j - 1) := by
      rw [← stepGridX_zero (d + 1) R]; exact stepGridX_mono (by omega) (Nat.zero_le _)
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1)
  have hu2 : 2 ≤ u := by omega
  have hceil_le := (ceil_log_ratio_le_iff (by omega) hR2 hu2).mpr hu_le_j
  have hA_pos : (0 : ℝ) < stepGridA (d + 1) :=
    Nat.cast_pos.mpr (stepGridA_bounds (by omega)).2.1
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast hR2)
  have hceil_eq :
      ⌈(stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ = j := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have hlogu : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast hu2)
      have hge1 : 1 ≤ ⌈(stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ :=
        Nat.ceil_pos.mpr (by positivity)
      omega
    · have hnot_le :
          ¬ ⌈(stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ j - 1 :=
        fun hle ↦ hu_gt_prev ((ceil_log_ratio_le_iff (by omega) hR2 hu2).mp hle)
      omega
  refine ⟨?_, ?_⟩
  · rw [simplexStepWeight_def]
    simp only [show u ≠ 0 by omega, show u ≠ 1 by omega,
      show ¬ (d + 1 < 2 ∨ R < 2) by omega, ↓reduceIte]
    have hceil_eq' :
        ⌈((40 * (d + 1) * ⌈Real.log ((d + 1 : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) * Real.log (u : ℝ) /
          Real.log (R : ℝ)⌉₊ = j := hceil_eq
    rw [hceil_eq', Nat.add_sub_cancel, ite_eq_left hjd]
  · have h1 : (stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ) ≤ (j : ℝ) := by
      rw [← hceil_eq]; exact Nat.le_ceil _
    rw [div_le_div_iff₀ hlogR hA_pos]
    rwa [div_le_iff₀ hlogR, mul_comm (stepGridA (d + 1) : ℝ)] at h1

private lemma simplexStepWeight_eq_zero_of_not_mem_top {d W R u : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) (huR : u ∈ sqfreeCoprimeFinset W R)
    (hu_not : u ∉ sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R d⌋₊) :
    simplexStepWeight (d + 1) R u = 0 := by
  have hR2 : 2 ≤ R := (stepGridX_d_le_R hd hR_grid).1
  rw [mem_sqfreeCoprimeFinset_iff] at huR hu_not
  rcases huR with ⟨hu1, _, hsq, hcop⟩
  have hu_gt : ¬ u ≤ ⌊stepGridX (d + 1) R d⌋₊ := fun hle ↦ hu_not ⟨hu1, hle, hsq, hcop⟩
  have hx0_le : 1 ≤ ⌊stepGridX (d + 1) R d⌋₊ := by
    have h1 : (1 : ℝ) ≤ stepGridX (d + 1) R d := by
      rw [← stepGridX_zero (d + 1) R]; exact stepGridX_mono (by omega) (Nat.zero_le _)
    exact (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast h1)
  have hnot_le :
      ¬ ⌈(stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤ d :=
    fun hle ↦ hu_gt ((ceil_log_ratio_le_iff (by omega) hR2 (by omega)).mp hle)
  rw [simplexStepWeight_def]
  simp only [show u ≠ 0 by omega, show u ≠ 1 by omega,
    show ¬ (d + 1 < 2 ∨ R < 2) by omega, ↓reduceIte]
  change (if ⌈(stepGridA (d + 1) : ℝ) * Real.log (u : ℝ) / Real.log (R : ℝ)⌉₊ ≤
      (d + 1) - 1 then _ else 0) = 0
  rw [Nat.add_sub_cancel, ite_eq_right hnot_le]

private lemma sum_sqfreeCoprimeFinset_eq_one_add_sdiff {d W R : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) {g : ℕ → ℝ}
    (hg_zero : ∀ u ∈ sqfreeCoprimeFinset W R, simplexStepWeight (d + 1) R u = 0 → g u = 0) :
    ∑ u ∈ sqfreeCoprimeFinset W R, g u =
      g 1 + ∑ j ∈ Finset.Icc 1 d,
        ∑ u ∈ sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R j⌋₊ \
          sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R (j - 1)⌋₊, g u := by
  obtain ⟨hR2, htop_le⟩ := stepGridX_d_le_R hd hR_grid
  let F : ℕ → Finset ℕ := fun j ↦ sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R j⌋₊
  have hred : ∑ u ∈ sqfreeCoprimeFinset W R, g u = ∑ u ∈ F d, g u :=
    (Finset.sum_subset (sqfreeCoprimeFinset_mono htop_le) fun u huR hu_not ↦
      hg_zero u huR (simplexStepWeight_eq_zero_of_not_mem_top hd hR_grid huR hu_not)).symm
  have hmono : ∀ j, F j ⊆ F (j + 1) := fun j ↦
    sqfreeCoprimeFinset_mono (Nat.floor_mono (stepGridX_mono (by omega) (Nat.le_succ j)))
  have hF0 : F 0 = {1} := by
    dsimp [F]; rw [stepGridX_zero, Nat.floor_one, sqfreeCoprimeFinset_one_right]
  rw [hred, sum_chain_eq_add_sum_sdiff F hmono g d, hF0, Finset.sum_singleton]

private lemma sum_sdiff_inv_totient_eq_sub {d W R j : ℕ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) (hj : 1 ≤ j) :
    (∑ u ∈ sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R j⌋₊ \
        sqfreeCoprimeFinset W ⌊stepGridX (d + 1) R (j - 1)⌋₊, (u.totient : ℝ)⁻¹) =
      sqfreeTotientSum W (stepGridX (d + 1) R j) -
        sqfreeTotientSum W (stepGridX (d + 1) R (j - 1)) := by
  have hR2 : 2 ≤ R := (stepGridX_d_le_R hd hR_grid).1
  have hs := Finset.sum_sdiff (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
    (sqfreeCoprimeFinset_mono (W := W)
      (Nat.floor_mono (stepGridX_mono (k := d + 1) (R := R) (by omega) (by omega : j - 1 ≤ j))))
  rw [sqfreeTotientSum_def, sqfreeTotientSum_def]; linarith

private lemma stepGridX_totient_diff_bounds {d W R j : ℕ} {K_W : ℝ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) (hj : 1 ≤ j)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hLA : 20 * K_W + 20 ≤
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (stepGridA (d + 1) : ℝ)) :
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    let A : ℝ := (stepGridA (d + 1) : ℝ)
    let Δ := sqfreeTotientSum W (stepGridX (d + 1) R j) -
      sqfreeTotientSum W (stepGridX (d + 1) R (j - 1))
    (9 / 10 : ℝ) * (L / A) ≤ Δ ∧ Δ ≤ (11 / 10 : ℝ) * (L / A) := by
  have hR2 : 2 ≤ R := (stepGridX_d_le_R hd hR_grid).1
  have hR_pos : (0 : ℝ) < R := by positivity
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  set A : ℝ := (stepGridA (d + 1) : ℝ)
  have hx_ge1 : ∀ m : ℕ, 1 ≤ stepGridX (d + 1) R m := fun m ↦ by
    rw [← stepGridX_zero (d + 1) R]; exact stepGridX_mono (by omega) (Nat.zero_le m)
  have hlog_x : ∀ m : ℕ, (W.totient : ℝ) / (W : ℝ) * Real.log (stepGridX (d + 1) R m) =
      (m : ℝ) * (L / A) := fun m ↦ by
    dsimp [L, A]; unfold stepGridX; rw [Real.log_rpow hR_pos]; ring
  have hb1 := hKW (stepGridX (d + 1) R j) (hx_ge1 j)
  have hb2 := hKW (stepGridX (d + 1) R (j - 1)) (hx_ge1 (j - 1))
  rw [hlog_x j, abs_le] at hb1
  rw [hlog_x (j - 1), Nat.cast_sub hj, Nat.cast_one, abs_le] at hb2
  dsimp only; constructor <;> linarith

private lemma one_dim_moment_core {d W R : ℕ} {K_W : ℝ} (hd : 7 ≤ d)
    (hR_grid : 2 ≤ stepGridX (d + 1) R 1) (hKW_pos : 0 < K_W)
    (hKW : ∀ x : ℝ, 1 ≤ x →
      |sqfreeTotientSum W x - (W.totient : ℝ) / (W : ℝ) * Real.log x| ≤ K_W)
    (hLA : 20 * K_W + 20 ≤
      ((W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)) / (stepGridA (d + 1) : ℝ)) :
    let k := d + 1
    let A : ℝ := (stepGridA k : ℝ)
    let L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
    (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
    sqfreeTotientSum W (R : ℝ) ≤ 2 * L ∧
    (Real.log (k : ℝ) / (3 * A)) * L ≤ simplexMu1 W k R ∧
    simplexMu1 W k R ≤ (6 / 5 : ℝ) * (Real.log (k : ℝ) / A) * L ∧
    (1 / (5 * A)) * L ≤ simplexMu2 W k R ∧
    simplexMu2 W k R ≤ (2 / A) * L ∧
    simplexMuLog W k R ≤ (1 / (4 * (k : ℝ))) * simplexMu2 W k R := by
  have hR2 : 2 ≤ R := (stepGridX_d_le_R hd hR_grid).1
  obtain ⟨hlogk, hA_pos_nat, _, _⟩ := stepGridA_bounds (k := d + 1) (by omega)
  set k := d + 1
  set A : ℝ := (stepGridA k : ℝ)
  set L := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A := Nat.one_le_cast.mpr hA_pos_nat
  have hA_pos : 0 < A := by positivity
  have hLA_pos : 0 < L / A := by linarith
  have hL_ge : (20 * K_W + 20) * A ≤ L := (le_div_iff₀ hA_pos).mp hLA
  have hS_bound : (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
      sqfreeTotientSum W (R : ℝ) ≤ 2 * L := by
    have hb := abs_le.mp (hKW (R : ℝ) (by exact_mod_cast (by omega : 1 ≤ R)))
    have hK_le : K_W ≤ (1 / 20 : ℝ) * L := by nlinarith
    exact ⟨by linarith, by linarith⟩
  let Sdiff : ℕ → Finset ℕ := fun j ↦
    sqfreeCoprimeFinset W ⌊stepGridX k R j⌋₊ \ sqfreeCoprimeFinset W ⌊stepGridX k R (j - 1)⌋₊
  let Δ : ℕ → ℝ := fun j ↦
    sqfreeTotientSum W (stepGridX k R j) - sqfreeTotientSum W (stepGridX k R (j - 1))
  have hΔ_bounds : ∀ j ∈ Finset.Icc 1 d,
      (9 / 10 : ℝ) * (L / A) ≤ Δ j ∧ Δ j ≤ (11 / 10 : ℝ) * (L / A) := fun j hj ↦
    stepGridX_totient_diff_bounds hd hR_grid (Finset.mem_Icc.mp hj).1 hKW hLA
  have hmu1_eq : simplexMu1 W k R =
      1 + ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1)) * Δ j := by
    unfold simplexMu1
    rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
      change simplexStepWeight k R u = 0 at hz; simp [hz])]
    simp only [simplexStepWeight_one_right, totient_one, Nat.cast_one, div_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hterm : ∀ u ∈ Sdiff j, simplexStepWeight k R u / (u.totient : ℝ) =
        (1 / ((j : ℝ) + 1)) * (u.totient : ℝ)⁻¹ := fun u hu ↦ by
      rw [(simplexStepWeight_on_sdiff hd hR_grid hj hu).1, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
  have hmu1_low : (Real.log (k : ℝ) / (3 * A)) * L ≤ simplexMu1 W k R := by
    rw [hmu1_eq]
    have hsum_low : (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1)) * ((9 / 10 : ℝ) * (L / A)) ≤
        ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1)) * Δ j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΔ_bounds j hj).1 (by positivity)
    have hprod_harm := mul_le_mul_of_nonneg_right (half_log_le_sum_Icc_succ_inv hd)
      (by positivity : 0 ≤ (9 / 10 : ℝ) * (L / A))
    have halg : (Real.log (k : ℝ) / (3 * A)) * L ≤
        1 + ((1 / 2 : ℝ) * Real.log (k : ℝ)) * ((9 / 10 : ℝ) * (L / A)) := by
      rw [show (Real.log (k : ℝ) / (3 * A)) * L =
          (1 / 3 : ℝ) * (Real.log (k : ℝ) * (L / A)) by ring,
        show ((1 / 2 : ℝ) * Real.log (k : ℝ)) * ((9 / 10 : ℝ) * (L / A)) =
          (9 / 20 : ℝ) * (Real.log (k : ℝ) * (L / A)) by ring]
      nlinarith
    linarith
  have hmu1_high : simplexMu1 W k R ≤ (6 / 5 : ℝ) * (Real.log (k : ℝ) / A) * L := by
    rw [hmu1_eq]
    have hsum_up : ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1)) * Δ j ≤
        (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1)) * ((11 / 10 : ℝ) * (L / A)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΔ_bounds j hj).2 (by positivity)
    have hharm_up := mul_le_mul_of_nonneg_right (sum_Icc_succ_inv_bounds d).2
      (by positivity : 0 ≤ (11 / 10 : ℝ) * (L / A))
    have h1_le : (1 : ℝ) ≤ (1 / 10 : ℝ) * (Real.log (k : ℝ) * (L / A)) := by nlinarith
    have halg : 1 + Real.log (k : ℝ) * ((11 / 10 : ℝ) * (L / A)) ≤
        (6 / 5 : ℝ) * (Real.log (k : ℝ) / A) * L := by
      rw [show (6 / 5 : ℝ) * (Real.log (k : ℝ) / A) * L =
          (6 / 5 : ℝ) * (Real.log (k : ℝ) * (L / A)) by ring]
      linarith
    linarith
  have hmu2_eq : simplexMu2 W k R =
      1 + ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1) ^ 2) * Δ j := by
    unfold simplexMu2
    rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
      change simplexStepWeight k R u = 0 at hz; simp [hz])]
    simp only [simplexStepWeight_one_right, one_pow, totient_one, Nat.cast_one, div_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hterm : ∀ u ∈ Sdiff j, (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ) =
        (1 / ((j : ℝ) + 1) ^ 2) * (u.totient : ℝ)⁻¹ := fun u hu ↦ by
      rw [(simplexStepWeight_on_sdiff hd hR_grid hj hu).1, one_div_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
  have hmu2_low : (1 / (5 * A)) * L ≤ simplexMu2 W k R := by
    rw [hmu2_eq, show (1 / (5 * A)) * L = (1 / 5 : ℝ) * (L / A) by ring]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum (f := fun j : ℕ ↦ (1 / ((j : ℝ) + 1) ^ 2) * Δ j)
      (fun j hj ↦ mul_nonneg (by positivity) (by linarith [(hΔ_bounds j hj).1])) h1_mem
    have h1_val : (1 / (((1 : ℕ) : ℝ) + 1) ^ 2) * Δ 1 = (1 / 4 : ℝ) * Δ 1 := by norm_num
    linarith [(hΔ_bounds 1 h1_mem).1]
  have hmu2_high : simplexMu2 W k R ≤ (2 / A) * L := by
    rw [hmu2_eq, show (2 / A) * L = 2 * (L / A) by ring]
    have hsum_up : ∑ j ∈ Finset.Icc 1 d, (1 / ((j : ℝ) + 1) ^ 2) * Δ j ≤
        (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2) * ((11 / 10 : ℝ) * (L / A)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hΔ_bounds j hj).2 (by positivity)
    have hsq_sum : ∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 :=
      (sum_Icc_succ_inv_sq_le_sub d).trans
        (by linarith [show (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) by positivity])
    linarith [mul_le_mul_of_nonneg_right hsq_sum (by positivity : 0 ≤ (11 / 10 : ℝ) * (L / A))]
  have hmuLog : simplexMuLog W k R ≤ (1 / (4 * (k : ℝ))) * simplexMu2 W k R := by
    have hmuLog_up : simplexMuLog W k R ≤ (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) := by
      unfold simplexMuLog
      rw [sum_sqfreeCoprimeFinset_eq_one_add_sdiff hd hR_grid (fun u _ hz ↦ by
        change simplexStepWeight k R u = 0 at hz; simp [hz])]
      simp only [Nat.cast_one, Real.log_one, zero_div, zero_mul, zero_add]
      have hinner : ∀ j ∈ Finset.Icc 1 d,
          (∑ u ∈ Sdiff j, (Real.log (u : ℝ) / Real.log (R : ℝ)) *
            (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)) ≤
            ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j := fun j hj ↦ by
        calc ∑ u ∈ Sdiff j, (Real.log (u : ℝ) / Real.log (R : ℝ)) *
                (simplexStepWeight k R u) ^ 2 / (u.totient : ℝ)
            ≤ ∑ u ∈ Sdiff j, ((1 / A) * (1 / ((j : ℝ) + 1))) * (u.totient : ℝ)⁻¹ :=
              Finset.sum_le_sum fun u hu ↦ by
                obtain ⟨hf, ht⟩ := simplexStepWeight_on_sdiff hd hR_grid hj hu
                have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
                have hj_le : ((j : ℝ) / A) * (1 / ((j : ℝ) + 1)) ^ 2 ≤
                    (1 / A) * (1 / ((j : ℝ) + 1)) := by
                  rw [show ((j : ℝ) / A) * (1 / ((j : ℝ) + 1)) ^ 2 =
                      (j : ℝ) / (A * ((j : ℝ) + 1) ^ 2) by field_simp [hA_pos.ne', hj1_pos.ne'],
                    show (1 / A) * (1 / ((j : ℝ) + 1)) =
                      ((j : ℝ) + 1) / (A * ((j : ℝ) + 1) ^ 2) by
                        field_simp [hA_pos.ne', hj1_pos.ne']]
                  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
                rw [hf, div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_right ht (by positivity)).trans hj_le) (by positivity)
          _ = ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j := by
              rw [← Finset.mul_sum,
                sum_sdiff_inv_totient_eq_sub hd hR_grid (Finset.mem_Icc.mp hj).1]
      have hsum1 := Finset.sum_le_sum hinner
      have hsum2 : ∑ j ∈ Finset.Icc 1 d, ((1 / A) * (1 / ((j : ℝ) + 1))) * Δ j ≤
          (∑ j ∈ Finset.Icc 1 d, 1 / ((j : ℝ) + 1)) * ((1 / A) * ((11 / 10 : ℝ) * (L / A))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ by
          have := mul_le_mul_of_nonneg_left (hΔ_bounds j hj).2
            (by positivity : 0 ≤ (1 / A) * (1 / ((j : ℝ) + 1)))
          linarith
      have hharm_up := mul_le_mul_of_nonneg_right (sum_Icc_succ_inv_bounds d).2
        (by positivity : 0 ≤ (1 / A) * ((11 / 10 : ℝ) * (L / A)))
      have hgoal_eq : Real.log (k : ℝ) * ((1 / A) * ((11 / 10 : ℝ) * (L / A))) =
          (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) := by ring
      linarith
    have hlog_div_A : Real.log (k : ℝ) / A ≤ 1 / (40 * (k : ℝ)) := by
      rw [div_le_div_iff₀ hA_pos (by positivity)]
      linarith [(stepGridA_bounds (k := k) (by omega)).2.2.1]
    have hstep1 : (11 / 10 : ℝ) * (Real.log (k : ℝ) / A) * (L / A) ≤
        (1 / (4 * (k : ℝ))) * ((1 / (5 * A)) * L) := by
      rw [show (1 / (4 * (k : ℝ))) * ((1 / (5 * A)) * L) =
          (2 : ℝ) * (1 / (40 * (k : ℝ))) * (L / A) by ring]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [show (0 : ℝ) ≤ 1 / (40 * (k : ℝ)) by positivity]) hLA_pos.le
    exact hmuLog_up.trans (hstep1.trans (mul_le_mul_of_nonneg_left hmu2_low (by positivity)))
  exact ⟨hS_bound.1, hS_bound.2, hmu1_low, hmu1_high, hmu2_low, hmu2_high, hmuLog⟩

/-- Uniform one-dimensional moment bounds for `Nat.simplexMu1`, `Nat.simplexMu2`, and
`Nat.simplexMuLog` when `8 ≤ k` and `R` is sufficiently large relative to `W` and `k`. -/
theorem simplex_moment_bounds {k W : ℕ} (hk : 8 ≤ k) (hW : 1 ≤ W) :
    ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ {R : ℕ}, R₀ ≤ R →
      let A : ℝ := ((40 * k * ⌈Real.log (k : ℝ)⌉₊ : ℕ) : ℝ)
      let L : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
      (1 / 2 : ℝ) * L ≤ sqfreeTotientSum W (R : ℝ) ∧
      sqfreeTotientSum W (R : ℝ) ≤ 2 * L ∧
      (Real.log (k : ℝ) / (3 * A)) * L ≤ simplexMu1 W k R ∧
      simplexMu1 W k R ≤ (6 / 5 : ℝ) * (Real.log (k : ℝ) / A) * L ∧
      (1 / (5 * A)) * L ≤ simplexMu2 W k R ∧
      simplexMu2 W k R ≤ (2 / A) * L ∧
      simplexMuLog W k R ≤ (1 / (4 * (k : ℝ))) * simplexMu2 W k R := by
  obtain ⟨K_W, hKW_pos, hKW⟩ := exists_abs_sqfreeTotientSum_sub_log_le (W := W) hW
  obtain ⟨_, hA_pos_nat, _, _⟩ := stepGridA_bounds hk
  set A : ℝ := (stepGridA k : ℝ)
  have hA_pos : 0 < A := Nat.cast_pos.mpr hA_pos_nat
  let M_req : ℝ := (20 * K_W + 20) * A * (W : ℝ)
  let R₀ : ℕ := max (2 ^ stepGridA k) (⌈Real.exp M_req⌉₊ + 2)
  refine ⟨R₀, (by omega : 2 ≤ ⌈Real.exp M_req⌉₊ + 2).trans (le_max_right _ _), fun {R} hR_ge ↦ ?_⟩
  have hR_pow : 2 ^ stepGridA k ≤ R := (le_max_left _ _).trans hR_ge
  have hR_exp : ⌈Real.exp M_req⌉₊ + 2 ≤ R := (le_max_right _ _).trans hR_ge
  have hR2 : 2 ≤ R := by omega
  have hR_grid : 2 ≤ stepGridX k R 1 := by
    unfold stepGridX
    have hpowR : (2 : ℝ) ^ (stepGridA k : ℝ) ≤ (R : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hR_pow
    have h1 := Real.rpow_le_rpow (by positivity) hpowR (by positivity : 0 ≤ (1 : ℝ) / A)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hA_pos.ne', Real.rpow_one] at h1
    simpa using h1
  set L : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ)
  have hLA : 20 * K_W + 20 ≤ L / A := by
    have hexp_le : Real.exp M_req ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp M_req⌉₊ ≤ R))
    have hlog_ge : M_req ≤ Real.log (R : ℝ) := by
      rw [← Real.log_exp M_req]; exact Real.log_le_log (Real.exp_pos _) hexp_le
    have htotW_ge1 : (1 : ℝ) ≤ (W.totient : ℝ) :=
      Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
    have hW_pos : (0 : ℝ) < W := by positivity
    rw [le_div_iff₀ hA_pos]
    calc (20 * K_W + 20) * A = M_req / (W : ℝ) := by dsimp [M_req]; field_simp [hW_pos.ne']
      _ ≤ Real.log (R : ℝ) / (W : ℝ) := div_le_div_of_nonneg_right hlog_ge hW_pos.le
      _ ≤ (W.totient : ℝ) / (W : ℝ) * Real.log (R : ℝ) := by
          rw [show Real.log (R : ℝ) / (W : ℝ) = (1 / (W : ℝ)) * Real.log (R : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htotW_ge1 hW_pos.le)
            (Real.log_pos (by exact_mod_cast hR2)).le
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  exact one_dim_moment_core (by omega : 7 ≤ d) hR_grid hKW_pos hKW hLA

/-! ### 3. Multi-block Maynard simplex weight -/

/-- Multi-block Maynard simplex sieve weight on `Fin (Nat.blockDim M + 1) → ℕ`. -/
noncomputable def blockSimplexWeight (M W : ℕ) (R_b : Fin M → ℕ)
    (u : Fin (blockDim M + 1) → ℕ) : ℝ :=
  if 1 ≤ M ∧ Squarefree (∏ l, u l) ∧ primeInvTotientSum (∏ l, u l) ≤ 1 / 16 then
    ∏ b : Fin M, maynardSimplexTuple (blockSize b.1) W (R_b b)
      (fun i ↦ u (blockCoordIndex M b i))
  else 0

/-- Definitional unfolding of `Nat.blockSimplexWeight`. -/
theorem blockSimplexWeight_def (M W : ℕ) (R_b : Fin M → ℕ)
    (u : Fin (blockDim M + 1) → ℕ) :
    blockSimplexWeight M W R_b u =
      if 1 ≤ M ∧ Squarefree (∏ l, u l) ∧ primeInvTotientSum (∏ l, u l) ≤ 1 / 16 then
        ∏ b : Fin M, maynardSimplexTuple (blockSize b.1) W (R_b b)
          (fun i ↦ u (blockCoordIndex M b i))
      else 0 := by
  rfl

/-- At `M = 0`, `Nat.blockSimplexWeight` vanishes identically. -/
@[simp]
theorem blockSimplexWeight_zero (W : ℕ) (R_b : Fin 0 → ℕ)
    (u : Fin (blockDim 0 + 1) → ℕ) :
    blockSimplexWeight 0 W R_b u = 0 := by
  rw [blockSimplexWeight_def]; simp

/-- Support characterization of `Nat.blockSimplexWeight`: any nonzero value implies `1 ≤ M`,
global product `< ∏ b, R_b b`, global squarefreeness and coprimality to `W`,
`primeInvTotientSum (∏ l, u l) ≤ 1 / 16`, and block products `< R_b b`. -/
theorem blockSimplexWeight_support {M W : ℕ} {R_b : Fin M → ℕ}
    {u : Fin (blockDim M + 1) → ℕ} (hne : blockSimplexWeight M W R_b u ≠ 0) :
    1 ≤ M ∧ (∏ l, u l) < (∏ b : Fin M, R_b b) ∧ Squarefree (∏ l, u l) ∧
      (∏ l, u l).Coprime W ∧ primeInvTotientSum (∏ l, u l) ≤ 1 / 16 ∧
      ∀ b : Fin M, (∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i)) < R_b b := by
  rw [blockSimplexWeight_def] at hne
  by_cases hc : 1 ≤ M ∧ Squarefree (∏ l, u l) ∧ primeInvTotientSum (∏ l, u l) ≤ 1 / 16
  · rw [ite_eq_left hc] at hne
    rcases hc with ⟨hM, hsq, hpit⟩
    have hblock : ∀ b : Fin M,
        (∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i)) < R_b b ∧
          Squarefree (∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i)) ∧
          (∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i)).Coprime W := by
      intro b
      apply maynardSimplexTuple_support
      intro hbz
      exact hne (Finset.prod_eq_zero (Finset.mem_univ b) hbz)
    have hprod_eq :
        (∏ l : Fin (blockDim M + 1), u l) =
          ∏ b : Fin M, ∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i) := by
      rw [← Fintype.prod_equiv (blockCoordEquiv hM) _ u (fun _ ↦ rfl), Fintype.prod_sigma]
      rfl
    have hprod_lt : (∏ l, u l) < ∏ b : Fin M, R_b b := by
      rw [hprod_eq]
      let b₀ : Fin M := ⟨0, hM⟩
      have hb₀_mem : b₀ ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ b₀
      rw [← Finset.mul_prod_erase Finset.univ _ hb₀_mem,
        ← Finset.mul_prod_erase Finset.univ R_b hb₀_mem]
      have hrest_le :
          (∏ b ∈ Finset.univ.erase b₀, ∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i)) ≤
            ∏ b ∈ Finset.univ.erase b₀, R_b b :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun b _ ↦ Nat.le_of_lt (hblock b).1
      have hrest_pos : 0 < ∏ b ∈ Finset.univ.erase b₀, R_b b :=
        Finset.prod_pos fun b _ ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hblock b).1
      calc (∏ i : Fin (blockSize b₀.1), u (blockCoordIndex M b₀ i)) *
              (∏ b ∈ Finset.univ.erase b₀, ∏ i : Fin (blockSize b.1), u (blockCoordIndex M b i))
          ≤ (∏ i : Fin (blockSize b₀.1), u (blockCoordIndex M b₀ i)) *
              (∏ b ∈ Finset.univ.erase b₀, R_b b) := Nat.mul_le_mul_left _ hrest_le
        _ < R_b b₀ * (∏ b ∈ Finset.univ.erase b₀, R_b b) :=
            Nat.mul_lt_mul_of_pos_right (hblock b₀).1 hrest_pos
    have hcop : (∏ l, u l).Coprime W := by
      rw [hprod_eq]
      exact Nat.Coprime.prod_left fun b _ ↦ (hblock b).2.2
    exact ⟨hM, hprod_lt, hsq, hcop, hpit, fun b ↦ (hblock b).1⟩
  · exact absurd (ite_eq_right hc) hne

/-- Nonnegativity of `Nat.blockSimplexWeight`. -/
theorem blockSimplexWeight_nonneg (M W : ℕ) (R_b : Fin M → ℕ)
    (u : Fin (blockDim M + 1) → ℕ) : 0 ≤ blockSimplexWeight M W R_b u := by
  rw [blockSimplexWeight_def]; split_ifs
  · exact Finset.prod_nonneg fun b _ ↦ maynardSimplexTuple_nonneg _ _ _ _
  · exact le_rfl

/-- Upper bound `Nat.blockSimplexWeight M W R_b u ≤ 1`. -/
theorem blockSimplexWeight_le_one (M W : ℕ) (R_b : Fin M → ℕ)
    (u : Fin (blockDim M + 1) → ℕ) : blockSimplexWeight M W R_b u ≤ 1 := by
  rw [blockSimplexWeight_def]; split_ifs
  · exact Finset.prod_le_one₀ (fun b _ ↦ maynardSimplexTuple_nonneg _ _ _ _)
      fun b _ ↦ maynardSimplexTuple_le_one _ _ _ _
  · exact zero_le_one

/-- Product-of-step-weights pointwise upper bound on `Nat.blockSimplexWeight`. -/
theorem blockSimplexWeight_le_prod_step (M W : ℕ) (R_b : Fin M → ℕ)
    (u : Fin (blockDim M + 1) → ℕ) :
    blockSimplexWeight M W R_b u ≤
      ∏ b : Fin M, ∏ i : Fin (blockSize b.1),
        simplexStepWeight (blockSize b.1) (R_b b) (u (blockCoordIndex M b i)) := by
  have hprod_nn : 0 ≤ ∏ b : Fin M, ∏ i : Fin (blockSize b.1),
      simplexStepWeight (blockSize b.1) (R_b b) (u (blockCoordIndex M b i)) :=
    Finset.prod_nonneg fun b _ ↦ Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg _ _ _
  rw [blockSimplexWeight_def]
  split_ifs
  · refine Finset.prod_le_prod₀ (fun b _ ↦ maynardSimplexTuple_nonneg _ _ _ _) fun b _ ↦ ?_
    rw [maynardSimplexTuple_def]; split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun i _ ↦ simplexStepWeight_nonneg _ _ _
  · exact hprod_nn

end Nat
