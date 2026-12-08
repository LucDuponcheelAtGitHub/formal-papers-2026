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
public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockSimplexWeight

import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift
import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.AsymmetricSelbergForm
import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.BlockSimplexConcentration
import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.ProgressionSieve
import PaperLib.NumberTheory.CongruentPrimes.SelbergMatrix
import PaperLib.NumberTheory.CongruentPrimes.WeightedThetaBombieri
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive Prime Density in Every Admissible Factorial Block

This module combines the uniform multi-block simplex concentration theorem
`Nat.exists_blockSimplexWeight_concentration` with the progression Selberg sieve bounds
(`Nat.sum_progressionSieveWeight_le`, `Nat.sum_prime_log_progressionSieveWeight_coord_ge`, and
`Nat.sum_pairUpperSieveWeight_le`) and a finite-set Paley–Zygmund argument to establish a
block-uniform positive prime-hit density theorem (`Nat.exists_block_sieve_positive_density`) on
the factorial admissible blocks `Nat.factorialBlock Nat.blockSize` under standard Lean axioms.

## Main declarations

* `Nat.exists_block_sieve_positive_density`: existence of an absolute constant $c_0 > 0$ such
  that for every $M \ge 1$ there exist a nonempty finite window $A \subseteq [M, \infty)$ and
  nonnegative weights $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with positive total weight such
  that every block `Nat.factorialBlock Nat.blockSize j` ($j < M$) contains a shift $h$ making
  $n + h$ prime on at least a $c_0$-fraction of the $w$-weighted window $A$.
-/

public section

namespace Nat

private lemma log_pow_le_factorial_mul {R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    (Real.log (R : ℝ)) ^ m ≤ (m.factorial : ℝ) * (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hdiv := Real.pow_div_factorial_le_exp (Real.log (R : ℝ)) (Real.log_natCast_nonneg R) m
  rw [Real.exp_log hR_pos] at hdiv
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  exact (div_le_iff₀ hm_pos).mp hdiv |>.trans_eq (mul_comm _ _)

private lemma progressionAPWindow_nonempty {N W ν₀ : ℕ} (hW : 1 ≤ W) (hWN : W ≤ N) :
    (progressionAPWindow N W ν₀).Nonempty := by
  let off : ℕ := (W - N % W + ν₀ % W) % W
  let n : ℕ := N + off
  have hoff_lt : off < W := Nat.mod_lt _ hW
  have hmod : n ≡ ν₀ [MOD W] := by
    change n % W = ν₀ % W
    have hNmod : N % W < W := Nat.mod_lt N hW
    calc (N + off) % W
        = (N % W + off % W) % W := Nat.add_mod N off W
      _ = (N % W + (W - N % W + ν₀ % W) % W) % W := by simp [off]
      _ = (N % W + (W - N % W + ν₀ % W)) % W := Nat.add_mod_mod _ _ _
      _ = (W + ν₀ % W) % W := by congr 1; omega
      _ = ν₀ % W := by rw [Nat.add_mod_left, Nat.mod_mod]
  refine ⟨n, mem_progressionAPWindow_iff.mpr ⟨by omega, by omega, hmod⟩⟩

private lemma paley_zygmund_finset_indicator_sq {k : ℕ} (A : Finset ℕ) (P : ℕ → Fin k → Prop)
    [DecidablePred (fun n ↦ ∃ i : Fin k, P n i)] [∀ n i, Decidable (P n i)]
    (w : ℕ → ℝ) (hw : ∀ n ∈ A, 0 ≤ w n) {a_lo b_hi : ℝ} (ha_pos : 0 < a_lo) (hb_nn : 0 ≤ b_hi)
    (hS₁_ge : a_lo ≤ ∑ i : Fin k, ∑ n ∈ A.filter (fun n ↦ P n i), w n)
    (hSoff_le :
      (∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
        ∑ n ∈ A.filter (fun n ↦ P n i₁ ∧ P n i₂), w n) ≤ b_hi) :
    a_lo ^ 2 ≤ (∑ n ∈ A.filter (fun n ↦ ∃ i : Fin k, P n i), w n) * (a_lo + b_hi) := by
  let A_hit := A.filter (fun n ↦ ∃ i : Fin k, P n i)
  let ind : ℕ → Fin k → ℝ := fun n i ↦ if P n i then 1 else 0
  let X : ℕ → ℝ := fun n ↦ ∑ i : Fin k, ind n i
  let S₁ : ℝ := ∑ i : Fin k, ∑ n ∈ A.filter (fun n ↦ P n i), w n
  let S_off : ℝ := ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
    ∑ n ∈ A.filter (fun n ↦ P n i₁ ∧ P n i₂), w n
  have hS₁_eq : S₁ = ∑ n ∈ A_hit, w n * X n := by
    calc S₁
        = ∑ i : Fin k, ∑ n ∈ A, w n * ind n i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [ind]; split_ifs <;> ring
      _ = ∑ n ∈ A, ∑ i : Fin k, w n * ind n i := Finset.sum_comm
      _ = ∑ n ∈ A, w n * X n := Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ n ∈ A_hit, w n * X n := by
          refine (Finset.sum_subset (Finset.filter_subset _ A) fun n hn hnh ↦ ?_).symm
          have hno : ∀ i : Fin k, ¬ P n i := by
            intro i hi
            exact hnh (Finset.mem_filter.mpr ⟨hn, i, hi⟩)
          have hX0 : X n = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [ind, hno i]
          rw [hX0, mul_zero]
  have hX_sq : ∀ n, X n ^ 2 =
      X n + ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁, (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0) :=
    fun n ↦ by
      rw [sq]
      simp_rw [X, Finset.sum_mul, Finset.mul_sum]
      have hsplit : ∀ i₁ : Fin k,
          (∑ i₂ : Fin k, ind n i₁ * ind n i₂) =
            ind n i₁ + ∑ i₂ ∈ Finset.univ.erase i₁,
              (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0) := fun i₁ ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun i₂ ↦ ind n i₁ * ind n i₂)
          (Finset.mem_univ i₁)]
        congr 1
        · by_cases h1 : P n i₁ <;> simp [ind, h1]
        · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          by_cases h1 : P n i₁ <;> by_cases h2 : P n i₂ <;> simp [ind, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
  have hSoff_eq : S_off = ∑ n ∈ A, w n *
      (∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
        (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0)) := by
    calc S_off
        = ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
            ∑ n ∈ A, w n * (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ i₁ : Fin k, ∑ n ∈ A, ∑ i₂ ∈ Finset.univ.erase i₁,
            w n * (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ n ∈ A, ∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
            w n * (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ n ∈ A, w n *
            (∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
              (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  have hS2_eq : (∑ n ∈ A_hit, w n * X n ^ 2) ≤ S₁ + S_off := by
    calc ∑ n ∈ A_hit, w n * X n ^ 2
        ≤ ∑ n ∈ A, w n * X n ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun n hn _ ↦
            mul_nonneg (hw n hn) (sq_nonneg _)
      _ = ∑ n ∈ A, (w n * X n + w n *
            (∑ i₁ : Fin k, ∑ i₂ ∈ Finset.univ.erase i₁,
              (if P n i₁ ∧ P n i₂ then (1 : ℝ) else 0))) :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hX_sq n, mul_add]
      _ = (∑ n ∈ A, w n * X n) + S_off := by rw [Finset.sum_add_distrib, ← hSoff_eq]
      _ = S₁ + S_off := by
          congr 1
          rw [hS₁_eq]
          refine (Finset.sum_subset (Finset.filter_subset _ A) fun n hn hnh ↦ ?_).symm
          have hno : ∀ i : Fin k, ¬ P n i := fun i hi ↦ hnh (Finset.mem_filter.mpr ⟨hn, i, hi⟩)
          have hX0 : X n = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [ind, hno i]
          rw [hX0, mul_zero]
  have hCS : S₁ ^ 2 ≤ (∑ n ∈ A_hit, w n) * (S₁ + S_off) := by
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq A_hit
      (fun n ↦ Real.sqrt (w n)) (fun n ↦ Real.sqrt (w n) * X n)
    have hlhs : (∑ n ∈ A_hit, Real.sqrt (w n) * (Real.sqrt (w n) * X n)) = S₁ := by
      rw [hS₁_eq]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hwn : 0 ≤ w n := hw n (Finset.mem_filter.mp hn).1
      rw [← mul_assoc, Real.mul_self_sqrt hwn]
    have hsq1 : (∑ n ∈ A_hit, (Real.sqrt (w n)) ^ 2) = ∑ n ∈ A_hit, w n :=
      Finset.sum_congr rfl fun n hn ↦ Real.sq_sqrt (hw n (Finset.mem_filter.mp hn).1)
    have hsq2 : (∑ n ∈ A_hit, (Real.sqrt (w n) * X n) ^ 2) = ∑ n ∈ A_hit, w n * X n ^ 2 :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [mul_pow, Real.sq_sqrt (hw n (Finset.mem_filter.mp hn).1)]
    rw [hlhs, hsq1, hsq2] at hcs0
    exact hcs0.trans (mul_le_mul_of_nonneg_left hS2_eq
      (Finset.sum_nonneg fun n hn ↦ hw n (Finset.mem_filter.mp hn).1))
  have hSoff_nn : 0 ≤ S_off := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun n hn ↦ hw n (Finset.mem_filter.mp hn).1
  have hWh_nn : 0 ≤ ∑ n ∈ A_hit, w n :=
    Finset.sum_nonneg fun n hn ↦ hw n (Finset.mem_filter.mp hn).1
  have hsum_pos : 0 < S₁ + S_off := by linarith
  have h1 : a_lo ^ 2 * (S₁ + S_off) ≤ S₁ ^ 2 * (a_lo + b_hi) := by
    have hS₁_nn : 0 ≤ S₁ := ha_pos.le.trans hS₁_ge
    have hp1 : a_lo ^ 2 * S₁ ≤ S₁ ^ 2 * a_lo := by
      calc a_lo ^ 2 * S₁ = a_lo * (a_lo * S₁) := by ring
        _ ≤ S₁ * (a_lo * S₁) := mul_le_mul_of_nonneg_right hS₁_ge (mul_nonneg ha_pos.le hS₁_nn)
        _ = S₁ ^ 2 * a_lo := by ring
    have hp2 : a_lo ^ 2 * S_off ≤ S₁ ^ 2 * b_hi :=
      mul_le_mul (pow_le_pow_left₀ ha_pos.le hS₁_ge 2) hSoff_le hSoff_nn (sq_nonneg S₁)
    calc a_lo ^ 2 * (S₁ + S_off) = a_lo ^ 2 * S₁ + a_lo ^ 2 * S_off := by ring
      _ ≤ S₁ ^ 2 * a_lo + S₁ ^ 2 * b_hi := by linarith [hp1, hp2]
      _ = S₁ ^ 2 * (a_lo + b_hi) := by ring
  have h2 : S₁ ^ 2 * (a_lo + b_hi) ≤ (∑ n ∈ A_hit, w n) * (a_lo + b_hi) * (S₁ + S_off) :=
    calc S₁ ^ 2 * (a_lo + b_hi)
        ≤ ((∑ n ∈ A_hit, w n) * (S₁ + S_off)) * (a_lo + b_hi) :=
          mul_le_mul_of_nonneg_right hCS (by linarith)
      _ = (∑ n ∈ A_hit, w n) * (a_lo + b_hi) * (S₁ + S_off) := by ring
  exact le_of_mul_le_mul_right (h1.trans h2) hsum_pos

private lemma h_tuple_coord_mem_factorialBlock {M : ℕ}
    (b : Fin M) (i : Fin (blockSize b.1)) :
    factorialShift (blockCoordIndex M b i).1 ∈ factorialBlock blockSize b.1 := by
  rw [factorialBlock_def, blockCoordIndex_val]
  exact Finset.mem_image.mpr
    ⟨factorialBlockStart blockSize b.1 + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩

private lemma h_tuple_mem_biUnion {M : ℕ} (hM : 1 ≤ M) (l : Fin (blockDim M + 1)) :
    factorialShift l.1 ∈ (Finset.range M).biUnion (factorialBlock blockSize) := by
  rcases hp : (blockCoordEquiv hM).symm l with ⟨b, i⟩
  have hl : l = blockCoordIndex M b i := by
    have := congrArg (blockCoordEquiv hM) hp
    simpa only [blockCoordEquiv_apply, Equiv.apply_symm_apply] using this
  rw [hl]
  exact Finset.mem_biUnion.mpr
    ⟨b.1, Finset.mem_range.mpr b.2, h_tuple_coord_mem_factorialBlock b i⟩

private lemma h_tuple_injective (M : ℕ) :
    Function.Injective (fun l : Fin (blockDim M + 1) ↦ factorialShift l.1) := fun _ _ heq ↦
  Fin.ext (factorialShift_strictMono.injective heq)

private lemma h_tuple_two_le_and_le (M : ℕ) (l : Fin (blockDim M + 1)) :
    2 ≤ factorialShift l.1 ∧ factorialShift l.1 ≤ factorialShift (blockDim M) := by
  refine ⟨?_, factorialShift_strictMono.monotone (Nat.lt_succ_iff.mp l.isLt)⟩
  rw [factorialShift_def]
  exact (by omega : 2 ≤ l.1 + 2).trans (Nat.self_le_factorial _)

private lemma choose_large_R_base {M W B₀ N₀ R_req : ℕ} (hM : 1 ≤ M) (hW : 2 ≤ W)
    {B_BV C_BV c_vol : ℝ} (hC_BV_pos : 0 < C_BV) (hc_pos : 0 < c_vol) :
    let K := blockDim M + 1
    ∃ R_base : ℕ, R_req ≤ R_base ∧
      max 5 (max W (max M (max N₀ (B₀ + 4)))) ≤ R_base ∧
      let R_all := blockCutoffProd M R_base
      let N := R_all ^ 8
      2 * (((R_all * R_all ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K *
        (4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ))) ^ (2 * K)) ^ 2 ≤
        ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) ∧
      (∀ x : ℝ, (N : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
        ((W * R_all ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV) ∧
      10 * (2 : ℝ) ^ (4 * K) * C_BV * (N : ℝ) ≤
        (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (K : ℝ))) * ((N : ℝ) / (W : ℝ)) *
          Real.log (R_all : ℝ) * c_vol) ∧
      Real.log (5 * (N : ℝ)) ≤ 9 * Real.log (R_all : ℝ) := by
  intro K
  let m_BV : ℕ := max 1 (Nat.ceil B_BV)
  let C_rem : ℝ :=
    2 * ((4 : ℝ) ^ K * (16 : ℝ) ^ (2 * K)) ^ 2 * (((6 * K).factorial : ℕ) : ℝ)
  let R_rem_req : ℕ := Nat.ceil (C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol)) + 1
  let R_bv_req : ℕ := W * 9 ^ m_BV * m_BV.factorial + 1
  let R_err_req : ℕ :=
    Nat.ceil (Real.exp (480000 * (2 : ℝ) ^ (4 * K) * C_BV * (K : ℝ) * (W : ℝ) / c_vol)) + 2
  let R_base : ℕ := max (max R_req 5)
    (max (max W (max M (max N₀ (B₀ + 4)))) (max R_rem_req (max R_bv_req R_err_req)))
  have hA : max R_req 5 ≤ R_base := le_max_left _ _
  have hBC : max (max W (max M (max N₀ (B₀ + 4))))
      (max R_rem_req (max R_bv_req R_err_req)) ≤ R_base := le_max_right _ _
  have hC : max R_rem_req (max R_bv_req R_err_req) ≤ R_base := (le_max_right _ _).trans hBC
  have hR_base_req : R_req ≤ R_base := (le_max_left _ _).trans hA
  have hR_base_5 : 5 ≤ R_base := (le_max_right _ _).trans hA
  have hR_base_grid : max W (max M (max N₀ (B₀ + 4))) ≤ R_base := (le_max_left _ _).trans hBC
  have hR_base_rem : R_rem_req ≤ R_base := (le_max_left _ _).trans hC
  have hR_base_bv : R_bv_req ≤ R_base := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hR_base_err : R_err_req ≤ R_base := ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  refine ⟨R_base, hR_base_req, max_le hR_base_5 hR_base_grid, ?_⟩
  intro R_all N
  have hR_base_all : R_base ≤ R_all :=
    (le_blockCutoff M R_base ⟨0, hM⟩).trans
      (blockCutoff_le_blockCutoffProd (by omega) ⟨0, hM⟩)
  have hR_all_5 : 5 ≤ R_all := hR_base_5.trans hR_base_all
  have hR_all_1 : 1 ≤ R_all := by omega
  have hR_all_pos : (0 : ℝ) < (R_all : ℝ) := Nat.cast_pos.mpr hR_all_1
  have hlogR_1 : 1 ≤ Real.log (R_all : ℝ) :=
    (Real.le_log_iff_exp_le hR_all_pos).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ R_all)))
  have hlogR_pos : 0 < Real.log (R_all : ℝ) := by linarith
  have hN_cast : (N : ℝ) = (R_all : ℝ) ^ 8 := by simp [N]
  have hlog5N : Real.log (5 * (N : ℝ)) ≤ 9 * Real.log (R_all : ℝ) := by
    have h5N_le : 5 * (N : ℝ) ≤ (R_all : ℝ) ^ 9 := by
      have h5R : (5 : ℝ) ≤ (R_all : ℝ) := by exact_mod_cast hR_all_5
      calc 5 * (N : ℝ) = 5 * (R_all : ℝ) ^ 8 := by rw [hN_cast]
        _ ≤ (R_all : ℝ) * (R_all : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h5R (by positivity)
        _ = (R_all : ℝ) ^ 9 := by ring
    have h5N_pos : 0 < 5 * (N : ℝ) := by rw [hN_cast]; positivity
    calc Real.log (5 * (N : ℝ))
        ≤ Real.log ((R_all : ℝ) ^ 9) := Real.log_le_log h5N_pos h5N_le
      _ = 9 * Real.log (R_all : ℝ) := by rw [Real.log_pow]; norm_num
  have hrem : 2 * (((R_all * R_all ^ 2 : ℕ) : ℝ) *
      (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K *
      (4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ))) ^ (2 * K)) ^ 2 ≤
      ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) := by
    have hRp_eq : ((R_all * R_all ^ 2 : ℕ) : ℝ) = (R_all : ℝ) ^ 3 := by push_cast; ring
    have hlogRp : Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ) = 3 * Real.log (R_all : ℝ) := by
      rw [hRp_eq, Real.log_pow]; norm_num
    have h1_log : 1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ) ≤ 4 * Real.log (R_all : ℝ) := by
      rw [hlogRp]; linarith
    have h4_log : 4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ≤ 16 * Real.log (R_all : ℝ) := by
      linarith
    have h1_nn : 0 ≤ 1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ) := by rw [hlogRp]; positivity
    have hpow1 : (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K ≤
        (4 * Real.log (R_all : ℝ)) ^ K := pow_le_pow_left₀ h1_nn h1_log K
    have hpow2 : (4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ))) ^ (2 * K) ≤
        (16 * Real.log (R_all : ℝ)) ^ (2 * K) := pow_le_pow_left₀ (by positivity) h4_log (2 * K)
    have hlog_pow := log_pow_le_factorial_mul hR_all_1 (6 * K)
    have hrem_bound : C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol) ≤ (R_all : ℝ) := by
      have h1 : C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol) ≤
          (⌈C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol)⌉₊ ≤ R_rem_req := Nat.le_succ _
      exact (h1.trans (Nat.cast_le.mpr h2)).trans
        (by exact_mod_cast (hR_base_rem.trans hR_base_all))
    have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hC_step : C_rem * (R_all : ℝ) ^ 7 ≤ ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) := by
      have hmul := mul_le_mul_of_nonneg_right hrem_bound
        (by positivity : 0 ≤ 6 * c_vol * (R_all : ℝ) ^ 7 / ((W : ℝ) * (K : ℝ) ^ 2))
      have heq1 : (C_rem * (W : ℝ) * (K : ℝ) ^ 2 / (6 * c_vol)) *
          (6 * c_vol * (R_all : ℝ) ^ 7 / ((W : ℝ) * (K : ℝ) ^ 2)) = C_rem * (R_all : ℝ) ^ 7 := by
        field_simp [hc_pos.ne', hW_pos.ne', hK_pos.ne']
      have heq2 : (R_all : ℝ) * (6 * c_vol * (R_all : ℝ) ^ 7 / ((W : ℝ) * (K : ℝ) ^ 2)) =
          ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) := by
        rw [hN_cast]; field_simp [hW_pos.ne', hK_pos.ne']
      rw [heq1, heq2] at hmul
      exact hmul
    calc 2 * (((R_all * R_all ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K *
          (4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ))) ^ (2 * K)) ^ 2
        ≤ 2 * ((R_all : ℝ) ^ 3 * (4 * Real.log (R_all : ℝ)) ^ K *
            (16 * Real.log (R_all : ℝ)) ^ (2 * K)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num)
          rw [← hRp_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hpow2
            (by positivity) (by positivity)
      _ = 2 * ((4 : ℝ) ^ K * (16 : ℝ) ^ (2 * K)) ^ 2 * (R_all : ℝ) ^ 6 *
            ((Real.log (R_all : ℝ)) ^ (6 * K)) := by
          have hp6K : ((Real.log (R_all : ℝ)) ^ K) ^ 2 *
              ((Real.log (R_all : ℝ)) ^ (2 * K)) ^ 2 = (Real.log (R_all : ℝ)) ^ (6 * K) := by
            rw [← pow_mul, ← pow_mul, ← _root_.pow_add]
            congr 1; ring
          rw [← hp6K]
          ring
      _ ≤ 2 * ((4 : ℝ) ^ K * (16 : ℝ) ^ (2 * K)) ^ 2 * (R_all : ℝ) ^ 6 *
            ((((6 * K).factorial : ℕ) : ℝ) * (R_all : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = C_rem * (R_all : ℝ) ^ 7 := by dsimp [C_rem]; ring
      _ ≤ ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) := hC_step
  have hWR_x : ∀ x : ℝ, (N : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
      ((W * R_all ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV := by
    intro x hx_lo hx_hi
    have hx_pos : 0 < x := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_cast]; positivity
      linarith
    have hlogx_1 : 1 ≤ Real.log x :=
      hlogR_1.trans (Real.log_le_log hR_all_pos ((by
        exact_mod_cast Nat.le_self_pow (by norm_num : 8 ≠ 0) R_all : (R_all : ℝ) ≤ (N : ℝ)).trans
        hx_lo))
    have hlogx_pos : 0 < Real.log x := by linarith
    have hm_ge : B_BV ≤ (m_BV : ℝ) :=
      (Nat.le_ceil B_BV).trans (by exact_mod_cast le_max_right 1 (Nat.ceil B_BV))
    have hlogx_rpow : (Real.log x) ^ B_BV ≤ (Real.log x) ^ m_BV := by
      calc (Real.log x) ^ B_BV
          ≤ (Real.log x) ^ (m_BV : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogx_1 hm_ge
        _ = (Real.log x) ^ m_BV := Real.rpow_natCast _ _
    have hlogx_le : Real.log x ≤ 9 * Real.log (R_all : ℝ) :=
      (Real.log_le_log hx_pos hx_hi).trans hlog5N
    have hlog_pow := log_pow_le_factorial_mul hR_all_1 m_BV
    have hbv_nat : ((W * 9 ^ m_BV * m_BV.factorial : ℕ) : ℝ) ≤ (R_all : ℝ) := by
      exact_mod_cast (by omega : W * 9 ^ m_BV * m_BV.factorial ≤ R_bv_req).trans
        (hR_base_bv.trans hR_base_all)
    have hsqrt : (R_all : ℝ) ^ 4 ≤ Real.sqrt x := by
      have hsq : (R_all : ℝ) ^ 4 = Real.sqrt ((N : ℝ)) := by
        rw [hN_cast, show (R_all : ℝ) ^ 8 = ((R_all : ℝ) ^ 4) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq]
      exact Real.sqrt_le_sqrt hx_lo
    have hprod_le : ((W * R_all ^ 2 : ℕ) : ℝ) * (Real.log x) ^ B_BV ≤ Real.sqrt x := by
      calc ((W * R_all ^ 2 : ℕ) : ℝ) * (Real.log x) ^ B_BV
          ≤ ((W : ℝ) * (R_all : ℝ) ^ 2) * (9 * Real.log (R_all : ℝ)) ^ m_BV := by
            push_cast
            exact mul_le_mul_of_nonneg_left
              (hlogx_rpow.trans (pow_le_pow_left₀ hlogx_pos.le hlogx_le m_BV)) (by positivity)
        _ = ((W : ℝ) * (9 : ℝ) ^ m_BV * (R_all : ℝ) ^ 2) * (Real.log (R_all : ℝ)) ^ m_BV := by
            rw [mul_pow]; ring
        _ ≤ ((W : ℝ) * (9 : ℝ) ^ m_BV * (R_all : ℝ) ^ 2) *
              (((m_BV.factorial : ℕ) : ℝ) * (R_all : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_pow (by positivity)
        _ = ((W * 9 ^ m_BV * m_BV.factorial : ℕ) : ℝ) * (R_all : ℝ) ^ 3 := by push_cast; ring
        _ ≤ (R_all : ℝ) * (R_all : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hbv_nat (by positivity)
        _ = (R_all : ℝ) ^ 4 := by ring
        _ ≤ Real.sqrt x := hsqrt
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B_BV)).mpr hprod_le
  have herr_dom : 10 * (2 : ℝ) ^ (4 * K) * C_BV * (N : ℝ) ≤
      (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (K : ℝ))) * ((N : ℝ) / (W : ℝ)) *
        Real.log (R_all : ℝ) * c_vol) := by
    let E_arg : ℝ := 480000 * (2 : ℝ) ^ (4 * K) * C_BV * (K : ℝ) * (W : ℝ) / c_vol
    have hexp_le : Real.exp E_arg ≤ (R_all : ℝ) := by
      have hceil_le : ⌈Real.exp E_arg⌉₊ ≤ R_err_req := by
        change ⌈Real.exp E_arg⌉₊ ≤ ⌈Real.exp E_arg⌉₊ + 2
        omega
      have h1 : Real.exp E_arg ≤ (R_err_req : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
      exact h1.trans (by exact_mod_cast (hR_base_err.trans hR_base_all))
    have hlog_ge : E_arg ≤ Real.log (R_all : ℝ) := by
      rw [← Real.log_exp E_arg]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hN_nn : 0 ≤ (N : ℝ) := by positivity
    have hW_pos : (0 : ℝ) < (W : ℝ) := by positivity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    calc 10 * (2 : ℝ) ^ (4 * K) * C_BV * (N : ℝ)
        = (1 / 2 : ℝ) * (((1 / 2 : ℝ) / (12000 * (K : ℝ))) * ((N : ℝ) / (W : ℝ)) *
            E_arg * c_vol) := by
          dsimp [E_arg]
          field_simp [hK_pos.ne', hW_pos.ne', hc_pos.ne']
          ring
      _ ≤ (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (K : ℝ))) * ((N : ℝ) / (W : ℝ)) *
            Real.log (R_all : ℝ) * c_vol) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine mul_le_mul_of_nonneg_right ?_ hc_pos.le
          refine mul_le_mul ?_ hlog_ge (by dsimp [E_arg]; positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hlog2 (by positivity)) (by positivity)
  exact ⟨hrem, hWR_x, herr_dom, hlog5N⟩

private lemma single_coord_prime_sum_ge {M B₀ W R_base N ν₀ : ℕ} {B_BV C_BV c_vol : ℝ}
    (hM : 1 ≤ M) (hB₀_9 : 9 ≤ B₀) (hW : 2 ≤ W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (h_lt : ∀ l : Fin (blockDim M + 1), factorialShift l.1 < B₀)
    (hν_cop : ∀ l : Fin (blockDim M + 1), (ν₀ + factorialShift l.1).Coprime W)
    (hR_all_5 : 5 ≤ blockCutoffProd M R_base)
    (hB₀N : B₀ + 4 ≤ N) (hRN : blockCutoffProd M R_base ≤ N)
    (hR4N : (blockCutoffProd M R_base) ^ 4 ≤ N - 1)
    (hN_le : ∀ l : Fin (blockDim M + 1), (N : ℝ) ≤ ((N + factorialShift l.1 - 1 : ℕ) : ℝ))
    (h4N_le : ∀ l : Fin (blockDim M + 1), ((4 * N + factorialShift l.1 - 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ))
    (hWR_x : ∀ x : ℝ, (N : ℝ) ≤ x → x ≤ 5 * (N : ℝ) →
      ((W * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV)
    (hC_BV_nn : 0 ≤ C_BV)
    (hBV : ∀ {x : ℝ}, 3 ≤ x →
      ((W * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      (∑ v₁' ∈ selbergSupportFinset (blockDim M) W (blockCutoffProd M R_base),
        ∑ v₂' ∈ selbergSupportFinset (blockDim M) W (blockCutoffProd M R_base),
          if ∀ i₁ i₂ : Fin (blockDim M), i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            Chebyshev.maxThetaModError x (W * ∏ i : Fin (blockDim M), Nat.lcm (v₁' i) (v₂' i))
          else 0) ≤ C_BV * x / (Real.log x) ^ (((4 * (blockDim M + 1) : ℕ) : ℝ)))
    (htheta : ∀ l : Fin (blockDim M + 1), Real.log 2 * (N : ℝ) ≤
      Chebyshev.theta ((4 * N + factorialShift l.1 - 1 : ℕ) : ℝ) -
        Chebyshev.theta ((N + factorialShift l.1 - 1 : ℕ) : ℝ))
    (hlog5N : Real.log (5 * (N : ℝ)) ≤ 9 * Real.log (blockCutoffProd M R_base : ℝ))
    (hc_pos : 0 < c_vol)
    (herr_dom : 10 * (2 : ℝ) ^ (4 * (blockDim M + 1)) * C_BV * (N : ℝ) ≤
      (1 / 2 : ℝ) * ((Real.log 2 / (12000 * ((blockDim M + 1 : ℕ) : ℝ))) *
        ((N : ℝ) / (W : ℝ)) * Real.log (blockCutoffProd M R_base : ℝ) * c_vol))
    {C₂ : ℝ} (hS2_bound : ∀ {y : (Fin (blockDim M + 1) → ℕ) → ℝ},
      (∀ r, y r ≠ 0 → (∏ i, r i) < blockCutoffProd M R_base ∧ Squarefree (∏ i, r i) ∧
        (∏ i, r i).Coprime W) →
      (∀ r, 0 ≤ y r ∧ y r ≤ 1) →
      ∀ j : Fin (blockDim M + 1),
        (∑ u' ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
            (∑ r₀ ∈ sqfreeCoprimeFinset W (blockCutoffProd M R_base),
              y (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2) -
          C₂ / ((B₀ : ℝ) - 1) *
            (sqfreeTotientSum W (blockCutoffProd M R_base : ℝ)) ^ (blockDim M + 2) ≤
        ∑ v₁' ∈ selbergSupportFinset (blockDim M) W (blockCutoffProd M R_base),
          ∑ v₂' ∈ selbergSupportFinset (blockDim M) W (blockCutoffProd M R_base),
            if ∀ i₁ i₂ : Fin (blockDim M), i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
              selbergTupleLambda W (blockCutoffProd M R_base) y (j.insertNth 1 v₁') *
                selbergTupleLambda W (blockCutoffProd M R_base) y (j.insertNth 1 v₂') /
                ∏ i : Fin (blockDim M), ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
            else 0)
    (hB₀_S2 : C₂ / ((B₀ : ℝ) - 1) *
      (sqfreeTotientSum W (blockCutoffProd M R_base : ℝ)) ^ (blockDim M + 2) ≤
      (1 / (12000 * ((blockDim M + 1 : ℕ) : ℝ))) *
        ((W.totient : ℝ) / (W : ℝ) * Real.log (blockCutoffProd M R_base : ℝ)) *
        (∑ u ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)))
    (hc_vol_le : c_vol *
      ((W.totient : ℝ) / (W : ℝ) * Real.log (blockCutoffProd M R_base : ℝ)) ^ (blockDim M + 1) ≤
      ∑ u ∈ Fintype.piFinset
        (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
        (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ))
    (hL_1 : 1 ≤ (W.totient : ℝ) / (W : ℝ) * Real.log (blockCutoffProd M R_base : ℝ))
    (b₀ : Fin M) (i₀ : Fin (blockSize b₀.1))
    (hdiag : ((1 / 6000 : ℝ) *
        ((W.totient : ℝ) / (W : ℝ) * Real.log (blockCutoffProd M R_base : ℝ))) *
        (∑ u ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)) ≤
      (blockSize b₀.1 : ℝ) *
        ∑ u' ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
            (∑ r₀ ∈ sqfreeCoprimeFinset W (blockCutoffProd M R_base),
              blockSimplexWeight M W (blockCutoff M R_base)
                ((blockCoordIndex M b₀ i₀).insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2) :
    let R_all := blockCutoffProd M R_base
    let y := blockSimplexWeight M W (blockCutoff M R_base)
    let h := fun l : Fin (blockDim M + 1) ↦ factorialShift l.1
    let D_blk := ∑ u ∈ Fintype.piFinset
      (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all),
      (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)
    (1 / 432000 : ℝ) / (blockSize b₀.1 : ℝ) * ((N : ℝ) / (W : ℝ)) * D_blk ≤
      ∑ n ∈ (progressionAPWindow N W ν₀).filter
        (fun n ↦ (n + h (blockCoordIndex M b₀ i₀)).Prime),
        progressionSieveWeight (blockDim M) W R_all y h n := by
  intro R_all y h D_blk
  let j := blockCoordIndex M b₀ i₀
  let L_all : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_all : ℝ)
  let k₀ : ℕ := blockSize b₀.1
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by
    have := eight_le_blockSize b₀.1; positivity
  have hk₀_le_K : (k₀ : ℝ) ≤ ((blockDim M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by
      rw [blockDim_add_one hM, factorialBlockStart_eq_sum_range]
      exact Finset.single_le_sum (f := fun b : Fin M ↦ blockSize b.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀) :
        blockSize b₀.1 ≤ blockDim M + 1)
  have hD_nn : 0 ≤ D_blk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hD_ge_cvol : c_vol ≤ D_blk := by
    have hL_1' : 1 ≤ L_all := hL_1
    calc c_vol = c_vol * 1 ^ (blockDim M + 1) := by simp
      _ ≤ c_vol * L_all ^ (blockDim M + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL_1' _) hc_pos.le
      _ ≤ D_blk := hc_vol_le
  have hy_supp : ∀ r, y r ≠ 0 →
      (∏ i, r i) < R_all ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W := fun r hr ↦ by
    obtain ⟨_, hlt, hsq, hcop, _⟩ := blockSimplexWeight_support hr
    rw [prod_blockCutoff_eq_blockCutoffProd] at hlt
    exact ⟨hlt, hsq, hcop⟩
  have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦
    ⟨blockSimplexWeight_nonneg _ _ _ r, blockSimplexWeight_le_one _ _ _ r⟩
  have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨by linarith [(hy_bounds r).1], (hy_bounds r).2⟩
  let N_bd : ℝ := (1 / (12000 * (k₀ : ℝ))) * L_all * D_blk
  have hN_nn : 0 ≤ N_bd := by positivity
  have hQ2_ge : N_bd ≤ ∑ v₁' ∈ selbergSupportFinset (blockDim M) W R_all,
      ∑ v₂' ∈ selbergSupportFinset (blockDim M) W R_all,
        if ∀ i₁ i₂ : Fin (blockDim M), i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          selbergTupleLambda W R_all y (j.insertNth 1 v₁') *
            selbergTupleLambda W R_all y (j.insertNth 1 v₂') /
            ∏ i : Fin (blockDim M), ((Nat.lcm (v₁' i) (v₂' i)).totient : ℝ)
        else 0 := by
    have hdiag_div : (1 / (6000 * (k₀ : ℝ))) * L_all * D_blk ≤
        ∑ u' ∈ Fintype.piFinset (fun _ : Fin (blockDim M) ↦ sqfreeCoprimeFinset W R_all),
          (1 / ∏ i : Fin (blockDim M), ((u' i).totient : ℝ)) *
            (∑ r₀ ∈ sqfreeCoprimeFinset W R_all, y (j.insertNth r₀ u') / (r₀.totient : ℝ)) ^ 2 := by
      have h1 := div_le_div_of_nonneg_right hdiag hk₀_pos.le
      rw [mul_div_cancel_left₀ _ hk₀_pos.ne'] at h1
      calc (1 / (6000 * (k₀ : ℝ))) * L_all * D_blk
          = ((1 / 6000 : ℝ) * L_all) * D_blk / (k₀ : ℝ) := by ring
        _ ≤ _ := h1
    have herr_k0 : C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ (blockDim M + 2) ≤
        (1 / (12000 * (k₀ : ℝ))) * L_all * D_blk := by
      refine hB₀_S2.trans ?_
      have hdiv : 1 / (12000 * ((blockDim M + 1 : ℕ) : ℝ)) ≤ 1 / (12000 * (k₀ : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiv (by positivity)) hD_nn
    have h2N : (1 / (6000 * (k₀ : ℝ))) * L_all * D_blk = 2 * N_bd := by dsimp [N_bd]; ring
    rw [h2N] at hdiag_div
    change _ ≤ N_bd at herr_k0
    have hs2 := hS2_bound hy_supp hy_bounds j
    dsimp only [R_all] at hdiag_div herr_k0 ⊢
    linarith [hdiag_div, herr_k0, hs2]
  have hhj_val : h j = factorialShift j.1 := rfl
  have hx1 : ((W * R_all ^ 2 : ℕ) : ℝ) ≤
      Real.sqrt (((N + h j - 1 : ℕ) : ℝ)) / (Real.log (((N + h j - 1 : ℕ) : ℝ))) ^ B_BV :=
    hWR_x _ (hN_le j) ((Nat.cast_le.mpr (by rw [hhj_val]; omega)).trans (h4N_le j))
  have hx2 : ((W * R_all ^ 2 : ℕ) : ℝ) ≤
      Real.sqrt (((4 * N + h j - 1 : ℕ) : ℝ)) /
        (Real.log (((4 * N + h j - 1 : ℕ) : ℝ))) ^ B_BV :=
    hWR_x _ ((hN_le j).trans (Nat.cast_le.mpr (by rw [hhj_val]; omega))) (h4N_le j)
  have hplog := sum_prime_log_progressionSieveWeight_coord_ge (d := blockDim M) (B₀ := B₀)
    (W := W) (R := R_all) (N := N) (ν₀ := ν₀) (B_BV := B_BV) (C_BV := C_BV) (N_bd := N_bd)
    (by omega) (by omega) hRN hB₀N hW_primes (h_tuple_injective M) h_lt hν_cop y hy_abs j
    hN_nn hQ2_ge hC_BV_nn hBV hR4N ⟨hx1, hx2⟩ (htheta j)
  have htot_pos : (0 : ℝ) < (W.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hmain_eq : ((Real.log 2 * (N : ℝ)) / (W.totient : ℝ)) * N_bd =
      (Real.log 2 / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
        Real.log (R_all : ℝ) * D_blk := by
    dsimp [N_bd, L_all]
    field_simp [htot_pos.ne']
  have herr_k0 : 10 * (2 : ℝ) ^ (4 * (blockDim M + 1)) * C_BV * (N : ℝ) ≤
      (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
        Real.log (R_all : ℝ) * D_blk) := by
    have hlogR_nn : 0 ≤ Real.log (R_all : ℝ) := Real.log_natCast_nonneg R_all
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hdiv : Real.log 2 / (12000 * ((blockDim M + 1 : ℕ) : ℝ)) ≤
        Real.log 2 / (12000 * (k₀ : ℝ)) :=
      div_le_div_of_nonneg_left hlog2_nn (by positivity) (by linarith)
    refine herr_dom.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv (by positivity)) hlogR_nn)
      hD_ge_cvol hc_pos.le (by positivity)
  have hlog_step : (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
      Real.log (R_all : ℝ) * D_blk) ≤
      (9 * Real.log (R_all : ℝ)) *
        ∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
          progressionSieveWeight (blockDim M) W R_all y h n := by
    have h1 : (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
        Real.log (R_all : ℝ) * D_blk) ≤
        ∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
          Real.log ((n + h j : ℕ) : ℝ) * progressionSieveWeight (blockDim M) W R_all y h n := by
      rw [← hmain_eq]
      linarith
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hnW, _⟩
    have hn_lt : n < 4 * N := (mem_progressionAPWindow_iff.mp hnW).2.1
    have hhj_lt : h j < B₀ := h_lt j
    have hnh_le : ((n + h j : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by
      exact_mod_cast (by omega : n + h j ≤ 5 * N)
    have hnh_pos : (0 : ℝ) < ((n + h j : ℕ) : ℝ) := by
      have h2 := (h_tuple_two_le_and_le M j).1
      have hhj_val : h j = factorialShift j.1 := rfl
      exact_mod_cast (by rw [hhj_val]; omega : 0 < n + h j)
    have hlog_nh : Real.log ((n + h j : ℕ) : ℝ) ≤ 9 * Real.log (R_all : ℝ) :=
      (Real.log_le_log hnh_pos hnh_le).trans hlog5N
    exact mul_le_mul_of_nonneg_right hlog_nh (progressionSieveWeight_nonneg _ _ _ _ _ _)
  have hlogR_pos : 0 < Real.log (R_all : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < R_all))
  have h9_pos : 0 < 9 * Real.log (R_all : ℝ) := by positivity
  have hdiv_ge := div_le_div_of_nonneg_right hlog_step h9_pos.le
  rw [mul_div_cancel_left₀ _ h9_pos.ne'] at hdiv_ge
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc (1 / 432000 : ℝ) / (k₀ : ℝ) * ((N : ℝ) / (W : ℝ)) * D_blk
      = (1 / 2 : ℝ) * (((1 / 2 : ℝ) / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
          Real.log (R_all : ℝ) * D_blk) / (9 * Real.log (R_all : ℝ)) := by
        field_simp [hlogR_pos.ne', hk₀_pos.ne']
        ring
    _ ≤ (1 / 2 : ℝ) * ((Real.log 2 / (12000 * (k₀ : ℝ))) * ((N : ℝ) / (W : ℝ)) *
          Real.log (R_all : ℝ) * D_blk) / (9 * Real.log (R_all : ℝ)) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h9_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog2 (by positivity))
            (by positivity)) hlogR_pos.le) hD_nn
    _ ≤ ∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h j).Prime),
          progressionSieveWeight (blockDim M) W R_all y h n := hdiv_ge

private lemma pair_coord_prime_sum_le {M B₀ W R_base N ν₀ : ℕ} {c_vol : ℝ}
    (hM : 1 ≤ M) (hB₀ : 129 ≤ B₀) (hW : 2 ≤ W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (h_lt : ∀ l : Fin (blockDim M + 1), factorialShift l.1 < B₀)
    (hR_all_1 : 1 ≤ blockCutoffProd M R_base)
    (hRN : blockCutoffProd M R_base ≤ N)
    (hR3N : (blockCutoffProd M R_base) * (blockCutoffProd M R_base) ^ 2 ≤ N)
    (hc_pos : 0 < c_vol) (hL_1 : 1 ≤ (W.totient : ℝ) / (W : ℝ) *
      Real.log (blockCutoffProd M R_base : ℝ))
    (hc_vol_le : c_vol *
      ((W.totient : ℝ) / (W : ℝ) * Real.log (blockCutoffProd M R_base : ℝ)) ^ (blockDim M + 1) ≤
      ∑ u ∈ Fintype.piFinset
        (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
        (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ))
    (hrem_pair : 2 * (((blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ) *
      (1 + Real.log ((blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ)) ^
        (blockDim M + 1) *
      (4 * (1 + Real.log ((blockCutoffProd M R_base *
        (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ))) ^ (2 * (blockDim M + 1))) ^ 2 ≤
      ((N : ℝ) / (W : ℝ)) * ((6 / ((blockDim M + 1 : ℕ) : ℝ) ^ 2) * c_vol))
    {C₁ : ℝ}
    (hS1_pair : ∀ {y_p : (Fin (blockDim M + 1) → ℕ) → ℝ},
      (∀ r, y_p r ≠ 0 →
        (∏ i, r i) < blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2 ∧
        Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W) →
      (∀ r, 0 ≤ y_p r ∧ y_p r ≤ 1) →
      (∑ v₁ ∈ selbergSupportFinset (blockDim M + 1) W
          (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2),
        ∑ v₂ ∈ selbergSupportFinset (blockDim M + 1) W
          (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2),
          if ∀ i₁ i₂ : Fin (blockDim M + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
            selbergTupleLambda W
                (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2) y_p v₁ *
              selbergTupleLambda W
                (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2) y_p v₂ /
              ∏ i : Fin (blockDim M + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
          else 0) ≤
        (∑ u ∈ Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦
            sqfreeCoprimeFinset W (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2)),
          (y_p u) ^ 2 / ∏ i : Fin (blockDim M + 1), ((u i).totient : ℝ)) +
          C₁ / ((B₀ : ℝ) - 1) *
            (sqfreeTotientSum W
              ((blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ)) ^
              (blockDim M + 1))
    (hB₀_S1 : C₁ / ((B₀ : ℝ) - 1) *
      (sqfreeTotientSum W
        ((blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2 : ℕ) : ℝ)) ^
        (blockDim M + 1) ≤
      (1 / ((blockDim M + 1 : ℕ) : ℝ) ^ 2) *
        (∑ u ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)))
    (b₀ : Fin M) {i₁ i₂ : Fin (blockSize b₀.1)} (hi : i₁ ≠ i₂)
    (hpair : ∑ r ∈ selbergSupportFinset (blockDim M + 1) W
        (blockCutoffProd M R_base * (blockCutoffProd M R_base) ^ 2),
        (pairUpperSieveWeight W (blockCutoffProd M R_base) (blockCutoffProd M R_base)
          (blockCoordIndex M b₀ i₁) (blockCoordIndex M b₀ i₂)
          (blockSimplexWeight M W (blockCutoff M R_base)) r) ^ 2 /
          ∏ l : Fin (blockDim M + 1), ((r l).totient : ℝ) ≤
      (5 / (blockSize b₀.1 : ℝ) ^ 2) *
        (∑ u ∈ Fintype.piFinset
          (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W (blockCutoffProd M R_base)),
          (blockSimplexWeight M W (blockCutoff M R_base) u) ^ 2 /
            ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ))) :
    let R_all := blockCutoffProd M R_base
    let y := blockSimplexWeight M W (blockCutoff M R_base)
    let h := fun l : Fin (blockDim M + 1) ↦ factorialShift l.1
    let D_blk := ∑ u ∈ Fintype.piFinset
      (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_all),
      (y u) ^ 2 / ∏ l : Fin (blockDim M + 1), ((u l).totient : ℝ)
    ∑ n ∈ (progressionAPWindow N W ν₀).filter
      (fun n ↦ (n + h (blockCoordIndex M b₀ i₁)).Prime ∧
        (n + h (blockCoordIndex M b₀ i₂)).Prime),
      progressionSieveWeight (blockDim M) W R_all y h n ≤
      (384 / (blockSize b₀.1 : ℝ) ^ 2) * ((N : ℝ) / (W : ℝ)) * D_blk := by
  intro R_all y h D_blk
  let ι₁ := blockCoordIndex M b₀ i₁
  let ι₂ := blockCoordIndex M b₀ i₂
  let R_pair : ℕ := R_all * R_all ^ 2
  let y_pair := pairUpperSieveWeight W R_all R_all ι₁ ι₂ y
  let k₀ : ℕ := blockSize b₀.1
  have hι : ι₁ ≠ ι₂ := fun heq ↦ by
    have hp : (⟨b₀, i₁⟩ : Σ b : Fin M, Fin (blockSize b.1)) = ⟨b₀, i₂⟩ :=
      blockCoordIndex_injective M heq
    exact hi (eq_of_heq (Sigma.ext_iff.mp hp).2)
  have hy_pair_spec : ∀ r, y r ≠ 0 →
      (∏ l, r l) < R_all ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
        r ι₁ ≤ R_all ∧ r ι₂ ≤ R_all ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4 := by
    intro r hr
    have hs := blockSimplexWeight_pair_support (ι₁ := ι₁) (ι₂ := ι₂) hr
    simpa only [prod_blockCutoff_eq_blockCutoffProd] using hs
  have hstep1 := sum_pairUpperSieveWeight_le (d := blockDim M) (B₀ := B₀) (W := W)
    (R := R_all) (R_p := R_all) (N := N) (ν₀ := ν₀) hB₀ hR_all_1 hRN hR3N hW_primes hι
    hy_pair_spec h
  have hy_pair_supp : ∀ r, y_pair r ≠ 0 →
      (∏ i, r i) < R_pair ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W :=
    fun r hr ↦ pairUpperSieveWeight_support (R_p := R_all) hR_all_1 hr
  have hy_pair_bounds : ∀ r, 0 ≤ y_pair r ∧ y_pair r ≤ 1 := fun r ↦
    ⟨pairUpperSieveWeight_nonneg ι₁ ι₂ (fun r' ↦ blockSimplexWeight_nonneg _ _ _ r') r,
      pairUpperSieveWeight_le_one hB₀ hW_primes
        (fun r' ↦ ⟨blockSimplexWeight_nonneg _ _ _ r', blockSimplexWeight_le_one _ _ _ r'⟩)
        (fun r' hr' ↦ let hs := hy_pair_spec r' hr'; ⟨hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
        r⟩
  have hy_pair_abs : ∀ r, |y_pair r| ≤ 1 := fun r ↦
    abs_le.mpr ⟨by linarith [(hy_pair_bounds r).1], (hy_pair_bounds r).2⟩
  have hk₀_le_K : (k₀ : ℝ) ≤ ((blockDim M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by
      rw [blockDim_add_one hM, factorialBlockStart_eq_sum_range]
      exact Finset.single_le_sum (f := fun b : Fin M ↦ blockSize b.1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b₀) :
        blockSize b₀.1 ≤ blockDim M + 1)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by have := eight_le_blockSize b₀.1; positivity
  have hD_nn : 0 ≤ D_blk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpi_eq : (∑ u ∈ Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦
        sqfreeCoprimeFinset W R_pair),
      (y_pair u) ^ 2 / ∏ i : Fin (blockDim M + 1), ((u i).totient : ℝ)) =
      ∑ r ∈ selbergSupportFinset (blockDim M + 1) W R_pair,
        (y_pair r) ^ 2 / ∏ l : Fin (blockDim M + 1), ((r l).totient : ℝ) := by
    have hsub : selbergSupportFinset (blockDim M + 1) W R_pair ⊆
        Fintype.piFinset (fun _ : Fin (blockDim M + 1) ↦ sqfreeCoprimeFinset W R_pair) := by
      rw [selbergSupportFinset_def]
      exact Finset.filter_subset _ _
    refine (Finset.sum_subset hsub fun r _ hnot ↦ ?_).symm
    have hy0 : y_pair r = 0 := by
      by_contra hne
      exact hnot (mem_selbergSupportFinset_iff.mpr (hy_pair_supp r hne))
    simp [hy0]
  have hQ1_le : (∑ v₁ ∈ selbergSupportFinset (blockDim M + 1) W R_pair,
      ∑ v₂ ∈ selbergSupportFinset (blockDim M + 1) W R_pair,
        if ∀ i₁ i₂ : Fin (blockDim M + 1), i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
          selbergTupleLambda W R_pair y_pair v₁ * selbergTupleLambda W R_pair y_pair v₂ /
            ∏ i : Fin (blockDim M + 1), (Nat.lcm (v₁ i) (v₂ i) : ℝ)
        else 0) ≤ (6 / (k₀ : ℝ) ^ 2) * D_blk := by
    have hs1 := hS1_pair hy_pair_supp hy_pair_bounds
    rw [hpi_eq] at hs1
    have herr_le : C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_pair : ℝ)) ^ (blockDim M + 1) ≤
        (1 / (k₀ : ℝ) ^ 2) * D_blk := by
      refine hB₀_S1.trans (mul_le_mul_of_nonneg_right ?_ hD_nn)
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos hk₀_pos 2)
        (pow_le_pow_left₀ hk₀_pos.le hk₀_le_K 2)
    have h6 : (5 / (k₀ : ℝ) ^ 2) * D_blk + (1 / (k₀ : ℝ) ^ 2) * D_blk =
        (6 / (k₀ : ℝ) ^ 2) * D_blk := by ring
    linarith
  have hD_ge_cvol : c_vol ≤ D_blk := by
    have hL_1' : 1 ≤ (W.totient : ℝ) / (W : ℝ) * Real.log (R_all : ℝ) := hL_1
    calc c_vol = c_vol * 1 ^ (blockDim M + 1) := by simp
      _ ≤ c_vol * ((W.totient : ℝ) / (W : ℝ) * Real.log (R_all : ℝ)) ^ (blockDim M + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL_1' _) hc_pos.le
      _ ≤ D_blk := hc_vol_le
  have hrem : 2 * ((R_pair : ℝ) * (1 + Real.log (R_pair : ℝ)) ^ (blockDim M + 1) *
      (4 * (1 + Real.log (R_pair : ℝ))) ^ (2 * (blockDim M + 1))) ^ 2 ≤
      ((N : ℝ) / (W : ℝ)) * ((6 / (k₀ : ℝ) ^ 2) * D_blk) := by
    refine hrem_pair.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos hk₀_pos 2)
      (pow_le_pow_left₀ hk₀_pos.le hk₀_le_K 2)) hD_ge_cvol hc_pos.le (by positivity)
  have hR_pair_1 : 1 ≤ R_pair := Nat.mul_pos hR_all_1 (pow_pos hR_all_1 2)
  have hstep2 := sum_progressionSieveWeight_le (d := blockDim M) (B₀ := B₀) (W := W)
    (R := R_pair) (N := N) (ν₀ := ν₀) (D_bd := (6 / (k₀ : ℝ) ^ 2) * D_blk)
    (by omega) hR_pair_1 hW_primes (h_tuple_injective M) h_lt y_pair hy_pair_abs hQ1_le hrem
  calc ∑ n ∈ (progressionAPWindow N W ν₀).filter
          (fun n ↦ (n + h ι₁).Prime ∧ (n + h ι₂).Prime),
        progressionSieveWeight (blockDim M) W R_all y h n
      ≤ 16 * ∑ n ∈ progressionAPWindow N W ν₀,
          progressionSieveWeight (blockDim M) W R_pair y_pair h n := hstep1
    _ ≤ 16 * (4 * ((N : ℝ) / (W : ℝ)) * ((6 / (k₀ : ℝ) ^ 2) * D_blk)) :=
        mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ = (384 / (k₀ : ℝ) ^ 2) * ((N : ℝ) / (W : ℝ)) * D_blk := by ring

/-- **Multi-block positive prime-hit density theorem**: there exists an absolute constant
$c_0 > 0$ such that for every $M \ge 1$, there exist a nonempty finite subset
$A \subseteq [M, \infty)$ and nonnegative weights $w : \mathbb{N} \to \mathbb{R}_{\ge 0}$ of
strictly positive total mass such that every factorial admissible block
`Nat.factorialBlock Nat.blockSize j` ($j < M$) realizes a simultaneous prime hit
$n + h \in \mathbb{P}$ on at least a $c_0$-fraction of the $w$-weighted window $A$. -/
theorem exists_block_sieve_positive_density :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ M : ℕ, 1 ≤ M →
      ∃ A : Finset ℕ, A.Nonempty ∧ (∀ n ∈ A, M ≤ n) ∧
        ∃ w : ℕ → ℝ, (∀ n ∈ A, 0 ≤ w n) ∧ 0 < (∑ n ∈ A, w n) ∧
          ∀ j < M, c₀ * (∑ n ∈ A, w n) ≤
            ∑ n ∈ A.filter (fun n ↦ ∃ h ∈ factorialBlock blockSize j, Nat.Prime (n + h)),
              w n := by
  let c₀ : ℝ := (1 : ℝ) / (8 * 385 * 432000 ^ 2)
  refine ⟨c₀, by norm_num, fun M hM ↦ ?_⟩
  let d : ℕ := blockDim M
  let K : ℕ := d + 1
  have hd : 1 ≤ d := (by omega : 1 ≤ 7).trans (seven_le_blockDim hM)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  obtain ⟨C₁, hC₁_pos, hS1_bound⟩ := selbergS1QuadForm_le d
  obtain ⟨C₂, hC₂_pos, hS2_bound⟩ := asymmSelbergS2QuadForm_ge hd
  obtain ⟨hc_vol_pos, hconc⟩ := exists_blockSimplexWeight_concentration hM
  let c_vol : ℝ := (1 / 2 : ℝ) * ∏ b : Fin M,
    (1 / (5 * ((40 * blockSize b.1 * ⌈Real.log (blockSize b.1 : ℝ)⌉₊ : ℕ) : ℝ) *
      ((2 ^ (b.1 + 1) : ℕ) : ℝ))) ^ (blockSize b.1)
  have hc_pos : 0 < c_vol := hc_vol_pos
  obtain ⟨B₀, hB₀_conc, hB₀_6400, hB₀_9, hB₀_129, hB₀_shift, hB₀_S1_raw, hB₀_S2_raw⟩ :
      ∃ B₀ : ℕ, max (100 * K ^ 2) (1600 * K) ≤ B₀ ∧ 6400 ≤ B₀ ∧ 9 ≤ B₀ ∧ 129 ≤ B₀ ∧
        factorialShift d + 1 ≤ B₀ ∧
        C₁ * (4 : ℝ) ^ K * (K : ℝ) ^ 2 / c_vol + 2 ≤ (B₀ : ℝ) ∧
        12000 * (K : ℝ) * C₂ * (2 : ℝ) ^ (K + 1) / c_vol + 2 ≤ (B₀ : ℝ) := by
    let B₀ : ℕ := max (max (100 * K ^ 2) (1600 * K))
      (max (factorialShift d + 1)
        (max (Nat.ceil (C₁ * (4 : ℝ) ^ K * (K : ℝ) ^ 2 / c_vol + 2))
          (Nat.ceil (12000 * (K : ℝ) * C₂ * (2 : ℝ) ^ (K + 1) / c_vol + 2))))
    have hB₀_conc : max (100 * K ^ 2) (1600 * K) ≤ B₀ := le_max_left _ _
    have hB₀_6400 : 6400 ≤ B₀ := by
      have h7 : 7 ≤ d := seven_le_blockDim hM
      have hK8 : 8 ≤ K := by dsimp [K]; omega
      have h1 : 100 * 8 ^ 2 ≤ 100 * K ^ 2 := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hK8 2)
      have h2 : 100 * K ^ 2 ≤ max (100 * K ^ 2) (1600 * K) := le_max_left _ _
      omega
    refine ⟨B₀, hB₀_conc, hB₀_6400, by omega, by omega,
      (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let H_all : Finset ℕ := (Finset.range M).biUnion (factorialBlock blockSize)
  have hadm : H_all.IsPrimeAdmissible := isPrimeAdmissible_biUnion_factorialBlock blockSize _
  obtain ⟨W, ν₀, hW, _, hW_primes, _, hν₀_cop⟩ :=
    exists_wtrick_modulus_and_residue hadm (W₀ := 1) (b₀ := 0) (B₀ := B₀)
      (by norm_num) (fun _ _ ↦ Nat.coprime_one_right _) hB₀_9 (by omega)
  let h : Fin K → ℕ := fun l ↦ factorialShift l.1
  have h_lt : ∀ l : Fin K, h l < B₀ := fun l ↦
    lt_of_le_of_lt (h_tuple_two_le_and_le M l).2 hB₀_shift
  have hν_cop : ∀ l : Fin K, (ν₀ + h l).Coprime W :=
    fun l ↦ hν₀_cop (h l) (h_tuple_mem_biUnion hM l)
  obtain ⟨R_req, hR_req, hconc_R⟩ := hconc hB₀_conc hW hW_primes
  obtain ⟨N₀, hN₀, htheta_sub⟩ := exists_theta_four_mul_sub_ge B₀
  obtain ⟨B_BV, C_BV, hB_BV_pos, hC_BV_pos, hBV⟩ :=
    exists_sum_selbergSupport_maxThetaModError_le hd (by omega : 1 ≤ W)
      ((4 * K : ℕ) : ℝ) (by positivity)
  obtain ⟨R_base, hR_base_req, hR_base_min, hrem_pair, hWR_x, herr_dom, hlog5N⟩ :=
    choose_large_R_base hM hW hC_BV_pos hc_pos (B₀ := B₀) (N₀ := N₀) (R_req := R_req)
      (B_BV := B_BV)
  let R_b := blockCutoff M R_base
  let R_all := blockCutoffProd M R_base
  let N := R_all ^ 8
  let y := blockSimplexWeight M W R_b
  let L_all : ℝ := (W.totient : ℝ) / (W : ℝ) * Real.log (R_all : ℝ)
  let D_blk : ℝ := ∑ u ∈ Fintype.piFinset (fun _ : Fin K ↦ sqfreeCoprimeFinset W R_all),
    (y u) ^ 2 / ∏ l : Fin K, ((u l).totient : ℝ)
  obtain ⟨hL_1, hS_all_lo, hS_all_hi, hS_pair_hi, hc_vol_le, hdiag, hpair⟩ :=
    hconc_R hR_base_req
  have hR_base_all : R_base ≤ R_all :=
    (le_blockCutoff M R_base ⟨0, hM⟩).trans
      (blockCutoff_le_blockCutoffProd (by omega) ⟨0, hM⟩)
  have hR_base_5 : 5 ≤ R_base := (le_max_left _ _).trans hR_base_min
  have hR_base_W : W ≤ R_base := (le_max_left _ _).trans ((le_max_right _ _).trans hR_base_min)
  have hR_base_M : M ≤ R_base :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR_base_min))
  have hR_base_N₀ : N₀ ≤ R_base :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR_base_min)))
  have hR_base_B₀ : B₀ + 4 ≤ R_base :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hR_base_min)))
  have hR_all_5 : 5 ≤ R_all := hR_base_5.trans hR_base_all
  have hR_all_N : R_all ≤ N := Nat.le_self_pow (by norm_num : 8 ≠ 0) R_all
  have hR3_N : R_all * R_all ^ 2 ≤ N := by
    have : R_all * R_all ^ 2 = R_all ^ 3 := by ring
    rw [this]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hR4_N : R_all ^ 4 ≤ N - 1 := by
    have h5R : 5 * R_all ^ 4 ≤ R_all ^ 8 := by
      have h5R4 : 5 ≤ R_all ^ 4 :=
        hR_all_5.trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) R_all)
      calc 5 * R_all ^ 4 ≤ R_all ^ 4 * R_all ^ 4 := Nat.mul_le_mul_right _ h5R4
        _ = R_all ^ 8 := by ring
    have hR4_1 : 1 ≤ R_all ^ 4 := Nat.one_le_pow 4 R_all (by omega : 0 < R_all)
    change R_all ^ 4 ≤ R_all ^ 8 - 1
    omega
  have hW_N : W ≤ N := hR_base_W.trans (hR_base_all.trans hR_all_N)
  have hM_N : M ≤ N := hR_base_M.trans (hR_base_all.trans hR_all_N)
  have hN₀_N : N₀ ≤ N := hR_base_N₀.trans (hR_base_all.trans hR_all_N)
  have hB₀_N : B₀ + 4 ≤ N := hR_base_B₀.trans (hR_base_all.trans hR_all_N)
  have hN_le : ∀ l : Fin K, (N : ℝ) ≤ ((N + h l - 1 : ℕ) : ℝ) := fun l ↦ by
    have h2 : 2 ≤ h l := (h_tuple_two_le_and_le M l).1
    exact_mod_cast (by omega : N ≤ N + h l - 1)
  have h4N_le : ∀ l : Fin K, ((4 * N + h l - 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) := fun l ↦ by
    have := h_lt l
    exact_mod_cast (by omega : 4 * N + h l - 1 ≤ 5 * N)
  have htheta : ∀ l : Fin K, Real.log 2 * (N : ℝ) ≤
      Chebyshev.theta ((4 * N + h l - 1 : ℕ) : ℝ) -
        Chebyshev.theta ((N + h l - 1 : ℕ) : ℝ) := fun l ↦ htheta_sub hN₀_N (h_lt l)
  let A : Finset ℕ := progressionAPWindow N W ν₀
  let w : ℕ → ℝ := progressionSieveWeight d W R_all y h
  have hA_ne : A.Nonempty := progressionAPWindow_nonempty (by omega) hW_N
  have hA_ge : ∀ n ∈ A, M ≤ n := fun n hn ↦ hM_N.trans (mem_progressionAPWindow_iff.mp hn).1
  have hw_nn : ∀ n ∈ A, 0 ≤ w n := fun n _ ↦ progressionSieveWeight_nonneg d W R_all y h n
  have hL_nn : 0 ≤ L_all := by positivity
  have hD_nn : 0 ≤ D_blk := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hD_ge_cvol : c_vol ≤ D_blk := by
    have hL_1' : 1 ≤ L_all := hL_1
    calc c_vol = c_vol * 1 ^ K := by simp
      _ ≤ c_vol * L_all ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL_1' _) hc_pos.le
      _ ≤ D_blk := hc_vol_le
  have hT_pos : 0 < ((N : ℝ) / (W : ℝ)) * D_blk := by
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (Nat.one_le_pow _ _ (by omega : 1 ≤ R_all))
    have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega : 0 < W)
    have hNW_pos : (0 : ℝ) < (N : ℝ) / (W : ℝ) := _root_.div_pos hN_pos hW_pos
    exact mul_pos hNW_pos (lt_of_lt_of_le hc_pos hD_ge_cvol)
  have hB₀_sub : (0 : ℝ) < (B₀ : ℝ) - 1 := by
    have h9 : (9 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀_9
    linarith only [h9]
  have hB₀_S1_pair : C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K ≤
      (1 / (K : ℝ) ^ 2) * D_blk := by
    have hcoef : C₁ / ((B₀ : ℝ) - 1) * (4 : ℝ) ^ K ≤ c_vol / (K : ℝ) ^ 2 := by
      have hsub_ge : C₁ * (4 : ℝ) ^ K * (K : ℝ) ^ 2 / c_vol ≤ (B₀ : ℝ) - 1 := by
        linarith only [hB₀_S1_raw]
      have hmul := mul_le_mul_of_nonneg_right hsub_ge
        (by positivity : 0 ≤ c_vol / ((K : ℝ) ^ 2 * ((B₀ : ℝ) - 1)))
      have heq1 : (C₁ * (4 : ℝ) ^ K * (K : ℝ) ^ 2 / c_vol) *
          (c_vol / ((K : ℝ) ^ 2 * ((B₀ : ℝ) - 1))) = C₁ / ((B₀ : ℝ) - 1) * (4 : ℝ) ^ K := by
        field_simp [hc_pos.ne', hK_pos.ne', hB₀_sub.ne']
      have heq2 : ((B₀ : ℝ) - 1) * (c_vol / ((K : ℝ) ^ 2 * ((B₀ : ℝ) - 1))) =
          c_vol / (K : ℝ) ^ 2 := by
        field_simp [hK_pos.ne', hB₀_sub.ne']
      rw [heq1, heq2] at hmul
      exact hmul
    have hpow :
        (sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K ≤ (4 : ℝ) ^ K * L_all ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sqfreeTotientSum_nonneg _ _) hS_pair_hi K
    calc C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K
        ≤ (C₁ / ((B₀ : ℝ) - 1) * (4 : ℝ) ^ K) * L_all ^ K := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hpow (div_nonneg hC₁_pos.le hB₀_sub.le)
      _ ≤ (c_vol / (K : ℝ) ^ 2) * L_all ^ K :=
          mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL_nn K)
      _ = (1 / (K : ℝ) ^ 2) * (c_vol * L_all ^ K) := by ring
      _ ≤ (1 / (K : ℝ) ^ 2) * D_blk := mul_le_mul_of_nonneg_left hc_vol_le (by positivity)
  have hB₀_S2 : C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ (d + 2) ≤
      (1 / (12000 * (K : ℝ))) * L_all * D_blk := by
    have hcoef : C₂ / ((B₀ : ℝ) - 1) * (2 : ℝ) ^ (K + 1) ≤ c_vol / (12000 * (K : ℝ)) := by
      have hsub_ge : 12000 * (K : ℝ) * C₂ * (2 : ℝ) ^ (K + 1) / c_vol ≤ (B₀ : ℝ) - 1 := by
        linarith only [hB₀_S2_raw]
      have hmul := mul_le_mul_of_nonneg_right hsub_ge
        (by positivity : 0 ≤ c_vol / (12000 * (K : ℝ) * ((B₀ : ℝ) - 1)))
      have heq1 : (12000 * (K : ℝ) * C₂ * (2 : ℝ) ^ (K + 1) / c_vol) *
          (c_vol / (12000 * (K : ℝ) * ((B₀ : ℝ) - 1))) =
          C₂ / ((B₀ : ℝ) - 1) * (2 : ℝ) ^ (K + 1) := by
        field_simp [hc_pos.ne', hK_pos.ne', hB₀_sub.ne']
      have heq2 : ((B₀ : ℝ) - 1) * (c_vol / (12000 * (K : ℝ) * ((B₀ : ℝ) - 1))) =
          c_vol / (12000 * (K : ℝ)) := by
        field_simp [hK_pos.ne', hB₀_sub.ne']
      rw [heq1, heq2] at hmul
      exact hmul
    have hpow : (sqfreeTotientSum W (R_all : ℝ)) ^ (d + 2) ≤
        (2 : ℝ) ^ (K + 1) * (L_all * L_all ^ K) := by
      have hk1 : d + 2 = K + 1 := by dsimp [K]
      rw [hk1]
      calc (sqfreeTotientSum W (R_all : ℝ)) ^ (K + 1)
          ≤ (2 * L_all) ^ (K + 1) := pow_le_pow_left₀ (sqfreeTotientSum_nonneg _ _) hS_all_hi _
        _ = (2 : ℝ) ^ (K + 1) * L_all ^ (K + 1) := mul_pow 2 L_all (K + 1)
        _ = (2 : ℝ) ^ (K + 1) * (L_all * L_all ^ K) := by rw [pow_succ]; ring
    calc C₂ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ (d + 2)
        ≤ (C₂ / ((B₀ : ℝ) - 1) * (2 : ℝ) ^ (K + 1)) * (L_all * L_all ^ K) := by
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hpow (div_nonneg hC₂_pos.le hB₀_sub.le)
      _ ≤ (c_vol / (12000 * (K : ℝ))) * (L_all * L_all ^ K) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hL_nn (pow_nonneg hL_nn K))
      _ = (1 / (12000 * (K : ℝ))) * L_all * (c_vol * L_all ^ K) := by ring
      _ ≤ (1 / (12000 * (K : ℝ))) * L_all * D_blk :=
          mul_le_mul_of_nonneg_left hc_vol_le (by positivity)
  have hWtot_le : ∑ n ∈ A, w n ≤ 8 * ((N : ℝ) / (W : ℝ)) * D_blk := by
    have hy_supp : ∀ r, y r ≠ 0 →
        (∏ i, r i) < R_all ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W := fun r hr ↦ by
      obtain ⟨_, hlt, hsq, hcop, _⟩ := blockSimplexWeight_support hr
      rw [prod_blockCutoff_eq_blockCutoffProd] at hlt
      exact ⟨hlt, hsq, hcop⟩
    have hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1 := fun r ↦
      ⟨blockSimplexWeight_nonneg _ _ _ r, blockSimplexWeight_le_one _ _ _ r⟩
    have hy_abs : ∀ r, |y r| ≤ 1 := fun r ↦
      abs_le.mpr ⟨by linarith only [(hy_bounds r).1], (hy_bounds r).2⟩
    have hQ1_le : (∑ v₁ ∈ selbergSupportFinset K W R_all,
        ∑ v₂ ∈ selbergSupportFinset K W R_all,
          if ∀ i₁ i₂ : Fin K, i₁ ≠ i₂ → (v₁ i₁).Coprime (v₂ i₂) then
            selbergTupleLambda W R_all y v₁ * selbergTupleLambda W R_all y v₂ /
              ∏ i : Fin K, (Nat.lcm (v₁ i) (v₂ i) : ℝ)
          else 0) ≤ 2 * D_blk := by
      have hs1 := hS1_bound hB₀_9 hW (by omega : 1 ≤ R_all) hW_primes hy_supp hy_bounds
      have hS_le_pair : sqfreeTotientSum W (R_all : ℝ) ≤
          sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ) :=
        sqfreeTotientSum_mono
          (by exact_mod_cast Nat.le_mul_of_pos_right R_all (pow_pos (by omega : 0 < R_all) 2))
      have herr_D : C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ K ≤ D_blk := by
        calc C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ K
            ≤ C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (sqfreeTotientSum_nonneg _ _) hS_le_pair K)
                (div_nonneg hC₁_pos.le hB₀_sub.le)
          _ ≤ (1 / (K : ℝ) ^ 2) * D_blk := hB₀_S1_pair
          _ ≤ 1 * D_blk := mul_le_mul_of_nonneg_right
              (div_le_one_of_le₀ (by
                have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_pos d
                exact (by norm_num : (1 : ℝ) ≤ 1 ^ 2).trans (pow_le_pow_left₀ zero_le_one hK1 2))
                (by positivity)) hD_nn
          _ = D_blk := one_mul _
      change _ ≤ D_blk + C₁ / ((B₀ : ℝ) - 1) * (sqfreeTotientSum W (R_all : ℝ)) ^ K at hs1
      linarith only [hs1, herr_D]
    have hrem_y : 2 * ((R_all : ℝ) * (1 + Real.log (R_all : ℝ)) ^ K *
        (4 * (1 + Real.log (R_all : ℝ))) ^ (2 * K)) ^ 2 ≤
        ((N : ℝ) / (W : ℝ)) * (2 * D_blk) := by
      have hR_le_R3 : (R_all : ℝ) ≤ ((R_all * R_all ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right R_all (pow_pos (by omega : 0 < R_all) 2)
      have hlog_le : Real.log (R_all : ℝ) ≤ Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hR_le_R3
      have hlog_nn : 0 ≤ Real.log (R_all : ℝ) := Real.log_natCast_nonneg R_all
      have hlhs : 2 * ((R_all : ℝ) * (1 + Real.log (R_all : ℝ)) ^ K *
          (4 * (1 + Real.log (R_all : ℝ))) ^ (2 * K)) ^ 2 ≤
          2 * (((R_all * R_all ^ 2 : ℕ) : ℝ) *
            (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ)) ^ K *
            (4 * (1 + Real.log ((R_all * R_all ^ 2 : ℕ) : ℝ))) ^ (2 * K)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by norm_num)
        refine mul_le_mul (mul_le_mul hR_le_R3
          (pow_le_pow_left₀ (by positivity) (by linarith only [hlog_le]) K)
            (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) (by linarith only [hlog_le]) (2 * K))
            (by positivity) (by positivity)
      have hrhs : ((N : ℝ) / (W : ℝ)) * ((6 / (K : ℝ) ^ 2) * c_vol) ≤
          ((N : ℝ) / (W : ℝ)) * (2 * D_blk) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h6K : 6 / (K : ℝ) ^ 2 ≤ 2 := by
          have h7 : 7 ≤ d := seven_le_blockDim hM
          have hK8 : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by dsimp [K]; omega : 8 ≤ K)
          have hK2 : (3 : ℝ) ≤ (K : ℝ) ^ 2 :=
            (by norm_num : (3 : ℝ) ≤ 8 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hK8 2)
          rw [div_le_iff₀ (by positivity)]
          linarith only [hK2]
        exact (mul_le_mul h6K hD_ge_cvol hc_pos.le (by norm_num))
      exact hlhs.trans (hrem_pair.trans hrhs)
    have hs := sum_progressionSieveWeight_le (d := d) (B₀ := B₀) (W := W) (R := R_all) (N := N)
      (ν₀ := ν₀) (D_bd := 2 * D_blk) (by omega) (by omega) hW_primes (h_tuple_injective M)
      h_lt y hy_abs hQ1_le hrem_y
    calc ∑ n ∈ A, w n ≤ 4 * ((N : ℝ) / (W : ℝ)) * (2 * D_blk) := hs
      _ = 8 * ((N : ℝ) / (W : ℝ)) * D_blk := by ring
  have hblock_hit : ∀ b₀ : Fin M,
      let T := ((N : ℝ) / (W : ℝ)) * D_blk
      ((1 / 432000 : ℝ) * T) ^ 2 ≤
        (∑ n ∈ A.filter (fun n ↦ ∃ x ∈ factorialBlock blockSize b₀.1, Nat.Prime (n + x)), w n) *
          (385 * T) := by
    intro b₀ T
    let k₀ : ℕ := blockSize b₀.1
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by have := eight_le_blockSize b₀.1; positivity
    let P : ℕ → Fin k₀ → Prop := fun n i₀ ↦ (n + h (blockCoordIndex M b₀ i₀)).Prime
    have hS₁_ge : (1 / 432000 : ℝ) * T ≤
        ∑ i₀ : Fin k₀, ∑ n ∈ A.filter (fun n ↦ P n i₀), w n := by
      have hpt : ∀ i₀ : Fin k₀,
          (1 / 432000 : ℝ) / (k₀ : ℝ) * T ≤ ∑ n ∈ A.filter (fun n ↦ P n i₀), w n := fun i₀ ↦ by
        have hres := single_coord_prime_sum_ge hM hB₀_9 hW hW_primes h_lt hν_cop hR_all_5 hB₀_N
          hR_all_N hR4_N hN_le h4N_le hWR_x hC_BV_pos.le
          (fun {x} hx hWR ↦ hBV (by omega : 2 ≤ R_all) hx hWR) htheta hlog5N hc_pos herr_dom
          (fun hy1 hy2 j ↦ hS2_bound hB₀_9 hW (by omega : 1 ≤ R_all) hW_primes hy1 hy2 j)
          hB₀_S2 hc_vol_le hL_1 b₀ i₀ (hdiag b₀ i₀)
        dsimp only [T, k₀, P, A, w]
        simpa only [mul_assoc] using hres
      calc (1 / 432000 : ℝ) * T
          = (k₀ : ℝ) * ((1 / 432000 : ℝ) / (k₀ : ℝ) * T) := by
            field_simp [hk₀_pos.ne']
        _ = ∑ _i₀ : Fin k₀, (1 / 432000 : ℝ) / (k₀ : ℝ) * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i₀ : Fin k₀, ∑ n ∈ A.filter (fun n ↦ P n i₀), w n :=
            Finset.sum_le_sum fun i₀ _ ↦ hpt i₀
    have hSoff_le :
        (∑ i₁ : Fin k₀, ∑ i₂ ∈ Finset.univ.erase i₁,
          ∑ n ∈ A.filter (fun n ↦ P n i₁ ∧ P n i₂), w n) ≤ 384 * T := by
      have hpt : ∀ (i₁ : Fin k₀), ∀ i₂ ∈ Finset.univ.erase i₁,
          ∑ n ∈ A.filter (fun n ↦ P n i₁ ∧ P n i₂), w n ≤ (384 / (k₀ : ℝ) ^ 2) * T := by
        intro i₁ i₂ hi₂
        have hi : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
        have hR3_pos : 1 ≤ R_all * R_all ^ 2 :=
          Nat.mul_pos (by omega : 0 < R_all) (pow_pos (by omega : 0 < R_all) 2)
        have hres := pair_coord_prime_sum_le (ν₀ := ν₀) hM hB₀_129 hW hW_primes h_lt
          (by omega : 1 ≤ R_all) hR_all_N hR3_N hc_pos hL_1 hc_vol_le hrem_pair
          (fun hy1 hy2 ↦ hS1_bound hB₀_9 hW hR3_pos hW_primes hy1 hy2)
          hB₀_S1_pair b₀ hi (hpair b₀ hi)
        dsimp only [T, k₀, P, A, w]
        simpa only [mul_assoc] using hres
      calc ∑ i₁ : Fin k₀, ∑ i₂ ∈ Finset.univ.erase i₁,
              ∑ n ∈ A.filter (fun n ↦ P n i₁ ∧ P n i₂), w n
          ≤ ∑ _i₁ : Fin k₀, ∑ _i₂ ∈ Finset.univ.erase _i₁, (384 / (k₀ : ℝ) ^ 2) * T :=
            Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ hi₂ ↦ hpt i₁ i₂ hi₂
        _ = ∑ _i₁ : Fin k₀, ((k₀ - 1 : ℕ) : ℝ) * ((384 / (k₀ : ℝ) ^ 2) * T) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (k₀ : ℝ) * (((k₀ - 1 : ℕ) : ℝ) * ((384 / (k₀ : ℝ) ^ 2) * T)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (k₀ : ℝ) * ((k₀ : ℝ) * ((384 / (k₀ : ℝ) ^ 2) * T)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
              hk₀_pos.le
            exact_mod_cast (Nat.sub_le k₀ 1)
        _ = 384 * T := by field_simp [hk₀_pos.ne']
    have hPZ := paley_zygmund_finset_indicator_sq A P w hw_nn
      (mul_pos (by norm_num) hT_pos) (mul_pos (by norm_num) hT_pos).le
      hS₁_ge hSoff_le
    have hsub : A.filter (fun n ↦ ∃ i₀ : Fin k₀, P n i₀) ⊆
        A.filter (fun n ↦ ∃ x ∈ factorialBlock blockSize b₀.1, Nat.Prime (n + x)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnA, i₀, hi₀⟩
      exact Finset.mem_filter.mpr
        ⟨hnA, h (blockCoordIndex M b₀ i₀), h_tuple_coord_mem_factorialBlock b₀ i₀, hi₀⟩
    have hhit_le : ∑ n ∈ A.filter (fun n ↦ ∃ i₀ : Fin k₀, P n i₀), w n ≤
        ∑ n ∈ A.filter (fun n ↦ ∃ x ∈ factorialBlock blockSize b₀.1, Nat.Prime (n + x)), w n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦
        hw_nn n (Finset.mem_filter.mp hn).1
    have hlin : (1 / 432000 : ℝ) * T + 384 * T ≤ 385 * T := by
      calc (1 / 432000 : ℝ) * T + 384 * T = (1 / 432000 + 384) * T := by ring
        _ ≤ 385 * T := mul_le_mul_of_nonneg_right (by norm_num) hT_pos.le
    calc ((1 / 432000 : ℝ) * T) ^ 2
        ≤ (∑ n ∈ A.filter (fun n ↦ ∃ i₀ : Fin k₀, P n i₀), w n) *
            ((1 / 432000 : ℝ) * T + 384 * T) := hPZ
      _ ≤ (∑ n ∈ A.filter (fun n ↦ ∃ x ∈ factorialBlock blockSize b₀.1, Nat.Prime (n + x)), w n) *
            (385 * T) :=
          mul_le_mul hhit_le hlin (add_pos (mul_pos (by norm_num) hT_pos)
            (mul_pos (by norm_num) hT_pos)).le
            (Finset.sum_nonneg fun n hn ↦ hw_nn n (Finset.mem_filter.mp hn).1)
  have hj_hit : ∀ j (hj : j < M),
      c₀ * ∑ n ∈ A, w n ≤
        ∑ n ∈ A.filter (fun n ↦ ∃ x ∈ factorialBlock blockSize j, Nat.Prime (n + x)), w n := by
    intro j hj
    let T := ((N : ℝ) / (W : ℝ)) * D_blk
    have hbh := hblock_hit ⟨j, hj⟩
    have h385_pos : 0 < 385 * T := mul_pos (by norm_num) hT_pos
    have hWtot_T : ∑ n ∈ A, w n ≤ 8 * T := by
      dsimp only [T]
      simpa only [mul_assoc] using hWtot_le
    have hc₀_mul : c₀ * (∑ n ∈ A, w n) * (385 * T) ≤ ((1 / 432000 : ℝ) * T) ^ 2 := by
      calc c₀ * (∑ n ∈ A, w n) * (385 * T)
          ≤ c₀ * (8 * T) * (385 * T) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWtot_T (by norm_num : 0 ≤ c₀))
              h385_pos.le
        _ = ((1 / 432000 : ℝ) * T) ^ 2 := by dsimp [c₀]; ring
    exact le_of_mul_le_mul_right (hc₀_mul.trans hbh) h385_pos
  have hw_pos : 0 < ∑ n ∈ A, w n := by
    have hbh0 := hblock_hit ⟨0, hM⟩
    dsimp only at hbh0
    have hhit_pos : 0 < ∑ n ∈ A.filter
        (fun n ↦ ∃ x ∈ factorialBlock blockSize 0, Nat.Prime (n + x)), w n := by
      by_contra hnot
      have hle0 : ∑ n ∈ A.filter
          (fun n ↦ ∃ x ∈ factorialBlock blockSize 0, Nat.Prime (n + x)), w n ≤ 0 :=
        not_lt.mp hnot
      have hprod_le : (∑ n ∈ A.filter
          (fun n ↦ ∃ x ∈ factorialBlock blockSize 0, Nat.Prime (n + x)), w n) *
          (385 * (((N : ℝ) / (W : ℝ)) * D_blk)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle0 (mul_pos (by norm_num) hT_pos).le
      have hsq_pos : (0 : ℝ) < ((1 / 432000 : ℝ) * (((N : ℝ) / (W : ℝ)) * D_blk)) ^ 2 :=
        sq_pos_of_pos (mul_pos (by norm_num) hT_pos)
      exact (hsq_pos.trans_le (hbh0.trans hprod_le)).false
    exact hhit_pos.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
      fun n hn _ ↦ hw_nn n hn)
  exact ⟨A, hA_ne, hA_ge, w, hw_nn, hw_pos, hj_hit⟩

end Nat
