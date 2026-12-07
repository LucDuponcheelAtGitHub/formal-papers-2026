module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs
public import Papers.arxiv_2603_19212.PrimeDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree

/-!
# Repaired Prime Blocks and Size Bounds

Formalizes the prime block partition `D_j = (λ_{j-1}, λ_j]` (with repaired starting cutoff
`blockStart c = max 1.9 ⌈2 / (c log 2)⌉`), the counterexample showing that the printed
`λ_0 = 1.9` fails when `2 ∈ Q` and `δ = 1/10`, Lemma 3.3, and the
block squarefree sets `𝒜(b)` of Jeremy Schlitt, *Multiplication tables for integers with
restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `Papers.arxiv_2603_19212.printed_lambda_one_empty`
- `Papers.arxiv_2603_19212.blockStart`, `Papers.arxiv_2603_19212.lambdaSeq`,
  `Papers.arxiv_2603_19212.primeBlock`, `Papers.arxiv_2603_19212.primeBlockFinset`
- `Papers.arxiv_2603_19212.exists_log_lambdaSeq_bounds`
- `Papers.arxiv_2603_19212.blockSquarefreeSet`

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- eq. (3.4): `printed_lambda_one_empty`, `blockStart`, `lambdaSeq`,
  `primeBlock`, `blockSquarefreeSet`
- Lemma 3.3: `exists_log_lambdaSeq_bounds`

## Formalization Notes

In `MTP_arxiv_v1.tex` (line 450, eq. (3.4)), the printed starting value `λ_0 = 1.9` can leave the
defining set for `λ_1` empty when `2 ∈ Q` and `δ ≤ 1 / (2 log 2)` (e.g. `δ = 1/10`, verified in
`printed_lambda_one_empty`). Starting at `blockStart c = max 1.9 ⌈2 / (c log 2)⌉` ensures every
block is nonempty and leaves Lemmas 3.3–3.6 intact.
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal

/-! ### Counterexample for Printed `λ_0 = 1.9` -/

/-- Counterexample for eq. (3.4) with the printed starting value `λ_0 = 1.9`: taking every 10th
prime gives a set `Q` of density `δ = 1/10` containing `2`, for which every `q ∈ Q` with
`q > 1.9` already has `∑_{1.9 < p ≤ q, p ∈ Q} 1 / p ≥ 1/2 > (1/10) log 2`. -/
theorem printed_lambda_one_empty :
    ∃ Q : Set ℕ, ∃ κ : ℝ, HasPrimeDensity Q (1 / 10) κ ∧
      ∀ q ∈ Q, (1.9 : ℝ) < (q : ℝ) →
        (1 / 10 : ℝ) * Real.log 2 < primeRecipSumIn Q (q : ℝ) - primeRecipSumIn Q (1.9 : ℝ) := by
  classical
  let Q : Set ℕ := {p : ℕ | ∃ j : ℕ, p = Nat.nth Nat.Prime (10 * j)}
  obtain ⟨κ, hκ⟩ := hasPrimeDensity_nthPrime_mul (m := 10) (by norm_num)
  have hκ' : HasPrimeDensity Q (1 / 10) κ := by
    simpa only [Q, Nat.cast_ofNat] using hκ
  refine ⟨Q, κ, hκ', fun q hq hq19 ↦ ?_⟩
  have h2Q : 2 ∈ Q := two_mem_nthPrime_mul (m := 10)
  have hfl19 : ⌊(1.9 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hsum19 : primeRecipSumIn Q (1.9 : ℝ) = 0 := by
    rw [primeRecipSumIn_def, hfl19]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : p = 1 := by omega
    exact absurd (hp1 ▸ hκ'.1 p hp.2) Nat.not_prime_one
  have hq2 : 2 ≤ q := (hκ'.1 q hq).two_le
  have h2mem : 2 ∈ (Finset.Icc 1 ⌊(q : ℝ)⌋₊).filter (· ∈ Q) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
    exact ⟨⟨by omega, hq2⟩, h2Q⟩
  have hsumq : (1 / 2 : ℝ) ≤ primeRecipSumIn Q (q : ℝ) := by
    rw [primeRecipSumIn_def]
    have hle := Finset.single_le_sum (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))
      (fun _ _ ↦ by positivity) h2mem
    simpa using hle
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-! ### Repaired `λ_j` Sequence and Prime Blocks `D_j` -/

/-- Repaired starting threshold `λ_0(c) = max(1.9, ⌈2 / (c log 2)⌉)` ensuring that the first
prime after each `λ_j` contributes strictly less than `(δ / 2) log 2` to the reciprocal sum. -/
noncomputable def blockStart (c : ℝ) : ℝ :=
  max (1.9 : ℝ) ((Nat.ceil (2 / (c * Real.log 2)) : ℕ) : ℝ)

/-- Definitional unfolding of `blockStart`. -/
lemma blockStart_def (c : ℝ) :
    blockStart c = max (1.9 : ℝ) ((Nat.ceil (2 / (c * Real.log 2)) : ℕ) : ℝ) := by
  unfold blockStart; rfl

/-- `blockStart c` is always at least `1.9`. -/
lemma one_point_nine_le_blockStart (c : ℝ) : (1.9 : ℝ) ≤ blockStart c :=
  le_max_left _ _

/-- `blockStart c` is at least `2 / (c log 2)`. -/
lemma two_div_le_blockStart (c : ℝ) :
    2 / (c * Real.log 2) ≤ blockStart c :=
  (Nat.le_ceil _).trans (le_max_right _ _)

/-- For `0 < c ≤ 1/10`, `blockStart c` is at least `20`. -/
lemma twenty_le_blockStart {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 10) :
    (20 : ℝ) ≤ blockStart c := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h1 : (20 : ℝ) ≤ 2 / (c * Real.log 2) := by
    rw [le_div_iff₀ (mul_pos hc hlog2_pos)]
    nlinarith
  exact h1.trans (two_div_le_blockStart c)

/-- Repaired threshold sequence `λ_j` with `λ_0 = blockStart c` and `λ_{j+1}` the largest
prime `q ∈ Q` above `λ_j` such that `∑_{λ_j < p ≤ q, p ∈ Q} 1 / p ≤ δ log 2`. -/
noncomputable def lambdaSeq (Q : Set ℕ) (δ c : ℝ) : ℕ → ℝ
  | 0 => blockStart c
  | j + 1 =>
    let x := lambdaSeq Q δ c j
    let S : Set ℕ := {q : ℕ | q ∈ Q ∧ x < (q : ℝ) ∧
      primeRecipSumIn Q (q : ℝ) - primeRecipSumIn Q x ≤ δ * Real.log 2}
    @dite ℝ (S.Nonempty ∧ S.Finite) (Classical.propDecidable _)
      (fun h ↦ ((h.2.toFinset.max' (h.2.toFinset_nonempty.mpr h.1) : ℕ) : ℝ))
      (fun _ ↦ x)

/-- Base value `lambdaSeq Q δ c 0 = blockStart c`. -/
@[simp]
lemma lambdaSeq_zero (Q : Set ℕ) (δ c : ℝ) : lambdaSeq Q δ c 0 = blockStart c := by
  unfold lambdaSeq; rfl

/-- Recursive step of `lambdaSeq`. -/
lemma lambdaSeq_succ (Q : Set ℕ) (δ c : ℝ) (j : ℕ) :
    lambdaSeq Q δ c (j + 1) =
      let x := lambdaSeq Q δ c j
      let S : Set ℕ := {q : ℕ | q ∈ Q ∧ x < (q : ℝ) ∧
        primeRecipSumIn Q (q : ℝ) - primeRecipSumIn Q x ≤ δ * Real.log 2}
      @dite ℝ (S.Nonempty ∧ S.Finite) (Classical.propDecidable _)
        (fun h ↦ ((h.2.toFinset.max' (h.2.toFinset_nonempty.mpr h.1) : ℕ) : ℝ))
        (fun _ ↦ x) := by
  rw [lambdaSeq]

/-- `lambdaSeq Q δ c` is unconditionally monotone in the block index. -/
lemma lambdaSeq_mono (Q : Set ℕ) (δ c : ℝ) : Monotone (lambdaSeq Q δ c) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  rw [lambdaSeq_succ]
  dsimp only
  split_ifs with h
  · have hmem := h.2.toFinset.max'_mem (h.2.toFinset_nonempty.mpr h.1)
    exact ((h.2.mem_toFinset).mp hmem).2.1.le
  · exact le_rfl

/-- Every term of `lambdaSeq Q δ c` is at least `blockStart c`. -/
lemma blockStart_le_lambdaSeq (Q : Set ℕ) (δ c : ℝ) (j : ℕ) :
    blockStart c ≤ lambdaSeq Q δ c j :=
  lambdaSeq_mono Q δ c (Nat.zero_le j)

/-- Every term of `lambdaSeq Q δ c` is at least `1.9`. -/
lemma one_point_nine_le_lambdaSeq (Q : Set ℕ) (δ c : ℝ) (j : ℕ) :
    (1.9 : ℝ) ≤ lambdaSeq Q δ c j :=
  (one_point_nine_le_blockStart c).trans (blockStart_le_lambdaSeq Q δ c j)

/-- Prime block `D_j`: `Q ∩ [1, λ_0]` for `j = 0`, and `Q ∩ (λ_{j-1}, λ_j]` for `j ≥ 1`. -/
def primeBlock (Q : Set ℕ) (δ c : ℝ) : ℕ → Set ℕ
  | 0 => {p : ℕ | p ∈ Q ∧ (p : ℝ) ≤ lambdaSeq Q δ c 0}
  | j + 1 => {p : ℕ | p ∈ Q ∧ lambdaSeq Q δ c j < (p : ℝ) ∧ (p : ℝ) ≤ lambdaSeq Q δ c (j + 1)}

/-- Membership characterization of the initial block `primeBlock Q δ c 0`. -/
@[simp, grind =]
lemma mem_primeBlock_zero_iff {Q : Set ℕ} {δ c : ℝ} {p : ℕ} :
    p ∈ primeBlock Q δ c 0 ↔ p ∈ Q ∧ (p : ℝ) ≤ lambdaSeq Q δ c 0 := by
  unfold primeBlock; rfl

/-- Membership characterization of `primeBlock Q δ c (j + 1)`. -/
@[simp, grind =]
lemma mem_primeBlock_succ_iff {Q : Set ℕ} {δ c : ℝ} {j p : ℕ} :
    p ∈ primeBlock Q δ c (j + 1) ↔
      p ∈ Q ∧ lambdaSeq Q δ c j < (p : ℝ) ∧ (p : ℝ) ≤ lambdaSeq Q δ c (j + 1) := by
  unfold primeBlock; rfl

/-- Distinct prime blocks `primeBlock Q δ c i` and `primeBlock Q δ c j` are disjoint. -/
lemma pairwise_disjoint_primeBlock (Q : Set ℕ) (δ c : ℝ) :
    Pairwise (Function.onFun Disjoint (primeBlock Q δ c)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro p hpi hpj
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [mem_primeBlock_succ_iff] at hpj
  have hpi_le : (p : ℝ) ≤ lambdaSeq Q δ c i := by
    cases i with
    | zero => exact hpi.2
    | succ i' => exact hpi.2.2
  have hmono : lambdaSeq Q δ c i ≤ lambdaSeq Q δ c j' :=
    lambdaSeq_mono Q δ c (Nat.lt_succ_iff.mp hlt)
  linarith

/-- Finite set representation of `primeBlock Q δ c j`. -/
noncomputable def primeBlockFinset (Q : Set ℕ) (δ c : ℝ) (j : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (· ∈ primeBlock Q δ c j) (Classical.decPred _)
    (Finset.range (⌊lambdaSeq Q δ c j⌋₊ + 1))

/-- Membership characterization of `primeBlockFinset`. -/
@[simp, grind =]
lemma mem_primeBlockFinset_iff {Q : Set ℕ} {δ c : ℝ} {j p : ℕ} :
    p ∈ primeBlockFinset Q δ c j ↔ p ∈ primeBlock Q δ c j := by
  classical
  have hnn : 0 ≤ lambdaSeq Q δ c j := by linarith [one_point_nine_le_lambdaSeq Q δ c j]
  unfold primeBlockFinset
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hp
  have hp_le : (p : ℝ) ≤ lambdaSeq Q δ c j := by
    cases j with
    | zero => exact hp.2
    | succ j' => exact hp.2.2
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff hnn).mpr hp_le)

/-- Distinct finite prime blocks are disjoint. -/
lemma pairwise_disjoint_primeBlockFinset (Q : Set ℕ) (δ c : ℝ) :
    Pairwise (Function.onFun Disjoint (primeBlockFinset Q δ c)) := by
  intro i j hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hi hj
  exact Set.disjoint_left.mp (pairwise_disjoint_primeBlock Q δ c hij)
    (mem_primeBlockFinset_iff.mp hi) (mem_primeBlockFinset_iff.mp hj)

/-- The prime blocks `0, ..., h` cover every `p ∈ Q` with `p ≤ λ_h`. -/
lemma mem_biUnion_primeBlockFinset_iff {Q : Set ℕ} {δ c : ℝ} {h p : ℕ} :
    p ∈ (Finset.Icc 0 h).biUnion (primeBlockFinset Q δ c) ↔
      p ∈ Q ∧ (p : ℝ) ≤ lambdaSeq Q δ c h := by
  simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_primeBlockFinset_iff]
  constructor
  · rintro ⟨j, hj, hpj⟩
    have hmono := lambdaSeq_mono Q δ c hj
    cases j with
    | zero => exact ⟨hpj.1, hpj.2.trans hmono⟩
    | succ j' => exact ⟨hpj.1, hpj.2.2.trans hmono⟩
  · rintro ⟨hpQ, hph⟩
    classical
    let S := (Finset.Icc 0 h).filter fun j ↦ (p : ℝ) ≤ lambdaSeq Q δ c j
    have hSne : S.Nonempty :=
      ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le h, le_rfl⟩, hph⟩⟩
    set j := S.min' hSne with hj_eq
    have hj_mem := Finset.mem_filter.mp (S.min'_mem hSne)
    rw [← hj_eq] at hj_mem
    have hj_le : j ≤ h := (Finset.mem_Icc.mp hj_mem.1).2
    refine ⟨j, hj_le, ?_⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0] at hj_mem ⊢
      exact ⟨hpQ, hj_mem.2⟩
    · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hj'] at hj_mem ⊢
      refine ⟨hpQ, ?_, hj_mem.2⟩
      by_contra hle
      push Not at hle
      have hj'_in : j' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j', by omega⟩, hle⟩
      have hmin := S.min'_le j' hj'_in
      rw [← hj_eq, hj'] at hmin
      omega

/-- Sum of `1 / p` over `primeBlockFinset Q δ c (j + 1)` equals the difference of
`primeRecipSumIn` between `λ_j` and `λ_{j+1}`. -/
lemma sum_inv_primeBlockFinset_succ (Q : Set ℕ) (δ c : ℝ) (j : ℕ) :
    ∑ p ∈ primeBlockFinset Q δ c (j + 1), (1 : ℝ) / (p : ℝ) =
      primeRecipSumIn Q (lambdaSeq Q δ c (j + 1)) - primeRecipSumIn Q (lambdaSeq Q δ c j) := by
  classical
  have hle : lambdaSeq Q δ c j ≤ lambdaSeq Q δ c (j + 1) :=
    lambdaSeq_mono Q δ c (Nat.le_succ j)
  have hnn1 : 0 ≤ lambdaSeq Q δ c j := by linarith [one_point_nine_le_lambdaSeq Q δ c j]
  have hnn2 : 0 ≤ lambdaSeq Q δ c (j + 1) := hnn1.trans hle
  rw [primeRecipSumIn_sub_eq_sum_Ioc Q hle]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_primeBlockFinset_iff, mem_primeBlock_succ_iff, Finset.mem_filter, Finset.mem_Ioc]
  rw [Nat.floor_lt hnn1, Nat.le_floor_iff hnn2]
  tauto

private lemma exists_mem_Q_gt {Q : Set ℕ} {δ κ : ℝ} (hQ : HasPrimeDensity Q δ κ) (X : ℝ) :
    ∃ q ∈ Q, X < (q : ℝ) := by
  classical
  have hδ : 0 < δ := hQ.2.1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set T : ℝ := (primeRecipSumIn Q X - primeDensityConst Q δ + 8 * κ + 1) / δ
  set Y : ℝ := max 2 (max X (Real.exp (Real.exp T)))
  have h2Y : 2 ≤ Y := le_max_left _ _
  have hXY : X ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  have hTY : T ≤ Real.log (Real.log Y) := by
    have h1 : Real.exp (Real.exp T) ≤ Y := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : Real.exp T ≤ Real.log Y := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have herr := abs_primeRecipSumIn_sub_le hQ h2Y
  have hlogY : (1 / 2 : ℝ) < Real.log Y := hlog2.trans_le (Real.log_le_log two_pos h2Y)
  have h4κ : 4 * κ / Real.log Y ≤ 8 * κ := by
    have hκ0 : 0 ≤ 4 * κ := by linarith [hQ.2.2.2.1]
    exact (div_le_div_of_nonneg_left hκ0 (by norm_num : (0 : ℝ) < 1 / 2) hlogY.le).trans_eq
      (by ring)
  have hdiff_pos : 0 < primeRecipSumIn Q Y - primeRecipSumIn Q X := by
    have hlo : δ * Real.log (Real.log Y) + primeDensityConst Q δ - 4 * κ / Real.log Y ≤
        primeRecipSumIn Q Y := by linarith [(abs_le.mp herr).1]
    have hδT : δ * T = primeRecipSumIn Q X - primeDensityConst Q δ + 8 * κ + 1 :=
      mul_div_cancel₀ _ hδ.ne'
    have hδle : δ * T ≤ δ * Real.log (Real.log Y) := mul_le_mul_of_nonneg_left hTY hδ.le
    linarith
  rw [primeRecipSumIn_sub_eq_sum_Ioc Q hXY] at hdiff_pos
  have hne : ((Finset.Ioc ⌊X⌋₊ ⌊Y⌋₊).filter (· ∈ Q)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hdiff_pos
    exact lt_irrefl 0 hdiff_pos
  obtain ⟨q, hq⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
  refine ⟨q, hq.2, ?_⟩
  rcases le_or_gt 0 X with hX | hX
  · exact (Nat.floor_lt hX).mp hq.1.1
  · linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

private lemma lambdaStep_nonempty_finite {Q : Set ℕ} {δ κ c x : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ)
    (hx : blockStart c ≤ x) :
    let S : Set ℕ := {q : ℕ | q ∈ Q ∧ x < (q : ℝ) ∧
      primeRecipSumIn Q (q : ℝ) - primeRecipSumIn Q x ≤ δ * Real.log 2}
    S.Nonempty ∧ S.Finite := by
  classical
  have hδ : 0 < δ := hQ.2.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : 0 ≤ x := by linarith [one_point_nine_le_blockStart c]
  have hx_lo : 2 / (c * Real.log 2) ≤ x := (two_div_le_blockStart c).trans hx
  dsimp only
  constructor
  · have hex : ∃ q : ℕ, q ∈ Q ∧ x < (q : ℝ) := exists_mem_Q_gt hQ x
    let q₀ : ℕ := Nat.find hex
    have hq₀ : q₀ ∈ Q ∧ x < (q₀ : ℝ) := Nat.find_spec hex
    have hq₀_min : ∀ p < q₀, ¬ (p ∈ Q ∧ x < (p : ℝ)) := fun p hp ↦ Nat.find_min hex hp
    have hsub : primeRecipSumIn Q (q₀ : ℝ) - primeRecipSumIn Q x = (1 : ℝ) / (q₀ : ℝ) := by
      rw [primeRecipSumIn_sub_eq_sum_Ioc Q hq₀.2.le]
      have hset : (Finset.Ioc ⌊x⌋₊ ⌊(q₀ : ℝ)⌋₊).filter (· ∈ Q) = {q₀} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast, Finset.mem_singleton]
        rw [Nat.floor_lt hx0]
        constructor
        · rintro ⟨⟨hxp, hpq⟩, hpQ⟩
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · rfl
          · exact absurd ⟨hpQ, hxp⟩ (hq₀_min p hlt)
        · rintro rfl; exact ⟨⟨hq₀.2, le_rfl⟩, hq₀.1⟩
      rw [hset, Finset.sum_singleton]
    refine ⟨q₀, hq₀.1, hq₀.2, ?_⟩
    rw [hsub]
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith [twenty_le_blockStart hc hc1]
    have h1 : (1 : ℝ) / (q₀ : ℝ) ≤ (c / 2) * Real.log 2 := by
      rw [div_le_iff₀ hq₀_pos]
      have h2 : 2 ≤ x * (c * Real.log 2) := (div_le_iff₀ (mul_pos hc hlog2_pos)).mp hx_lo
      nlinarith [mul_pos hc hlog2_pos]
    nlinarith
  · have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    set T : ℝ := (primeRecipSumIn Q x + δ * Real.log 2 - primeDensityConst Q δ + 8 * κ + 1) / δ
    set B : ℝ := max 2 (max x (Real.exp (Real.exp T)))
    refine (Set.finite_Iic ⌊B⌋₊).subset fun q hq ↦ ?_
    by_contra hgt
    rw [Set.mem_Iic, not_le] at hgt
    have hB0 : 0 ≤ B := le_trans zero_le_two (le_max_left _ _)
    have hBq : B < (q : ℝ) := (Nat.floor_lt hB0).mp hgt
    have h2q : 2 ≤ (q : ℝ) := (le_max_left _ _).trans hBq.le
    have hTY : T ≤ Real.log (Real.log (q : ℝ)) := by
      have h1 : Real.exp (Real.exp T) ≤ (q : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hBq.le
      have h2 : Real.exp T ≤ Real.log (q : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
      have h3 := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at h3
    have herr := abs_primeRecipSumIn_sub_le hQ h2q
    have hlogq : (1 / 2 : ℝ) < Real.log (q : ℝ) := hlog2.trans_le (Real.log_le_log two_pos h2q)
    have h4κ : 4 * κ / Real.log (q : ℝ) ≤ 8 * κ := by
      have hκ0 : 0 ≤ 4 * κ := by linarith [hQ.2.2.2.1]
      exact (div_le_div_of_nonneg_left hκ0 (by norm_num : (0 : ℝ) < 1 / 2) hlogq.le).trans_eq
        (by ring)
    have hδT : δ * T = primeRecipSumIn Q x + δ * Real.log 2 - primeDensityConst Q δ + 8 * κ + 1 :=
      mul_div_cancel₀ _ hδ.ne'
    have hδle : δ * T ≤ δ * Real.log (Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left hTY hδ.le
    have hlo : δ * Real.log (Real.log (q : ℝ)) + primeDensityConst Q δ - 4 * κ / Real.log (q : ℝ) ≤
        primeRecipSumIn Q (q : ℝ) := by linarith [(abs_le.mp herr).1]
    linarith [hq.2.2]

/-- Under `HasPrimeDensity Q δ κ` with `0 < c ≤ 1/10` and `c ≤ δ`, `lambdaSeq Q δ c` is strictly
increasing. -/
lemma lambdaSeq_strictMono {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ) :
    StrictMono (lambdaSeq Q δ c) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have hnf := lambdaStep_nonempty_finite hQ hc hc1 hcδ (blockStart_le_lambdaSeq Q δ c j)
  rw [lambdaSeq_succ]
  dsimp only
  split_ifs with h
  · have hmem := h.2.toFinset.max'_mem (h.2.toFinset_nonempty.mpr h.1)
    exact ((h.2.mem_toFinset).mp hmem).2.1
  · exact absurd hnf h

/-- For `j ≥ 1`, `lambdaSeq Q δ c j` is the cast of a prime in `Q`. -/
lemma lambdaSeq_mem_Q {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ q ∈ Q, lambdaSeq Q δ c j = (q : ℝ) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnf := lambdaStep_nonempty_finite hQ hc hc1 hcδ (blockStart_le_lambdaSeq Q δ c j')
  rw [lambdaSeq_succ]
  dsimp only
  split_ifs with h
  · have hmem := h.2.toFinset.max'_mem (h.2.toFinset_nonempty.mpr h.1)
    exact ⟨_, ((h.2.mem_toFinset).mp hmem).1, rfl⟩
  · exact absurd hnf h

/-- Upper bound on each prime block's reciprocal sum: `∑_{p ∈ D_{j+1}} 1 / p ≤ δ log 2`. -/
lemma primeRecipSumIn_block_le {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ) (j : ℕ) :
    ∑ p ∈ primeBlockFinset Q δ c (j + 1), (1 : ℝ) / (p : ℝ) ≤ δ * Real.log 2 := by
  rw [sum_inv_primeBlockFinset_succ]
  have hnf := lambdaStep_nonempty_finite hQ hc hc1 hcδ (blockStart_le_lambdaSeq Q δ c j)
  rw [lambdaSeq_succ]
  dsimp only
  split_ifs with h
  · have hmem := h.2.toFinset.max'_mem (h.2.toFinset_nonempty.mpr h.1)
    exact ((h.2.mem_toFinset).mp hmem).2.2
  · exact absurd hnf h

/-- Sharp lower bound on each prime block's reciprocal sum:
`δ log 2 - 1 / λ_j ≤ ∑_{p ∈ D_{j+1}} 1 / p`. -/
lemma primeRecipSumIn_block_ge {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ) (j : ℕ) :
    δ * Real.log 2 - 1 / lambdaSeq Q δ c j ≤
      ∑ p ∈ primeBlockFinset Q δ c (j + 1), (1 : ℝ) / (p : ℝ) := by
  classical
  rw [sum_inv_primeBlockFinset_succ]
  set x := lambdaSeq Q δ c j
  set y := lambdaSeq Q δ c (j + 1)
  have hxy : x < y := lambdaSeq_strictMono hQ hc hc1 hcδ (Nat.lt_succ_self j)
  have hx0 : 0 < x := by linarith [one_point_nine_le_lambdaSeq Q δ c j]
  have hy0 : 0 < y := hx0.trans hxy
  have hex : ∃ q : ℕ, q ∈ Q ∧ y < (q : ℝ) := exists_mem_Q_gt hQ y
  let q₁ : ℕ := Nat.find hex
  have hq₁ : q₁ ∈ Q ∧ y < (q₁ : ℝ) := Nat.find_spec hex
  have hq₁_min : ∀ p < q₁, ¬ (p ∈ Q ∧ y < (p : ℝ)) := fun p hp ↦ Nat.find_min hex hp
  have hq₁_step : primeRecipSumIn Q (q₁ : ℝ) - primeRecipSumIn Q y = (1 : ℝ) / (q₁ : ℝ) := by
    rw [primeRecipSumIn_sub_eq_sum_Ioc Q hq₁.2.le]
    have hset : (Finset.Ioc ⌊y⌋₊ ⌊(q₁ : ℝ)⌋₊).filter (· ∈ Q) = {q₁} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast, Finset.mem_singleton]
      rw [Nat.floor_lt hy0.le]
      constructor
      · rintro ⟨⟨hyp, hpq⟩, hpQ⟩
        rcases eq_or_lt_of_le hpq with rfl | hlt
        · rfl
        · exact absurd ⟨hpQ, hyp⟩ (hq₁_min p hlt)
      · rintro rfl; exact ⟨⟨hq₁.2, le_rfl⟩, hq₁.1⟩
    rw [hset, Finset.sum_singleton]
  have hgt : δ * Real.log 2 < primeRecipSumIn Q (q₁ : ℝ) - primeRecipSumIn Q x := by
    by_contra hle
    push Not at hle
    have hnf := lambdaStep_nonempty_finite hQ hc hc1 hcδ (blockStart_le_lambdaSeq Q δ c j)
    have hq₁_in : q₁ ∈ hnf.2.toFinset :=
      hnf.2.mem_toFinset.mpr ⟨hq₁.1, hxy.trans hq₁.2, hle⟩
    have hle_max := hnf.2.toFinset.le_max' q₁ hq₁_in
    have hy_eq : y = ((hnf.2.toFinset.max' (hnf.2.toFinset_nonempty.mpr hnf.1) : ℕ) : ℝ) := by
      dsimp only [y]; rw [lambdaSeq_succ]; dsimp only
      split_ifs with h
      · rfl
      · exact absurd hnf h
    have hcast : (q₁ : ℝ) ≤ y := by rw [hy_eq]; exact_mod_cast hle_max
    linarith [hq₁.2]
  have hinv : (1 : ℝ) / (q₁ : ℝ) ≤ 1 / x :=
    one_div_le_one_div_of_le hx0 (hxy.trans hq₁.2).le
  linarith

/-- Coarse lower bound on each prime block's reciprocal sum:
`(δ / 2) log 2 ≤ ∑_{p ∈ D_{j+1}} 1 / p`. -/
lemma primeRecipSumIn_block_ge_half {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ) (j : ℕ) :
    (δ / 2) * Real.log 2 ≤ ∑ p ∈ primeBlockFinset Q δ c (j + 1), (1 : ℝ) / (p : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hge := primeRecipSumIn_block_ge hQ hc hc1 hcδ j
  have hlam : 2 / (c * Real.log 2) ≤ lambdaSeq Q δ c j :=
    (two_div_le_blockStart c).trans (blockStart_le_lambdaSeq Q δ c j)
  have hinv : 1 / lambdaSeq Q δ c j ≤ (c / 2) * Real.log 2 := by
    have h1 : 1 / lambdaSeq Q δ c j ≤ 1 / (2 / (c * Real.log 2)) :=
      one_div_le_one_div_of_le (div_pos two_pos (mul_pos hc hlog2)) hlam
    have h2 : 1 / (2 / (c * Real.log 2)) = (c / 2) * Real.log 2 := by
      field_simp [hc.ne', hlog2.ne']
    linarith
  nlinarith

/-! ### Lemma 3.3: Size of `λ_j` -/

private lemma abs_log_log_lambdaSeq_step {Q : Set ℕ} {δ κ c : ℝ}
    (hQ : HasPrimeDensity Q δ κ) (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hcδ : c ≤ δ) (i : ℕ) :
    |Real.log (Real.log (lambdaSeq Q δ c (i + 1))) -
        Real.log (Real.log (lambdaSeq Q δ c i)) - Real.log 2| ≤
      ((8 * κ + 1) / c) / Real.log (lambdaSeq Q δ c i) := by
  set a := lambdaSeq Q δ c i
  set b := lambdaSeq Q δ c (i + 1)
  have h2a : 2 ≤ a := by linarith [twenty_le_blockStart hc hc1, blockStart_le_lambdaSeq Q δ c i]
  have hab : a ≤ b := lambdaSeq_mono Q δ c (Nat.le_succ i)
  have h2b : 2 ≤ b := h2a.trans hab
  have hloga : 0 < Real.log a := Real.log_pos (one_lt_two.trans_le h2a)
  have hlogb : 0 < Real.log b := Real.log_pos (one_lt_two.trans_le h2b)
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hblock_le := primeRecipSumIn_block_le hQ hc hc1 hcδ i
  have hblock_ge := primeRecipSumIn_block_ge hQ hc hc1 hcδ i
  rw [sum_inv_primeBlockFinset_succ] at hblock_le hblock_ge
  have h1 : |(primeRecipSumIn Q b - primeRecipSumIn Q a) - δ * Real.log 2| ≤ 1 / Real.log a := by
    have hloga_le : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hinv : 1 / a ≤ 1 / Real.log a := one_div_le_one_div_of_le hloga hloga_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hea := abs_primeRecipSumIn_sub_le hQ h2a
  have heb := abs_primeRecipSumIn_sub_le hQ h2b
  have h2 : |(primeRecipSumIn Q b - primeRecipSumIn Q a) -
      δ * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 8 * κ / Real.log a := by
    have hκ0 : 0 ≤ 4 * κ := by linarith [hQ.2.2.2.1]
    have h4b : 4 * κ / Real.log b ≤ 4 * κ / Real.log a :=
      div_le_div_of_nonneg_left hκ0 hloga hlogab
    have heq : (primeRecipSumIn Q b - primeRecipSumIn Q a) -
        δ * (Real.log (Real.log b) - Real.log (Real.log a)) =
        (primeRecipSumIn Q b - (δ * Real.log (Real.log b) + primeDensityConst Q δ)) -
          (primeRecipSumIn Q a - (δ * Real.log (Real.log a) + primeDensityConst Q δ)) := by ring
    rw [heq]
    have hsum : 4 * κ / Real.log a + 4 * κ / Real.log a = 8 * κ / Real.log a := by ring
    exact ((abs_sub _ _).trans (add_le_add heb hea)).trans (by linarith)
  have hcomb : |δ * (Real.log (Real.log b) - Real.log (Real.log a) - Real.log 2)| ≤
      (8 * κ + 1) / Real.log a := by
    have heq : δ * (Real.log (Real.log b) - Real.log (Real.log a) - Real.log 2) =
        ((primeRecipSumIn Q b - primeRecipSumIn Q a) - δ * Real.log 2) -
          ((primeRecipSumIn Q b - primeRecipSumIn Q a) -
            δ * (Real.log (Real.log b) - Real.log (Real.log a))) := by ring
    rw [heq]
    exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (by rw [add_div]; linarith)
  rw [abs_mul, abs_of_pos hQ.2.1] at hcomb
  have hdiv := (le_div_iff₀' hQ.2.1).mpr hcomb
  refine hdiv.trans ?_
  rw [div_div, div_div, mul_comm (Real.log a) δ]
  exact div_le_div_of_nonneg_left (by linarith [hQ.2.2.2.1]) (mul_pos hc hloga)
    (mul_le_mul_of_nonneg_right hcδ hloga.le)

/-- **Lemma 3.3**: there exists `R = R(c, κ) > 0` such that
`2^{j - R} ≤ log λ_j ≤ 2^{j + R}` uniformly for all `Q`, `δ ≥ c`, and `j ≥ 1`. -/
theorem exists_log_lambdaSeq_bounds {c κ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 10) (hκ : 2 ≤ κ) :
    ∃ R : ℝ, 0 < R ∧ ∀ {Q : Set ℕ} {δ : ℝ}, HasPrimeDensity Q δ κ → c ≤ δ →
      ∀ j : ℕ, 1 ≤ j →
        (2 : ℝ) ^ ((j : ℝ) - R) ≤ Real.log (lambdaSeq Q δ c j) ∧
          Real.log (lambdaSeq Q δ c j) ≤ (2 : ℝ) ^ ((j : ℝ) + R) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set r : ℝ := (8 * κ + 1) / c
  have hr_pos : 0 < r := div_pos (by linarith) hc
  have h20 : (20 : ℝ) ≤ blockStart c := twenty_le_blockStart hc hc1
  have hlog0_gt : (1 / 2 : ℝ) < Real.log (blockStart c) :=
    hlog2_half.trans_le (Real.log_le_log two_pos (by linarith))
  set J₀ : ℕ :=
    Nat.ceil (max 1 ((Real.log (4 * r) - Real.log (Real.log (blockStart c)) + 16 * κ / c) /
      (Real.log 2 / 2)))
  have hJ₀_ge1 : 1 ≤ J₀ := by
    have h1 : (1 : ℝ) ≤ (J₀ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hJ₀_bound : Real.log (4 * r) ≤
      Real.log (Real.log (blockStart c)) + (J₀ : ℝ) * (Real.log 2 / 2) - 16 * κ / c := by
    have h : (Real.log (4 * r) - Real.log (Real.log (blockStart c)) + 16 * κ / c) /
        (Real.log 2 / 2) ≤ (J₀ : ℝ) :=
      (le_max_right (1 : ℝ) _).trans (Nat.le_ceil _)
    have h' := (div_le_iff₀ (half_pos hlog2_pos)).mp h
    linarith
  set B : ℝ := |Real.log (Real.log (blockStart c))| + (J₀ : ℝ) * Real.log 2 + 16 * κ / c + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B / Real.log 2, div_pos hB_pos hlog2_pos, fun {Q δ} hQ hcδ j hj ↦ ?_⟩
  have hδ : 0 < δ := hQ.2.1
  have hcoarse : ∀ n : ℕ,
      Real.log (Real.log (blockStart c)) + (n : ℝ) * (Real.log 2 / 2) - 16 * κ / c ≤
        Real.log (Real.log (lambdaSeq Q δ c n)) ∧
      Real.log (Real.log (lambdaSeq Q δ c n)) ≤
        Real.log (Real.log (blockStart c)) + (n : ℝ) * Real.log 2 + 16 * κ / c := by
    intro n
    have htele : primeRecipSumIn Q (lambdaSeq Q δ c n) - primeRecipSumIn Q (lambdaSeq Q δ c 0) =
        ∑ i ∈ Finset.range n,
          (primeRecipSumIn Q (lambdaSeq Q δ c (i + 1)) - primeRecipSumIn Q (lambdaSeq Q δ c i)) :=
      (Finset.sum_range_sub (fun i ↦ primeRecipSumIn Q (lambdaSeq Q δ c i)) n).symm
    have hsum_lo : (n : ℝ) * ((δ / 2) * Real.log 2) ≤
        primeRecipSumIn Q (lambdaSeq Q δ c n) - primeRecipSumIn Q (lambdaSeq Q δ c 0) := by
      rw [htele]
      calc (n : ℝ) * ((δ / 2) * Real.log 2)
          = ∑ _i ∈ Finset.range n, (δ / 2) * Real.log 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by
            rw [← sum_inv_primeBlockFinset_succ]
            exact primeRecipSumIn_block_ge_half hQ hc hc1 hcδ i
    have hsum_hi : primeRecipSumIn Q (lambdaSeq Q δ c n) - primeRecipSumIn Q (lambdaSeq Q δ c 0) ≤
        (n : ℝ) * (δ * Real.log 2) := by
      rw [htele]
      calc _ ≤ ∑ _i ∈ Finset.range n, δ * Real.log 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sum_inv_primeBlockFinset_succ]; exact primeRecipSumIn_block_le hQ hc hc1 hcδ i
        _ = (n : ℝ) * (δ * Real.log 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h20' : 2 ≤ lambdaSeq Q δ c 0 := by rw [lambdaSeq_zero]; linarith
    have h2n : 2 ≤ lambdaSeq Q δ c n := h20'.trans (lambdaSeq_mono Q δ c (Nat.zero_le n))
    have hlogn_gt : (1 / 2 : ℝ) < Real.log (lambdaSeq Q δ c n) :=
      hlog0_gt.trans_le (Real.log_le_log (by linarith) (blockStart_le_lambdaSeq Q δ c n))
    have he0 := abs_primeRecipSumIn_sub_le hQ h20'
    have hen := abs_primeRecipSumIn_sub_le hQ h2n
    have h4κ0 : 4 * κ / Real.log (lambdaSeq Q δ c 0) ≤ 8 * κ :=
      (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
        (by rw [lambdaSeq_zero]; exact hlog0_gt.le)).trans_eq (by ring)
    have h4κn : 4 * κ / Real.log (lambdaSeq Q δ c n) ≤ 8 * κ :=
      (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
        hlogn_gt.le).trans_eq (by ring)
    have herr : |(primeRecipSumIn Q (lambdaSeq Q δ c n) - primeRecipSumIn Q (lambdaSeq Q δ c 0)) -
        δ * (Real.log (Real.log (lambdaSeq Q δ c n)) -
          Real.log (Real.log (lambdaSeq Q δ c 0)))| ≤ 16 * κ := by
      have heq : (primeRecipSumIn Q (lambdaSeq Q δ c n) - primeRecipSumIn Q (lambdaSeq Q δ c 0)) -
          δ * (Real.log (Real.log (lambdaSeq Q δ c n)) -
            Real.log (Real.log (lambdaSeq Q δ c 0))) =
          (primeRecipSumIn Q (lambdaSeq Q δ c n) -
            (δ * Real.log (Real.log (lambdaSeq Q δ c n)) + primeDensityConst Q δ)) -
          (primeRecipSumIn Q (lambdaSeq Q δ c 0) -
            (δ * Real.log (Real.log (lambdaSeq Q δ c 0)) + primeDensityConst Q δ)) := by ring
      rw [heq]
      exact ((abs_sub _ _).trans (add_le_add hen he0)).trans (by linarith)
    have hκ_div : 16 * κ / δ ≤ 16 * κ / c :=
      div_le_div_of_nonneg_left (by linarith) hc hcδ
    rw [lambdaSeq_zero] at herr hsum_lo hsum_hi
    have h1 := (abs_le.mp herr).1
    have h2 := (abs_le.mp herr).2
    constructor
    · have hmul : δ * ((n : ℝ) * (Real.log 2 / 2) - 16 * κ / δ) ≤
          δ * (Real.log (Real.log (lambdaSeq Q δ c n)) - Real.log (Real.log (blockStart c))) := by
        rw [mul_sub, mul_div_cancel₀ _ hδ.ne']; linarith
      have := le_of_mul_le_mul_left hmul hδ
      linarith
    · have hmul : δ * (Real.log (Real.log (lambdaSeq Q δ c n)) -
          Real.log (Real.log (blockStart c))) ≤
          δ * ((n : ℝ) * Real.log 2 + 16 * κ / δ) := by
        rw [mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
      have := le_of_mul_le_mul_left hmul hδ
      linarith
  have habs_j : |Real.log (Real.log (lambdaSeq Q δ c j)) - (j : ℝ) * Real.log 2| ≤ B := by
    rcases le_or_gt j J₀ with hjJ | hJj
    · have hc_j := hcoarse j
      have hj_le : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hjJ
      have hlo : Real.log (Real.log (blockStart c)) ≥ -|Real.log (Real.log (blockStart c))| :=
        neg_abs_le _
      have hhi : Real.log (Real.log (blockStart c)) ≤ |Real.log (Real.log (blockStart c))| :=
        le_abs_self _
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · have hJ_le : J₀ ≤ j := hJj.le
      have hJ_abs : |Real.log (Real.log (lambdaSeq Q δ c J₀)) - (J₀ : ℝ) * Real.log 2| ≤ B - 1 := by
        have hc_J := hcoarse J₀
        have hlo : Real.log (Real.log (blockStart c)) ≥ -|Real.log (Real.log (blockStart c))| :=
          neg_abs_le _
        have hhi : Real.log (Real.log (blockStart c)) ≤ |Real.log (Real.log (blockStart c))| :=
          le_abs_self _
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      set m := j - J₀
      have htele : Real.log (Real.log (lambdaSeq Q δ c j)) -
          Real.log (Real.log (lambdaSeq Q δ c J₀)) - (m : ℝ) * Real.log 2 =
          ∑ t ∈ Finset.range m,
            (Real.log (Real.log (lambdaSeq Q δ c (J₀ + t + 1))) -
              Real.log (Real.log (lambdaSeq Q δ c (J₀ + t))) - Real.log 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hs := Finset.sum_range_sub (fun t ↦ Real.log (Real.log (lambdaSeq Q δ c (J₀ + t)))) m
        have hcongr : ∑ t ∈ Finset.range m,
            (Real.log (Real.log (lambdaSeq Q δ c (J₀ + t + 1))) -
              Real.log (Real.log (lambdaSeq Q δ c (J₀ + t)))) =
            ∑ t ∈ Finset.range m,
              (Real.log (Real.log (lambdaSeq Q δ c (J₀ + (t + 1)))) -
                Real.log (Real.log (lambdaSeq Q δ c (J₀ + t)))) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [Nat.add_assoc]
        rw [hcongr, hs, Nat.add_zero, show J₀ + m = j by omega]
      have hq_lt : Real.exp (-(Real.log 2 / 2)) ≤ 3 / 4 := by
        have hsq : (Real.exp (-(Real.log 2 / 2))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have heq : (2 : ℕ) * (-(Real.log 2 / 2)) = -Real.log 2 := by push_cast; ring
          rw [heq, Real.exp_neg, Real.exp_log two_pos]; norm_num
        nlinarith [Real.exp_pos (-(Real.log 2 / 2))]
      have hstep_sum : |Real.log (Real.log (lambdaSeq Q δ c j)) -
          Real.log (Real.log (lambdaSeq Q δ c J₀)) - (m : ℝ) * Real.log 2| ≤ 1 := by
        rw [htele]
        calc |∑ t ∈ Finset.range m,
                (Real.log (Real.log (lambdaSeq Q δ c (J₀ + t + 1))) -
                  Real.log (Real.log (lambdaSeq Q δ c (J₀ + t))) - Real.log 2)|
            ≤ ∑ t ∈ Finset.range m,
                |Real.log (Real.log (lambdaSeq Q δ c (J₀ + t + 1))) -
                  Real.log (Real.log (lambdaSeq Q δ c (J₀ + t))) - Real.log 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range m, (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ t := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hs := abs_log_log_lambdaSeq_step hQ hc hc1 hcδ (J₀ + t)
              refine hs.trans ?_
              have hc_t := (hcoarse (J₀ + t)).1
              have hll_lo : Real.log (4 * r) + (t : ℝ) * (Real.log 2 / 2) ≤
                  Real.log (Real.log (lambdaSeq Q δ c (J₀ + t))) := by
                push_cast at hc_t; linarith
              have hlogt_pos : 0 < Real.log (lambdaSeq Q δ c (J₀ + t)) :=
                (by norm_num : (0 : ℝ) < 1 / 2).trans (hlog0_gt.trans_le
                  (Real.log_le_log (by linarith) (blockStart_le_lambdaSeq Q δ c (J₀ + t))))
              have hlog_lo : 4 * r * Real.exp ((t : ℝ) * (Real.log 2 / 2)) ≤
                  Real.log (lambdaSeq Q δ c (J₀ + t)) := by
                have hexp := Real.exp_le_exp.mpr hll_lo
                rw [Real.exp_add, Real.exp_log (by positivity : 0 < 4 * r),
                  Real.exp_log hlogt_pos] at hexp
                exact hexp
              have hdiv : r / Real.log (lambdaSeq Q δ c (J₀ + t)) ≤
                  (1 / 4 : ℝ) * Real.exp (-((t : ℝ) * (Real.log 2 / 2))) := by
                have h1 := div_le_div_of_nonneg_left hr_pos.le
                  (by positivity : 0 < 4 * r * Real.exp ((t : ℝ) * (Real.log 2 / 2))) hlog_lo
                refine h1.trans_eq ?_
                rw [Real.exp_neg]; field_simp [hr_pos.ne', (Real.exp_pos _).ne']
              refine hdiv.trans ?_
              have heq_pow : Real.exp (-((t : ℝ) * (Real.log 2 / 2))) =
                  (Real.exp (-(Real.log 2 / 2))) ^ t := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              rw [heq_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Real.exp_pos _).le hq_lt t) (by norm_num)
          _ ≤ 1 := by
              rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
              have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
              have h34 : (1 / 4 : ℝ) * (((3 / 4 : ℝ) ^ m - 1) / (3 / 4 - 1)) =
                  1 - (3 / 4 : ℝ) ^ m := by ring
              linarith
      have hsplit : Real.log (Real.log (lambdaSeq Q δ c j)) - (j : ℝ) * Real.log 2 =
          (Real.log (Real.log (lambdaSeq Q δ c j)) -
            Real.log (Real.log (lambdaSeq Q δ c J₀)) - (m : ℝ) * Real.log 2) +
          (Real.log (Real.log (lambdaSeq Q δ c J₀)) - (J₀ : ℝ) * Real.log 2) := by
        have hmj : (m : ℝ) + (J₀ : ℝ) = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hJ_le
        rw [← hmj]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
  have hlogj_pos : 0 < Real.log (lambdaSeq Q δ c j) :=
    (by linarith : (0 : ℝ) < 1 / 2).trans (hlog0_gt.trans_le
      (Real.log_le_log (by linarith) (blockStart_le_lambdaSeq Q δ c j)))
  have hlo := (abs_le.mp habs_j).1
  have hhi := (abs_le.mp habs_j).2
  constructor
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hlogj_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_sub, mul_div_cancel₀ _ hlog2_pos.ne']; linarith
  · rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hlogj_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_add, mul_div_cancel₀ _ hlog2_pos.ne']; linarith

/-! ### Block Squarefree Sets `𝒜(b)` -/

private lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 1 ≤ ∏ p ∈ S, p :=
  Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ (hS p hp).pos)

/-- A product of a finite set of distinct primes is squarefree. -/
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    have hpP : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hpP (hS' q hq)).mpr (fun h ↦ hp (h ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hpP.squarefree, ih hS'⟩

/-- The prime factors of a product of distinct primes are exactly those primes. -/
lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpP : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hpos : ∏ q ∈ S, q ≠ 0 := Nat.one_le_iff_ne_zero.mp (prod_primes_pos hS')
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpP.ne_zero hpos,
      hpP.primeFactors, ih hS', Finset.singleton_union]

/-- A product of `k` distinct primes has `2 ^ k` positive divisors. -/
lemma card_divisors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors.card = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpP : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hpP (hS' q hq)).mpr (fun h ↦ hp (h ▸ hq))
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ',
      Nat.Coprime.card_divisors_mul hcop, hpP.divisors, Finset.card_pair hpP.one_lt.ne, ih hS']

/-- Finite set `𝒜(b)` of squarefree integers in `S_Q` whose prime factors all lie in
`⋃_{1 ≤ j ≤ h} D_j` with exactly `b j` prime factors in `D_j` for each `1 ≤ j ≤ h`. -/
noncomputable def blockSquarefreeSet (Q : Set ℕ) (δ c : ℝ) (h : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  let P := (Finset.Icc 1 h).biUnion (primeBlockFinset Q δ c)
  (@Finset.filter (Finset ℕ) (fun S ↦
    ∀ j ∈ Finset.Icc 1 h, (S ∩ primeBlockFinset Q δ c j).card = b j)
    (Classical.decPred _) P.powerset).image fun S ↦ ∏ p ∈ S, p

/-- Definitional unfolding of `blockSquarefreeSet`. -/
lemma blockSquarefreeSet_def (Q : Set ℕ) (δ c : ℝ) (h : ℕ) (b : ℕ → ℕ) :
    blockSquarefreeSet Q δ c h b =
      let P := (Finset.Icc 1 h).biUnion (primeBlockFinset Q δ c)
      (@Finset.filter (Finset ℕ) (fun S ↦
        ∀ j ∈ Finset.Icc 1 h, (S ∩ primeBlockFinset Q δ c j).card = b j)
        (Classical.decPred _) P.powerset).image fun S ↦ ∏ p ∈ S, p := by
  unfold blockSquarefreeSet; rfl

/-- Membership characterization of `blockSquarefreeSet` when `Q` consists of primes. -/
lemma mem_blockSquarefreeSet_iff {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime) {δ c : ℝ}
    {h : ℕ} {b : ℕ → ℕ} {a : ℕ} :
    a ∈ blockSquarefreeSet Q δ c h b ↔
      a ∈ restrictedInts Q ∧ Squarefree a ∧
        (∀ p ∈ a.primeFactors, ∃ j ∈ Finset.Icc 1 h, p ∈ primeBlock Q δ c j) ∧
        ∀ j ∈ Finset.Icc 1 h, (a.primeFactors ∩ primeBlockFinset Q δ c j).card = b j := by
  rw [blockSquarefreeSet_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  have hP_prime : ∀ p ∈ (Finset.Icc 1 h).biUnion (primeBlockFinset Q δ c), p.Prime := by
    intro p hp
    simp only [Finset.mem_biUnion, mem_primeBlockFinset_iff] at hp
    rcases hp with ⟨j, _, hpj⟩
    cases j with
    | zero => exact hprime p hpj.1
    | succ j' => exact hprime p hpj.1
  constructor
  · rintro ⟨S, ⟨hSP, hcard⟩, rfl⟩
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ hP_prime p (hSP hp)
    have hpf : (∏ p ∈ S, p).primeFactors = S := primeFactors_prod_primes hS_prime
    refine ⟨?_, squarefree_prod_primes hS_prime, ?_, by simpa [hpf] using hcard⟩
    · rw [mem_restrictedInts_iff, hpf]
      refine ⟨prod_primes_pos hS_prime, fun p hp ↦ ?_⟩
      have := hSP hp
      simp only [Finset.mem_biUnion, mem_primeBlockFinset_iff] at this
      rcases this with ⟨j, _, hpj⟩
      cases j with
      | zero => exact hpj.1
      | succ j' => exact hpj.1
    · rw [hpf]; intro p hp
      simpa [Finset.mem_biUnion, mem_primeBlockFinset_iff] using hSP hp
  · rintro ⟨_, hsq, hcov, hcard⟩
    refine ⟨a.primeFactors, ⟨fun p hp ↦ ?_, hcard⟩, Nat.prod_primeFactors_of_squarefree hsq⟩
    simpa [Finset.mem_biUnion, mem_primeBlockFinset_iff] using hcov p hp

/-- Every element of `blockSquarefreeSet` belongs to `restrictedInts Q`. -/
lemma mem_restrictedInts_of_mem_blockSquarefreeSet {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    {δ c : ℝ} {h : ℕ} {b : ℕ → ℕ} {a : ℕ} (ha : a ∈ blockSquarefreeSet Q δ c h b) :
    a ∈ restrictedInts Q :=
  ((mem_blockSquarefreeSet_iff hprime).mp ha).1

/-- Every element of `blockSquarefreeSet` is squarefree. -/
lemma squarefree_of_mem_blockSquarefreeSet {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    {δ c : ℝ} {h : ℕ} {b : ℕ → ℕ} {a : ℕ} (ha : a ∈ blockSquarefreeSet Q δ c h b) :
    Squarefree a :=
  ((mem_blockSquarefreeSet_iff hprime).mp ha).2.1

/-- Every element `a ∈ blockSquarefreeSet Q δ c h b` has `ω(a) = ∑_{1 ≤ j ≤ h} b_j`. -/
lemma card_primeFactors_of_mem_blockSquarefreeSet {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    {δ c : ℝ} {h : ℕ} {b : ℕ → ℕ} {a : ℕ} (ha : a ∈ blockSquarefreeSet Q δ c h b) :
    a.primeFactors.card = ∑ j ∈ Finset.Icc 1 h, b j := by
  obtain ⟨_, _, hcov, hcard⟩ := (mem_blockSquarefreeSet_iff hprime).mp ha
  have hunion : a.primeFactors =
      (Finset.Icc 1 h).biUnion fun j ↦ a.primeFactors ∩ primeBlockFinset Q δ c j := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_inter, mem_primeBlockFinset_iff]
    exact ⟨fun hp ↦ by obtain ⟨j, hj, hpj⟩ := hcov p hp; exact ⟨j, hj, hp, hpj⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 h) : Set ℕ)
      (fun j ↦ a.primeFactors ∩ primeBlockFinset Q δ c j) := fun i _ j _ hij ↦
    (pairwise_disjoint_primeBlockFinset Q δ c hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun j hj ↦ hcard j hj

/-- `blockSquarefreeSet` sets for count vectors differing on `[1, h]` are disjoint. -/
lemma disjoint_blockSquarefreeSet {Q : Set ℕ} (hprime : ∀ p ∈ Q, p.Prime) {δ c : ℝ} {h : ℕ}
    {b₁ b₂ : ℕ → ℕ} (hne : ∃ j ∈ Finset.Icc 1 h, b₁ j ≠ b₂ j) :
    Disjoint (blockSquarefreeSet Q δ c h b₁) (blockSquarefreeSet Q δ c h b₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  obtain ⟨j, hj, hjb⟩ := hne
  have h1 := ((mem_blockSquarefreeSet_iff hprime).mp ha₁).2.2.2 j hj
  have h2 := ((mem_blockSquarefreeSet_iff hprime).mp ha₂).2.2.2 j hj
  exact hjb (h1.symm.trans h2)

end Papers.arxiv_2603_19212
