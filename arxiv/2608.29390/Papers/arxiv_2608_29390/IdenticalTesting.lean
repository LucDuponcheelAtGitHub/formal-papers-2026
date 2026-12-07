module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2608_29390.Defs

/-!
# Identical Testing in the Test and Find Model

This module formalizes Section 3 (Identical Testing) of the Test and Find (TF) problem, where all
$n$ boxes share common sensitivity $a_i = a$ and specificity $b_i = b$. We study the signal
zero-count $N = M(S)$, false-zero count $N_1 = M_1(T, S)$, and true-zero count $N_2 = M_2(T, S)$,
their sharp combinatorial bounds, their prior-free binomial laws and independence from the object
allocation $T$, the convolution and joint probability mass functions $g_{n,k}$ and $s(t, x)$, and
the cell partition $G(t, x)$ on which $p(s \mid \gamma) = p(t, x)$ is constant and antitone in $t$.

## Main declarations

* Zero-count functions and bounds: `Papers.arxiv_2608_29390.tfZeroCount`,
  `Papers.arxiv_2608_29390.tfFalseZeroCount`, `Papers.arxiv_2608_29390.tfTrueZeroCount`,
  `Papers.arxiv_2608_29390.tfZeroCount_eq_add`, `Papers.arxiv_2608_29390.tfTrueZeroCount_le`,
  `Papers.arxiv_2608_29390.tfFalseZeroCount_bounds`,
  `Papers.arxiv_2608_29390.tfFalseZeroCount_int_bounds`,
  `Papers.arxiv_2608_29390.toNat_max_zero_sub_add_eq`, `Papers.arxiv_2608_29390.tfRVZeroCount`,
  `Papers.arxiv_2608_29390.tfRVFalseZero`, `Papers.arxiv_2608_29390.tfRVTrueZero`.
* Identical-testing measure, PMFs, and binomial independence:
  `Papers.arxiv_2608_29390.tfIdentMeasure`, `Papers.arxiv_2608_29390.tfFalseZeroPMF`,
  `Papers.arxiv_2608_29390.tfTrueZeroPMF`, `Papers.arxiv_2608_29390.tfZeroConvPMF`,
  `Papers.arxiv_2608_29390.tfZeroConvPMF_zero_step`,
  `Papers.arxiv_2608_29390.tfZeroConvPMF_succ_step`,
  `Papers.arxiv_2608_29390.tfJointZeroPMF`, `Papers.arxiv_2608_29390.hasLaw_tfRVFalseZero`,
  `Papers.arxiv_2608_29390.hasLaw_tfRVTrueZero`,
  `Papers.arxiv_2608_29390.indepFun_tfRVFalseZero_tfRVTrueZero`,
  `Papers.arxiv_2608_29390.indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst`,
  `Papers.arxiv_2608_29390.indepFun_tfRVZeroCount_fst`.
* Cell partition $G(t, x)$ and conditional signal probability $p(t, x)$:
  `Papers.arxiv_2608_29390.tfZeroCell`, `Papers.arxiv_2608_29390.pairwiseDisjoint_tfZeroCell`,
  `Papers.arxiv_2608_29390.biUnion_tfZeroCell_eq_univ`,
  `Papers.arxiv_2608_29390.tfIdentCondProb`,
  `Papers.arxiv_2608_29390.tfCondSignalProb_eq_tfIdentCondProb`,
  `Papers.arxiv_2608_29390.antitoneOn_tfIdentCondProb`,
  `Papers.arxiv_2608_29390.strictAntiOn_tfIdentCondProb`,
  `Papers.arxiv_2608_29390.card_tfZeroCell_eq_choose_alloc`,
  `Papers.arxiv_2608_29390.card_tfZeroCell_eq_choose_signal`,
  `Papers.arxiv_2608_29390.tfIdentCondProb_mul_card_tfZeroCell`,
  `Papers.arxiv_2608_29390.tfIdentCondProb_eq_tfJointZeroPMF_div`.

## Source correspondence

Formalizes Section 3 (lines 231–292) of `arXiv:2608.29390v1`:
false-zero bounds (Eq. (11)), Lemma 2 (binomial laws of $N_1, N_2$ and
independence from $T$), discrete convolution PMF $g_{n,k}$ (Eq. (12)), joint PMF $s(t, x)$
(Eq. (13)), functions $M, M_1, M_2$ and partition $G(t, x)$, and Proposition 2
(Eqs. (14)–(16)).

## Formalization Notes

None.
-/

public section

open scoped ENNReal ProbabilityTheory unitInterval
open MeasureTheory

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

/-! ### 1. Zero-Count Functions, Combinatorial Bounds, and Random Variables -/

/-- Total number of zero coordinates $M(s) = \sum_{i=1}^n (1 - s_i)$ in `s : TFSignal n`. -/
def tfZeroCount {n : ℕ} (s : TFSignal n) : ℕ :=
  ∑ i : Fin n, (1 - (s i : ℕ))

theorem tfZeroCount_def {n : ℕ} (s : TFSignal n) :
    tfZeroCount s = ∑ i : Fin n, (1 - (s i : ℕ)) := by rfl

/-- `tfZeroCount s` equals the number of boxes `i` where `s i = 0`. -/
theorem tfZeroCount_eq_card_filter_zero {n : ℕ} (s : TFSignal n) :
    tfZeroCount s = (Finset.univ.filter (fun i : Fin n ↦ s i = 0)).card := by
  rw [tfZeroCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases fin_two_eq_zero_or_one (s i) <;> simp [*]

/-- The number of boxes `i` where `s i = 1` equals `n - tfZeroCount s`. -/
theorem card_filter_one_eq_sub_tfZeroCount {n : ℕ} (s : TFSignal n) :
    (Finset.univ.filter (fun i : Fin n ↦ s i = 1)).card = n - tfZeroCount s := by
  have hnot : Finset.univ.filter (fun i : Fin n ↦ ¬ s i = 0) =
      Finset.univ.filter (fun i : Fin n ↦ s i = 1) := by
    ext i; rcases fin_two_eq_zero_or_one (s i) <;> simp [*]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n ↦ s i = 0)
  rw [hnot, ← tfZeroCount_eq_card_filter_zero, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- Every signal `s : TFSignal n` has at most `n` zeros. -/
theorem tfZeroCount_le {n : ℕ} (s : TFSignal n) : tfZeroCount s ≤ n := by
  rw [tfZeroCount_eq_card_filter_zero]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ s i = 0)

/-- If coordinate `i` of `s` is `0`, then `1 ≤ tfZeroCount s`. -/
theorem pos_tfZeroCount_of_eq_zero {n : ℕ} {s : TFSignal n} {i : Fin n} (h : s i = 0) :
    1 ≤ tfZeroCount s := by
  rw [tfZeroCount_eq_card_filter_zero, Finset.one_le_card]
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩

/-- If coordinate `i` of `s` is `1`, then `tfZeroCount s < n`. -/
theorem tfZeroCount_lt_of_eq_one {n : ℕ} {s : TFSignal n} {i : Fin n} (h : s i = 1) :
    tfZeroCount s < n := by
  have hone : 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ s j = 1)).card :=
    Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
  rw [card_filter_one_eq_sub_tfZeroCount] at hone
  omega

/-- If coordinate `i` of `s` is `1`, then `tfZeroCount s ≤ n - 1`. -/
theorem tfZeroCount_le_pred_of_eq_one {n : ℕ} {s : TFSignal n} {i : Fin n} (h : s i = 1) :
    tfZeroCount s ≤ n - 1 := by
  have hlt := tfZeroCount_lt_of_eq_one h
  omega

/-- Number of false zeros $M_1(\gamma, s) = \sum_{i=1}^n \gamma_i (1 - s_i)$ (zeros in occupied
boxes). -/
def tfFalseZeroCount {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) : ℕ :=
  ∑ i : Fin n, (γ i : ℕ) * (1 - (s i : ℕ))

theorem tfFalseZeroCount_def {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfFalseZeroCount γ s = ∑ i : Fin n, (γ i : ℕ) * (1 - (s i : ℕ)) := by rfl

/-- `tfFalseZeroCount γ s` equals the number of boxes `i` with `γ i = 1` and `s i = 0`. -/
theorem tfFalseZeroCount_eq_card_filter {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfFalseZeroCount γ s = (Finset.univ.filter (fun i : Fin n ↦ γ i = 1 ∧ s i = 0)).card := by
  rw [tfFalseZeroCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases fin_two_eq_zero_or_one (γ i) <;> rcases fin_two_eq_zero_or_one (s i) <;> simp [*]

/-- Number of true (correct) zeros $M_2(\gamma, s) = \sum_{i=1}^n (1 - \gamma_i) (1 - s_i)$ (zeros
in empty boxes). -/
def tfTrueZeroCount {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) : ℕ :=
  ∑ i : Fin n, (1 - (γ i : ℕ)) * (1 - (s i : ℕ))

theorem tfTrueZeroCount_def {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfTrueZeroCount γ s = ∑ i : Fin n, (1 - (γ i : ℕ)) * (1 - (s i : ℕ)) := by rfl

/-- `tfTrueZeroCount γ s` equals the number of boxes `i` with `γ i = 0` and `s i = 0`. -/
theorem tfTrueZeroCount_eq_card_filter {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfTrueZeroCount γ s = (Finset.univ.filter (fun i : Fin n ↦ γ i = 0 ∧ s i = 0)).card := by
  rw [tfTrueZeroCount_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases fin_two_eq_zero_or_one (γ i) <;> rcases fin_two_eq_zero_or_one (s i) <;> simp [*]

/-- Decomposition $M(s) = M_1(\gamma, s) + M_2(\gamma, s)$ of total zeros into false and true
zeros. -/
theorem tfZeroCount_eq_add {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfZeroCount s = tfFalseZeroCount γ s + tfTrueZeroCount γ s := by
  rw [tfZeroCount_def, tfFalseZeroCount_def, tfTrueZeroCount_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases fin_two_eq_zero_or_one (γ i) <;> rcases fin_two_eq_zero_or_one (s i) <;> simp [*]

/-- The false-zero count never exceeds the total zero count. -/
theorem tfFalseZeroCount_le_tfZeroCount {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfFalseZeroCount γ s ≤ tfZeroCount s := by
  rw [tfZeroCount_eq_add γ s]
  exact Nat.le_add_right _ _

/-- Expression of true zeros as `tfZeroCount s - tfFalseZeroCount γ s`. -/
theorem tfTrueZeroCount_eq_sub {n : ℕ} (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfTrueZeroCount γ s = tfZeroCount s - tfFalseZeroCount γ s := by
  have h := tfZeroCount_eq_add γ s
  omega

/-- For any allocation `γ : TFAllocation n k`, at most `n - k` zeros can occur in empty boxes. -/
theorem tfTrueZeroCount_le {n k : ℕ} (γ : TFAllocation n k) (s : TFSignal n) :
    tfTrueZeroCount γ.1 s ≤ n - k := by
  rw [tfTrueZeroCount_eq_card_filter]
  exact (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩).trans_eq
    (card_filter_eq_zero_tfAllocation γ)

/-- For any allocation `γ : TFAllocation n k`, at most `k` zeros can occur in occupied boxes. -/
theorem tfFalseZeroCount_le_alloc {n k : ℕ} (γ : TFAllocation n k) (s : TFSignal n) :
    tfFalseZeroCount γ.1 s ≤ k := by
  rw [tfFalseZeroCount_eq_card_filter]
  exact (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩).trans_eq
    (card_filter_eq_one_tfAllocation γ)

/-- Natural-number conversion of $\max(0, k - n + x)$ equals `(k + x) - n`. -/
theorem toNat_max_zero_sub_add_eq (n k x : ℕ) :
    Int.toNat (max (0 : ℤ) ((k : ℤ) - n + x)) = (k + x) - n := by
  omega

/-- Sharp natural-number bounds `(k + M(s)) - n ≤ M₁(γ, s) ≤ min M(s) k` for `γ : TFAllocation n k`
and `s : TFSignal n`. -/
theorem tfFalseZeroCount_bounds {n k : ℕ} (γ : TFAllocation n k) (s : TFSignal n) :
    (k + tfZeroCount s) - n ≤ tfFalseZeroCount γ.1 s ∧
      tfFalseZeroCount γ.1 s ≤ min (tfZeroCount s) k := by
  have hkn : k ≤ n := le_of_tfAllocation γ
  have hadd := tfZeroCount_eq_add γ.1 s
  have htrue := tfTrueZeroCount_le γ s
  have hfalse := tfFalseZeroCount_le_alloc γ s
  omega

/-- Sharp integer bounds $\max(0, k - n + M(s)) \le M_1(\gamma, s) \le \min(M(s), k)$ for
`γ : TFAllocation n k` and `s : TFSignal n`. -/
theorem tfFalseZeroCount_int_bounds {n k : ℕ} (γ : TFAllocation n k) (s : TFSignal n) :
    max (0 : ℤ) ((k : ℤ) - n + tfZeroCount s) ≤ (tfFalseZeroCount γ.1 s : ℤ) ∧
      (tfFalseZeroCount γ.1 s : ℤ) ≤ min (tfZeroCount s : ℤ) k := by
  have hb := tfFalseZeroCount_bounds γ s
  omega

/-- Random variable $N(\gamma, s) = M(s)$ counting total zeros in the observed signal. -/
def tfRVZeroCount {n k : ℕ} (ω : TFAllocation n k × TFSignal n) : ℕ :=
  tfZeroCount ω.2

theorem tfRVZeroCount_def {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVZeroCount ω = tfZeroCount ω.2 := by rfl

@[simp, grind =] theorem tfRVZeroCount_apply {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVZeroCount ω = tfZeroCount ω.2 := by rfl

/-- Random variable $N_1(\gamma, s) = M_1(\gamma, s)$ counting false zeros on
`TFAllocation n k × TFSignal n`. -/
def tfRVFalseZero {n k : ℕ} (ω : TFAllocation n k × TFSignal n) : ℕ :=
  tfFalseZeroCount ω.1.1 ω.2

theorem tfRVFalseZero_def {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVFalseZero ω = tfFalseZeroCount ω.1.1 ω.2 := by rfl

@[simp, grind =] theorem tfRVFalseZero_apply {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVFalseZero ω = tfFalseZeroCount ω.1.1 ω.2 := by rfl

/-- Random variable $N_2(\gamma, s) = M_2(\gamma, s)$ counting true zeros on
`TFAllocation n k × TFSignal n`. -/
def tfRVTrueZero {n k : ℕ} (ω : TFAllocation n k × TFSignal n) : ℕ :=
  tfTrueZeroCount ω.1.1 ω.2

theorem tfRVTrueZero_def {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVTrueZero ω = tfTrueZeroCount ω.1.1 ω.2 := by rfl

@[simp, grind =] theorem tfRVTrueZero_apply {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVTrueZero ω = tfTrueZeroCount ω.1.1 ω.2 := by rfl

/-- Pointwise decomposition $N = N_1 + N_2$ on the outcome space `TFAllocation n k × TFSignal n`. -/
theorem tfRVZeroCount_eq_add {n k : ℕ} (ω : TFAllocation n k × TFSignal n) :
    tfRVZeroCount ω = tfRVFalseZero ω + tfRVTrueZero ω :=
  tfZeroCount_eq_add ω.1.1 ω.2

/-! ### 2. Identical-Testing Measure and Binomial / Convolution PMFs -/

/-- Two-stage probability measure on `TFAllocation n k × TFSignal n` under identical testing
parameters $a_i = a$ and $b_i = b$ across all $n$ boxes. -/
noncomputable abbrev tfIdentMeasure {n k : ℕ} (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) :
    Measure (TFAllocation n k × TFSignal n) :=
  tfMeasure (Function.const (Fin n) a) (Function.const (Fin n) b) (fun _ ↦ ha) (fun _ ↦ hb) π

theorem tfIdentMeasure_def {n k : ℕ} (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) :
    tfIdentMeasure a b ha hb π =
      tfMeasure (Function.const (Fin n) a) (Function.const (Fin n) b)
        (fun _ ↦ ha) (fun _ ↦ hb) π := by rfl

/-- `tfIdentMeasure` is a probability measure on `TFAllocation n k × TFSignal n`. -/
scoped instance instIsProbabilityMeasureTfIdentMeasure {n k : ℕ} (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) :
    IsProbabilityMeasure (tfIdentMeasure a b ha hb π) :=
  instIsProbabilityMeasureTfMeasure _ _ _ _ π

/-- Probability mass function $p_1(t) = \binom{k}{t} (1 - a)^t a^{k - t}$ of the false-zero count
$N_1 \sim \mathrm{Bin}(k, 1 - a)$. -/
def tfFalseZeroPMF (k : ℕ) (a : ℝ) (t : ℕ) : ℝ :=
  (k.choose t : ℝ) * (1 - a) ^ t * a ^ (k - t)

theorem tfFalseZeroPMF_def (k : ℕ) (a : ℝ) (t : ℕ) :
    tfFalseZeroPMF k a t = (k.choose t : ℝ) * (1 - a) ^ t * a ^ (k - t) := by rfl

/-- `tfFalseZeroPMF k a t` vanishes whenever `k < t`. -/
theorem tfFalseZeroPMF_eq_zero_of_lt {k t : ℕ} (a : ℝ) (ht : k < t) :
    tfFalseZeroPMF k a t = 0 := by
  simp [tfFalseZeroPMF_def, Nat.choose_eq_zero_of_lt ht]

/-- `tfFalseZeroPMF k a t` is nonnegative for `a ∈ [0, 1]`. -/
theorem tfFalseZeroPMF_nonneg (k : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (t : ℕ) :
    0 ≤ tfFalseZeroPMF k a t :=
  mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr ha.2) _))
    (pow_nonneg ha.1 _)

/-- `tfFalseZeroPMF k a t` is strictly positive for `t ≤ k` and `0 < a < 1`. -/
theorem tfFalseZeroPMF_pos {k t : ℕ} {a : ℝ} (ht : t ≤ k) (ha : 0 < a ∧ a < 1) :
    0 < tfFalseZeroPMF k a t :=
  mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ht)) (pow_pos (sub_pos.mpr ha.2) _))
    (pow_pos ha.1 _)

/-- The binomial probabilities `tfFalseZeroPMF k a t` sum to `1` over `t ∈ range (k + 1)`. -/
@[simp] theorem sum_tfFalseZeroPMF_eq_one (k : ℕ) (a : ℝ) :
    ∑ t ∈ Finset.range (k + 1), tfFalseZeroPMF k a t = 1 := by
  have hpow := add_pow (1 - a) a k
  rw [sub_add_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [tfFalseZeroPMF_def]; ring

/-- Probability mass function $p_2(u) = \binom{n - k}{u} b^u (1 - b)^{n - k - u}$ of the true-zero
count $N_2 \sim \mathrm{Bin}(n - k, b)$. -/
def tfTrueZeroPMF (n k : ℕ) (b : ℝ) (u : ℕ) : ℝ :=
  ((n - k).choose u : ℝ) * b ^ u * (1 - b) ^ (n - k - u)

theorem tfTrueZeroPMF_def (n k : ℕ) (b : ℝ) (u : ℕ) :
    tfTrueZeroPMF n k b u = ((n - k).choose u : ℝ) * b ^ u * (1 - b) ^ (n - k - u) := by rfl

/-- `tfTrueZeroPMF n k b u` vanishes whenever `n - k < u`. -/
theorem tfTrueZeroPMF_eq_zero_of_lt {n k u : ℕ} (b : ℝ) (hu : n - k < u) :
    tfTrueZeroPMF n k b u = 0 := by
  simp [tfTrueZeroPMF_def, Nat.choose_eq_zero_of_lt hu]

/-- `tfTrueZeroPMF n k b u` is nonnegative for `b ∈ [0, 1]`. -/
theorem tfTrueZeroPMF_nonneg (n k : ℕ) {b : ℝ} (hb : b ∈ Set.Icc 0 1) (u : ℕ) :
    0 ≤ tfTrueZeroPMF n k b u :=
  mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb.1 _))
    (pow_nonneg (sub_nonneg.mpr hb.2) _)

/-- `tfTrueZeroPMF n k b u` is strictly positive for `u ≤ n - k` and `0 < b < 1`. -/
theorem tfTrueZeroPMF_pos {n k u : ℕ} {b : ℝ} (hu : u ≤ n - k) (hb : 0 < b ∧ b < 1) :
    0 < tfTrueZeroPMF n k b u :=
  mul_pos
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hu)) (pow_pos hb.1 _))
    (pow_pos (sub_pos.mpr hb.2) _)

/-- The binomial probabilities `tfTrueZeroPMF n k b u` sum to `1` over `u ∈ range (n - k + 1)`. -/
@[simp] theorem sum_tfTrueZeroPMF_eq_one (n k : ℕ) (b : ℝ) :
    ∑ u ∈ Finset.range (n - k + 1), tfTrueZeroPMF n k b u = 1 := by
  have hpow := add_pow b (1 - b) (n - k)
  rw [add_sub_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [tfTrueZeroPMF_def]; ring

/-- Convolution probability mass function $g_{n,k}(x) = \sum_{t=0}^x p_1(t) p_2(x - t)$ of the
total zero count $N = N_1 + N_2$. -/
def tfZeroConvPMF (n k : ℕ) (a b : ℝ) (x : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (x + 1), tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t)

theorem tfZeroConvPMF_def (n k : ℕ) (a b : ℝ) (x : ℕ) :
    tfZeroConvPMF n k a b x =
      ∑ t ∈ Finset.range (x + 1), tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t) := by rfl

/-- Symmetric convolution form $g_{n,k}(x) = \sum_{t=0}^x p_1(x - t) p_2(t)$. -/
theorem tfZeroConvPMF_eq_sum_swap (n k : ℕ) (a b : ℝ) (x : ℕ) :
    tfZeroConvPMF n k a b x =
      ∑ t ∈ Finset.range (x + 1), tfFalseZeroPMF k a (x - t) * tfTrueZeroPMF n k b t := by
  rw [tfZeroConvPMF_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htx : t ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show x + 1 - 1 - t = x - t by omega, Nat.sub_sub_self htx]

/-- Support-trimmed convolution formula summing only over the feasible false-zero interval
`Icc ((k + x) - n) (min x k)` when `k ≤ n`. -/
theorem tfZeroConvPMF_eq_sum_Icc {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (x : ℕ) :
    tfZeroConvPMF n k a b x =
      ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
        tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t) := by
  rw [tfZeroConvPMF_def]
  symm
  refine Finset.sum_subset (fun t ht ↦ ?_) (fun t ht hnot ↦ ?_)
  · rw [Finset.mem_Icc] at ht
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_range] at ht
    rw [Finset.mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · rw [tfTrueZeroPMF_eq_zero_of_lt b (by omega), mul_zero]
    · rw [tfFalseZeroPMF_eq_zero_of_lt a (by omega), zero_mul]

/-- `tfZeroConvPMF n k a b x` vanishes for `n < x` when `k ≤ n`. -/
theorem tfZeroConvPMF_eq_zero_of_lt {n k x : ℕ} (hk : k ≤ n) (hnx : n < x) (a b : ℝ) :
    tfZeroConvPMF n k a b x = 0 := by
  rw [tfZeroConvPMF_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases hkt : k < t
  · rw [tfFalseZeroPMF_eq_zero_of_lt a hkt, zero_mul]
  · rw [tfTrueZeroPMF_eq_zero_of_lt b (by omega), mul_zero]

/-- The convolution PMF `tfZeroConvPMF n k a b x` sums to `1` over `x ∈ range (n + 1)` when
`k ≤ n`. -/
@[simp] theorem sum_tfZeroConvPMF_eq_one {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    ∑ x ∈ Finset.range (n + 1), tfZeroConvPMF n k a b x = 1 := by
  have hprod : (∑ t ∈ Finset.range (k + 1), tfFalseZeroPMF k a t) *
      (∑ u ∈ Finset.range (n - k + 1), tfTrueZeroPMF n k b u) = 1 := by
    rw [sum_tfFalseZeroPMF_eq_one, sum_tfTrueZeroPMF_eq_one, mul_one]
  rw [← hprod, Finset.sum_mul_sum, ← Finset.sum_product']
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (k + 1) ×ˢ Finset.range (n - k + 1))
    (t := Finset.range (n + 1)) (g := fun p : ℕ × ℕ ↦ p.1 + p.2)
    (fun p hp ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact Finset.mem_range.mpr (by omega))
    (fun p ↦ tfFalseZeroPMF k a p.1 * tfTrueZeroPMF n k b p.2)
  rw [← hfib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [tfZeroConvPMF_eq_sum_Icc hk a b x]
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun t ht ↦ ⟨(t, x - t), ?_, rfl⟩) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp only [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext heq (by omega)
  · rw [Finset.mem_Icc] at ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · simp only [Finset.mem_filter] at hp
    rw [show x - p.1 = p.2 by omega]

/-- `tfZeroConvPMF n k a b x` is nonnegative whenever `a, b ∈ [0, 1]`. -/
theorem tfZeroConvPMF_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (x : ℕ) : 0 ≤ tfZeroConvPMF n k a b x :=
  Finset.sum_nonneg fun t _ ↦
    mul_nonneg (tfFalseZeroPMF_nonneg k ha t) (tfTrueZeroPMF_nonneg n k hb (x - t))

/-- `tfZeroConvPMF n k a b x` is strictly positive when `k ≤ n`, `x ≤ n`, `0 < a < 1`, and
`0 < b < 1`. -/
theorem tfZeroConvPMF_pos {n k x : ℕ} {a b : ℝ} (hk : k ≤ n) (hx : x ≤ n)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) : 0 < tfZeroConvPMF n k a b x := by
  rw [tfZeroConvPMF_def]
  let t₀ : ℕ := (k + x) - n
  have ht₀_mem : t₀ ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
  have ht₀_pos : 0 < tfFalseZeroPMF k a t₀ * tfTrueZeroPMF n k b (x - t₀) :=
    mul_pos (tfFalseZeroPMF_pos (by omega) ha) (tfTrueZeroPMF_pos (by omega) hb)
  exact lt_of_lt_of_le ht₀_pos
    (Finset.single_le_sum (fun t _ ↦ mul_nonneg
      (tfFalseZeroPMF_nonneg k ⟨ha.1.le, ha.2.le⟩ t)
      (tfTrueZeroPMF_nonneg n k ⟨hb.1.le, hb.2.le⟩ (x - t))) ht₀_mem)

/-- `tfZeroConvPMF n k a b x` is strictly positive when `k ≤ n`, `x ≤ n`, `1 / 2 ≤ a < 1`, and
`1 / 2 ≤ b < 1`. -/
theorem tfZeroConvPMF_pos_of_half_le {n k x : ℕ} {a b : ℝ} (hk : k ≤ n) (hx : x ≤ n)
    (ha : 1 / 2 ≤ a ∧ a < 1) (hb : 1 / 2 ≤ b ∧ b < 1) : 0 < tfZeroConvPMF n k a b x :=
  tfZeroConvPMF_pos hk hx ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩

private lemma tfTrueZeroPMF_zero_step_aux {n k : ℕ} (hk : k < n) (b : ℝ) :
    tfTrueZeroPMF n k b 0 = (1 - b) * tfTrueZeroPMF (n - 1) k b 0 := by
  have hnk : n - k = (n - 1 - k) + 1 := by omega
  simp only [tfTrueZeroPMF_def, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.sub_zero, hnk, pow_succ]
  ring

private lemma tfTrueZeroPMF_succ_step_aux {n k v : ℕ} (hk : k < n) (b : ℝ) :
    tfTrueZeroPMF n k b (v + 1) =
      b * tfTrueZeroPMF (n - 1) k b v + (1 - b) * tfTrueZeroPMF (n - 1) k b (v + 1) := by
  have hnk : n - k = (n - 1 - k) + 1 := by omega
  rw [tfTrueZeroPMF_def, tfTrueZeroPMF_def, tfTrueZeroPMF_def, hnk]
  by_cases hvm : v < n - 1 - k
  · rw [Nat.choose_succ_succ' (n - 1 - k) v, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
      show n - 1 - k - v = (n - 1 - k - (v + 1)) + 1 by omega,
      pow_succ b v, pow_succ (1 - b) (n - 1 - k - (v + 1))]
    ring
  · by_cases hveq : v = n - 1 - k
    · rw [hveq, Nat.choose_succ_succ' (n - 1 - k) (n - 1 - k), Nat.choose_self,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _)]
      simp [pow_succ]; ring
    · have h1 : n - 1 - k < v := by omega
      have h2 : n - 1 - k < v + 1 := by omega
      have h3 : n - 1 - k + 1 < v + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
        Nat.choose_eq_zero_of_lt h3]
      simp

/-- Base Pascal empty-box recurrence $g_{n,k}(0) = (1 - b) g_{n-1,k}(0)$ for `k < n`. -/
theorem tfZeroConvPMF_zero_step {n k : ℕ} (hk : k < n) (a b : ℝ) :
    tfZeroConvPMF n k a b 0 = (1 - b) * tfZeroConvPMF (n - 1) k a b 0 := by
  rw [tfZeroConvPMF_def, tfZeroConvPMF_def, Finset.sum_range_one, Finset.sum_range_one,
    Nat.sub_zero, tfTrueZeroPMF_zero_step_aux hk b]
  ring

/-- Step Pascal empty-box recurrence
$g_{n,k}(x) = b g_{n-1,k}(x - 1) + (1 - b) g_{n-1,k}(x)$ for `k < n` and `1 ≤ x`. -/
theorem tfZeroConvPMF_succ_step {n k x : ℕ} (hk : k < n) (hx1 : 1 ≤ x) (a b : ℝ) :
    tfZeroConvPMF n k a b x =
      b * tfZeroConvPMF (n - 1) k a b (x - 1) + (1 - b) * tfZeroConvPMF (n - 1) k a b x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel, tfZeroConvPMF_def, tfZeroConvPMF_def, tfZeroConvPMF_def,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ _ (y + 1),
    Nat.sub_self, tfTrueZeroPMF_zero_step_aux hk b]
  have hsum : ∑ t ∈ Finset.range (y + 1), tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (y + 1 - t) =
      (∑ t ∈ Finset.range (y + 1), b * (tfFalseZeroPMF k a t *
        tfTrueZeroPMF (n - 1) k b (y - t))) +
      (∑ t ∈ Finset.range (y + 1), (1 - b) * (tfFalseZeroPMF k a t *
        tfTrueZeroPMF (n - 1) k b (y + 1 - t))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hty : t ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [show y + 1 - t = (y - t) + 1 by omega, tfTrueZeroPMF_succ_step_aux hk b]
    ring
  rw [hsum]; ring

/-- Joint probability mass function $s(t, x) = p_1(t) p_2(x - t)$ (for $t \le x$, and $0$ otherwise)
of the pair $(N_1, N)$. -/
def tfJointZeroPMF (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  if t ≤ x then tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t) else 0

theorem tfJointZeroPMF_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    tfJointZeroPMF n k a b t x =
      if t ≤ x then tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t) else 0 := by rfl

/-- When `t ≤ x`, `tfJointZeroPMF n k a b t x` factors as `p₁(t) p₂(x - t)`. -/
theorem tfJointZeroPMF_of_le {n k t x : ℕ} (htx : t ≤ x) (a b : ℝ) :
    tfJointZeroPMF n k a b t x = tfFalseZeroPMF k a t * tfTrueZeroPMF n k b (x - t) := by
  simp [tfJointZeroPMF_def, htx]

/-- When `x < t`, `tfJointZeroPMF n k a b t x` is `0`. -/
theorem tfJointZeroPMF_of_gt {n k t x : ℕ} (hxt : x < t) (a b : ℝ) :
    tfJointZeroPMF n k a b t x = 0 := by
  simp [tfJointZeroPMF_def, not_le.mpr hxt]

/-- Explicit binomial product formula for $s(t, x)$ when `t ≤ x`. -/
theorem tfJointZeroPMF_eq_choose_mul {n k t x : ℕ} (htx : t ≤ x) (a b : ℝ) :
    tfJointZeroPMF n k a b t x =
      (k.choose t : ℝ) * (1 - a) ^ t * a ^ (k - t) *
        ((n - k).choose (x - t) : ℝ) * b ^ (x - t) * (1 - b) ^ ((n + t) - (k + x)) := by
  rw [tfJointZeroPMF_of_le htx, tfFalseZeroPMF_def, tfTrueZeroPMF_def,
    show n - k - (x - t) = (n + t) - (k + x) by omega]
  ring

/-- `tfJointZeroPMF n k a b t x` is nonnegative whenever `a, b ∈ [0, 1]`. -/
theorem tfJointZeroPMF_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (t x : ℕ) : 0 ≤ tfJointZeroPMF n k a b t x := by
  rw [tfJointZeroPMF_def]
  split_ifs
  · exact mul_nonneg (tfFalseZeroPMF_nonneg k ha t) (tfTrueZeroPMF_nonneg n k hb (x - t))
  · exact le_rfl

/-- Marginalizing `tfJointZeroPMF` over `t ∈ range (x + 1)` recovers `tfZeroConvPMF`. -/
@[simp] theorem sum_t_tfJointZeroPMF_eq_tfZeroConvPMF (n k : ℕ) (a b : ℝ) (x : ℕ) :
    ∑ t ∈ Finset.range (x + 1), tfJointZeroPMF n k a b t x = tfZeroConvPMF n k a b x := by
  rw [tfZeroConvPMF_def]
  exact Finset.sum_congr rfl fun t ht ↦
    tfJointZeroPMF_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) a b

/-- Marginalizing `tfJointZeroPMF` over the feasible interval `Icc ((k + x) - n) (min x k)` recovers
`tfZeroConvPMF` when `k ≤ n`. -/
theorem sum_Icc_tfJointZeroPMF_eq_tfZeroConvPMF {n k : ℕ} (hk : k ≤ n) (a b : ℝ) (x : ℕ) :
    ∑ t ∈ Finset.Icc ((k + x) - n) (min x k), tfJointZeroPMF n k a b t x =
      tfZeroConvPMF n k a b x := by
  rw [tfZeroConvPMF_eq_sum_Icc hk a b x]
  exact Finset.sum_congr rfl fun t ht ↦
    tfJointZeroPMF_of_le ((Finset.mem_Icc.mp ht).2.trans (Nat.min_le_left x k)) a b

/-- Double sum of `tfJointZeroPMF` over all `x ≤ n` and `t ≤ x` equals `1` when `k ≤ n`. -/
theorem sum_tx_tfJointZeroPMF_eq_one {n k : ℕ} (hk : k ≤ n) (a b : ℝ) :
    ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (x + 1), tfJointZeroPMF n k a b t x = 1 := by
  simp_rw [sum_t_tfJointZeroPMF_eq_tfZeroConvPMF]
  exact sum_tfZeroConvPMF_eq_one hk a b

/-! ### 3. Combinatorial Fiber Sizes, Binomial Laws, and Independence from $T$ -/

private lemma card_filter_inter_compl_eq {n : ℕ} (A : Finset (Fin n)) (c₁ c₂ : ℕ) :
    (Finset.univ.filter (fun B : Finset (Fin n) ↦
      (B ∩ A).card = c₁ ∧ (B ∩ Aᶜ).card = c₂)).card = A.card.choose c₁ * Aᶜ.card.choose c₂ := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  refine Finset.card_bij (fun B _ ↦ (B ∩ A, B ∩ Aᶜ)) (fun B hB ↦ ?_)
    (fun B₁ _ B₂ _ heq ↦ ?_) (fun P hP ↦ ?_)
  · rcases (Finset.mem_filter.mp hB).2 with ⟨hc₁, hc₂⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc₁⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc₂⟩⟩
  · rcases Prod.mk.inj heq with ⟨h₁, h₂⟩
    ext i
    by_cases hi : i ∈ A
    · simpa [hi] using Finset.ext_iff.mp h₁ i
    · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      simpa [hic] using Finset.ext_iff.mp h₂ i
  · rcases Finset.mem_product.mp hP with ⟨hP₁, hP₂⟩
    rcases Finset.mem_powersetCard.mp hP₁ with ⟨hsub₁, hcard₁⟩
    rcases Finset.mem_powersetCard.mp hP₂ with ⟨hsub₂, hcard₂⟩
    refine ⟨P.1 ∪ P.2, ?_, ?_⟩
    · have hinter₁ : (P.1 ∪ P.2) ∩ A = P.1 := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h12, hiA⟩ ↦ h12.elim id fun h2 ↦
          False.elim ((Finset.mem_compl.mp (hsub₂ h2)) hiA), fun h1 ↦ ⟨Or.inl h1, hsub₁ h1⟩⟩
      have hinter₂ : (P.1 ∪ P.2) ∩ Aᶜ = P.2 := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h12, hiAc⟩ ↦ h12.elim
          (fun h1 ↦ False.elim ((Finset.mem_compl.mp hiAc) (hsub₁ h1))) id,
          fun h2 ↦ ⟨Or.inr h2, hsub₂ h2⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hinter₁, hcard₁]
      · rw [hinter₂, hcard₂]
    · ext i <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun ⟨h12, hiA⟩ ↦ h12.elim id fun h2 ↦
          False.elim ((Finset.mem_compl.mp (hsub₂ h2)) hiA), fun h1 ↦ ⟨Or.inl h1, hsub₁ h1⟩⟩
      · exact ⟨fun ⟨h12, hiAc⟩ ↦ h12.elim
          (fun h1 ↦ False.elim ((Finset.mem_compl.mp hiAc) (hsub₁ h1))) id,
          fun h2 ↦ ⟨Or.inr h2, hsub₂ h2⟩⟩

/-- Canonical equivalence between `TFSignal n` and subsets of `Fin n` given by zero coordinates. -/
def tfSignalEquivZeroSet (n : ℕ) : TFSignal n ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter (fun i : Fin n ↦ s i = 0)
  invFun B i := if i ∈ B then 0 else 1
  left_inv s := funext fun i ↦ by rcases fin_two_eq_zero_or_one (s i) <;> simp [*]
  right_inv B := by ext i; simp

@[simp, grind =] theorem tfSignalEquivZeroSet_apply (n : ℕ) (s : TFSignal n) :
    tfSignalEquivZeroSet n s = Finset.univ.filter (fun i : Fin n ↦ s i = 0) := by rfl

@[simp, grind =] theorem tfSignalEquivZeroSet_symm_apply (n : ℕ) (B : Finset (Fin n)) (i : Fin n) :
    (tfSignalEquivZeroSet n).symm B i = if i ∈ B then 0 else 1 := by rfl

/-- Exactly `n.choose x` signals in `TFSignal n` have `tfZeroCount s = x`. -/
theorem card_filter_tfZeroCount_eq (n x : ℕ) :
    (Finset.univ.filter (fun s : TFSignal n ↦ tfZeroCount s = x)).card = n.choose x := by
  have huniv : ((Finset.univ : Finset (Fin n)).powersetCard x).card = n.choose x := by simp
  rw [← huniv]
  refine Finset.card_bij (fun s _ ↦ tfSignalEquivZeroSet n s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ (tfSignalEquivZeroSet n).injective h) (fun B hB ↦ ?_)
  · rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (tfZeroCount_eq_card_filter_zero s).symm.trans
      (Finset.mem_filter.mp hs).2⟩
  · refine ⟨(tfSignalEquivZeroSet n).symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (tfSignalEquivZeroSet n).apply_symm_apply B⟩
    rw [tfZeroCount_eq_card_filter_zero, ← tfSignalEquivZeroSet_apply,
      (tfSignalEquivZeroSet n).apply_symm_apply]
    exact (Finset.mem_powersetCard.mp hB).2

/-- For any `γ : TFAllocation n k` and `t₁, t₂ : ℕ`, the number of signals `s : TFSignal n` with
`tfFalseZeroCount γ.1 s = t₁` and `tfTrueZeroCount γ.1 s = t₂` is `k.choose t₁ * (n - k).choose t₂`.
-/
theorem card_filter_tfFalseZeroCount_and_tfTrueZeroCount {n k : ℕ} (γ : TFAllocation n k)
    (t₁ t₂ : ℕ) :
    (Finset.univ.filter (fun s : TFSignal n ↦
      tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂)).card =
      k.choose t₁ * (n - k).choose t₂ := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i ↦ γ.1 i = 1)
  have hAc : Aᶜ = Finset.univ.filter (fun i ↦ γ.1 i = 0) := by
    ext i; rcases fin_two_eq_zero_or_one (γ.1 i) <;> simp [A, *]
  have hAcard : A.card = k := card_filter_eq_one_tfAllocation γ
  have hAccard : Aᶜ.card = n - k := hAc ▸ card_filter_eq_zero_tfAllocation γ
  refine (Finset.card_bij (t := Finset.univ.filter (fun B : Finset (Fin n) ↦
      (B ∩ A).card = t₁ ∧ (B ∩ Aᶜ).card = t₂))
    (fun s _ ↦ tfSignalEquivZeroSet n s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ (tfSignalEquivZeroSet n).injective h) (fun B hB ↦ ?_)).trans ?_
  · rcases (Finset.mem_filter.mp hs).2 with ⟨h₁, h₂⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [show tfSignalEquivZeroSet n s ∩ A =
        Finset.univ.filter (fun i ↦ γ.1 i = 1 ∧ s i = 0) by ext i; simp [A, and_comm]]
      exact (tfFalseZeroCount_eq_card_filter γ.1 s).symm.trans h₁
    · rw [hAc, show tfSignalEquivZeroSet n s ∩ Finset.univ.filter (fun i ↦ γ.1 i = 0) =
        Finset.univ.filter (fun i ↦ γ.1 i = 0 ∧ s i = 0) by ext i; simp [and_comm]]
      exact (tfTrueZeroCount_eq_card_filter γ.1 s).symm.trans h₂
  · rcases (Finset.mem_filter.mp hB).2 with ⟨h₁, h₂⟩
    refine ⟨(tfSignalEquivZeroSet n).symm B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      (tfSignalEquivZeroSet n).apply_symm_apply B⟩
    · rw [tfFalseZeroCount_eq_card_filter,
        show Finset.univ.filter (fun i ↦ γ.1 i = 1 ∧ (tfSignalEquivZeroSet n).symm B i = 0) =
          B ∩ A by ext i; simp [A, and_comm]]
      exact h₁
    · rw [tfTrueZeroCount_eq_card_filter,
        show Finset.univ.filter (fun i ↦ γ.1 i = 0 ∧ (tfSignalEquivZeroSet n).symm B i = 0) =
          B ∩ Aᶜ by rw [hAc]; ext i; simp [and_comm]]
      exact h₂
  · rw [card_filter_inter_compl_eq A t₁ t₂, hAcard, hAccard]

/-- Pointwise formula for `tfCondSignalProb` under identical testing parameters `a` and `b` in terms
of `tfFalseZeroCount` and `tfTrueZeroCount`. -/
theorem tfCondSignalProb_const_eq {n k : ℕ} (a b : ℝ) (γ : TFAllocation n k) (s : TFSignal n) :
    tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      a ^ (k - tfFalseZeroCount γ.1 s) * (1 - a) ^ tfFalseZeroCount γ.1 s *
        b ^ tfTrueZeroCount γ.1 s * (1 - b) ^ (n - k - tfTrueZeroCount γ.1 s) := by
  rw [tfCondSignalProb_eq_prod_ones_mul_prod_zeros]
  simp only [Function.const_apply]
  set A₁ := Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 1)
  set A₀ := Finset.univ.filter (fun i : Fin n ↦ γ.1 i = 0)
  have hprod₁ : (∏ i ∈ A₁, a ^ (s i : ℕ) * (1 - a) ^ (1 - (s i : ℕ))) =
      (1 - a) ^ tfFalseZeroCount γ.1 s * a ^ (k - tfFalseZeroCount γ.1 s) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A₁ (fun i ↦ s i = 0)]
    have hf0 : A₁.filter (fun i ↦ s i = 0) =
        Finset.univ.filter (fun i ↦ γ.1 i = 1 ∧ s i = 0) := by
      ext i; simp [A₁, and_comm]
    have hcard0 : (A₁.filter (fun i ↦ s i = 0)).card = tfFalseZeroCount γ.1 s := by
      rw [hf0, ← tfFalseZeroCount_eq_card_filter]
    have hcard1 : (A₁.filter (fun i ↦ ¬ s i = 0)).card = k - tfFalseZeroCount γ.1 s := by
      have hadd := Finset.card_filter_add_card_filter_not (s := A₁) (fun i ↦ s i = 0)
      have hA₁ : A₁.card = k := card_filter_eq_one_tfAllocation γ
      omega
    have hc0 : ∀ i ∈ A₁.filter (fun i ↦ s i = 0),
        a ^ (s i : ℕ) * (1 - a) ^ (1 - (s i : ℕ)) = 1 - a :=
      fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have hc1 : ∀ i ∈ A₁.filter (fun i ↦ ¬ s i = 0),
        a ^ (s i : ℕ) * (1 - a) ^ (1 - (s i : ℕ)) = a := fun i hi ↦ by
      rcases fin_two_eq_zero_or_one (s i) with h | h
      · exact False.elim ((Finset.mem_filter.mp hi).2 h)
      · simp [h]
    rw [Finset.prod_congr rfl hc0, Finset.prod_const, hcard0,
      Finset.prod_congr rfl hc1, Finset.prod_const, hcard1]
  have hprod₀ : (∏ i ∈ A₀, b ^ (1 - (s i : ℕ)) * (1 - b) ^ (s i : ℕ)) =
      b ^ tfTrueZeroCount γ.1 s * (1 - b) ^ (n - k - tfTrueZeroCount γ.1 s) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A₀ (fun i ↦ s i = 0)]
    have hf0 : A₀.filter (fun i ↦ s i = 0) =
        Finset.univ.filter (fun i ↦ γ.1 i = 0 ∧ s i = 0) := by
      ext i; simp [A₀, and_comm]
    have hcard0 : (A₀.filter (fun i ↦ s i = 0)).card = tfTrueZeroCount γ.1 s := by
      rw [hf0, ← tfTrueZeroCount_eq_card_filter]
    have hcard1 : (A₀.filter (fun i ↦ ¬ s i = 0)).card = n - k - tfTrueZeroCount γ.1 s := by
      have hadd := Finset.card_filter_add_card_filter_not (s := A₀) (fun i ↦ s i = 0)
      have hA₀ : A₀.card = n - k := card_filter_eq_zero_tfAllocation γ
      omega
    have hc0 : ∀ i ∈ A₀.filter (fun i ↦ s i = 0),
        b ^ (1 - (s i : ℕ)) * (1 - b) ^ (s i : ℕ) = b :=
      fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have hc1 : ∀ i ∈ A₀.filter (fun i ↦ ¬ s i = 0),
        b ^ (1 - (s i : ℕ)) * (1 - b) ^ (s i : ℕ) = 1 - b := fun i hi ↦ by
      rcases fin_two_eq_zero_or_one (s i) with h | h
      · exact False.elim ((Finset.mem_filter.mp hi).2 h)
      · simp [h]
    rw [Finset.prod_congr rfl hc0, Finset.prod_const, hcard0,
      Finset.prod_congr rfl hc1, Finset.prod_const, hcard1]
  rw [hprod₁, hprod₀]; ring

/-- Exact fiber identity: for every allocation `γ : TFAllocation n k` and `t₁, t₂ : ℕ`, summing
`tfCondSignalProb` over signals with `t₁` false zeros and `t₂` true zeros yields
`tfFalseZeroPMF k a t₁ * tfTrueZeroPMF n k b t₂` independently of `γ`. -/
theorem sum_filter_tfCondSignalProb_eq_mul_pmf {n k : ℕ} (a b : ℝ) (γ : TFAllocation n k)
    (t₁ t₂ : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s : TFSignal n ↦
      tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂),
      tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      tfFalseZeroPMF k a t₁ * tfTrueZeroPMF n k b t₂ := by
  have hcongr : ∑ s ∈ Finset.univ.filter (fun s : TFSignal n ↦
      tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂),
      tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s =
      ∑ _s ∈ Finset.univ.filter (fun s : TFSignal n ↦
        tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂),
        (a ^ (k - t₁) * (1 - a) ^ t₁ * b ^ t₂ * (1 - b) ^ (n - k - t₂)) :=
    Finset.sum_congr rfl fun s hs ↦ by
      rcases (Finset.mem_filter.mp hs).2 with ⟨h₁, h₂⟩
      rw [tfCondSignalProb_const_eq, h₁, h₂]
  rw [hcongr, Finset.sum_const, card_filter_tfFalseZeroCount_and_tfTrueZeroCount, nsmul_eq_mul,
    Nat.cast_mul, tfFalseZeroPMF_def, tfTrueZeroPMF_def]
  ring

section IdenticalTestingLaws

variable {n k : ℕ} {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
  (π : PMF (TFAllocation n k))

/-- Real measure of `{ω | ω.1 = γ}` under `tfIdentMeasure` equals `(π γ).toReal`. -/
theorem tfIdentMeasure_real_fst_eq (γ : TFAllocation n k) :
    (tfIdentMeasure a b ha hb π).real {ω | ω.1 = γ} = (π γ).toReal :=
  tfMeasure_real_fst_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) π γ

/-- Real measure of `{ω | ω.2 = s}` under `tfIdentMeasure` equals `tfMarginalProb` under identical
testing. -/
theorem tfIdentMeasure_real_snd_eq (s : TFSignal n) :
    (tfIdentMeasure a b ha hb π).real {ω | ω.2 = s} =
      tfMarginalProb (Function.const (Fin n) a) (Function.const (Fin n) b) π s :=
  tfMeasure_real_snd_eq (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) π s

/-- Real measure of singleton `{(γ, s)}` under `tfIdentMeasure` equals `tfJointProb` under
identical testing. -/
theorem tfIdentMeasure_real_singleton (γ : TFAllocation n k) (s : TFSignal n) :
    (tfIdentMeasure a b ha hb π).real {(γ, s)} =
      tfJointProb (Function.const (Fin n) a) (Function.const (Fin n) b) π γ s :=
  tfMeasure_real_singleton (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) π γ s

/-- Joint real probability of `{N₁ = t₁, N₂ = t₂, T = γ}` under `tfIdentMeasure` factors as
`p₁(t₁) * p₂(t₂) * π(γ)`. -/
theorem tfIdentMeasure_real_falseZero_trueZero_fst (t₁ t₂ : ℕ) (γ : TFAllocation n k) :
    (tfIdentMeasure a b ha hb π).real
        {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ} =
      tfFalseZeroPMF k a t₁ * tfTrueZeroPMF n k b t₂ * (π γ).toReal := by
  have happ := tfMeasure_real_apply (Function.const (Fin n) a) (Function.const (Fin n) b)
    (fun _ ↦ ha) (fun _ ↦ hb) π {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ}
  rw [tfIdentMeasure_def, happ, Fintype.sum_prod_type, Finset.sum_eq_single γ]
  · have hind : (∑ s : TFSignal n,
        ({ω : TFAllocation n k × TFSignal n |
          tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ}).indicator
          (fun ω ↦ tfJointProb (Function.const (Fin n) a) (Function.const (Fin n) b) π ω.1 ω.2)
          (γ, s)) =
        (π γ).toReal * ∑ s ∈ Finset.univ.filter (fun s : TFSignal n ↦
          tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂),
          tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) γ.1 s := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : tfFalseZeroCount γ.1 s = t₁ ∧ tfTrueZeroCount γ.1 s = t₂
      · simp [hs]
      · simp [hs]
    rw [hind, sum_filter_tfCondSignalProb_eq_mul_pmf]
    ring
  · intro γ' _ hne
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ γ))

/-- Joint real probability of `{N₁ = t₁, N₂ = t₂}` under `tfIdentMeasure` equals `p₁(t₁) * p₂(t₂)`,
independently of the prior `π`. -/
theorem tfIdentMeasure_real_falseZero_trueZero (t₁ t₂ : ℕ) :
    (tfIdentMeasure a b ha hb π).real {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂} =
      tfFalseZeroPMF k a t₁ * tfTrueZeroPMF n k b t₂ := by
  let U : Finset (TFAllocation n k) := Finset.univ
  have hunion : {ω : TFAllocation n k × TFSignal n |
      tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂} =
      ⋃ γ ∈ U, {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ} := by
    ext ω; simp [U]
  have hdisj : (U : Set (TFAllocation n k)).PairwiseDisjoint
      (fun γ ↦ {ω : TFAllocation n k × TFSignal n |
        tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [tfIdentMeasure_real_falseZero_trueZero_fst ha hb π, ← Finset.mul_sum,
    show ∑ γ ∈ U, (π γ).toReal = 1 from sum_toReal_pmf π, mul_one]

/-- Marginal real probability of `{N₁ = t}` under `tfIdentMeasure` equals `tfFalseZeroPMF k a t`,
independently of `π`. -/
theorem tfIdentMeasure_real_falseZero (t : ℕ) :
    (tfIdentMeasure a b ha hb π).real {ω | tfRVFalseZero ω = t} = tfFalseZeroPMF k a t := by
  have hunion : {ω : TFAllocation n k × TFSignal n | tfRVFalseZero ω = t} =
      ⋃ u ∈ Finset.range (n - k + 1), {ω | tfRVFalseZero ω = t ∧ tfRVTrueZero ω = u} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨tfRVTrueZero ω, Nat.lt_succ_of_le (tfTrueZeroCount_le ω.1 ω.2), h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (Finset.range (n - k + 1) : Set ℕ).PairwiseDisjoint
      (fun u ↦ {ω : TFAllocation n k × TFSignal n |
        tfRVFalseZero ω = t ∧ tfRVTrueZero ω = u}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [tfIdentMeasure_real_falseZero_trueZero ha hb π, ← Finset.mul_sum,
    sum_tfTrueZeroPMF_eq_one, mul_one]

/-- Marginal real probability of `{N₂ = u}` under `tfIdentMeasure` equals
`tfTrueZeroPMF n k b u`, independently of `π`. -/
theorem tfIdentMeasure_real_trueZero (u : ℕ) :
    (tfIdentMeasure a b ha hb π).real {ω | tfRVTrueZero ω = u} = tfTrueZeroPMF n k b u := by
  have hunion : {ω : TFAllocation n k × TFSignal n | tfRVTrueZero ω = u} =
      ⋃ t ∈ Finset.range (k + 1), {ω | tfRVFalseZero ω = t ∧ tfRVTrueZero ω = u} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨tfRVFalseZero ω, Nat.lt_succ_of_le (tfFalseZeroCount_le_alloc ω.1 ω.2),
      rfl, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  have hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
      (fun t ↦ {ω : TFAllocation n k × TFSignal n |
        tfRVFalseZero ω = t ∧ tfRVTrueZero ω = u}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [tfIdentMeasure_real_falseZero_trueZero ha hb π, ← Finset.sum_mul,
    sum_tfFalseZeroPMF_eq_one, one_mul]

/-- Joint real probability of `{N₁ = t, N = x}` under `tfIdentMeasure` equals
`tfJointZeroPMF n k a b t x`, independently of `π`. -/
theorem tfIdentMeasure_real_falseZero_zeroCount (t x : ℕ) :
    (tfIdentMeasure a b ha hb π).real {ω | tfRVFalseZero ω = t ∧ tfRVZeroCount ω = x} =
      tfJointZeroPMF n k a b t x := by
  by_cases htx : t ≤ x
  · have hset : {ω : TFAllocation n k × TFSignal n | tfRVFalseZero ω = t ∧ tfRVZeroCount ω = x} =
        {ω | tfRVFalseZero ω = t ∧ tfRVTrueZero ω = x - t} := by
      ext ω; simp only [Set.mem_ofPred_eq, tfRVZeroCount_eq_add ω]
      omega
    rw [hset, tfIdentMeasure_real_falseZero_trueZero ha hb π, tfJointZeroPMF_of_le htx]
  · have hempty : {ω : TFAllocation n k × TFSignal n |
        tfRVFalseZero ω = t ∧ tfRVZeroCount ω = x} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩
      exact htx (tfFalseZeroCount_le_tfZeroCount ω.1.1 ω.2)
    rw [hempty, measureReal_empty, tfJointZeroPMF_of_gt (not_le.mp htx)]

/-- Marginal real probability of `{N = x}` under `tfIdentMeasure` equals
`tfZeroConvPMF n k a b x`, independently of `π`. -/
theorem tfIdentMeasure_real_zeroCount (x : ℕ) :
    (tfIdentMeasure a b ha hb π).real {ω | tfRVZeroCount ω = x} = tfZeroConvPMF n k a b x := by
  have hunion : {ω : TFAllocation n k × TFSignal n | tfRVZeroCount ω = x} =
      ⋃ t ∈ Finset.range (x + 1), {ω | tfRVFalseZero ω = t ∧ tfRVZeroCount ω = x} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨tfRVFalseZero ω,
      Nat.lt_succ_of_le (h ▸ tfFalseZeroCount_le_tfZeroCount ω.1.1 ω.2), rfl, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  have hdisj : (Finset.range (x + 1) : Set ℕ).PairwiseDisjoint
      (fun t ↦ {ω : TFAllocation n k × TFSignal n |
        tfRVFalseZero ω = t ∧ tfRVZeroCount ω = x}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp_rw [tfIdentMeasure_real_falseZero_zeroCount ha hb π, sum_t_tfJointZeroPMF_eq_tfZeroConvPMF]

/-- Under `tfIdentMeasure`, the false-zero count $N_1$ has binomial law
$\mathrm{Bin}(k, 1 - a)$ independently of the prior `π`. -/
theorem hasLaw_tfRVFalseZero :
    HasLaw (tfRVFalseZero (n := n) (k := k))
      (binomial k ⟨1 - a, ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩⟩)
      (tfIdentMeasure a b ha hb π) where
  aemeasurable := (measurable_of_countable _).aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun t ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton t),
      binomial_singleton, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      show (tfRVFalseZero (n := n) (k := k)) ⁻¹' {t} = {ω | tfRVFalseZero ω = t} by rfl,
      tfIdentMeasure_real_falseZero ha hb π, tfFalseZeroPMF_def]
    simp

/-- Under `tfIdentMeasure`, the true-zero count $N_2$ has binomial law
$\mathrm{Bin}(n - k, b)$ independently of the prior `π`. -/
theorem hasLaw_tfRVTrueZero :
    HasLaw (tfRVTrueZero (n := n) (k := k)) (binomial (n - k) ⟨b, hb⟩)
      (tfIdentMeasure a b ha hb π) where
  aemeasurable := (measurable_of_countable _).aemeasurable
  map_eq := by
    refine Measure.ext_of_singleton fun u ↦ ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton u),
      binomial_singleton, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      show (tfRVTrueZero (n := n) (k := k)) ⁻¹' {u} = {ω | tfRVTrueZero ω = u} by rfl,
      tfIdentMeasure_real_trueZero ha hb π, tfTrueZeroPMF_def]

private lemma indepFun_of_real_eq_mul {Ω β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β₁] [Countable β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [Countable β₂] [MeasurableSingletonClass β₂]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → β₁} {Y : Ω → β₂}
    (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ y z, μ.real {ω | X ω = y ∧ Y ω = z} = μ.real {ω | X ω = y} * μ.real {ω | Y ω = z}) :
    IndepFun X Y μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  refine Measure.ext_of_singleton fun ⟨y, z⟩ ↦ ?_
  have : IsFiniteMeasure (μ.map Y) := Measure.isFiniteMeasure_map μ Y
  have hlhs : (μ.map (fun ω ↦ (X ω, Y ω))) {(y, z)} =
      ENNReal.ofReal (μ.real {ω | X ω = y} * μ.real {ω | Y ω = z}) := by
    rw [Measure.map_apply (hX.prodMk hY) (measurableSet_singleton (y, z)),
      show (fun ω ↦ (X ω, Y ω)) ⁻¹' {(y, z)} = {ω | X ω = y ∧ Y ω = z} by ext; simp,
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, h y z]
  have hrhs : ((μ.map X).prod (μ.map Y)) {(y, z)} =
      ENNReal.ofReal (μ.real {ω | X ω = y} * μ.real {ω | Y ω = z}) := by
    rw [show ({(y, z)} : Set (β₁ × β₂)) = {y} ×ˢ {z} by ext; simp,
      Measure.prod_prod, Measure.map_apply hX (measurableSet_singleton y),
      Measure.map_apply hY (measurableSet_singleton z), ENNReal.ofReal_mul measureReal_nonneg,
      measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rfl
  exact hlhs.trans hrhs.symm

/-- Under `tfIdentMeasure`, the false-zero count $N_1$ and true-zero count $N_2$ are independent. -/
theorem indepFun_tfRVFalseZero_tfRVTrueZero :
    IndepFun (tfRVFalseZero (n := n) (k := k)) tfRVTrueZero (tfIdentMeasure a b ha hb π) :=
  indepFun_of_real_eq_mul (measurable_of_countable _) (measurable_of_countable _) fun t₁ t₂ ↦ by
    rw [tfIdentMeasure_real_falseZero_trueZero ha hb π,
      tfIdentMeasure_real_falseZero ha hb π, tfIdentMeasure_real_trueZero ha hb π]

/-- Under `tfIdentMeasure`, the pair $(N_1, N_2)$ is jointly independent of the allocation
$T = \mathrm{Prod.fst}$. -/
theorem indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst :
    IndepFun (fun ω : TFAllocation n k × TFSignal n ↦ (tfRVFalseZero ω, tfRVTrueZero ω))
      Prod.fst (tfIdentMeasure a b ha hb π) :=
  indepFun_of_real_eq_mul (measurable_of_countable _) measurable_fst fun ⟨t₁, t₂⟩ γ ↦ by
    rw [show {ω : TFAllocation n k × TFSignal n |
        (tfRVFalseZero ω, tfRVTrueZero ω) = (t₁, t₂) ∧ ω.1 = γ} =
        {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂ ∧ ω.1 = γ} by ext; simp [and_assoc],
      show {ω : TFAllocation n k × TFSignal n |
        (tfRVFalseZero ω, tfRVTrueZero ω) = (t₁, t₂)} =
        {ω | tfRVFalseZero ω = t₁ ∧ tfRVTrueZero ω = t₂} by ext; simp,
      tfIdentMeasure_real_falseZero_trueZero_fst ha hb π,
      tfIdentMeasure_real_falseZero_trueZero ha hb π, tfIdentMeasure_real_fst_eq]

/-- Under `tfIdentMeasure`, the false-zero count $N_1$ is independent of the allocation $T$. -/
theorem indepFun_tfRVFalseZero_fst :
    IndepFun (tfRVFalseZero (n := n) (k := k)) Prod.fst (tfIdentMeasure a b ha hb π) :=
  (indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst ha hb π).comp measurable_fst measurable_id

/-- Under `tfIdentMeasure`, the true-zero count $N_2$ is independent of the allocation $T$. -/
theorem indepFun_tfRVTrueZero_fst :
    IndepFun (tfRVTrueZero (n := n) (k := k)) Prod.fst (tfIdentMeasure a b ha hb π) :=
  (indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst ha hb π).comp measurable_snd measurable_id

/-- Under `tfIdentMeasure`, the total zero count $N$ is independent of the allocation $T$. -/
theorem indepFun_tfRVZeroCount_fst :
    IndepFun (tfRVZeroCount (n := n) (k := k)) Prod.fst (tfIdentMeasure a b ha hb π) := by
  have heq : (tfRVZeroCount (n := n) (k := k)) =
      (fun p : ℕ × ℕ ↦ p.1 + p.2) ∘ (fun ω ↦ (tfRVFalseZero ω, tfRVTrueZero ω)) :=
    funext fun ω ↦ tfRVZeroCount_eq_add ω
  rw [heq]
  exact (indepFun_pair_tfRVFalseZero_tfRVTrueZero_fst ha hb π).comp
    (measurable_of_countable _) measurable_id

end IdenticalTestingLaws

/-! ### 4. Partition $G(t, x)$ and Constant / Antitone Conditional Probabilities -/

/-- Outcome cell $G(t, x) = \{(\gamma, s) \in \Gamma_{n,k} \times \Sigma : M_1(\gamma, s) = t,\
M(s) = x\}$ of allocation-signal pairs with `x` total zeros and `t` false zeros. -/
def tfZeroCell (n k t x : ℕ) : Finset (TFAllocation n k × TFSignal n) :=
  Finset.univ.filter (fun ω ↦ tfFalseZeroCount ω.1.1 ω.2 = t ∧ tfZeroCount ω.2 = x)

theorem tfZeroCell_def (n k t x : ℕ) :
    tfZeroCell n k t x =
      Finset.univ.filter (fun ω ↦ tfFalseZeroCount ω.1.1 ω.2 = t ∧ tfZeroCount ω.2 = x) := by rfl

@[simp, grind =] theorem mem_tfZeroCell {n k t x : ℕ} {ω : TFAllocation n k × TFSignal n} :
    ω ∈ tfZeroCell n k t x ↔ tfFalseZeroCount ω.1.1 ω.2 = t ∧ tfZeroCount ω.2 = x :=
  Finset.mem_filter_univ ω

/-- Distinct index pairs `(t₁, x₁) ≠ (t₂, x₂)` yield disjoint cells `tfZeroCell`. -/
theorem disjoint_tfZeroCell {n k t₁ x₁ t₂ x₂ : ℕ} (hne : (t₁, x₁) ≠ (t₂, x₂)) :
    Disjoint (tfZeroCell n k t₁ x₁) (tfZeroCell n k t₂ x₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| Prod.ext
    ((mem_tfZeroCell.mp h₁).1.symm.trans (mem_tfZeroCell.mp h₂).1)
    ((mem_tfZeroCell.mp h₁).2.symm.trans (mem_tfZeroCell.mp h₂).2)

/-- The family of cells `tfZeroCell n k p.1 p.2` indexed by `p : ℕ × ℕ` is pairwise disjoint. -/
theorem pairwiseDisjoint_tfZeroCell (n k : ℕ) :
    (Set.univ : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ tfZeroCell n k p.1 p.2) :=
  fun _ _ _ _ hne ↦ disjoint_tfZeroCell hne

/-- The cells `tfZeroCell n k t x` over `x ∈ range (n + 1)` and
`t ∈ Icc ((k + x) - n) (min x k)` partition `TFAllocation n k × TFSignal n`. -/
theorem biUnion_tfZeroCell_eq_univ (n k : ℕ) :
    (Finset.range (n + 1)).biUnion
      (fun x ↦ (Finset.Icc ((k + x) - n) (min x k)).biUnion (fun t ↦ tfZeroCell n k t x)) =
      Finset.univ := by
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, mem_tfZeroCell,
    Finset.mem_univ, iff_true]
  exact ⟨tfZeroCount ω.2, Nat.lt_succ_of_le (tfZeroCount_le ω.2),
    tfFalseZeroCount ω.1.1 ω.2, tfFalseZeroCount_bounds ω.1 ω.2, rfl, rfl⟩

/-- Decomposition of any sum over `TFAllocation n k × TFSignal n` along the cell partition
`tfZeroCell n k t x`. -/
theorem sum_univ_eq_sum_tfZeroCell {β : Type*} [AddCommMonoid β] (n k : ℕ)
    (f : TFAllocation n k × TFSignal n → β) :
    ∑ ω : TFAllocation n k × TFSignal n, f ω =
      ∑ x ∈ Finset.range (n + 1), ∑ t ∈ Finset.Icc ((k + x) - n) (min x k),
        ∑ ω ∈ tfZeroCell n k t x, f ω := by
  rw [← biUnion_tfZeroCell_eq_univ n k, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦
      disjoint_tfZeroCell fun h ↦ hne (Prod.mk.inj h).1
  · intro x₁ _ x₂ _ hne
    simp only [Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
    exact fun _ _ _ _ ↦ disjoint_tfZeroCell fun h ↦ hne (Prod.mk.inj h).2

/-- Common conditional signal probability
$p(t, x) = a^{k - t} (1 - a)^t b^{x - t} (1 - b)^{(n + t) - (k + x)}$ on cell $G(t, x)$. -/
def tfIdentCondProb (n k : ℕ) (a b : ℝ) (t x : ℕ) : ℝ :=
  a ^ (k - t) * (1 - a) ^ t * b ^ (x - t) * (1 - b) ^ ((n + t) - (k + x))

theorem tfIdentCondProb_def (n k : ℕ) (a b : ℝ) (t x : ℕ) :
    tfIdentCondProb n k a b t x =
      a ^ (k - t) * (1 - a) ^ t * b ^ (x - t) * (1 - b) ^ ((n + t) - (k + x)) := by rfl

/-- `tfIdentCondProb n k a b t x` is nonnegative whenever `a, b ∈ [0, 1]`. -/
theorem tfIdentCondProb_nonneg (n k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (t x : ℕ) : 0 ≤ tfIdentCondProb n k a b t x :=
  mul_nonneg
    (mul_nonneg
      (mul_nonneg (pow_nonneg ha.1 _) (pow_nonneg (sub_nonneg.mpr ha.2) _))
      (pow_nonneg hb.1 _))
    (pow_nonneg (sub_nonneg.mpr hb.2) _)

/-- `tfIdentCondProb n k a b t x` is strictly positive whenever `0 < a < 1` and `0 < b < 1`. -/
theorem tfIdentCondProb_pos (n k : ℕ) {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (t x : ℕ) : 0 < tfIdentCondProb n k a b t x :=
  mul_pos
    (mul_pos
      (mul_pos (pow_pos ha.1 _) (pow_pos (sub_pos.mpr ha.2) _))
      (pow_pos hb.1 _))
    (pow_pos (sub_pos.mpr hb.2) _)

/-- `tfIdentCondProb n k a b t x` is strictly positive whenever `1 / 2 ≤ a < 1` and
`1 / 2 ≤ b < 1`. -/
theorem tfIdentCondProb_pos_of_half_le (n k : ℕ) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (t x : ℕ) : 0 < tfIdentCondProb n k a b t x :=
  tfIdentCondProb_pos n k ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ t x

/-- For every outcome `ω ∈ tfZeroCell n k t x`, the conditional signal probability
`tfCondSignalProb` under identical testing equals `tfIdentCondProb n k a b t x`. -/
theorem tfCondSignalProb_eq_tfIdentCondProb {n k t x : ℕ} {ω : TFAllocation n k × TFSignal n}
    (hω : ω ∈ tfZeroCell n k t x) (a b : ℝ) :
    tfCondSignalProb (Function.const (Fin n) a) (Function.const (Fin n) b) ω.1.1 ω.2 =
      tfIdentCondProb n k a b t x := by
  rcases mem_tfZeroCell.mp hω with ⟨hfalse, hzero⟩
  have htx : t ≤ x := hfalse ▸ hzero ▸ tfFalseZeroCount_le_tfZeroCount ω.1.1 ω.2
  have htrue : tfTrueZeroCount ω.1.1 ω.2 = x - t := by
    rw [tfTrueZeroCount_eq_sub, hfalse, hzero]
  rw [tfCondSignalProb_const_eq, hfalse, htrue, tfIdentCondProb_def,
    show n - k - (x - t) = (n + t) - (k + x) by omega]

private lemma tfIdentCondProb_step_factor {n k x t : ℕ} (hlo : (k + x) - n ≤ t)
    (hhi : t + 1 ≤ min x k) (a b : ℝ) :
    tfIdentCondProb n k a b t x =
      (a * b) * (a ^ (k - (t + 1)) * (1 - a) ^ t * b ^ (x - (t + 1)) *
        (1 - b) ^ ((n + t) - (k + x))) ∧
    tfIdentCondProb n k a b (t + 1) x =
      ((1 - a) * (1 - b)) * (a ^ (k - (t + 1)) * (1 - a) ^ t * b ^ (x - (t + 1)) *
        (1 - b) ^ ((n + t) - (k + x))) := by
  constructor
  · rw [tfIdentCondProb_def, show k - t = (k - (t + 1)) + 1 by omega,
      show x - t = (x - (t + 1)) + 1 by omega, pow_succ a, pow_succ b]
    ring
  · rw [tfIdentCondProb_def, show (n + (t + 1)) - (k + x) = ((n + t) - (k + x)) + 1 by omega,
      pow_succ (1 - a), pow_succ (1 - b)]
    ring

/-- Adjacent-step monotonicity `tfIdentCondProb n k a b (t + 1) x ≤ tfIdentCondProb n k a b t x`
on the feasible false-zero interval when `1 / 2 ≤ a, b ≤ 1`. -/
theorem tfIdentCondProb_succ_le {n k x t : ℕ} {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 1)
    (hb : 1 / 2 ≤ b ∧ b ≤ 1) (hlo : (k + x) - n ≤ t) (hhi : t + 1 ≤ min x k) :
    tfIdentCondProb n k a b (t + 1) x ≤ tfIdentCondProb n k a b t x := by
  rcases tfIdentCondProb_step_factor hlo hhi a b with ⟨ht, ht1⟩
  rw [ht, ht1]
  have hC : 0 ≤ a ^ (k - (t + 1)) * (1 - a) ^ t * b ^ (x - (t + 1)) *
      (1 - b) ^ ((n + t) - (k + x)) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (pow_nonneg (by linarith [ha.1]) _) (pow_nonneg (by linarith [ha.2]) _))
        (pow_nonneg (by linarith [hb.1]) _))
      (pow_nonneg (by linarith [hb.2]) _)
  have hab : (1 - a) * (1 - b) ≤ a * b :=
    mul_le_mul (by linarith [ha.1]) (by linarith [hb.1]) (by linarith [hb.2]) (by linarith [ha.1])
  exact mul_le_mul_of_nonneg_right hab hC

/-- For fixed `x`, `t ↦ tfIdentCondProb n k a b t x` is antitone on
`Set.Icc ((k + x) - n) (min x k)` whenever `1 / 2 ≤ a ≤ 1` and `1 / 2 ≤ b ≤ 1`. -/
theorem antitoneOn_tfIdentCondProb (n k x : ℕ) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 1)
    (hb : 1 / 2 ≤ b ∧ b ≤ 1) :
    AntitoneOn (fun t ↦ tfIdentCondProb n k a b t x) (Set.Icc ((k + x) - n) (min x k)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  revert ht₂
  induction t₂, hle using Nat.le_induction with
  | base => exact fun _ ↦ le_rfl
  | succ m hm ih =>
    intro ⟨_, hhi₂⟩
    exact (tfIdentCondProb_succ_le ha hb (ht₁.1.trans hm) hhi₂).trans
      (ih ⟨ht₁.1.trans hm, by omega⟩)

/-- Strict adjacent-step inequality
`tfIdentCondProb n k a b (t + 1) x < tfIdentCondProb n k a b t x` when `1 / 2 ≤ a, b < 1` and at
least one of `a, b` differs from `1 / 2`. -/
theorem tfIdentCondProb_succ_lt {n k x t : ℕ} {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2)
    (hlo : (k + x) - n ≤ t) (hhi : t + 1 ≤ min x k) :
    tfIdentCondProb n k a b (t + 1) x < tfIdentCondProb n k a b t x := by
  rcases tfIdentCondProb_step_factor hlo hhi a b with ⟨ht, ht1⟩
  rw [ht, ht1]
  have hC : 0 < a ^ (k - (t + 1)) * (1 - a) ^ t * b ^ (x - (t + 1)) *
      (1 - b) ^ ((n + t) - (k + x)) :=
    mul_pos
      (mul_pos
        (mul_pos (pow_pos (by linarith [ha.1]) _) (pow_pos (by linarith [ha.2]) _))
        (pow_pos (by linarith [hb.1]) _))
      (pow_pos (by linarith [hb.2]) _)
  have hab : (1 - a) * (1 - b) < a * b := by
    rcases hne with ha' | hb'
    · have hal : 1 - a < a := by linarith [lt_of_le_of_ne ha.1 ha'.symm]
      nlinarith [hal, hb.1, hb.2]
    · have hbl : 1 - b < b := by linarith [lt_of_le_of_ne hb.1 hb'.symm]
      nlinarith [hbl, ha.1, ha.2]
  exact mul_lt_mul_of_pos_right hab hC

/-- For fixed `x`, `t ↦ tfIdentCondProb n k a b t x` is strictly antitone on
`Set.Icc ((k + x) - n) (min x k)` whenever `1 / 2 ≤ a < 1`, `1 / 2 ≤ b < 1`, and
`a ≠ 1 / 2 ∨ b ≠ 1 / 2`. -/
theorem strictAntiOn_tfIdentCondProb (n k x : ℕ) {a b : ℝ} (ha : 1 / 2 ≤ a ∧ a < 1)
    (hb : 1 / 2 ≤ b ∧ b < 1) (hne : a ≠ 1 / 2 ∨ b ≠ 1 / 2) :
    StrictAntiOn (fun t ↦ tfIdentCondProb n k a b t x) (Set.Icc ((k + x) - n) (min x k)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hle : t₁ + 1 ≤ t₂ := hlt
  revert ht₂
  induction t₂, hle using Nat.le_induction with
  | base =>
    intro ⟨_, hhi₂⟩
    exact tfIdentCondProb_succ_lt ha hb hne ht₁.1 hhi₂
  | succ m hm ih =>
    intro ⟨_, hhi₂⟩
    exact (tfIdentCondProb_succ_lt ha hb hne (by linarith [ht₁.1, hm]) hhi₂).trans
      (ih hm ⟨by linarith [ht₁.1, hm], by omega⟩)

/-- Fixed-allocation fiber size: for `γ : TFAllocation n k` and `t ≤ x`, the number of signals
`s : TFSignal n` with `tfFalseZeroCount γ.1 s = t` and `tfZeroCount s = x` is
`k.choose t * (n - k).choose (x - t)`. -/
theorem card_filter_tfFalseZeroCount_and_tfZeroCount {n k t x : ℕ} (γ : TFAllocation n k)
    (htx : t ≤ x) :
    (Finset.univ.filter (fun s : TFSignal n ↦
      tfFalseZeroCount γ.1 s = t ∧ tfZeroCount s = x)).card =
      k.choose t * (n - k).choose (x - t) := by
  have hfilt : Finset.univ.filter (fun s : TFSignal n ↦
      tfFalseZeroCount γ.1 s = t ∧ tfZeroCount s = x) =
      Finset.univ.filter (fun s : TFSignal n ↦
        tfFalseZeroCount γ.1 s = t ∧ tfTrueZeroCount γ.1 s = x - t) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tfZeroCount_eq_add γ.1 s]
    omega
  rw [hfilt, card_filter_tfFalseZeroCount_and_tfTrueZeroCount]

/-- Fixed-signal fiber size: for `s : TFSignal n` with `tfZeroCount s = x` and `t ≤ k`, the number
of allocations `γ : TFAllocation n k` with `tfFalseZeroCount γ.1 s = t` is
`x.choose t * (n - x).choose (k - t)`. -/
theorem card_filter_tfFalseZeroCount_of_tfZeroCount {n k t x : ℕ} {s : TFSignal n}
    (hs : tfZeroCount s = x) (htk : t ≤ k) :
    (Finset.univ.filter (fun γ : TFAllocation n k ↦ tfFalseZeroCount γ.1 s = t)).card =
      x.choose t * (n - x).choose (k - t) := by
  let Z : Finset (Fin n) := Finset.univ.filter (fun i ↦ s i = 0)
  have hZc : Zᶜ = Finset.univ.filter (fun i ↦ s i = 1) := by
    ext i; rcases fin_two_eq_zero_or_one (s i) <;> simp [Z, *]
  have hZcard : Z.card = x := (tfZeroCount_eq_card_filter_zero s).symm.trans hs
  have hZccard : Zᶜ.card = n - x := by
    rw [hZc, card_filter_one_eq_sub_tfZeroCount, hs]
  refine (Finset.card_bij (t := Finset.univ.filter (fun B : Finset (Fin n) ↦
      (B ∩ Z).card = t ∧ (B ∩ Zᶜ).card = k - t))
    (fun γ _ ↦ (tfAllocationEquivPowersetCard n k γ).1)
    (fun γ hγ ↦ ?_)
    (fun _ _ _ _ h ↦ (tfAllocationEquivPowersetCard n k).injective (Subtype.ext h))
    (fun B hB ↦ ?_)).trans ?_
  · have hBcard : ((tfAllocationEquivPowersetCard n k γ).1).card = k :=
      (tfAllocationEquivPowersetCard n k γ).2
    have hinter : ((tfAllocationEquivPowersetCard n k γ).1 ∩ Z).card = t := by
      rw [coe_tfAllocationEquivPowersetCard_apply,
        show Finset.univ.filter (fun j ↦ γ.1 j = 1) ∩ Z =
          Finset.univ.filter (fun j ↦ γ.1 j = 1 ∧ s j = 0) by ext j; simp [Z]]
      exact (tfFalseZeroCount_eq_card_filter γ.1 s).symm.trans (Finset.mem_filter.mp hγ).2
    have hadd := Finset.card_inter_add_card_sdiff (tfAllocationEquivPowersetCard n k γ).1 Z
    rw [Finset.sdiff_eq_inter_compl] at hadd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinter, by omega⟩
  · rcases (Finset.mem_filter.mp hB).2 with ⟨h₁, h₂⟩
    have hadd := Finset.card_inter_add_card_sdiff B Z
    rw [Finset.sdiff_eq_inter_compl] at hadd
    have hBk : B.card = k := by omega
    let γ : TFAllocation n k := (tfAllocationEquivPowersetCard n k).symm ⟨B, hBk⟩
    refine ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [tfFalseZeroCount_eq_card_filter,
        show Finset.univ.filter (fun i ↦ γ.1 i = 1 ∧ s i = 0) = B ∩ Z by
          ext i; simp [γ, Z]]
      exact h₁
    · simp [γ]
  · rw [card_filter_inter_compl_eq Z t (k - t), hZcard, hZccard]

/-- Allocation-first cardinality formula
$|G(t, x)| = \binom{n}{k} \binom{k}{t} \binom{n - k}{x - t}$ for `t ≤ x`. -/
theorem card_tfZeroCell_eq_choose_alloc {n k t x : ℕ} (htx : t ≤ x) :
    (tfZeroCell n k t x).card = n.choose k * k.choose t * (n - k).choose (x - t) := by
  rw [tfZeroCell_def, Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ γ : TFAllocation n k,
      (∑ s : TFSignal n, if tfFalseZeroCount γ.1 s = t ∧ tfZeroCount s = x then 1 else 0) =
        k.choose t * (n - k).choose (x - t) := fun γ ↦ by
    rw [← Finset.card_filter, card_filter_tfFalseZeroCount_and_tfZeroCount γ htx]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_tfAllocation, smul_eq_mul, mul_assoc]

/-- Signal-first cardinality formula
$|G(t, x)| = \binom{n}{x} \binom{x}{t} \binom{n - x}{k - t}$ for `t ≤ k`. -/
theorem card_tfZeroCell_eq_choose_signal {n k t x : ℕ} (htk : t ≤ k) :
    (tfZeroCell n k t x).card = n.choose x * x.choose t * (n - x).choose (k - t) := by
  rw [tfZeroCell_def, Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ s : TFSignal n,
      (∑ γ : TFAllocation n k, if tfFalseZeroCount γ.1 s = t ∧ tfZeroCount s = x then 1 else 0) =
        if tfZeroCount s = x then x.choose t * (n - x).choose (k - t) else 0 := fun s ↦ by
    by_cases hs : tfZeroCount s = x
    · simp only [hs, and_true, ↓reduceIte, ← Finset.card_filter]
      exact card_filter_tfFalseZeroCount_of_tfZeroCount hs htk
    · simp [hs]
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, card_filter_tfZeroCount_eq,
    smul_eq_mul, mul_assoc]

/-- Every feasible cell `tfZeroCell n k t x` (`(k + x) - n ≤ t ≤ min x k`) is nonempty. -/
theorem card_tfZeroCell_pos {n k t x : ℕ} (ht : (k + x) - n ≤ t ∧ t ≤ min x k) :
    0 < (tfZeroCell n k t x).card := by
  have htx : t ≤ x := ht.2.trans (Nat.min_le_left x k)
  rw [card_tfZeroCell_eq_choose_alloc htx]
  exact mul_pos (mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    (Nat.choose_pos (by omega))

/-- Product identity $p(t, x) |G(t, x)| = \binom{n}{k} s(t, x)$ for `t ≤ x`. -/
theorem tfIdentCondProb_mul_card_tfZeroCell {n k t x : ℕ} (htx : t ≤ x) (a b : ℝ) :
    tfIdentCondProb n k a b t x * ((tfZeroCell n k t x).card : ℝ) =
      (n.choose k : ℝ) * tfJointZeroPMF n k a b t x := by
  rw [card_tfZeroCell_eq_choose_alloc htx, Nat.cast_mul, Nat.cast_mul, tfIdentCondProb_def,
    tfJointZeroPMF_eq_choose_mul htx]
  ring

/-- Ratio identity $p(t, x) = s(t, x) / \left(\binom{k}{t} \binom{n - k}{x - t}\right)$ on the
feasible false-zero interval `(k + x) - n ≤ t ≤ min x k`. -/
theorem tfIdentCondProb_eq_tfJointZeroPMF_div {n k t x : ℕ}
    (ht : (k + x) - n ≤ t ∧ t ≤ min x k) (a b : ℝ) :
    tfIdentCondProb n k a b t x =
      tfJointZeroPMF n k a b t x / ((k.choose t : ℝ) * ((n - k).choose (x - t) : ℝ)) := by
  have htx : t ≤ x := ht.2.trans (Nat.min_le_left x k)
  have hden : (k.choose t : ℝ) * ((n - k).choose (x - t) : ℝ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  rw [eq_div_iff hden, tfIdentCondProb_def, tfJointZeroPMF_eq_choose_mul htx]
  ring

end Papers.arxiv_2608_29390
