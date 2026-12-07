module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# General Test and Find Model: Carriers, Probabilities, and Optimal Strategy

This module formalizes the foundational objects and theorems of the general Test and Find (TF)
problem with $n$ distinct boxes (sites), $k$ allocated objects (at most one per box), imperfect
independent site tests with sensitivities $a_i$ and specificities $b_i$, tag rewards $c_i$, tag
penalties $d_i$, and tag budget $m$.

## Main declarations

* Carriers & uniform prior: `Papers.arxiv_2608_29390.fin_two_val_le_one`,
  `Papers.arxiv_2608_29390.fin_two_val_eq_zero_iff`,
  `Papers.arxiv_2608_29390.toReal_pmf_nonneg`, `Papers.arxiv_2608_29390.TFSignal`,
  `Papers.arxiv_2608_29390.TFAllocation`, `Papers.arxiv_2608_29390.tfSignalRemove`,
  `Papers.arxiv_2608_29390.card_tfSignal`, `Papers.arxiv_2608_29390.card_tfAllocation`,
  `Papers.arxiv_2608_29390.tfUniformPrior`.
* Probabilities & measure: `Papers.arxiv_2608_29390.tfSiteProb`,
  `Papers.arxiv_2608_29390.tfCondSignalProb`, `Papers.arxiv_2608_29390.tfJointProb`,
  `Papers.arxiv_2608_29390.tfMarginalProb`, `Papers.arxiv_2608_29390.tfPosteriorProb`,
  `Papers.arxiv_2608_29390.tfEmptyBoxProb`, `Papers.arxiv_2608_29390.sum_tfEmptyBoxProb_eq_sub`,
  `Papers.arxiv_2608_29390.tfMeasure`,
  `Papers.arxiv_2608_29390.tfMeasure_cond_signal_eq_prod`,
  `Papers.arxiv_2608_29390.tfMeasure_cond_remove_and_coord_eq_mul`.
* Rewards & optimal strategy: `Papers.arxiv_2608_29390.tfTagPayoff`,
  `Papers.arxiv_2608_29390.tfStrategyExpectedReward`,
  `Papers.arxiv_2608_29390.tfRandStrategyExpectedReward`,
  `Papers.arxiv_2608_29390.tfSiteReward`, `Papers.arxiv_2608_29390.IsTopPositiveSubset`,
  `Papers.arxiv_2608_29390.topPositiveSubset`, `Papers.arxiv_2608_29390.IsAlgorithmOneStrategy`,
  `Papers.arxiv_2608_29390.algorithmOneStrategy`, `Papers.arxiv_2608_29390.tfOptimalReward`,
  `Papers.arxiv_2608_29390.tfStrategyExpectedReward_le_of_isAlgorithmOneStrategy`,
  `Papers.arxiv_2608_29390.tfRandStrategyExpectedReward_le_tfOptimalReward`.

## Source correspondence

Formalizes Sections 1–2 (lines 98–215) of `arXiv:2608.29390v1`: Lemma 1 (Eq. (1)),
Proposition 1 (Eqs. (2)–(7)), site and optimal rewards (Eqs. (8)–(9)),
Algorithm 1, and Theorem 1.

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

/-! ### 1. Finite Helpers, Carriers, Cardinalities, and Uniform Prior -/

/-- Every element of `Fin 2` is either `0` or `1`. -/
theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- The natural-number value of any `x : Fin 2` is at most `1`. -/
theorem fin_two_val_le_one (x : Fin 2) : (x : ℕ) ≤ 1 := Nat.lt_succ_iff.mp x.isLt

/-- The natural-number value of `x : Fin 2` equals `0` if and only if `x = 0`. -/
theorem fin_two_val_eq_zero_iff (x : Fin 2) : (x : ℕ) = 0 ↔ x = 0 := Fin.val_eq_zero_iff

/-- The natural-number value of `x : Fin 2` equals `1` if and only if `x = 1`. -/
@[simp, grind =] theorem fin_two_val_eq_one_iff (x : Fin 2) : (x : ℕ) = 1 ↔ x = 1 := by
  fin_cases x <;> simp

/-- Every probability mass assigned by a `PMF` has nonnegative `.toReal` value. -/
theorem toReal_pmf_nonneg {α : Type*} (p : PMF α) (x : α) : 0 ≤ (p x).toReal :=
  ENNReal.toReal_nonneg

/-- On a finite type, the real probability masses `(p x).toReal` of a `PMF` sum to `1`. -/
@[simp] theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ x : α, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x),
    (hasSum_fintype p).unique p.hasSum_coe_one, ENNReal.toReal_one]

/-- Binary test-signal vector $s = (s_1, \dots, s_n) \in \{0, 1\}^n$ across $n$ boxes. -/
abbrev TFSignal (n : ℕ) : Type := Fin n → Fin 2

/-- The signal space `TFSignal n` has cardinality $2^n$. -/
theorem card_tfSignal (n : ℕ) : Fintype.card (TFSignal n) = 2 ^ n := by simp [TFSignal]

/-- Signal vector $s_{-i}$ obtained by removing the $i$-th coordinate of `s : TFSignal n`. -/
def tfSignalRemove {n : ℕ} (i : Fin n) (s : TFSignal n) : {j : Fin n // j ≠ i} → Fin 2 :=
  fun j ↦ s j.1

theorem tfSignalRemove_def {n : ℕ} (i : Fin n) (s : TFSignal n) :
    tfSignalRemove i s = fun j ↦ s j.1 := by rfl

@[simp, grind =] theorem tfSignalRemove_apply {n : ℕ} (i : Fin n) (s : TFSignal n)
    (j : {j : Fin n // j ≠ i}) : tfSignalRemove i s j = s j.1 := by rfl

/-- Two signals in `TFSignal n` agree if and only if they agree outside `i` and at `i`. -/
@[simp] theorem tfSignalRemove_and_apply_eq_iff {n : ℕ} (i : Fin n) (s s' : TFSignal n) :
    tfSignalRemove i s = tfSignalRemove i s' ∧ s i = s' i ↔ s = s' := by
  refine ⟨fun ⟨hrem, hi⟩ ↦ funext fun j ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  exact if hj : j = i then hj ▸ hi else congrFun hrem ⟨j, hj⟩

/-- Allocation space $\Gamma_{n,k}$ of binary vectors placing $k$ objects into $n$ boxes. -/
abbrev TFAllocation (n k : ℕ) : Type := {γ : Fin n → Fin 2 // ∑ j : Fin n, (γ j : ℕ) = k}

/-- For any `γ : TFAllocation n k`, exactly `k` coordinates equal `1`. -/
theorem card_filter_eq_one_tfAllocation {n k : ℕ} (γ : TFAllocation n k) :
    (Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 1)).card = k := by
  rcases γ with ⟨γ, rfl⟩; rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by rcases fin_two_eq_zero_or_one (γ j) <;> simp [*]

/-- Canonical equivalence between `TFAllocation n k` and $k$-element subsets of `Fin n`. -/
def tfAllocationEquivPowersetCard (n k : ℕ) :
    TFAllocation n k ≃ {A : Finset (Fin n) // A.card = k} where
  toFun γ := ⟨Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 1), card_filter_eq_one_tfAllocation γ⟩
  invFun A := ⟨fun j ↦ if j ∈ A.1 then 1 else 0, by
    simp_rw [apply_ite Fin.val]
    rw [show (1 : Fin 2).val = 1 from rfl, show (0 : Fin 2).val = 0 from rfl,
      ← Finset.card_filter, show Finset.univ.filter (· ∈ A.1) = A.1 by ext; simp, A.2]⟩
  left_inv γ := Subtype.ext <| funext fun j ↦ by rcases fin_two_eq_zero_or_one (γ.1 j) <;> simp [*]
  right_inv A := Subtype.ext <| by ext j; simp

@[simp, grind =] theorem coe_tfAllocationEquivPowersetCard_apply (n k : ℕ) (γ : TFAllocation n k) :
    (tfAllocationEquivPowersetCard n k γ : Finset (Fin n)) =
      Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 1) := by rfl

@[simp, grind =] theorem tfAllocationEquivPowersetCard_symm_apply_coe (n k : ℕ)
    (A : {A : Finset (Fin n) // A.card = k}) (j : Fin n) :
    ((tfAllocationEquivPowersetCard n k).symm A).1 j = if j ∈ A.1 then 1 else 0 := by rfl

/-- The allocation space `TFAllocation n k` has cardinality $\binom{n}{k}$. -/
theorem card_tfAllocation (n k : ℕ) : Fintype.card (TFAllocation n k) = n.choose k := by
  rw [Fintype.card_congr (tfAllocationEquivPowersetCard n k)]
  let e : {A : Finset (Fin n) // A.card = k} ≃ (Finset.univ : Finset (Fin n)).powersetCard k :=
    { toFun := fun A ↦ ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
      invFun := fun B ↦ ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- `TFAllocation n k` is nonempty if and only if $k \le n$. -/
theorem nonempty_tfAllocation_iff {n k : ℕ} : Nonempty (TFAllocation n k) ↔ k ≤ n := by
  rw [← Fintype.card_pos_iff, card_tfAllocation]
  exact ⟨fun h ↦ le_of_not_gt fun hkn ↦ by simp [Nat.choose_eq_zero_of_lt hkn] at h, Nat.choose_pos⟩

/-- The existence of an allocation `γ : TFAllocation n k` implies $k \le n$. -/
theorem le_of_tfAllocation {n k : ℕ} (γ : TFAllocation n k) : k ≤ n :=
  nonempty_tfAllocation_iff.mp ⟨γ⟩

/-- For any `γ : TFAllocation n k`, exactly `n - k` coordinates equal `0`. -/
theorem card_filter_eq_zero_tfAllocation {n k : ℕ} (γ : TFAllocation n k) :
    (Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 0)).card = n - k := by
  have hnot : Finset.univ.filter (fun j : Fin n ↦ ¬ γ.1 j = 0) =
      Finset.univ.filter (fun j : Fin n ↦ γ.1 j = 1) := by
    ext j; rcases fin_two_eq_zero_or_one (γ.1 j) with h | h <;> simp [h]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j ↦ γ.1 j = 0)
  rw [hnot, card_filter_eq_one_tfAllocation, Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- Uniform prior $\pi_*$ on `TFAllocation n k` ($k \le n$) with mass $1 / \binom{n}{k}$. -/
noncomputable def tfUniformPrior (n k : ℕ) (hk : k ≤ n) : PMF (TFAllocation n k) :=
  PMF.ofFintype (fun _ ↦ (n.choose k : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, card_tfAllocation, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
      (ENNReal.natCast_ne_top _))

/-- Defining formula for `tfUniformPrior`. -/
theorem tfUniformPrior_def (n k : ℕ) (hk : k ≤ n) :
    tfUniformPrior n k hk = PMF.ofFintype (fun _ ↦ (n.choose k : ℝ≥0∞)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, card_tfAllocation, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
        (ENNReal.natCast_ne_top _)) := by rfl

/-- Pointwise evaluation of `tfUniformPrior` in `ℝ≥0∞`. -/
theorem tfUniformPrior_apply (n k : ℕ) (hk : k ≤ n) (γ : TFAllocation n k) :
    tfUniformPrior n k hk γ = (n.choose k : ℝ≥0∞)⁻¹ := by rfl

/-- Real mass of `tfUniformPrior` at any allocation `γ : TFAllocation n k`. -/
@[simp, grind =]
theorem toReal_tfUniformPrior (n k : ℕ) (hk : k ≤ n) (γ : TFAllocation n k) :
    (tfUniformPrior n k hk γ).toReal = 1 / (n.choose k : ℝ) := by
  rw [tfUniformPrior_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-! ### 2. Channel, Joint, Marginal, Posterior, and Empty-Box Probabilities -/

/-- Single-site channel probability of observing `si` in box `i` given `γi`, `a i`, and `b i`. -/
def tfSiteProb {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (γi si : Fin 2) : ℝ :=
  if γi = 1 then a i ^ (si : ℕ) * (1 - a i) ^ (1 - (si : ℕ))
  else b i ^ (1 - (si : ℕ)) * (1 - b i) ^ (si : ℕ)

theorem tfSiteProb_def {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (γi si : Fin 2) :
    tfSiteProb a b i γi si =
      if γi = 1 then a i ^ (si : ℕ) * (1 - a i) ^ (1 - (si : ℕ))
      else b i ^ (1 - (si : ℕ)) * (1 - b i) ^ (si : ℕ) := by rfl

@[simp, grind =] theorem tfSiteProb_one_one {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    tfSiteProb a b i 1 1 = a i := by simp [tfSiteProb]

@[simp, grind =] theorem tfSiteProb_one_zero {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    tfSiteProb a b i 1 0 = 1 - a i := by simp [tfSiteProb]

@[simp, grind =] theorem tfSiteProb_zero_zero {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    tfSiteProb a b i 0 0 = b i := by simp [tfSiteProb]

@[simp, grind =] theorem tfSiteProb_zero_one {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    tfSiteProb a b i 0 1 = 1 - b i := by simp [tfSiteProb]

/-- Bernoulli power formula for `tfSiteProb` when box `i` contains an object (`γi = 1`). -/
theorem tfSiteProb_one {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (si : Fin 2) :
    tfSiteProb a b i 1 si = a i ^ (si : ℕ) * (1 - a i) ^ (1 - (si : ℕ)) := by simp [tfSiteProb_def]

/-- Bernoulli power formula for `tfSiteProb` when box `i` is empty (`γi = 0`). -/
theorem tfSiteProb_zero {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (si : Fin 2) :
    tfSiteProb a b i 0 si = b i ^ (1 - (si : ℕ)) * (1 - b i) ^ (si : ℕ) := by simp [tfSiteProb_def]

/-- For every site `i` and occupancy `γi`, the two signal outcomes `0` and `1` sum to `1`. -/
@[simp, grind =] theorem tfSiteProb_add_tfSiteProb_eq_one {n : ℕ} (a b : Fin n → ℝ) (i : Fin n)
    (γi : Fin 2) : tfSiteProb a b i γi 0 + tfSiteProb a b i γi 1 = 1 := by fin_cases γi <;> simp

/-- Finite sum over `si : Fin 2` of `tfSiteProb` equals `1`. -/
theorem sum_tfSiteProb_eq_one {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (γi : Fin 2) :
    ∑ si : Fin 2, tfSiteProb a b i γi si = 1 := by
  rw [Fin.sum_univ_two, tfSiteProb_add_tfSiteProb_eq_one]

/-- `tfSiteProb` is nonnegative whenever `a i, b i ∈ [0, 1]`. -/
theorem tfSiteProb_nonneg {n : ℕ} {a b : Fin n → ℝ} {i : Fin n} (ha : a i ∈ Set.Icc 0 1)
    (hb : b i ∈ Set.Icc 0 1) (γi si : Fin 2) : 0 ≤ tfSiteProb a b i γi si := by
  rcases ha with ⟨_, _⟩; rcases hb with ⟨_, _⟩; fin_cases γi <;> fin_cases si <;> simp <;> linarith

/-- `tfSiteProb` is strictly positive whenever `a i, b i ∈ (0, 1)`. -/
theorem tfSiteProb_pos {n : ℕ} {a b : Fin n → ℝ} {i : Fin n} (ha : a i ∈ Set.Ioo 0 1)
    (hb : b i ∈ Set.Ioo 0 1) (γi si : Fin 2) : 0 < tfSiteProb a b i γi si := by
  rcases ha with ⟨_, _⟩; rcases hb with ⟨_, _⟩; fin_cases γi <;> fin_cases si <;> simp <;> linarith

/-- `tfSiteProb` is strictly positive whenever $1/2 \le a_i < 1$ and $1/2 \le b_i < 1$. -/
theorem tfSiteProb_pos_of_half_le {n : ℕ} {a b : Fin n → ℝ} {i : Fin n}
    (ha : 1 / 2 ≤ a i ∧ a i < 1) (hb : 1 / 2 ≤ b i ∧ b i < 1) (γi si : Fin 2) :
    0 < tfSiteProb a b i γi si :=
  tfSiteProb_pos ⟨by linarith [ha.1], ha.2⟩ ⟨by linarith [hb.1], hb.2⟩ γi si

/-- Conditional signal probability $p(s \mid \gamma) = \prod_{i=1}^n p(s_i \mid \gamma_i)$. -/
def tfCondSignalProb {n : ℕ} (a b : Fin n → ℝ) (γ : Fin n → Fin 2) (s : TFSignal n) : ℝ :=
  ∏ i : Fin n, tfSiteProb a b i (γ i) (s i)

/-- Defining equation for `tfCondSignalProb`. -/
theorem tfCondSignalProb_def {n : ℕ} (a b : Fin n → ℝ) (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfCondSignalProb a b γ s = ∏ i : Fin n, tfSiteProb a b i (γ i) (s i) := by rfl

/-- Decomposition of $p(s \mid \gamma)$ into products over occupied and empty boxes. -/
theorem tfCondSignalProb_eq_prod_ones_mul_prod_zeros {n : ℕ} (a b : Fin n → ℝ)
    (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfCondSignalProb a b γ s =
      (∏ i ∈ Finset.univ.filter (fun i ↦ γ i = 1),
        a i ^ (s i : ℕ) * (1 - a i) ^ (1 - (s i : ℕ))) *
      (∏ i ∈ Finset.univ.filter (fun i ↦ γ i = 0),
        b i ^ (1 - (s i : ℕ)) * (1 - b i) ^ (s i : ℕ)) := by
  rw [tfCondSignalProb_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ γ i = 1)]
  refine congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2, tfSiteProb_one]) ?_
  rw [show Finset.univ.filter (fun i : Fin n ↦ ¬ γ i = 1) =
    Finset.univ.filter (fun i ↦ γ i = 0) by ext i; rcases fin_two_eq_zero_or_one (γ i) <;> simp [*]]
  exact Finset.prod_congr rfl fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2, tfSiteProb_zero]

/-- Conditional signal probabilities `tfCondSignalProb a b γ s` sum to `1` over `s : TFSignal n`. -/
@[simp]
theorem sum_tfCondSignalProb_eq_one {n : ℕ} (a b : Fin n → ℝ) (γ : Fin n → Fin 2) :
    ∑ s : TFSignal n, tfCondSignalProb a b γ s = 1 := by
  simp_rw [tfCondSignalProb_def]; rw [← Fintype.prod_sum]; simp

/-- `tfCondSignalProb` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfCondSignalProb_nonneg {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (γ : Fin n → Fin 2) (s : TFSignal n) :
    0 ≤ tfCondSignalProb a b γ s :=
  Finset.prod_nonneg fun i _ ↦ tfSiteProb_nonneg (ha i) (hb i) (γ i) (s i)

/-- `tfCondSignalProb` is strictly positive when all site parameters lie in $(0, 1)$. -/
theorem tfCondSignalProb_pos {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hb : ∀ i, 0 < b i ∧ b i < 1) (γ : Fin n → Fin 2) (s : TFSignal n) :
    0 < tfCondSignalProb a b γ s :=
  Finset.prod_pos fun i _ ↦ tfSiteProb_pos (ha i) (hb i) (γ i) (s i)

/-- `tfCondSignalProb` is strictly positive when $1/2 \le a_i, b_i < 1$ for all sites `i`. -/
theorem tfCondSignalProb_pos_of_half_le {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 1 / 2 ≤ a i ∧ a i < 1)
    (hb : ∀ i, 1 / 2 ≤ b i ∧ b i < 1) (γ : Fin n → Fin 2) (s : TFSignal n) :
    0 < tfCondSignalProb a b γ s :=
  Finset.prod_pos fun i _ ↦ tfSiteProb_pos_of_half_le (ha i) (hb i) (γ i) (s i)

section PriorProbabilities

variable {n k : ℕ}

/-- Joint probability $p(\gamma, s \mid \pi) = \pi(\gamma) p(s \mid \gamma)$ under prior `π`. -/
noncomputable def tfJointProb (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (γ : TFAllocation n k) (s : TFSignal n) : ℝ :=
  (π γ).toReal * tfCondSignalProb a b γ.1 s

/-- Defining equation for `tfJointProb`. -/
theorem tfJointProb_def (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (γ : TFAllocation n k) (s : TFSignal n) :
    tfJointProb a b π γ s = (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

@[simp, grind =] theorem tfJointProb_apply (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (γ : TFAllocation n k) (s : TFSignal n) :
    tfJointProb a b π γ s = (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

/-- `tfJointProb` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfJointProb_nonneg {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (γ : TFAllocation n k)
    (s : TFSignal n) : 0 ≤ tfJointProb a b π γ s :=
  mul_nonneg (toReal_pmf_nonneg π γ) (tfCondSignalProb_nonneg ha hb γ.1 s)

/-- Marginal probability $p(s \mid \pi) = \sum_{\gamma \in \Gamma_{n,k}} p(\gamma, s \mid \pi)$. -/
noncomputable def tfMarginalProb (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    ℝ := ∑ γ : TFAllocation n k, tfJointProb a b π γ s

theorem tfMarginalProb_def (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    tfMarginalProb a b π s = ∑ γ : TFAllocation n k, tfJointProb a b π γ s := by rfl

/-- Expansion of `tfMarginalProb` as $\sum_{\gamma} \pi(\gamma) p(s \mid \gamma)$. -/
theorem tfMarginalProb_eq_sum_mul (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    tfMarginalProb a b π s = ∑ γ : TFAllocation n k, (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rfl

/-- Marginal signal probabilities sum to `1` across all signals `s : TFSignal n`. -/
@[simp] theorem sum_tfMarginalProb_eq_one (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) :
    ∑ s : TFSignal n, tfMarginalProb a b π s = 1 := by
  simp_rw [tfMarginalProb_eq_sum_mul]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_tfCondSignalProb_eq_one, mul_one, sum_toReal_pmf]

/-- `tfMarginalProb` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfMarginalProb_nonneg {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    0 ≤ tfMarginalProb a b π s :=
  Finset.sum_nonneg fun γ _ ↦ tfJointProb_nonneg ha hb π γ s

/-- When `tfMarginalProb a b π s = 0` and $a_i, b_i \in [0, 1]$, every joint probability term
`(π γ).toReal * tfCondSignalProb a b γ.1 s` at `s` vanishes. -/
theorem mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero {a b : Fin n → ℝ}
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) {π : PMF (TFAllocation n k)}
    {s : TFSignal n} (hs : tfMarginalProb a b π s = 0) (γ : TFAllocation n k) :
    (π γ).toReal * tfCondSignalProb a b γ.1 s = 0 := by
  rw [tfMarginalProb_eq_sum_mul, Finset.sum_eq_zero_iff_of_nonneg
    (fun γ' _ ↦ mul_nonneg (toReal_pmf_nonneg π γ') (tfCondSignalProb_nonneg ha hb γ'.1 s))] at hs
  exact hs γ (Finset.mem_univ γ)

/-- `tfMarginalProb` is strictly positive whenever $0 < a_i, b_i < 1$ for all `i`. -/
theorem tfMarginalProb_pos_of_pos {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    (hb : ∀ i, 0 < b i ∧ b i < 1) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    0 < tfMarginalProb a b π s := by
  obtain ⟨γ₀, hγ₀⟩ := π.support_nonempty
  exact lt_of_lt_of_le
    (mul_pos (ENNReal.toReal_pos hγ₀ (π.apply_ne_top γ₀)) (tfCondSignalProb_pos ha hb γ₀.1 s))
    (Finset.single_le_sum (fun γ _ ↦ tfJointProb_nonneg (fun i ↦ ⟨(ha i).1.le, (ha i).2.le⟩)
      (fun i ↦ ⟨(hb i).1.le, (hb i).2.le⟩) π γ s) (Finset.mem_univ γ₀))

/-- `tfMarginalProb` is strictly positive whenever $1/2 \le a_i, b_i < 1$ for all sites `i`. -/
theorem tfMarginalProb_pos {a b : Fin n → ℝ} (ha : ∀ i, 1 / 2 ≤ a i ∧ a i < 1)
    (hb : ∀ i, 1 / 2 ≤ b i ∧ b i < 1) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    0 < tfMarginalProb a b π s :=
  tfMarginalProb_pos_of_pos (fun i ↦ ⟨by linarith [(ha i).1], (ha i).2⟩)
    (fun i ↦ ⟨by linarith [(hb i).1], (hb i).2⟩) π s

/-- Posterior probability $\theta(\gamma \mid s, \pi) = p(\gamma, s \mid \pi) / p(s \mid \pi)$. -/
noncomputable def tfPosteriorProb (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (γ : TFAllocation n k) (s : TFSignal n) : ℝ :=
  tfJointProb a b π γ s / tfMarginalProb a b π s

theorem tfPosteriorProb_def (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (γ : TFAllocation n k)
    (s : TFSignal n) : tfPosteriorProb a b π γ s = tfJointProb a b π γ s / tfMarginalProb a b π s :=
  by rfl

/-- Bayes expansion of `tfPosteriorProb` as $(\pi(\gamma) p(s \mid \gamma)) / p(s \mid \pi)$. -/
theorem tfPosteriorProb_eq_div (a b : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (γ : TFAllocation n k) (s : TFSignal n) :
    tfPosteriorProb a b π γ s =
      ((π γ).toReal * tfCondSignalProb a b γ.1 s) / tfMarginalProb a b π s := by rfl

/-- When `tfMarginalProb a b π s ≠ 0`, posterior probabilities sum to `1` over `γ`. -/
theorem sum_tfPosteriorProb_eq_one {a b : Fin n → ℝ} {π : PMF (TFAllocation n k)} {s : TFSignal n}
    (hs : tfMarginalProb a b π s ≠ 0) : ∑ γ : TFAllocation n k, tfPosteriorProb a b π γ s = 1 := by
  simp_rw [tfPosteriorProb_def, ← Finset.sum_div, ← tfMarginalProb_def]; exact div_self hs

/-- `tfPosteriorProb` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfPosteriorProb_nonneg {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (γ : TFAllocation n k)
    (s : TFSignal n) : 0 ≤ tfPosteriorProb a b π γ s :=
  div_nonneg (tfJointProb_nonneg ha hb π γ s) (tfMarginalProb_nonneg ha hb π s)

/-- Clearing the marginal denominator from `tfPosteriorProb` when `tfMarginalProb a b π s ≠ 0`. -/
theorem tfPosteriorProb_mul_tfMarginalProb {a b : Fin n → ℝ} {π : PMF (TFAllocation n k)}
    (γ : TFAllocation n k) {s : TFSignal n} (hs : tfMarginalProb a b π s ≠ 0) :
    tfPosteriorProb a b π γ s * tfMarginalProb a b π s =
      (π γ).toReal * tfCondSignalProb a b γ.1 s := div_mul_cancel₀ _ hs

/-- Posterior probability $\alpha_i(s, \pi)$ that box `i` is empty given signal `s` and `π`. -/
noncomputable def tfEmptyBoxProb (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (i : Fin n)
    (s : TFSignal n) : ℝ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0), tfPosteriorProb a b π γ s

theorem tfEmptyBoxProb_def (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (i : Fin n)
    (s : TFSignal n) : tfEmptyBoxProb a b π i s =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
        tfPosteriorProb a b π γ s := by rfl

/-- Ratio formula for the posterior empty-box probability $\alpha_i(s, \pi)$. -/
theorem tfEmptyBoxProb_eq_div (a b : Fin n → ℝ) (π : PMF (TFAllocation n k)) (i : Fin n)
    (s : TFSignal n) :
    tfEmptyBoxProb a b π i s =
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 0),
        (π γ).toReal * tfCondSignalProb a b γ.1 s) /
      ∑ γ : TFAllocation n k, (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfEmptyBoxProb_def, ← tfMarginalProb_eq_sum_mul]
  simp_rw [tfPosteriorProb_eq_div]; rw [← Finset.sum_div]

/-- `tfEmptyBoxProb` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfEmptyBoxProb_nonneg {a b : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k)) (i : Fin n) (s : TFSignal n) :
    0 ≤ tfEmptyBoxProb a b π i s :=
  Finset.sum_nonneg fun γ _ ↦ tfPosteriorProb_nonneg ha hb π γ s

/-- Complement identity for the posterior probability that box `i` contains an object when
`tfMarginalProb a b π s ≠ 0`. -/
theorem one_sub_tfEmptyBoxProb {a b : Fin n → ℝ} {π : PMF (TFAllocation n k)} (i : Fin n)
    {s : TFSignal n} (hs : tfMarginalProb a b π s ≠ 0) :
    1 - tfEmptyBoxProb a b π i s =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 1),
        tfPosteriorProb a b π γ s := by
  rw [← sum_tfPosteriorProb_eq_one hs, tfEmptyBoxProb_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ : TFAllocation n k ↦ γ.1 i = 0),
    show Finset.univ.filter (fun γ : TFAllocation n k ↦ ¬ γ.1 i = 0) =
      Finset.univ.filter (fun γ ↦ γ.1 i = 1) by
      ext γ; rcases fin_two_eq_zero_or_one (γ.1 i) <;> simp [*],
    add_sub_cancel_left]

/-- Conservation law $\sum_{i=1}^n \alpha_i(s, \pi) = n - k$ when `tfMarginalProb a b π s ≠ 0`. -/
theorem sum_tfEmptyBoxProb_eq_sub {a b : Fin n → ℝ} {π : PMF (TFAllocation n k)} {s : TFSignal n}
    (hs : tfMarginalProb a b π s ≠ 0) :
    ∑ i : Fin n, tfEmptyBoxProb a b π i s = (n : ℝ) - (k : ℝ) := by
  obtain ⟨γ₀, _⟩ := π.support_nonempty
  have hkn : k ≤ n := le_of_tfAllocation γ₀
  simp_rw [tfEmptyBoxProb_def, Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner : ∀ γ : TFAllocation n k,
      (∑ i : Fin n, if γ.1 i = 0 then tfPosteriorProb a b π γ s else 0) =
        ((n : ℝ) - (k : ℝ)) * tfPosteriorProb a b π γ s := fun γ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_eq_zero_tfAllocation γ, nsmul_eq_mul,
      Nat.cast_sub hkn]
  simp_rw [hinner, ← Finset.mul_sum, sum_tfPosteriorProb_eq_one hs, mul_one]

/-- Conservation law $\sum_{i=1}^n \alpha_i(s, \pi) = n - k$ under $1/2 \le a_i, b_i < 1$. -/
theorem sum_tfEmptyBoxProb_eq_sub_of_half_le {a b : Fin n → ℝ} (ha : ∀ i, 1 / 2 ≤ a i ∧ a i < 1)
    (hb : ∀ i, 1 / 2 ≤ b i ∧ b i < 1) (π : PMF (TFAllocation n k)) (s : TFSignal n) :
    ∑ i : Fin n, tfEmptyBoxProb a b π i s = (n : ℝ) - (k : ℝ) :=
  sum_tfEmptyBoxProb_eq_sub (tfMarginalProb_pos ha hb π s).ne'

end PriorProbabilities

/-! ### 3. Canonical Two-Stage Probability Space and Conditional Independence -/

/-- Conditional channel `PMF` on `TFSignal n` given occupancy vector `γ : Fin n → Fin 2` when all
site sensitivities and specificities lie in $[0, 1]$. -/
noncomputable def tfChannelPMF {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : Fin n → Fin 2) : PMF (TFSignal n) :=
  PMF.ofFintype (fun s ↦ ENNReal.ofReal (tfCondSignalProb a b γ s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ tfCondSignalProb_nonneg ha hb γ s),
      sum_tfCondSignalProb_eq_one, ENNReal.ofReal_one])

/-- Defining formula for `tfChannelPMF`. -/
theorem tfChannelPMF_def {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1) (γ : Fin n → Fin 2) :
    tfChannelPMF a b ha hb γ =
      PMF.ofFintype (fun s ↦ ENNReal.ofReal (tfCondSignalProb a b γ s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ tfCondSignalProb_nonneg ha hb γ s),
          sum_tfCondSignalProb_eq_one, ENNReal.ofReal_one]) := by rfl

/-- Pointwise evaluation of `tfChannelPMF` in `ℝ≥0∞`. -/
theorem tfChannelPMF_apply {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : Fin n → Fin 2) (s : TFSignal n) :
    tfChannelPMF a b ha hb γ s = ENNReal.ofReal (tfCondSignalProb a b γ s) := by rfl

@[simp, grind =]
theorem toReal_tfChannelPMF {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (γ : Fin n → Fin 2) (s : TFSignal n) :
    (tfChannelPMF a b ha hb γ s).toReal = tfCondSignalProb a b γ s := by
  rw [tfChannelPMF_apply, ENNReal.toReal_ofReal (tfCondSignalProb_nonneg ha hb γ s)]

private lemma cond_real_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {A : Set Ω₀} (hA : MeasurableSet A) (B : Set Ω₀) :
    (P[|A]).real B = P.real (A ∩ B) / P.real A := by
  by_cases hPA : P A = 0
  · have h0 : P.real A = 0 := by simp [measureReal_def, hPA]
    simp [cond_eq_zero_of_meas_eq_zero hPA, h0]
  · rw [measureReal_def, cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def]

section TFMeasureEvents

variable {n k : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
  (π : PMF (TFAllocation n k))

/-- Two-stage joint `PMF` on `TFAllocation n k × TFSignal n` sampling `γ` from `π` and `s` from
`tfChannelPMF a b ha hb γ.1`. -/
noncomputable def tfJointPMF : PMF (TFAllocation n k × TFSignal n) :=
  π.bind (fun γ ↦ (tfChannelPMF a b ha hb γ.1).map (fun s ↦ (γ, s)))

theorem tfJointPMF_def : tfJointPMF a b ha hb π =
    π.bind (fun γ ↦ (tfChannelPMF a b ha hb γ.1).map (fun s ↦ (γ, s))) := by rfl

theorem tfJointPMF_apply (ω : TFAllocation n k × TFSignal n) :
    tfJointPMF a b ha hb π ω = π ω.1 * tfChannelPMF a b ha hb ω.1.1 ω.2 := by
  rcases ω with ⟨γ, s⟩; rw [tfJointPMF_def, PMF.bind_apply, tsum_eq_single γ]
  · congr 1; rw [PMF.map_apply, tsum_eq_single s]
    · simp
    · intro s' hs'; simp [hs'.symm]
  · intro γ' hγ'; rw [PMF.map_apply]; simp [hγ'.symm]

@[simp, grind =] theorem toReal_tfJointPMF (ω : TFAllocation n k × TFSignal n) :
    (tfJointPMF a b ha hb π ω).toReal = tfJointProb a b π ω.1 ω.2 := by
  rw [tfJointPMF_apply, ENNReal.toReal_mul, toReal_tfChannelPMF, tfJointProb_def]

/-- Canonical two-stage probability measure on $\Omega = \Gamma_{n,k} \times \Sigma$. -/
noncomputable def tfMeasure : Measure (TFAllocation n k × TFSignal n) :=
  (tfJointPMF a b ha hb π).toMeasure

theorem tfMeasure_def : tfMeasure a b ha hb π = (tfJointPMF a b ha hb π).toMeasure := by rfl

/-- `tfMeasure` is a probability measure on `TFAllocation n k × TFSignal n`. -/
scoped instance instIsProbabilityMeasureTfMeasure : IsProbabilityMeasure (tfMeasure a b ha hb π) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Real measure of an event `E` under `tfMeasure` as a finite indicator sum of `tfJointProb`. -/
theorem tfMeasure_real_apply (E : Set (TFAllocation n k × TFSignal n)) :
    (tfMeasure a b ha hb π).real E =
      ∑ ω : TFAllocation n k × TFSignal n, E.indicator (fun ω ↦ tfJointProb a b π ω.1 ω.2) ω := by
  classical
  rw [measureReal_def, tfMeasure_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω, PMF.apply_ne_top])]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ E <;> simp [hω]

private lemma tfMeasure_real_prod_pred (P : TFAllocation n k → Prop) [DecidablePred P]
    (Q : TFSignal n → Prop) [DecidablePred Q] :
    (tfMeasure a b ha hb π).real {ω | P ω.1 ∧ Q ω.2} =
      ∑ γ ∈ Finset.univ.filter P, ∑ s ∈ Finset.univ.filter Q,
        (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfMeasure_real_apply, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hP : P γ
  · simp only [hP, ↓reduceIte, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hQ : Q s <;> simp [hP, hQ]
  · simp [hP]

@[simp, grind =] theorem tfMeasure_real_singleton (γ : TFAllocation n k) (s : TFSignal n) :
    (tfMeasure a b ha hb π).real {(γ, s)} = tfJointProb a b π γ s := by
  rw [measureReal_def, tfMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toReal_tfJointPMF,
    tfJointProb_def]

theorem tfMeasure_real_eq_pair (γ : TFAllocation n k) (s : TFSignal n) :
    (tfMeasure a b ha hb π).real {ω | ω = (γ, s)} = tfJointProb a b π γ s := by simp

@[simp] theorem tfMeasure_real_snd_eq (s : TFSignal n) :
    (tfMeasure a b ha hb π).real {ω | ω.2 = s} = tfMarginalProb a b π s := by
  simpa [Finset.filter_eq', tfMarginalProb_eq_sum_mul] using
    tfMeasure_real_prod_pred a b ha hb π (fun _ ↦ True) (· = s)

@[simp] theorem tfMeasure_real_fst_eq (γ : TFAllocation n k) :
    (tfMeasure a b ha hb π).real {ω | ω.1 = γ} = (π γ).toReal := by
  simpa [Finset.filter_eq', ← Finset.mul_sum] using
    tfMeasure_real_prod_pred a b ha hb π (· = γ) (fun _ ↦ True)

@[simp] theorem tfMeasure_real_fst_coord_eq (i : Fin n) (γi : Fin 2) :
    (tfMeasure a b ha hb π).real {ω | ω.1.1 i = γi} =
      ∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = γi), (π γ).toReal := by
  simpa [← Finset.mul_sum] using
    tfMeasure_real_prod_pred a b ha hb π (fun γ ↦ γ.1 i = γi) (fun _ ↦ True)

@[simp] theorem tfMeasure_cond_snd_real_fst_eq (γ : TFAllocation n k) (s : TFSignal n) :
    (tfMeasure a b ha hb π)[|{ω | ω.2 = s}].real {ω | ω.1 = γ} = tfPosteriorProb a b π γ s := by
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_snd_eq, tfPosteriorProb_def,
    show ({ω : TFAllocation n k × TFSignal n | ω.2 = s} ∩ {ω | ω.1 = γ}) = {(γ, s)} by
      ext ⟨_, _⟩; simp [and_comm], tfMeasure_real_singleton]

@[simp] theorem tfMeasure_cond_snd_real_empty (i : Fin n) (s : TFSignal n) :
    (tfMeasure a b ha hb π)[|{ω | ω.2 = s}].real {ω | ω.1.1 i = 0} =
      tfEmptyBoxProb a b π i s := by
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_snd_eq, tfEmptyBoxProb_eq_div,
    ← tfMarginalProb_eq_sum_mul]
  congr 1
  have hpred := tfMeasure_real_prod_pred a b ha hb π (fun γ ↦ γ.1 i = 0) (· = s)
  rw [show ({ω : TFAllocation n k × TFSignal n | ω.2 = s} ∩ {ω | ω.1.1 i = 0}) =
      {ω | ω.1.1 i = 0 ∧ ω.2 = s} by ext ⟨_, _⟩; simp [and_comm]]
  simpa [Finset.filter_eq'] using hpred

end TFMeasureEvents

/-- If the coordinates of `S` are conditionally mutually independent given `T = γ` and each
coordinate's conditional distribution given `T = γ` coincides with its conditional distribution
given `T_i = γ_i`, then the conditional probability of `S = s` given `T = γ` factors as the product
of coordinatewise conditional probabilities given `T_i = γ_i`. -/
theorem cond_signal_eq_prod_of_condIndep {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) {n k : ℕ} {T : Ω₀ → TFAllocation n k} {S : Ω₀ → TFSignal n}
    {γ : TFAllocation n k} {s : TFSignal n}
    (hindep : iIndepFun (fun i ω ↦ S ω i) (P[|{ω | T ω = γ}]))
    (hcoord : ∀ i : Fin n,
      P[|{ω | T ω = γ}].real {ω | S ω i = s i} =
        P[|{ω | (T ω).1 i = γ.1 i}].real {ω | S ω i = s i}) :
    P[|{ω | T ω = γ}].real {ω | S ω = s} =
      ∏ i : Fin n, P[|{ω | (T ω).1 i = γ.1 i}].real {ω | S ω i = s i} := by
  have hset : {ω : Ω₀ | S ω = s} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω ↦ S ω i) ⁻¹' {s i} := by
    ext ω; simp [funext_iff]
  have hmeas := hindep.measure_inter_preimage_eq_mul (S := Finset.univ)
    (sets := fun i ↦ {s i}) (fun i _ ↦ measurableSet_singleton (s i))
  rw [measureReal_def, hset, hmeas, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hcoord i, measureReal_def]; rfl

/-- Given site occupancy `(T ω).1 i = γi`, if for every allocation `γ` with `γ.1 i = γi` and
`P {ω | T ω = γ} ≠ 0` the coordinates of `S` are conditionally mutually independent given `T = γ`
and satisfy $P(S_i = s_i \mid T = \gamma) = P(S_i = s_i \mid T_i = \gamma_i)$, then the removed
signal `tfSignalRemove i (S ω)` and coordinate `S ω i` factor conditionally on `(T ω).1 i = γi`. -/
theorem cond_remove_and_coord_eq_mul {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] {n k : ℕ}
    {T : Ω₀ → TFAllocation n k} {S : Ω₀ → TFSignal n}
    (hT : Measurable T) (hS : Measurable S) (i : Fin n) (s : TFSignal n) (γi : Fin 2)
    (hindep : ∀ γ : TFAllocation n k, γ.1 i = γi → P {ω | T ω = γ} ≠ 0 →
      iIndepFun (fun j ω ↦ S ω j) (P[|{ω | T ω = γ}]))
    (hcoord : ∀ γ : TFAllocation n k, γ.1 i = γi → P {ω | T ω = γ} ≠ 0 →
      P[|{ω | T ω = γ}].real {ω | S ω i = s i} =
        P[|{ω | (T ω).1 i = γi}].real {ω | S ω i = s i}) :
    P[|{ω | (T ω).1 i = γi}].real
        {ω | tfSignalRemove i (S ω) = tfSignalRemove i s ∧ S ω i = s i} =
      P[|{ω | (T ω).1 i = γi}].real {ω | tfSignalRemove i (S ω) = tfSignalRemove i s} *
        P[|{ω | (T ω).1 i = γi}].real {ω | S ω i = s i} := by
  let A : Set Ω₀ := {ω | (T ω).1 i = γi}
  let Erem : Set Ω₀ := {ω | tfSignalRemove i (S ω) = tfSignalRemove i s}
  let Ei : Set Ω₀ := {ω | S ω i = s i}
  have hAm : MeasurableSet A :=
    ((measurable_of_countable fun γ : TFAllocation n k ↦ γ.1 i).comp hT)
      (measurableSet_singleton γi)
  have hErem_m : MeasurableSet Erem :=
    ((measurable_of_countable (tfSignalRemove i)).comp hS) (measurableSet_singleton _)
  have hEi_m : MeasurableSet Ei :=
    ((measurable_pi_apply i).comp hS) (measurableSet_singleton (s i))
  by_cases hPA : P A = 0
  · simp [A, cond_eq_zero_of_meas_eq_zero hPA]
  let Γi : Finset (TFAllocation n k) := Finset.univ.filter (fun γ ↦ γ.1 i = γi)
  have hdecomp : ∀ E : Set Ω₀, MeasurableSet E →
      P.real (A ∩ E) = ∑ γ ∈ Γi, P.real ({ω | T ω = γ} ∩ E) := fun E hEm ↦ by
    have hunion : A ∩ E = ⋃ γ ∈ Γi, ({ω | T ω = γ} ∩ E) := by ext ω; simp [A, Γi]
    have hdisj : (Γi : Set (TFAllocation n k)).PairwiseDisjoint
        (fun γ ↦ {ω | T ω = γ} ∩ E) := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
    rw [hunion, measureReal_biUnion_finset hdisj
      (fun γ _ ↦ (hT (measurableSet_singleton γ)).inter hEm)]
  have hterm : ∀ γ ∈ Γi,
      P.real ({ω | T ω = γ} ∩ (Erem ∩ Ei)) =
        P.real ({ω | T ω = γ} ∩ Erem) * (P[|A]).real Ei := by
    intro γ hγ
    have hγi : γ.1 i = γi := (Finset.mem_filter.mp hγ).2
    have hTγ_m : MeasurableSet {ω | T ω = γ} := hT (measurableSet_singleton γ)
    by_cases hPγ : P {ω | T ω = γ} = 0
    · simp [measureReal_def, measure_mono_null Set.inter_subset_left hPγ]
    · have hPγ_real_ne : P.real {ω | T ω = γ} ≠ 0 :=
        (ENNReal.toReal_pos hPγ (measure_ne_top P _)).ne'
      have hind_rem : IndepFun (fun ω ↦ tfSignalRemove i (S ω)) (fun ω ↦ S ω i)
          (P[|{ω | T ω = γ}]) :=
        ((hindep γ hγi hPγ).indepFun_set {j : Fin n | j ≠ i} {i}
          (Set.disjoint_left.mpr fun _ hj hji ↦ hj hji)
          (fun j ↦ (measurable_pi_apply j).comp hS)).comp measurable_id
          (measurable_pi_apply (⟨i, rfl⟩ : ({i} : Set (Fin n))))
      have hprod_enn := hind_rem.measure_inter_preimage_eq_mul
        {tfSignalRemove i s} {s i} (measurableSet_singleton _) (measurableSet_singleton _)
      have hprod_real : (P[|{ω | T ω = γ}]).real (Erem ∩ Ei) =
          (P[|{ω | T ω = γ}]).real Erem * (P[|{ω | T ω = γ}]).real Ei := by
        rw [measureReal_def, measureReal_def, measureReal_def]
        exact (congrArg ENNReal.toReal hprod_enn).trans ENNReal.toReal_mul
      rw [cond_real_apply P hTγ_m (Erem ∩ Ei), cond_real_apply P hTγ_m Erem,
        hcoord γ hγi hPγ] at hprod_real
      calc
        P.real ({ω | T ω = γ} ∩ (Erem ∩ Ei))
            = (P.real ({ω | T ω = γ} ∩ (Erem ∩ Ei)) / P.real {ω | T ω = γ}) *
                P.real {ω | T ω = γ} := (div_mul_cancel₀ _ hPγ_real_ne).symm
        _ = ((P.real ({ω | T ω = γ} ∩ Erem) / P.real {ω | T ω = γ}) * (P[|A]).real Ei) *
              P.real {ω | T ω = γ} := by rw [hprod_real]
        _ = P.real ({ω | T ω = γ} ∩ Erem) * (P[|A]).real Ei := by
              rw [mul_right_comm, div_mul_cancel₀ _ hPγ_real_ne]
  change (P[|A]).real (Erem ∩ Ei) = (P[|A]).real Erem * (P[|A]).real Ei
  rw [cond_real_apply P hAm (Erem ∩ Ei), cond_real_apply P hAm Erem,
    hdecomp (Erem ∩ Ei) (hErem_m.inter hEi_m), hdecomp Erem hErem_m,
    Finset.sum_congr rfl hterm, ← Finset.sum_mul, mul_div_right_comm]

/-- Sum of `tfCondSignalProb a b γ s` over all signals `s` with fixed $i$-th coordinate `s i = si`
equals `tfSiteProb a b i (γ i) si`. -/
theorem sum_filter_coord_tfCondSignalProb {n : ℕ} (a b : Fin n → ℝ) (γ : Fin n → Fin 2)
    (i : Fin n) (si : Fin 2) :
    ∑ s ∈ Finset.univ.filter (fun s : TFSignal n ↦ s i = si), tfCondSignalProb a b γ s =
      tfSiteProb a b i (γ i) si := by
  let e : {s : TFSignal n // s i = si} ≃ ({j : Fin n // j ≠ i} → Fin 2) :=
    { toFun := fun s ↦ tfSignalRemove i s.1
      invFun := fun f ↦ ⟨fun j ↦ if hj : j = i then si else f ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [hs]
        · simp [hj]
      right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s : TFSignal n ↦ s i = si))]
  let e' : {s : TFSignal n // s ∈ Finset.univ.filter (fun s : TFSignal n ↦ s i = si)} ≃
      ({j : Fin n // j ≠ i} → Fin 2) := (Equiv.subtypeEquivRight fun _ ↦ by simp).trans e
  rw [Fintype.sum_equiv e' _ (fun f ↦ tfSiteProb a b i (γ i) si *
      ∏ j : {j : Fin n // j ≠ i}, tfSiteProb a b j.1 (γ j.1) (f j))]
  · rw [← Finset.mul_sum, ← Fintype.prod_sum]; simp
  · rintro ⟨s, hs⟩; dsimp only
    rw [tfCondSignalProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      (Finset.mem_filter.mp hs).2]
    congr 1
    rw [show Finset.univ.erase i = Finset.univ.filter (fun j : Fin n ↦ j ≠ i) by ext; simp,
      ← Finset.prod_coe_sort (Finset.univ.filter (fun j : Fin n ↦ j ≠ i))]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) _ _ fun _ ↦ rfl

section TFMeasureCondIndep

variable {n k : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
  (π : PMF (TFAllocation n k))

/-- Under `tfMeasure`, conditional on `{ω | ω.1 = γ}` of nonzero probability, the probability of
`{ω | ω.2 = s}` is `tfCondSignalProb a b γ.1 s`. -/
theorem tfMeasure_cond_fst_real_snd_eq {γ : TFAllocation n k}
    (hγ : (tfMeasure a b ha hb π) {ω | ω.1 = γ} ≠ 0) (s : TFSignal n) :
    (tfMeasure a b ha hb π)[|{ω | ω.1 = γ}].real {ω | ω.2 = s} = tfCondSignalProb a b γ.1 s := by
  have hπreal : (π γ).toReal ≠ 0 := by
    rw [← tfMeasure_real_fst_eq a b ha hb π γ, measureReal_def]
    exact (ENNReal.toReal_pos hγ (measure_ne_top _ _)).ne'
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_fst_eq,
    show ({ω : TFAllocation n k × TFSignal n | ω.1 = γ} ∩ {ω | ω.2 = s}) = {(γ, s)} by
      ext ⟨_, _⟩; simp, tfMeasure_real_singleton, tfJointProb_def, mul_div_cancel_left₀ _ hπreal]

/-- Under `tfMeasure`, conditional on `{ω | ω.1 = γ}` of nonzero probability, the $i$-th signal
coordinate has distribution `tfSiteProb a b i (γ.1 i) si`. -/
theorem tfMeasure_cond_fst_real_coord_eq {γ : TFAllocation n k}
    (hγ : (tfMeasure a b ha hb π) {ω | ω.1 = γ} ≠ 0) (i : Fin n) (si : Fin 2) :
    (tfMeasure a b ha hb π)[|{ω | ω.1 = γ}].real {ω | ω.2 i = si} =
      tfSiteProb a b i (γ.1 i) si := by
  have hπreal : (π γ).toReal ≠ 0 := by
    rw [← tfMeasure_real_fst_eq a b ha hb π γ, measureReal_def]
    exact (ENNReal.toReal_pos hγ (measure_ne_top _ _)).ne'
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_fst_eq,
    show ({ω : TFAllocation n k × TFSignal n | ω.1 = γ} ∩ {ω | ω.2 i = si}) =
      {ω | ω.1 = γ ∧ ω.2 i = si} by ext; rfl,
    tfMeasure_real_prod_pred a b ha hb π (· = γ) (fun s ↦ s i = si)]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton,
    ← Finset.mul_sum, sum_filter_coord_tfCondSignalProb, mul_div_cancel_left₀ _ hπreal]

/-- Under `tfMeasure`, conditional on `{ω | ω.1.1 i = γi}` of nonzero probability, the $i$-th
signal coordinate has distribution `tfSiteProb a b i γi si`. -/
theorem tfMeasure_cond_site_real_coord_eq {i : Fin n} {γi : Fin 2}
    (hi : (tfMeasure a b ha hb π) {ω | ω.1.1 i = γi} ≠ 0) (si : Fin 2) :
    (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γi}].real {ω | ω.2 i = si} =
      tfSiteProb a b i γi si := by
  have hden_ne : (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = γi),
      (π γ).toReal) ≠ 0 := by
    rw [← tfMeasure_real_fst_coord_eq a b ha hb π i γi, measureReal_def]
    exact (ENNReal.toReal_pos hi (measure_ne_top _ _)).ne'
  rw [cond_real_apply _ MeasurableSet.of_discrete, tfMeasure_real_fst_coord_eq,
    show ({ω : TFAllocation n k × TFSignal n | ω.1.1 i = γi} ∩ {ω | ω.2 i = si}) =
      {ω | ω.1.1 i = γi ∧ ω.2 i = si} by ext; rfl,
    tfMeasure_real_prod_pred a b ha hb π (fun γ ↦ γ.1 i = γi) (fun s ↦ s i = si)]
  have hnum : (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = γi),
      ∑ s ∈ Finset.univ.filter (fun s : TFSignal n ↦ s i = si),
        (π γ).toReal * tfCondSignalProb a b γ.1 s) =
      (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = γi), (π γ).toReal) *
        tfSiteProb a b i γi si := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ hγ ↦ by
      rw [← Finset.mul_sum, sum_filter_coord_tfCondSignalProb, (Finset.mem_filter.mp hγ).2]
  rw [hnum, mul_div_cancel_left₀ _ hden_ne]

/-- Conditional sensitivity identity $P(S_i = 1 \mid T_i = 1) = a_i$ on `tfMeasure`. -/
theorem tfMeasure_cond_site_sensitivity {i : Fin n}
    (hi : (tfMeasure a b ha hb π) {ω | ω.1.1 i = 1} ≠ 0) :
    (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = 1}].real {ω | ω.2 i = 1} = a i := by
  rw [tfMeasure_cond_site_real_coord_eq a b ha hb π hi 1, tfSiteProb_one_one]

/-- Conditional specificity identity $P(S_i = 0 \mid T_i = 0) = b_i$ on `tfMeasure`. -/
theorem tfMeasure_cond_site_specificity {i : Fin n}
    (hi : (tfMeasure a b ha hb π) {ω | ω.1.1 i = 0} ≠ 0) :
    (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = 0}].real {ω | ω.2 i = 0} = b i := by
  rw [tfMeasure_cond_site_real_coord_eq a b ha hb π hi 0, tfSiteProb_zero_zero]

/-- On `tfMeasure`, conditioning on `{ω | ω.1 = γ}` of nonzero measure gives the same $i$-th signal
distribution as conditioning only on `{ω | ω.1.1 i = γ.1 i}`. -/
theorem tfMeasure_cond_fst_coord_eq_cond_site {γ : TFAllocation n k}
    (hγ : (tfMeasure a b ha hb π) {ω | ω.1 = γ} ≠ 0) (i : Fin n) (si : Fin 2) :
    (tfMeasure a b ha hb π)[|{ω | ω.1 = γ}].real {ω | ω.2 i = si} =
      (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γ.1 i}].real {ω | ω.2 i = si} := by
  rw [tfMeasure_cond_fst_real_coord_eq a b ha hb π hγ,
    tfMeasure_cond_site_real_coord_eq a b ha hb π (fun h0 ↦
      hγ (measure_mono_null (fun _ hω ↦ by simp_all) h0))]

/-- On `tfMeasure`, the signal coordinates `fun ω ↦ ω.2 i` are conditionally mutually independent
given `{ω | ω.1 = γ}` whenever `P {ω | ω.1 = γ} ≠ 0`. -/
theorem tfMeasure_iIndepFun_snd_cond_fst {γ : TFAllocation n k}
    (hγ : (tfMeasure a b ha hb π) {ω | ω.1 = γ} ≠ 0) :
    iIndepFun (fun i (ω : TFAllocation n k × TFSignal n) ↦ ω.2 i)
      ((tfMeasure a b ha hb π)[|{ω | ω.1 = γ}]) := by
  let μ := (tfMeasure a b ha hb π)[|{ω | ω.1 = γ}]
  have hprob : IsProbabilityMeasure μ := cond_isProbabilityMeasure hγ
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_of_countable _).aemeasurable)]
  refine Measure.ext fun E _ ↦ ?_
  have hfin : ∀ ν : Measure (TFSignal n),
      ν E = ∑ s : TFSignal n, E.indicator (fun s ↦ ν {s}) s := fun ν ↦ by
    classical
    rw [show E = ⋃ s ∈ Finset.univ.filter (· ∈ E), ({s} : Set (TFSignal n)) by ext; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun s _ ↦ measurableSet_singleton s), Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : s ∈ E <;> simp [hs]
  rw [hfin, hfin]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ E
  · simp only [Set.indicator_of_mem hs]
    have hlhs : (μ.map (fun ω : TFAllocation n k × TFSignal n ↦ fun i ↦ ω.2 i)) {s} =
        ENNReal.ofReal (tfCondSignalProb a b γ.1 s) := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact congrArg ENNReal.ofReal (tfMeasure_cond_fst_real_snd_eq a b ha hb π hγ s)
    rw [hlhs, show ({s} : Set (TFSignal n)) = Set.univ.pi (fun i ↦ {s i}) by ext; simp [funext_iff],
      Measure.pi_pi, tfCondSignalProb_def,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ tfSiteProb_nonneg (ha i) (hb i) (γ.1 i) (s i))]
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).symm
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (s i)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact congrArg ENNReal.ofReal (tfMeasure_cond_fst_real_coord_eq a b ha hb π hγ i (s i))
  · simp [hs]

/-- Concrete instantiation of signal conditional-independence factorization on `tfMeasure`. -/
theorem tfMeasure_cond_signal_eq_prod {γ : TFAllocation n k}
    (hγ : (tfMeasure a b ha hb π) {ω | ω.1 = γ} ≠ 0) (s : TFSignal n) :
    (tfMeasure a b ha hb π)[|{ω | ω.1 = γ}].real {ω | ω.2 = s} =
      ∏ i : Fin n, (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γ.1 i}].real {ω | ω.2 i = s i} :=
  cond_signal_eq_prod_of_condIndep (tfMeasure a b ha hb π)
    (tfMeasure_iIndepFun_snd_cond_fst a b ha hb π hγ)
    (fun i ↦ tfMeasure_cond_fst_coord_eq_cond_site a b ha hb π hγ i (s i))

/-- Concrete instantiation of removed-signal and single-coordinate conditional independence given
site occupancy `ω.1.1 i = γi` on `tfMeasure`. -/
theorem tfMeasure_cond_remove_and_coord_eq_mul (i : Fin n) (s : TFSignal n) (γi : Fin 2) :
    (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γi}].real
        {ω | tfSignalRemove i ω.2 = tfSignalRemove i s ∧ ω.2 i = s i} =
      (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γi}].real
          {ω | tfSignalRemove i ω.2 = tfSignalRemove i s} *
        (tfMeasure a b ha hb π)[|{ω | ω.1.1 i = γi}].real {ω | ω.2 i = s i} :=
  cond_remove_and_coord_eq_mul (tfMeasure a b ha hb π) measurable_fst measurable_snd i s γi
    (fun _ _ hγ ↦ tfMeasure_iIndepFun_snd_cond_fst a b ha hb π hγ)
    (fun _ hγi hγ ↦ hγi ▸ tfMeasure_cond_fst_coord_eq_cond_site a b ha hb π hγ i (s i))

end TFMeasureCondIndep

/-! ### 4. Ex-Post Payoffs, Expected Rewards, Greedy Selection, and Optimal Strategy -/

/-- Ex-post total payoff from tagging `I : Finset (Fin n)` under occupancy `γ : Fin n → Fin 2`. -/
def tfTagPayoff {n : ℕ} (c d : Fin n → ℝ) (γ : Fin n → Fin 2) (I : Finset (Fin n)) : ℝ :=
  ∑ i ∈ I, if γ i = 1 then c i else -d i

theorem tfTagPayoff_def {n : ℕ} (c d : Fin n → ℝ) (γ : Fin n → Fin 2) (I : Finset (Fin n)) :
    tfTagPayoff c d γ I = ∑ i ∈ I, if γ i = 1 then c i else -d i := by rfl

@[simp] theorem tfTagPayoff_empty {n : ℕ} (c d : Fin n → ℝ) (γ : Fin n → Fin 2) :
    tfTagPayoff c d γ ∅ = 0 := by simp [tfTagPayoff]

/-- Algebraic expansion of `tfTagPayoff` in terms of `(γ i : ℝ)`. -/
theorem tfTagPayoff_eq_sum_linear {n : ℕ} (c d : Fin n → ℝ) (γ : Fin n → Fin 2)
    (I : Finset (Fin n)) :
    tfTagPayoff c d γ I = ∑ i ∈ I, (c i * (γ i : ℝ) - d i * (1 - (γ i : ℝ))) := by
  rw [tfTagPayoff_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases fin_two_eq_zero_or_one (γ i) <;> simp [*]

section Rewards

variable {n k : ℕ}

/-- Expected total reward of a deterministic tagging strategy `I : TFSignal n → Finset (Fin n)`. -/
noncomputable def tfStrategyExpectedReward (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    tfTagPayoff c d γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s

/-- Defining equation for `tfStrategyExpectedReward`. -/
theorem tfStrategyExpectedReward_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) :
    tfStrategyExpectedReward a b c d π I =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        tfTagPayoff c d γ.1 (I s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

/-- `tfStrategyExpectedReward` equals the Bochner expectation of `tfTagPayoff` under `tfMeasure`. -/
theorem integral_tfMeasure_tfTagPayoff (a b c d : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (hb : ∀ i, b i ∈ Set.Icc 0 1) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) :
    (∫ ω, tfTagPayoff c d ω.1.1 (I ω.2) ∂tfMeasure a b ha hb π) =
      tfStrategyExpectedReward a b c d π I := by
  rw [tfMeasure_def, PMF.integral_eq_sum, Fintype.sum_prod_type_right,
    tfStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [toReal_tfJointPMF, smul_eq_mul, tfJointProb_def]; ring

/-- Expected total reward of a randomized strategy `μ` respecting tag budget `m`. -/
noncomputable def tfRandStrategyExpectedReward {m : ℕ} (a b c d : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    (∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal * tfTagPayoff c d γ.1 A.1) *
      (π γ).toReal * tfCondSignalProb a b γ.1 s

/-- Defining equation for `tfRandStrategyExpectedReward`. -/
theorem tfRandStrategyExpectedReward_def {m : ℕ} (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward a b c d π μ =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        (∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal * tfTagPayoff c d γ.1 A.1) *
          (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

@[simp]
theorem tfRandStrategyExpectedReward_pure {m : ℕ} (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) (hI : ∀ s, (I s).card ≤ m) :
    tfRandStrategyExpectedReward a b c d π (fun s ↦ PMF.pure ⟨I s, hI s⟩) =
      tfStrategyExpectedReward a b c d π I := by
  classical
  rw [tfRandStrategyExpectedReward_def, tfStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single ⟨I s, hI s⟩]
  · simp
  · intro A _ hne; simp [PMF.pure_apply, hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Conditional expected reward $R_i(s, \pi) = c_i - (c_i + d_i) \alpha_i(s, \pi)$ at site `i`. -/
noncomputable def tfSiteReward (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (i : Fin n)
    (s : TFSignal n) : ℝ :=
  c i - (c i + d i) * tfEmptyBoxProb a b π i s

/-- Defining equation for `tfSiteReward`. -/
theorem tfSiteReward_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (i : Fin n)
    (s : TFSignal n) :
    tfSiteReward a b c d π i s = c i - (c i + d i) * tfEmptyBoxProb a b π i s := by rfl

/-- Algebraic rewrite $R_i(s, \pi) = c_i (1 - \alpha_i(s, \pi)) - d_i \alpha_i(s, \pi)$. -/
theorem tfSiteReward_eq_mul_one_sub_sub_mul (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (i : Fin n) (s : TFSignal n) :
    tfSiteReward a b c d π i s =
      c i * (1 - tfEmptyBoxProb a b π i s) - d i * tfEmptyBoxProb a b π i s := by
  rw [tfSiteReward_def]; ring

/-- Posterior expansion of `tfSiteReward` when `tfMarginalProb a b π s ≠ 0`. -/
theorem tfSiteReward_eq_posterior_sum {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    {π : PMF (TFAllocation n k)} (i : Fin n) {s : TFSignal n} (hs : tfMarginalProb a b π s ≠ 0) :
    tfSiteReward a b c d π i s =
      c i * (∑ γ ∈ Finset.univ.filter (fun γ : TFAllocation n k ↦ γ.1 i = 1),
        tfPosteriorProb a b π γ s) - d i * tfEmptyBoxProb a b π i s := by
  rw [tfSiteReward_eq_mul_one_sub_sub_mul, one_sub_tfEmptyBoxProb i hs]

/-- Positivity threshold: when $c_i + d_i > 0$, `0 < tfSiteReward` iff
$\alpha_i(s, \pi) < c_i / (c_i + d_i)$. -/
theorem tfSiteReward_pos_iff {a b c d : Fin n → ℝ} {π : PMF (TFAllocation n k)} {i : Fin n}
    {s : TFSignal n} (hcd : 0 < c i + d i) :
    0 < tfSiteReward a b c d π i s ↔ tfEmptyBoxProb a b π i s < c i / (c i + d i) := by
  rw [tfSiteReward_def, sub_pos, mul_comm, ← lt_div_iff₀ hcd]

/-- Zero-reward root: when $c_i + d_i > 0$, `tfSiteReward = 0` iff
$\alpha_i(s, \pi) = c_i / (c_i + d_i)$. -/
theorem tfSiteReward_eq_zero_iff {a b c d : Fin n → ℝ} {π : PMF (TFAllocation n k)} {i : Fin n}
    {s : TFSignal n} (hcd : 0 < c i + d i) :
    tfSiteReward a b c d π i s = 0 ↔ tfEmptyBoxProb a b π i s = c i / (c i + d i) := by
  rw [tfSiteReward_def, sub_eq_zero, eq_comm, mul_comm, eq_div_iff hcd.ne']

/-- Pointwise identity for fixed `s` and subset `A : Finset (Fin n)`: summing ex-post payoffs
against joint masses equals summing `tfSiteReward` against joint masses when $a_i, b_i \in [0, 1]$.
-/
theorem sum_tfTagPayoff_mul_eq_sum_tfSiteReward_mul {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    (s : TFSignal n) (A : Finset (Fin n)) :
    (∑ γ : TFAllocation n k,
        tfTagPayoff c d γ.1 A * (π γ).toReal * tfCondSignalProb a b γ.1 s) =
      ∑ γ : TFAllocation n k,
        (∑ i ∈ A, tfSiteReward a b c d π i s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  by_cases hs : tfMarginalProb a b π s = 0
  · simp [mul_assoc, mul_tfCondSignalProb_eq_zero_of_tfMarginalProb_eq_zero ha hb hs]
  · have hsite : ∀ i ∈ A,
        (∑ γ : TFAllocation n k,
          (if γ.1 i = 1 then c i else -d i) * ((π γ).toReal * tfCondSignalProb a b γ.1 s)) =
          tfSiteReward a b c d π i s * tfMarginalProb a b π s := by
      intro i _
      rw [tfSiteReward_eq_posterior_sum c d i hs, sub_mul, mul_assoc, mul_assoc,
        tfEmptyBoxProb_def, Finset.sum_mul, Finset.sum_mul]
      have hclear : ∀ S : Finset (TFAllocation n k),
          (∑ γ ∈ S, tfPosteriorProb a b π γ s * tfMarginalProb a b π s) =
            ∑ γ ∈ S, (π γ).toReal * tfCondSignalProb a b γ.1 s := fun S ↦
        Finset.sum_congr rfl fun γ _ ↦ tfPosteriorProb_mul_tfMarginalProb γ hs
      rw [hclear, hclear, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun γ ↦ γ.1 i = 1),
        show Finset.univ.filter (fun γ : TFAllocation n k ↦ ¬ γ.1 i = 1) =
          Finset.univ.filter (fun γ ↦ γ.1 i = 0) by
          ext γ; rcases fin_two_eq_zero_or_one (γ.1 i) <;> simp [*],
        Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ hγ ↦ by simp [(Finset.mem_filter.mp hγ).2])
        (Finset.sum_congr rfl fun _ hγ ↦ by simp [(Finset.mem_filter.mp hγ).2])
    calc
      _ = ∑ γ : TFAllocation n k, ∑ i ∈ A,
            (if γ.1 i = 1 then c i else -d i) * ((π γ).toReal * tfCondSignalProb a b γ.1 s) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [tfTagPayoff_def, mul_assoc, Finset.sum_mul]
      _ = ∑ i ∈ A, ∑ γ : TFAllocation n k,
            (if γ.1 i = 1 then c i else -d i) * ((π γ).toReal * tfCondSignalProb a b γ.1 s) :=
          Finset.sum_comm
      _ = (∑ i ∈ A, tfSiteReward a b c d π i s) * tfMarginalProb a b π s := by
          rw [Finset.sum_congr rfl hsite, ← Finset.sum_mul]
      _ = _ := by
          rw [tfMarginalProb_eq_sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unconditional decomposition of `tfStrategyExpectedReward` in terms of `tfSiteReward`. -/
theorem tfStrategyExpectedReward_eq_sum_tfSiteReward {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) :
    tfStrategyExpectedReward a b c d π I =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        (∑ i ∈ I s, tfSiteReward a b c d π i s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfStrategyExpectedReward_def]
  exact Finset.sum_congr rfl fun s _ ↦
    sum_tfTagPayoff_mul_eq_sum_tfSiteReward_mul c d ha hb π s (I s)

/-- Marginal-weighted form of `tfStrategyExpectedReward` in terms of `tfSiteReward`. -/
theorem tfStrategyExpectedReward_eq_sum_tfMarginalProb {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    (I : TFSignal n → Finset (Fin n)) :
    tfStrategyExpectedReward a b c d π I =
      ∑ s : TFSignal n, (∑ i ∈ I s, tfSiteReward a b c d π i s) * tfMarginalProb a b π s := by
  rw [tfStrategyExpectedReward_eq_sum_tfSiteReward c d ha hb π I]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← tfMarginalProb_eq_sum_mul]

/-- Unconditional decomposition of `tfRandStrategyExpectedReward` in terms of `tfSiteReward`. -/
theorem tfRandStrategyExpectedReward_eq_sum_tfSiteReward {m : ℕ} {a b : Fin n → ℝ}
    (c d : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (π : PMF (TFAllocation n k)) (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward a b c d π μ =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        (∑ A : {A : Finset (Fin n) // A.card ≤ m},
          (μ s A).toReal * ∑ i ∈ A.1, tfSiteReward a b c d π i s) *
          (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfRandStrategyExpectedReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have swap_sum : ∀ f : {A : Finset (Fin n) // A.card ≤ m} → TFAllocation n k → ℝ,
      (∑ γ : TFAllocation n k,
        (∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal * f A γ) *
          (π γ).toReal * tfCondSignalProb a b γ.1 s) =
      ∑ A : {A : Finset (Fin n) // A.card ≤ m}, (μ s A).toReal *
        ∑ γ : TFAllocation n k, f A γ * (π γ).toReal * tfCondSignalProb a b γ.1 s := fun f ↦
    (Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_assoc, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))
  rw [swap_sum (fun A γ ↦ tfTagPayoff c d γ.1 A.1),
    swap_sum (fun A _ ↦ ∑ i ∈ A.1, tfSiteReward a b c d π i s)]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [sum_tfTagPayoff_mul_eq_sum_tfSiteReward_mul c d ha hb π s A.1]

end Rewards

/-- Greedy top-positive selection predicate for `r : Fin n → ℝ` and tag budget `m : ℕ`. -/
def IsTopPositiveSubset {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (I : Finset (Fin n)) : Prop :=
  if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
    I = Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
  else
    I.card = m ∧ I ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < r i) ∧
      ∀ i ∈ I, ∀ j ∉ I, r j ≤ r i

theorem isTopPositiveSubset_def {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (I : Finset (Fin n)) :
    IsTopPositiveSubset r m I =
      if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
        I = Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
      else
        I.card = m ∧ I ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < r i) ∧
          ∀ i ∈ I, ∀ j ∉ I, r j ≤ r i := by rfl

@[simp, grind =] theorem isTopPositiveSubset_iff {n : ℕ} (r : Fin n → ℝ) (m : ℕ)
    (I : Finset (Fin n)) :
    IsTopPositiveSubset r m I ↔
      if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
        I = Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
      else
        I.card = m ∧ I ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < r i) ∧
          ∀ i ∈ I, ∀ j ∉ I, r j ≤ r i := by rfl

/-- Any subset `I` satisfying `IsTopPositiveSubset r m I` uses at most `m` tags. -/
theorem IsTopPositiveSubset.card_le {n : ℕ} {r : Fin n → ℝ} {m : ℕ} {I : Finset (Fin n)}
    (hI : IsTopPositiveSubset r m I) : I.card ≤ m := by
  rw [isTopPositiveSubset_iff] at hI
  split_ifs at hI with hle
  · exact hI ▸ hle
  · exact hI.1.le

/-- Every site in a `IsTopPositiveSubset` has strictly positive reward. -/
theorem IsTopPositiveSubset.pos_of_mem {n : ℕ} {r : Fin n → ℝ} {m : ℕ} {I : Finset (Fin n)}
    (hI : IsTopPositiveSubset r m I) {i : Fin n} (hi : i ∈ I) : 0 < r i := by
  rw [isTopPositiveSubset_iff] at hI
  split_ifs at hI with hle
  · subst hI; exact (Finset.mem_filter.mp hi).2
  · exact (Finset.mem_filter.mp (hI.2.1 hi)).2

/-- Canonical witness selecting all positive sites when at most `m` are positive, and the first `m`
sites of `List.finRange n` sorted in nonincreasing order of `r` otherwise. -/
noncomputable def topPositiveSubset {n : ℕ} (r : Fin n → ℝ) (m : ℕ) : Finset (Fin n) :=
  if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
    Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
  else
    ((@List.insertionSort (Fin n) (fun i j ↦ r j ≤ r i) (Classical.decRel _)
      (List.finRange n)).take m).toFinset

theorem topPositiveSubset_def {n : ℕ} (r : Fin n → ℝ) (m : ℕ) :
    topPositiveSubset r m =
      if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
        Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
      else
        ((@List.insertionSort (Fin n) (fun i j ↦ r j ≤ r i) (Classical.decRel _)
          (List.finRange n)).take m).toFinset := by rfl

/-- `topPositiveSubset r m` always satisfies `IsTopPositiveSubset r m`. -/
theorem isTopPositiveSubset_topPositiveSubset {n : ℕ} (r : Fin n → ℝ) (m : ℕ) :
    IsTopPositiveSubset r m (topPositiveSubset r m) := by
  rw [isTopPositiveSubset_iff, topPositiveSubset_def]
  set posSites := Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
  split_ifs with hle
  · rfl
  · have hlt : m < posSites.card := not_le.mp hle
    have hmn : m ≤ n := (hlt.trans_le (by simpa using Finset.card_le_univ posSites)).le
    set l := @List.insertionSort (Fin n) (fun i j ↦ r j ≤ r i) (Classical.decRel _)
      (List.finRange n)
    have hperm : List.Perm l (List.finRange n) := List.perm_insertionSort _ _
    have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
    have hlen : l.length = n := (List.length_insertionSort _ _).trans List.length_finRange
    have htot : Std.Total (fun i j : Fin n ↦ r j ≤ r i) := ⟨fun i j ↦ le_total (r j) (r i)⟩
    have hpair : l.Pairwise (fun i j ↦ r j ≤ r i) := List.pairwise_insertionSort _ _
    have hcard : (l.take m).toFinset.card = m := by
      rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, hlen, Nat.min_eq_left hmn]
    have hdom : ∀ i ∈ (l.take m).toFinset, ∀ j ∉ (l.take m).toFinset, r j ≤ r i := by
      intro i hi j hj; rw [List.mem_toFinset] at hi hj
      have hjl : j ∈ l := hperm.mem_iff.mpr (List.mem_finRange j)
      rw [← List.take_append_drop m l, List.mem_append] at hjl
      rw [← List.take_append_drop m l, List.pairwise_append] at hpair
      exact hpair.2.2 i hi j (hjl.resolve_left hj)
    have hsub : (l.take m).toFinset ⊆ posSites := by
      obtain ⟨j₀, hj₀pos, hj₀not⟩ := Finset.not_subset.mp fun hsub' ↦
        (hlt.trans_le (hcard ▸ Finset.card_le_card hsub')).false
      exact fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, (Finset.mem_filter.mp hj₀pos).2.trans_le (hdom i hi j₀ hj₀not)⟩
    exact ⟨hcard, hsub, hdom⟩

private lemma sum_sdiff_add_sum_inter {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    ∑ x ∈ A \ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma card_sdiff_le_of_card_le {α : Type*} [DecidableEq α] {J I : Finset α}
    (h : J.card ≤ I.card) : (J \ I).card ≤ (I \ J).card := by
  have h1 := Finset.card_sdiff_add_card_inter J I
  have h2 := Finset.card_sdiff_add_card_inter I J
  rw [Finset.inter_comm] at h1; omega

/-- Pointwise optimality: any `I` satisfying `IsTopPositiveSubset r m I` maximizes `∑ i ∈ J, r i`
among all subsets `J : Finset (Fin n)` of cardinality at most `m`. -/
theorem IsTopPositiveSubset.sum_le {n : ℕ} {r : Fin n → ℝ} {m : ℕ} {I : Finset (Fin n)}
    (hI : IsTopPositiveSubset r m I) {J : Finset (Fin n)} (hJ : J.card ≤ m) :
    ∑ j ∈ J, r j ≤ ∑ i ∈ I, r i := by
  rw [isTopPositiveSubset_iff] at hI
  set posSites := Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
  split_ifs at hI with hle
  · subst hI
    rw [← sum_sdiff_add_sum_inter J posSites]
    have hsdiff : ∑ j ∈ J \ posSites, r j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ not_lt.mp fun hpos ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
    have hinter : ∑ j ∈ J ∩ posSites, r j ≤ ∑ i ∈ posSites, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun i hi _ ↦ (Finset.mem_filter.mp hi).2.le
    linarith
  · rcases hI with ⟨hIcard, hIsub, hIdom⟩
    by_cases hm0 : m = 0
    · subst hm0; simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hJ), Finset.card_eq_zero.mp hIcard]
    · obtain ⟨i₀, hi₀I, hi₀min⟩ :=
        Finset.exists_min_image I r (Finset.card_pos.mp (hIcard ▸ Nat.pos_of_ne_zero hm0))
      have hi₀pos : 0 ≤ r i₀ := (Finset.mem_filter.mp (hIsub hi₀I)).2.le
      have hsdiff_le : ∑ j ∈ J \ I, r j ≤ ∑ i ∈ I \ J, r i :=
        calc
          ∑ j ∈ J \ I, r j ≤ ((J \ I).card : ℝ) * r i₀ := by
            simpa using Finset.sum_le_sum fun j hj ↦ hIdom i₀ hi₀I j (Finset.mem_sdiff.mp hj).2
          _ ≤ ((I \ J).card : ℝ) * r i₀ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_sdiff_le_of_card_le (hIcard ▸ hJ)))
              hi₀pos
          _ ≤ ∑ i ∈ I \ J, r i := by
            simpa using Finset.sum_le_sum fun i hi ↦ hi₀min i (Finset.mem_sdiff.mp hi).1
      rw [← sum_sdiff_add_sum_inter J I, ← sum_sdiff_add_sum_inter I J, Finset.inter_comm J I]
      linarith

/-- Tie-invariance: any two subsets `I₁, I₂` satisfying `IsTopPositiveSubset r m` achieve the exact
same total reward `∑ i ∈ I₁, r i = ∑ i ∈ I₂, r i`. -/
theorem IsTopPositiveSubset.sum_eq {n : ℕ} {r : Fin n → ℝ} {m : ℕ} {I₁ I₂ : Finset (Fin n)}
    (hI₁ : IsTopPositiveSubset r m I₁) (hI₂ : IsTopPositiveSubset r m I₂) :
    ∑ i ∈ I₁, r i = ∑ i ∈ I₂, r i :=
  le_antisymm (hI₂.sum_le hI₁.card_le) (hI₁.sum_le hI₂.card_le)

/-- Exact characterization of all budget-feasible subsets `J` (`J.card ≤ m`) achieving the maximum
sum `∑ i ∈ I, r i` when `IsTopPositiveSubset r m I`. -/
theorem IsTopPositiveSubset.sum_eq_iff {n : ℕ} {r : Fin n → ℝ} {m : ℕ} {I J : Finset (Fin n)}
    (hI : IsTopPositiveSubset r m I) (hJ : J.card ≤ m) :
    ∑ j ∈ J, r j = ∑ i ∈ I, r i ↔
      if (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m then
        Finset.univ.filter (fun i : Fin n ↦ 0 < r i) ⊆ J ∧ ∀ j ∈ J, 0 ≤ r j
      else IsTopPositiveSubset r m J := by
  set posSites := Finset.univ.filter (fun i : Fin n ↦ 0 < r i)
  split_ifs with hle
  · have hIeq : I = posSites := by
      have hI' := hI; simp only [isTopPositiveSubset_iff, posSites, hle, ↓reduceIte] at hI'
      exact hI'
    rw [hIeq]; constructor
    · intro heq
      have hdecompJ := (sum_sdiff_add_sum_inter J posSites r).symm
      have hdecompP := (sum_sdiff_add_sum_inter posSites J r).symm
      rw [Finset.inter_comm] at hdecompJ
      have hsdiffJ : ∀ j ∈ J \ posSites, r j ≤ 0 := fun j hj ↦
        not_lt.mp fun hp ↦
          (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
      have hsdiffP : ∀ i ∈ posSites \ J, 0 ≤ r i := fun i hi ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2.le
      have hboth : ∑ j ∈ J \ posSites, r j = 0 ∧ ∑ i ∈ posSites \ J, r i = 0 := by
        have := Finset.sum_nonpos hsdiffJ; have := Finset.sum_nonneg hsdiffP
        constructor <;> linarith
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · by_contra hinot
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hsdiffP).mp hboth.2 i
          (Finset.mem_sdiff.mpr ⟨hi, hinot⟩)
        linarith [(Finset.mem_filter.mp hi).2]
      · by_cases hjp : j ∈ posSites
        · exact (Finset.mem_filter.mp hjp).2.le
        · have hneg : ∀ k ∈ J \ posSites, 0 ≤ -r k := fun k hk ↦ neg_nonneg.mpr (hsdiffJ k hk)
          have h0 := neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hneg).mp
            (by simp [hboth.1]) j (Finset.mem_sdiff.mpr ⟨hj, hjp⟩))
          linarith
    · rintro ⟨hsub, hnonneg⟩
      rw [← sum_sdiff_add_sum_inter J posSites, Finset.inter_eq_right.mpr hsub]
      have hsdiff0 : ∑ j ∈ J \ posSites, r j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm
          (not_lt.mp fun hp ↦
            (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
          (hnonneg j (Finset.mem_sdiff.mp hj).1)
      linarith
  · refine ⟨fun heq ↦ ?_, fun hJtop ↦ hJtop.sum_eq hI⟩
    have hI' := hI; simp only [isTopPositiveSubset_iff, posSites, hle, ↓reduceIte] at hI' ⊢
    rcases hI' with ⟨hIcard, hIsub, hIdom⟩
    by_cases hm0 : m = 0
    · subst hm0; rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hJ)]
      exact ⟨rfl, Finset.empty_subset _, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
    · obtain ⟨i₀, hi₀I, hi₀min⟩ :=
        Finset.exists_min_image I r (Finset.card_pos.mp (hIcard ▸ Nat.pos_of_ne_zero hm0))
      have hi₀pos : 0 < r i₀ := (Finset.mem_filter.mp (hIsub hi₀I)).2
      have hsdiff_eq : ∑ j ∈ J \ I, r j = ∑ i ∈ I \ J, r i := by
        have h1 := sum_sdiff_add_sum_inter J I r; have h2 := sum_sdiff_add_sum_inter I J r
        rw [Finset.inter_comm] at h1; linarith
      have hle1 : ∑ j ∈ J \ I, r j ≤ ((J \ I).card : ℝ) * r i₀ := by
        simpa using Finset.sum_le_sum fun j hj ↦ hIdom i₀ hi₀I j (Finset.mem_sdiff.mp hj).2
      have hle2 : ((J \ I).card : ℝ) * r i₀ ≤ ((I \ J).card : ℝ) * r i₀ :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_sdiff_le_of_card_le (hIcard ▸ hJ))) hi₀pos.le
      have hle3 : ((I \ J).card : ℝ) * r i₀ ≤ ∑ i ∈ I \ J, r i := by
        simpa using Finset.sum_le_sum fun i hi ↦ hi₀min i (Finset.mem_sdiff.mp hi).1
      have hcard_sdiff_eq : (J \ I).card = (I \ J).card :=
        Nat.cast_injective (mul_right_cancel₀ hi₀pos.ne' (by linarith))
      have hJcard : J.card = m :=
        le_antisymm hJ (hIcard ▸ le_of_not_gt fun hlt ↦
          (lt_of_lt_of_le (by
            have h1 := Finset.card_sdiff_add_card_inter J I
            have h2 := Finset.card_sdiff_add_card_inter I J
            rw [Finset.inter_comm] at h1; omega) hcard_sdiff_eq.ge).false)
      have hj_eq : ∀ j ∈ J \ I, r j = r i₀ := fun j hj ↦ by
        have hsum0 : ∑ k ∈ J \ I, (r i₀ - r k) = 0 := by rw [Finset.sum_sub_distrib]; simp; linarith
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          sub_nonneg.mpr (hIdom i₀ hi₀I k (Finset.mem_sdiff.mp hk).2)).mp hsum0 j hj]
      have hi_eq : ∀ i ∈ I \ J, r i = r i₀ := fun i hi ↦ by
        have hsum0 : ∑ k ∈ I \ J, (r k - r i₀) = 0 := by rw [Finset.sum_sub_distrib]; simp; linarith
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
          sub_nonneg.mpr (hi₀min k (Finset.mem_sdiff.mp hk).1)).mp hsum0 i hi]
      refine ⟨hJcard, fun j hj ↦ ?_, fun j hj k hk ↦ ?_⟩
      · exact if hjI : j ∈ I then hIsub hjI else Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, (hj_eq j (Finset.mem_sdiff.mpr ⟨hj, hjI⟩)).symm ▸ hi₀pos⟩
      · exact (if hkI : k ∈ I then (hi_eq k (Finset.mem_sdiff.mpr ⟨hkI, hk⟩)).le
          else hIdom i₀ hi₀I k hkI).trans
          (if hjI : j ∈ I then hi₀min j hjI else (hj_eq j (Finset.mem_sdiff.mpr ⟨hj, hjI⟩)).ge)

/-- Strict optimality when more than `m` sites are strictly positive. -/
theorem IsTopPositiveSubset.sum_lt_of_lt_card {n : ℕ} {r : Fin n → ℝ} {m : ℕ}
    {I J : Finset (Fin n)} (hI : IsTopPositiveSubset r m I) (hJ : J.card ≤ m)
    (hlt : m < (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card)
    (hnot : ¬ IsTopPositiveSubset r m J) : ∑ j ∈ J, r j < ∑ i ∈ I, r i := by
  refine lt_of_le_of_ne (hI.sum_le hJ) fun heq ↦ hnot ?_
  have hiff := (hI.sum_eq_iff hJ).mp heq
  have hnle : ¬ (Finset.univ.filter (fun i : Fin n ↦ 0 < r i)).card ≤ m := not_le.mpr hlt
  simp only [hnle, ↓reduceIte] at hiff; exact hiff

/-- Strict optimality when no site has zero reward (`∀ i, r i ≠ 0`). -/
theorem IsTopPositiveSubset.sum_lt_of_ne_zero {n : ℕ} {r : Fin n → ℝ} {m : ℕ}
    {I J : Finset (Fin n)} (hI : IsTopPositiveSubset r m I) (hJ : J.card ≤ m)
    (hnz : ∀ i : Fin n, r i ≠ 0) (hnot : ¬ IsTopPositiveSubset r m J) :
    ∑ j ∈ J, r j < ∑ i ∈ I, r i := by
  refine lt_of_le_of_ne (hI.sum_le hJ) fun heq ↦ hnot ?_
  have hiff := (hI.sum_eq_iff hJ).mp heq
  split_ifs at hiff with hle
  · rw [isTopPositiveSubset_iff]; simp only [hle, ↓reduceIte]
    exact Finset.Subset.antisymm
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_le_of_ne (hiff.2 j hj) (hnz j).symm⟩) hiff.1
  · exact hiff

section AlgorithmOne

variable {n k : ℕ}

/-- Pointwise optimality predicate for deterministic tagging strategies under budget `m`. -/
def IsAlgorithmOneStrategy (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) : Prop :=
  ∀ s : TFSignal n, IsTopPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m (I s)

theorem isAlgorithmOneStrategy_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmOneStrategy a b c d π m I =
      ∀ s : TFSignal n, IsTopPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m (I s) := by rfl

@[simp, grind =] theorem isAlgorithmOneStrategy_iff (a b c d : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (m : ℕ) (I : TFSignal n → Finset (Fin n)) :
    IsAlgorithmOneStrategy a b c d π m I ↔
      ∀ s : TFSignal n, IsTopPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m (I s) := by rfl

/-- Every strategy satisfying `IsAlgorithmOneStrategy` places at most `m` tags for every signal. -/
theorem IsAlgorithmOneStrategy.card_le {a b c d : Fin n → ℝ} {π : PMF (TFAllocation n k)} {m : ℕ}
    {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmOneStrategy a b c d π m I)
    (s : TFSignal n) : (I s).card ≤ m := (hI s).card_le

/-- Canonical deterministic optimal strategy selecting `topPositiveSubset` at each signal `s`. -/
noncomputable def algorithmOneStrategy (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (s : TFSignal n) : Finset (Fin n) :=
  topPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m

theorem algorithmOneStrategy_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (s : TFSignal n) : algorithmOneStrategy a b c d π m s =
      topPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m := by rfl

/-- `algorithmOneStrategy` satisfies `IsAlgorithmOneStrategy`. -/
theorem isAlgorithmOneStrategy_algorithmOneStrategy (a b c d : Fin n → ℝ)
    (π : PMF (TFAllocation n k)) (m : ℕ) :
    IsAlgorithmOneStrategy a b c d π m (algorithmOneStrategy a b c d π m) :=
  fun s ↦ isTopPositiveSubset_topPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m

/-- `algorithmOneStrategy` places at most `m` tags for every signal `s`. -/
theorem card_algorithmOneStrategy_le (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (s : TFSignal n) : (algorithmOneStrategy a b c d π m s).card ≤ m :=
  (isAlgorithmOneStrategy_algorithmOneStrategy a b c d π m).card_le s

/-- Conditional optimal expected reward $R(s, \pi)$ given observed signal `s` and budget `m`. -/
noncomputable def tfSignalOptReward (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (s : TFSignal n) : ℝ :=
  ∑ i ∈ algorithmOneStrategy a b c d π m s, tfSiteReward a b c d π i s

theorem tfSignalOptReward_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ)
    (s : TFSignal n) : tfSignalOptReward a b c d π m s =
      ∑ i ∈ algorithmOneStrategy a b c d π m s, tfSiteReward a b c d π i s := by rfl

/-- Tie-invariance of `tfSignalOptReward` across all greedy top-positive selections `Is`. -/
theorem tfSignalOptReward_eq_sum_of_isTopPositiveSubset {a b c d : Fin n → ℝ}
    {π : PMF (TFAllocation n k)} {m : ℕ} {s : TFSignal n} {Is : Finset (Fin n)}
    (hIs : IsTopPositiveSubset (fun i ↦ tfSiteReward a b c d π i s) m Is) :
    tfSignalOptReward a b c d π m s = ∑ i ∈ Is, tfSiteReward a b c d π i s :=
  (isAlgorithmOneStrategy_algorithmOneStrategy a b c d π m s).sum_eq hIs

/-- Unconditional optimal expected reward $R_{\mathrm{opt}}(\pi)$ under budget `m`. -/
noncomputable def tfOptimalReward (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ) : ℝ :=
  ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
    tfSignalOptReward a b c d π m s * (π γ).toReal * tfCondSignalProb a b γ.1 s

theorem tfOptimalReward_def (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k)) (m : ℕ) :
    tfOptimalReward a b c d π m =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        tfSignalOptReward a b c d π m s * (π γ).toReal * tfCondSignalProb a b γ.1 s := by rfl

/-- Marginal-weighted expansion $R_{\mathrm{opt}}(\pi) = \sum_{s} R(s, \pi) p(s \mid \pi)$. -/
theorem tfOptimalReward_eq_sum_tfMarginalProb (a b c d : Fin n → ℝ) (π : PMF (TFAllocation n k))
    (m : ℕ) : tfOptimalReward a b c d π m =
      ∑ s : TFSignal n, tfSignalOptReward a b c d π m s * tfMarginalProb a b π s := by
  rw [tfOptimalReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← tfMarginalProb_eq_sum_mul]

/-- Tie-invariance of `tfOptimalReward` across all `IsAlgorithmOneStrategy` selections. -/
theorem tfOptimalReward_eq_sum_of_isAlgorithmOneStrategy {a b c d : Fin n → ℝ}
    {π : PMF (TFAllocation n k)} {m : ℕ} {I : TFSignal n → Finset (Fin n)}
    (hI : IsAlgorithmOneStrategy a b c d π m I) :
    tfOptimalReward a b c d π m =
      ∑ s : TFSignal n, ∑ γ : TFAllocation n k,
        (∑ i ∈ I s, tfSiteReward a b c d π i s) * (π γ).toReal * tfCondSignalProb a b γ.1 s := by
  rw [tfOptimalReward_def]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [tfSignalOptReward_eq_sum_of_isTopPositiveSubset (hI s)]

/-- Every `IsAlgorithmOneStrategy` strategy achieves `tfOptimalReward` for $a_i, b_i \in [0, 1]$. -/
theorem tfStrategyExpectedReward_eq_tfOptimalReward {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    {m : ℕ} {I : TFSignal n → Finset (Fin n)} (hI : IsAlgorithmOneStrategy a b c d π m I) :
    tfStrategyExpectedReward a b c d π I = tfOptimalReward a b c d π m := by
  rw [tfStrategyExpectedReward_eq_sum_tfSiteReward c d ha hb π I,
    tfOptimalReward_eq_sum_of_isAlgorithmOneStrategy hI]

/-- Every budget-feasible deterministic strategy `J` achieves at most `tfOptimalReward`. -/
theorem tfStrategyExpectedReward_le_tfOptimalReward {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    {m : ℕ} {J : TFSignal n → Finset (Fin n)} (hJ : ∀ s, (J s).card ≤ m) :
    tfStrategyExpectedReward a b c d π J ≤ tfOptimalReward a b c d π m := by
  rw [tfStrategyExpectedReward_eq_sum_tfSiteReward c d ha hb π J, tfOptimalReward_def]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((isAlgorithmOneStrategy_algorithmOneStrategy a b c d π m s).sum_le (hJ s))
    (tfJointProb_nonneg ha hb π γ s)

/-- Deterministic optimality: any `IsAlgorithmOneStrategy` strategy `I` maximizes
`tfStrategyExpectedReward` over all deterministic strategies `J` placing at most `m` tags. -/
theorem tfStrategyExpectedReward_le_of_isAlgorithmOneStrategy {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    {m : ℕ} {I J : TFSignal n → Finset (Fin n)}
    (hI : IsAlgorithmOneStrategy a b c d π m I) (hJ : ∀ s, (J s).card ≤ m) :
    tfStrategyExpectedReward a b c d π J ≤ tfStrategyExpectedReward a b c d π I := by
  rw [tfStrategyExpectedReward_eq_tfOptimalReward c d ha hb π hI]
  exact tfStrategyExpectedReward_le_tfOptimalReward c d ha hb π hJ

/-- Randomized optimality: any randomized strategy `μ` placing at most `m` tags achieves expected
reward at most `tfOptimalReward` whenever $0 \le a_i, b_i \le 1$. -/
theorem tfRandStrategyExpectedReward_le_tfOptimalReward {m : ℕ} {a b : Fin n → ℝ} (c d : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (π : PMF (TFAllocation n k))
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward a b c d π μ ≤ tfOptimalReward a b c d π m := by
  rw [tfRandStrategyExpectedReward_eq_sum_tfSiteReward c d ha hb π μ, tfOptimalReward_def]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun γ _ ↦ ?_
  have hopt : (∑ A : {A : Finset (Fin n) // A.card ≤ m},
      (μ s A).toReal * ∑ i ∈ A.1, tfSiteReward a b c d π i s) ≤
      tfSignalOptReward a b c d π m s :=
    (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
      ((isAlgorithmOneStrategy_algorithmOneStrategy a b c d π m s).sum_le A.2)
      (toReal_pmf_nonneg (μ s) A)).trans_eq
      (by rw [← tfSignalOptReward_def, ← Finset.sum_mul, sum_toReal_pmf, one_mul])
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hopt (tfJointProb_nonneg ha hb π γ s)

/-- Any deterministic `IsAlgorithmOneStrategy` strategy `I` maximizes expected total reward over all
randomized strategies `μ` respecting tag budget `m`. -/
theorem tfRandStrategyExpectedReward_le_of_isAlgorithmOneStrategy {m : ℕ} {a b : Fin n → ℝ}
    (c d : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (π : PMF (TFAllocation n k)) {I : TFSignal n → Finset (Fin n)}
    (hI : IsAlgorithmOneStrategy a b c d π m I)
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward a b c d π μ ≤ tfStrategyExpectedReward a b c d π I := by
  rw [tfStrategyExpectedReward_eq_tfOptimalReward c d ha hb π hI]
  exact tfRandStrategyExpectedReward_le_tfOptimalReward c d ha hb π μ

end AlgorithmOne

end Papers.arxiv_2608_29390
