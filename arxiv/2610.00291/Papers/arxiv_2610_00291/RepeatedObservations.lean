module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_00291.DirectBinary
public import Papers.arxiv_2610_00291.SymmetricFrontier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Repeated Noisy Binary Symmetric Observations

Formalization of Section 6 (`Repeated noisy observations`) of *When Information Is Not Enough:
Accuracy-Constrained Thermodynamic Costs of Binary Classification* (`arXiv:2610.00291v1`).

## Main declarations

- Section 6.1 (`Binomial experiment`): `repeatedBSCChannel`, `hammingCount`, `bitNot`,
  `isSymmBinaryExperiment_repeatedBSCChannel`, `binomLikeOne`, `binomLikeZero`,
  `binomCountWeight`, `binomCountScore`, `binomCountScore_strictMonoOn`,
  `bayesFloor_repeatedBSCChannel`, `symmetrizeByCount`, `isEncoder_symmetrizeByCount`,
  `encoderMass_symmetrizeByCount`, `encoderContrast_symmetrizeByCount`,
  `bayesRisk_symmetrizeByCount`, `targetMI_symmetrizeByCount`.
- Section 6.2 (`Same Bayes error, different transport costs`):
  `bayesFloor_repeatedBSCChannel_one`, `bayesFloor_repeatedBSCChannel_two`,
  `confidenceFrontier_repeatedBSCChannel_one`, `taskOptTransport_repeatedBSCChannel_one`,
  `repeatedBSCChannel_one_floor_eq`, `confidenceFrontier_repeatedBSCChannel_two`,
  `taskOptTransport_repeatedBSCChannel_two`, `repeatedBSCChannel_two_floor_gap`,
  `repeatedBSCChannel_two_lt_one`, `repeatedBSCChannel_point_two_at_point_two`,
  `repeatedBSCChannel_point_two_at_quarter`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_00291

/-! ### Section 6.1: Repeated i.i.d. BSC($\nu$) experiment and binomial count statistics -/

section BinomialExperiment

/-- Repeated i.i.d. $\mathrm{BSC}(\nu)$ observation channel $W^n : \{0, 1\} \to
\mathrm{PMF}(\{0, 1\}^n)$, where $X_1, \ldots, X_n$ are conditionally independent given $Y$ with
crossover probability $\nu \in [0, 1]$. -/
def repeatedBSCChannel (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    DiscreteChannel Bool (Fin n → Bool) :=
  fun y ↦ PMF.pi fun _ : Fin n ↦ binarySymmetricChannel ν hν0 hν1 y

/-- Definitional expansion of `repeatedBSCChannel`. -/
lemma repeatedBSCChannel_def (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    repeatedBSCChannel n ν hν0 hν1 =
      fun y ↦ PMF.pi fun _ : Fin n ↦ binarySymmetricChannel ν hν0 hν1 y := by rfl

@[simp, grind =]
theorem repeatedBSCChannel_apply (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (y : Bool) (x : Fin n → Bool) :
    repeatedBSCChannel n ν hν0 hν1 y x =
      ∏ i : Fin n, ENNReal.ofReal (if x i = y then 1 - ν else ν) := by
  rw [repeatedBSCChannel_def, PMF.pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦ binarySymmetricChannel_apply ν hν0 hν1 y (x i)

/-- Real-valued transition probability of `repeatedBSCChannel n ν hν0 hν1`. -/
theorem toReal_repeatedBSCChannel_apply (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (y : Bool) (x : Fin n → Bool) :
    (repeatedBSCChannel n ν hν0 hν1 y x).toReal =
      ∏ i : Fin n, (if x i = y then 1 - ν else ν) := by
  rw [repeatedBSCChannel_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hν1)
  · exact ENNReal.toReal_ofReal hν0

private lemma sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have h1 : (∑ x : α, p x) = 1 := (tsum_fintype p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), h1, ENNReal.toReal_one]

/-- Hamming count $j(x) = \sum_{i=1}^n \mathbf{1}_{\{x_i = 1\}}$ of a binary sequence
$x \in \{0, 1\}^n$. -/
def hammingCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

/-- Definitional expansion of `hammingCount`. -/
lemma hammingCount_def {n : ℕ} (x : Fin n → Bool) :
    hammingCount x = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by rfl

/-- Bitwise negation $T(x) = (\neg x_1, \ldots, \neg x_n)$ on $\{0, 1\}^n$. -/
def bitNot {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i ↦ !x i

/-- Definitional expansion of `bitNot`. -/
lemma bitNot_def {n : ℕ} (x : Fin n → Bool) : bitNot x = fun i ↦ !x i := by rfl

@[simp, grind =]
theorem bitNot_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) : bitNot x i = !x i := by rfl

/-- Bitwise negation `bitNot` is an involution on `Fin n → Bool`. -/
theorem bitNot_involutive (n : ℕ) : Function.Involutive (@bitNot n) := fun x ↦ by
  funext i; simp [bitNot_apply]

/-- `hammingCount x` is at most the sequence length `n`. -/
theorem hammingCount_le {n : ℕ} (x : Fin n → Bool) : hammingCount x ≤ n := by
  rw [hammingCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

private lemma card_filter_not_true {n : ℕ} (x : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin n ↦ ¬(x i = true)).card = n - hammingCount x := by
  have hsum := Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ x i = true)
    (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin, ← hammingCount_def] at hsum; omega

/-- Negating every bit transforms Hamming count $j$ into $n - j$. -/
theorem hammingCount_bitNot {n : ℕ} (x : Fin n → Bool) :
    hammingCount (bitNot x) = n - hammingCount x := by
  rw [hammingCount_def, ← card_filter_not_true x]; congr 1

/-- Conditional likelihood $W^n(x \mid 1) = (1 - \nu)^{j(x)} \nu^{n - j(x)}$. -/
theorem toReal_repeatedBSCChannel_true (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (x : Fin n → Bool) :
    (repeatedBSCChannel n ν hν0 hν1 true x).toReal =
      (1 - ν) ^ hammingCount x * ν ^ (n - hammingCount x) := by
  rw [toReal_repeatedBSCChannel_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x i = true)]
  congr 1
  · rw [hammingCount_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  · rw [← card_filter_not_true x, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]

/-- Conditional likelihood $W^n(x \mid 0) = \nu^{j(x)} (1 - \nu)^{n - j(x)}$. -/
theorem toReal_repeatedBSCChannel_false (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (x : Fin n → Bool) :
    (repeatedBSCChannel n ν hν0 hν1 false x).toReal =
      ν ^ hammingCount x * (1 - ν) ^ (n - hammingCount x) := by
  rw [toReal_repeatedBSCChannel_apply,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ x i = true)]
  congr 1
  · rw [hammingCount_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  · rw [← card_filter_not_true x, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]

/-- Binomial count likelihood $p_1(j) = \binom{n}{j} (1 - \nu)^j \nu^{n - j}$ under $Y = 1$. -/
def binomLikeOne (n : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * (1 - ν) ^ j * ν ^ (n - j)

/-- Definitional expansion of `binomLikeOne`. -/
lemma binomLikeOne_def (n : ℕ) (ν : ℝ) (j : ℕ) :
    binomLikeOne n ν j = (Nat.choose n j : ℝ) * (1 - ν) ^ j * ν ^ (n - j) := by rfl

/-- Binomial count likelihood $p_0(j) = \binom{n}{j} \nu^j (1 - \nu)^{n - j}$ under $Y = 0$. -/
def binomLikeZero (n : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j)

/-- Definitional expansion of `binomLikeZero`. -/
lemma binomLikeZero_def (n : ℕ) (ν : ℝ) (j : ℕ) :
    binomLikeZero n ν j = (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j) := by rfl

/-- Marginal probability mass $w_j = \frac{1}{2}(p_1(j) + p_0(j))$ of Hamming count $j$. -/
def binomCountWeight (n : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  (binomLikeOne n ν j + binomLikeZero n ν j) / 2

/-- Definitional expansion of `binomCountWeight`. -/
lemma binomCountWeight_def (n : ℕ) (ν : ℝ) (j : ℕ) :
    binomCountWeight n ν j = (binomLikeOne n ν j + binomLikeZero n ν j) / 2 := by rfl

/-- Posterior confidence score $s_j = \frac{p_1(j) - p_0(j)}{p_1(j) + p_0(j)}$ of Hamming count $j$.
-/
def binomCountScore (n : ℕ) (ν : ℝ) (j : ℕ) : ℝ :=
  (binomLikeOne n ν j - binomLikeZero n ν j) / (binomLikeOne n ν j + binomLikeZero n ν j)

/-- Definitional expansion of `binomCountScore`. -/
lemma binomCountScore_def (n : ℕ) (ν : ℝ) (j : ℕ) :
    binomCountScore n ν j =
      (binomLikeOne n ν j - binomLikeZero n ν j) / (binomLikeOne n ν j + binomLikeZero n ν j) := by
  rfl

/-- Symmetry $p_1(n - j) = p_0(j)$ for $j \le n$. -/
theorem binomLikeOne_sub (n : ℕ) (ν : ℝ) {j : ℕ} (hj : j ≤ n) :
    binomLikeOne n ν (n - j) = binomLikeZero n ν j := by
  rw [binomLikeOne_def, binomLikeZero_def, Nat.choose_symm hj, Nat.sub_sub_self hj]; ring

/-- Symmetry $p_0(n - j) = p_1(j)$ for $j \le n$. -/
theorem binomLikeZero_sub (n : ℕ) (ν : ℝ) {j : ℕ} (hj : j ≤ n) :
    binomLikeZero n ν (n - j) = binomLikeOne n ν j := by
  rw [← binomLikeOne_sub n ν (Nat.sub_le n j), Nat.sub_sub_self hj]

/-- The number of binary sequences in `{0, 1}^n` with Hamming count `j` is `Nat.choose n j`. -/
theorem card_filter_hammingCount_eq (n j : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j).card = Nat.choose n j := by
  calc (Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j).card
      = ((Finset.univ : Finset (Fin n)).powersetCard j).card := by
          refine Finset.card_bij
            (fun (x : Fin n → Bool) _ ↦ Finset.univ.filter fun i : Fin n ↦ x i = true) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ h; funext i
            have hi : (x₁ i = true) ↔ (x₂ i = true) := by simpa using Finset.ext_iff.mp h i
            cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
          · intro s hs; rw [Finset.mem_powersetCard] at hs
            refine ⟨fun i ↦ decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by ext i; simp⟩
            rw [hammingCount_def,
              show (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ s) = true) = s by ext i; simp,
              hs.2]
    _ = Nat.choose n j := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Under `repeatedBSCChannel n ν hν0 hν1`, the observation weight `obsWeight` depends only on
`hammingCount x`. -/
theorem obsWeight_repeatedBSCChannel (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (x : Fin n → Bool) :
    obsWeight (repeatedBSCChannel n ν hν0 hν1) x =
      (ν ^ hammingCount x * (1 - ν) ^ (n - hammingCount x) +
        (1 - ν) ^ hammingCount x * ν ^ (n - hammingCount x)) / 2 := by
  rw [obsWeight_def, toReal_repeatedBSCChannel_false, toReal_repeatedBSCChannel_true]

/-- Summing `obsWeight` over all sequences of Hamming count `j` gives `binomCountWeight n ν j`. -/
theorem sum_obsWeight_hammingCount_eq (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (j : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x) = binomCountWeight n ν j := by
  have hterm : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      obsWeight (repeatedBSCChannel n ν hν0 hν1) x =
        (ν ^ j * (1 - ν) ^ (n - j) + (1 - ν) ^ j * ν ^ (n - j)) / 2 := fun x hx ↦ by
    rw [obsWeight_repeatedBSCChannel, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_hammingCount_eq, nsmul_eq_mul,
    binomCountWeight_def, binomLikeOne_def, binomLikeZero_def]; ring

private lemma binomCountScore_eq_ratio {n : ℕ} (ν : ℝ) {j : ℕ} (hj : j ≤ n) :
    binomCountScore n ν j =
      ((1 - ν) ^ j * ν ^ (n - j) - ν ^ j * (1 - ν) ^ (n - j)) /
        ((1 - ν) ^ j * ν ^ (n - j) + ν ^ j * (1 - ν) ^ (n - j)) := by
  rw [binomCountScore_def, binomLikeOne_def, binomLikeZero_def]
  have hc : (Nat.choose n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  rw [show (Nat.choose n j : ℝ) * (1 - ν) ^ j * ν ^ (n - j) -
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j) =
      (Nat.choose n j : ℝ) * ((1 - ν) ^ j * ν ^ (n - j) - ν ^ j * (1 - ν) ^ (n - j)) by ring,
    show (Nat.choose n j : ℝ) * (1 - ν) ^ j * ν ^ (n - j) +
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j) =
      (Nat.choose n j : ℝ) * ((1 - ν) ^ j * ν ^ (n - j) + ν ^ j * (1 - ν) ^ (n - j)) by ring,
    mul_div_mul_left _ _ hc]

/-- For `0 < ν < 1`, the posterior score `postScore` of `x` equals
`binomCountScore n ν (hammingCount x)`. -/
theorem postScore_repeatedBSCChannel {n : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (x : Fin n → Bool) :
    postScore (repeatedBSCChannel n ν hν0.le hν1.le) x =
      binomCountScore n ν (hammingCount x) := by
  rw [postScore_def, toReal_repeatedBSCChannel_false, toReal_repeatedBSCChannel_true,
    binomCountScore_eq_ratio ν (hammingCount_le x)]; congr 1; ring

/-- For `0 < n` and `0 < ν < 1 / 2`, `repeatedBSCChannel n ν hν0 hν1` with bitwise negation `bitNot`
is an informative symmetric binary observation experiment. -/
theorem isSymmBinaryExperiment_repeatedBSCChannel {n : ℕ} (hn : 0 < n) {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    IsSymmBinaryExperiment
      (repeatedBSCChannel n ν (by linarith) (by linarith)) bitNot := by
  have hν_le : ν ≤ 1 := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hw_pos : ∀ z : Fin n → Bool,
      0 < obsWeight (repeatedBSCChannel n ν hν0.le hν_le) z := fun z ↦ by
    rw [obsWeight_repeatedBSCChannel]
    have hp1 := mul_pos (pow_pos hν0 (hammingCount z)) (pow_pos h1ν (n - hammingCount z))
    have hp2 := mul_pos (pow_pos h1ν (hammingCount z)) (pow_pos hν0 (n - hammingCount z)); linarith
  refine isSymmBinaryExperiment_iff.mpr ⟨bitNot_involutive n, fun x ↦ ?_, hw_pos, ?_⟩
  · simp only [repeatedBSCChannel_apply, bitNot_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; by_cases hxi : x i <;> simp [hxi]
  · let xAll : Fin n → Bool := fun _ ↦ true
    have hcount_all : hammingCount xAll = n := by simp [hammingCount_def, xAll]
    have hscore_pos : 0 < postScore (repeatedBSCChannel n ν hν0.le hν_le) xAll := by
      simp only [postScore_def, toReal_repeatedBSCChannel_false, toReal_repeatedBSCChannel_true,
        hcount_all, Nat.sub_self, pow_zero, mul_one]
      exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hν0.le hn.ne'))
        (add_pos (pow_pos hν0 n) (pow_pos h1ν n))
    rw [totalContrast_def]
    exact lt_of_lt_of_le (mul_pos (hw_pos xAll) (lt_max_of_lt_left hscore_pos))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (obsWeight_nonneg _ x) (le_max_right _ _))
        (Finset.mem_univ xAll))

/-- For `0 < ν < 1 / 2`, the posterior score $s_j$ is strictly increasing in the Hamming count
$j \in \{0, \ldots, n\}$. -/
theorem binomCountScore_strictMonoOn {n : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    StrictMonoOn (binomCountScore n ν) (Iic n) := by
  intro j₁ hj₁ j₂ hj₂ hlt; rw [mem_Iic] at hj₁ hj₂
  rw [binomCountScore_eq_ratio ν hj₁, binomCountScore_eq_ratio ν hj₂]
  have h1ν : 0 < 1 - ν := by linarith
  set a₁ := (1 - ν) ^ j₁ * ν ^ (n - j₁); set b₁ := ν ^ j₁ * (1 - ν) ^ (n - j₁)
  set a₂ := (1 - ν) ^ j₂ * ν ^ (n - j₂); set b₂ := ν ^ j₂ * (1 - ν) ^ (n - j₂)
  rw [div_lt_div_iff₀ (add_pos (mul_pos (pow_pos h1ν _) (pow_pos hν0 _))
        (mul_pos (pow_pos hν0 _) (pow_pos h1ν _)))
      (add_pos (mul_pos (pow_pos h1ν _) (pow_pos hν0 _))
        (mul_pos (pow_pos hν0 _) (pow_pos h1ν _)))]
  have he : j₂ + (n - j₁) = ((n - j₂) + j₁) + 2 * (j₂ - j₁) := by omega
  have h1 : b₂ * a₁ =
      ((1 - ν) ^ ((n - j₂) + j₁) * ν ^ ((n - j₂) + j₁)) * ν ^ (2 * (j₂ - j₁)) := by
    dsimp [b₂, a₁]; rw [show ν ^ j₂ * (1 - ν) ^ (n - j₂) * ((1 - ν) ^ j₁ * ν ^ (n - j₁)) =
      (1 - ν) ^ ((n - j₂) + j₁) * ν ^ (j₂ + (n - j₁)) by rw [pow_add, pow_add]; ring, he,
      pow_add]; ring
  have h2 : a₂ * b₁ =
      ((1 - ν) ^ ((n - j₂) + j₁) * ν ^ ((n - j₂) + j₁)) * (1 - ν) ^ (2 * (j₂ - j₁)) := by
    dsimp [a₂, b₁]; rw [show (1 - ν) ^ j₂ * ν ^ (n - j₂) * (ν ^ j₁ * (1 - ν) ^ (n - j₁)) =
      (1 - ν) ^ (j₂ + (n - j₁)) * ν ^ ((n - j₂) + j₁) by rw [pow_add, pow_add]; ring, he,
      pow_add]; ring
  have hcross : b₂ * a₁ < a₂ * b₁ := by
    rw [h1, h2]; exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) hν0.le (by omega))
      (mul_pos (pow_pos h1ν _) (pow_pos hν0 _))
  nlinarith

private lemma sum_filter_hammingCount_toReal_false {n : ℕ} {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P (hammingCount x)),
        (repeatedBSCChannel n ν hν0 hν1 false x).toReal) =
      ∑ j ∈ (Finset.range (n + 1)).filter P,
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j) := by
  have hmap : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ P (hammingCount x)),
      hammingCount x ∈ (Finset.range (n + 1)).filter P := fun x hx ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨Nat.lt_succ_of_le (hammingCount_le x), hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hf : ((Finset.univ.filter fun x : Fin n → Bool ↦ P (hammingCount x)).filter
      fun x ↦ hammingCount x = j) =
      Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hj).2, h⟩⟩
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
      (repeatedBSCChannel n ν hν0 hν1 false x).toReal = ν ^ j * (1 - ν) ^ (n - j) := fun x hx ↦ by
    rw [toReal_repeatedBSCChannel_false, (Finset.mem_filter.mp hx).2]
  rw [hf, Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_hammingCount_eq,
    nsmul_eq_mul, mul_assoc]

/-- Exact Bayes error floor $r_n = \mathbb{P}(\mathrm{Bin}(n, \nu) > n / 2) +
\frac{1}{2} \mathbb{P}(\mathrm{Bin}(n, \nu) = n / 2)$ for $n$ i.i.d. $\mathrm{BSC}(\nu)$
observations with $0 < \nu < 1 / 2$. -/
theorem bayesFloor_repeatedBSCChannel (n : ℕ) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    bayesFloor (repeatedBSCChannel n ν (by linarith) (by linarith)) =
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ n < 2 * j),
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j)) +
      (1 / 2) * (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 2 * j = n),
        (Nat.choose n j : ℝ) * ν ^ j * (1 - ν) ^ (n - j)) := by
  let W := repeatedBSCChannel n ν (by linarith) (by linarith)
  have h1ν : 0 < 1 - ν := by linarith
  have hscore_pos_iff : ∀ x : Fin n → Bool, 0 < postScore W x ↔ n < 2 * hammingCount x := by
    intro x; rw [postScore_def, toReal_repeatedBSCChannel_false, toReal_repeatedBSCChannel_true]
    set j := hammingCount x; have hj : j ≤ n := hammingCount_le x
    rw [div_pos_iff_of_pos_right (add_pos (mul_pos (pow_pos hν0 _) (pow_pos h1ν _))
      (mul_pos (pow_pos h1ν _) (pow_pos hν0 _))), sub_pos]
    constructor
    · intro hlt; by_contra hle; have he : n - j = j + (n - 2 * j) := by omega
      rw [show (1 - ν) ^ j * ν ^ (n - j) = ((1 - ν) ^ j * ν ^ j) * ν ^ (n - 2 * j) by
            rw [he, pow_add]; ring,
          show ν ^ j * (1 - ν) ^ (n - j) = ((1 - ν) ^ j * ν ^ j) * (1 - ν) ^ (n - 2 * j) by
            rw [he, pow_add]; ring] at hlt
      have hpow := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hν0.le (by linarith : ν ≤ 1 - ν) (n - 2 * j))
        (mul_nonneg (pow_nonneg h1ν.le j) (pow_nonneg hν0.le j)); linarith
    · intro hgt; have he1 : j = (n - j) + (2 * j - n) := by omega
      rw [show ν ^ j * (1 - ν) ^ (n - j) = ((1 - ν) ^ (n - j) * ν ^ (n - j)) * ν ^ (2 * j - n) by
            rw [show ν ^ j = ν ^ (n - j) * ν ^ (2 * j - n) by rw [← pow_add, ← he1]]; ring,
          show (1 - ν) ^ j * ν ^ (n - j) =
              ((1 - ν) ^ (n - j) * ν ^ (n - j)) * (1 - ν) ^ (2 * j - n) by
            rw [show (1 - ν) ^ j = (1 - ν) ^ (n - j) * (1 - ν) ^ (2 * j - n) by
              rw [← pow_add, ← he1]]; ring]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) hν0.le (by omega))
        (mul_pos (pow_pos h1ν _) (pow_pos hν0 _))
  let S_gt := Finset.univ.filter fun x : Fin n → Bool ↦ n < 2 * hammingCount x
  let S_eq := Finset.univ.filter fun x : Fin n → Bool ↦ 2 * hammingCount x = n
  let S_lt := Finset.univ.filter fun x : Fin n → Bool ↦ 2 * hammingCount x < n
  have hpart : (∑ x : Fin n → Bool, (W true x).toReal) =
      (∑ x ∈ S_gt, (W true x).toReal) + (∑ x ∈ S_eq, (W true x).toReal) +
        ∑ x ∈ S_lt, (W true x).toReal := by
    have hnot : (Finset.univ.filter fun x : Fin n → Bool ↦ ¬(n < 2 * hammingCount x)) =
        S_eq ∪ S_lt := by
      ext x; simp only [S_eq, S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint S_eq S_lt := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [S_eq, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool ↦ n < 2 * hammingCount x), hnot, Finset.sum_union hdisj, add_assoc]
  have hsum1 : (∑ x : Fin n → Bool, (W true x).toReal) = 1 := sum_toReal_pmf (W true)
  have hcontrast : totalContrast W =
      ((∑ x ∈ S_gt, (W true x).toReal) - ∑ x ∈ S_gt, (W false x).toReal) / 2 := by
    rw [totalContrast_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n → Bool ↦ 0 < postScore W x),
      Finset.sum_eq_zero (s := Finset.univ.filter fun x : Fin n → Bool ↦ ¬0 < postScore W x)
        fun x hx ↦ by rw [max_eq_right (not_lt.mp (Finset.mem_filter.mp hx).2), mul_zero],
      add_zero,
      show (Finset.univ.filter fun x : Fin n → Bool ↦ 0 < postScore W x) = S_gt by
        ext x; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, hscore_pos_iff],
      Finset.sum_congr rfl fun x hx ↦ by
        rw [max_eq_left ((hscore_pos_iff x).mpr (Finset.mem_filter.mp hx).2).le,
          obsWeight_mul_postScore],
      ← Finset.sum_sub_distrib, Finset.sum_div]
  have hbij_lt : (∑ x ∈ S_lt, (W true x).toReal) = ∑ x ∈ S_gt, (W false x).toReal := by
    refine Finset.sum_bij (fun x _ ↦ bitNot x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hj := hammingCount_le x; rw [hammingCount_bitNot]; omega
    · intro x₁ _ x₂ _ h; simpa [bitNot_involutive n _] using congrArg bitNot h
    · intro x hx; refine ⟨bitNot x, ?_, bitNot_involutive n x⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hj := hammingCount_le x; rw [hammingCount_bitNot]; omega
    · intro x _; rw [toReal_repeatedBSCChannel_true, toReal_repeatedBSCChannel_false,
        hammingCount_bitNot, Nat.sub_sub_self (hammingCount_le x), mul_comm]
  have heq_row : (∑ x ∈ S_eq, (W true x).toReal) = ∑ x ∈ S_eq, (W false x).toReal :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hj := (Finset.mem_filter.mp hx).2
      rw [toReal_repeatedBSCChannel_true, toReal_repeatedBSCChannel_false,
        show n - hammingCount x = hammingCount x by omega, mul_comm]
  rw [bayesFloor_def, hcontrast,
    ← sum_filter_hammingCount_toReal_false (by linarith) (by linarith) (fun j ↦ n < 2 * j),
    ← sum_filter_hammingCount_toReal_false (by linarith) (by linarith) (fun j ↦ 2 * j = n)]
  change 1 / 2 - ((∑ x ∈ S_gt, (W true x).toReal) - ∑ x ∈ S_gt, (W false x).toReal) / 2 =
    (∑ x ∈ S_gt, (W false x).toReal) + 1 / 2 * ∑ x ∈ S_eq, (W false x).toReal
  linarith

end BinomialExperiment

/-! ### Sufficiency of Hamming count -/

section SufficientStatistic

/-- Count-symmetrized encoder averaging `k` over all binary sequences in `{0, 1}^n` having the
same Hamming count `hammingCount x`. -/
def symmetrizeByCount {n : ℕ} (k : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  let fiber := Finset.univ.filter fun x' : Fin n → Bool ↦ hammingCount x' = hammingCount x
  (∑ x' ∈ fiber, k x') / (fiber.card : ℝ)

/-- Definitional expansion of `symmetrizeByCount`. -/
lemma symmetrizeByCount_def {n : ℕ} (k : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    symmetrizeByCount k x =
      let fiber := Finset.univ.filter fun x' : Fin n → Bool ↦ hammingCount x' = hammingCount x
      (∑ x' ∈ fiber, k x') / (fiber.card : ℝ) := by rfl

/-- `symmetrizeByCount k` depends only on `hammingCount x`. -/
theorem symmetrizeByCount_eq_of_hammingCount_eq {n : ℕ} (k : (Fin n → Bool) → ℝ)
    {x₁ x₂ : Fin n → Bool} (h : hammingCount x₁ = hammingCount x₂) :
    symmetrizeByCount k x₁ = symmetrizeByCount k x₂ := by
  simp only [symmetrizeByCount_def, h]

/-- Count-symmetrizing a valid encoder yields a valid encoder. -/
theorem isEncoder_symmetrizeByCount {n : ℕ} {k : (Fin n → Bool) → ℝ} (hk : IsEncoder k) :
    IsEncoder (symmetrizeByCount k) := by
  refine isEncoder_iff.mpr fun x ↦ ?_
  rw [symmetrizeByCount_def]; dsimp only
  let fiber := Finset.univ.filter fun x' : Fin n → Bool ↦ hammingCount x' = hammingCount x
  have hpos : (0 : ℝ) < (fiber.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, by simp [fiber]⟩)
  refine ⟨div_nonneg (Finset.sum_nonneg fun x' _ ↦ hk.nonneg x') hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc ∑ x' ∈ fiber, k x' ≤ ∑ _x' ∈ fiber, (1 : ℝ) := Finset.sum_le_sum fun x' _ ↦ hk.le_one x'
    _ = (fiber.card : ℝ) := by simp

private lemma sum_fiber_symmetrizeByCount {n : ℕ} (k : (Fin n → Bool) → ℝ) (j : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j),
        symmetrizeByCount k x) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ hammingCount x = j), k x := by
  let fiber := Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j
  by_cases hne : fiber.Nonempty
  · have hpos : (0 : ℝ) < (fiber.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hterm : ∀ x ∈ fiber, symmetrizeByCount k x = (∑ x' ∈ fiber, k x') / (fiber.card : ℝ) :=
      fun x hx ↦ by
        rw [symmetrizeByCount_def]; dsimp only
        have hf : (Finset.univ.filter fun x' : Fin n → Bool ↦ hammingCount x' = hammingCount x) =
            fiber := by ext x'; simp [fiber, (Finset.mem_filter.mp hx).2]
        rw [hf]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [fiber, hne]

/-- Count-symmetrizing an encoder preserves its transported mass under `repeatedBSCChannel`. -/
theorem encoderMass_symmetrizeByCount (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (k : (Fin n → Bool) → ℝ) :
    encoderMass (repeatedBSCChannel n ν hν0 hν1) (symmetrizeByCount k) =
      encoderMass (repeatedBSCChannel n ν hν0 hν1) k := by
  let W := repeatedBSCChannel n ν hν0 hν1
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      hammingCount x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingCount_le x))
  rw [encoderMass_def, encoderMass_def, ← Finset.sum_fiberwise_of_maps_to hmap,
    ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let fiber := Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j
  let wj := (ν ^ j * (1 - ν) ^ (n - j) + (1 - ν) ^ j * ν ^ (n - j)) / 2
  have hw : ∀ x ∈ fiber, obsWeight W x = wj := fun x hx ↦ by
    rw [obsWeight_repeatedBSCChannel, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl fun x hx ↦ show obsWeight W x * symmetrizeByCount k x =
      wj * symmetrizeByCount k x by rw [hw x hx], ← Finset.mul_sum,
    sum_fiber_symmetrizeByCount, Finset.mul_sum,
    Finset.sum_congr rfl fun x hx ↦ show wj * k x = obsWeight W x * k x by rw [hw x hx]]

/-- Count-symmetrizing an encoder preserves its posterior contrast under `repeatedBSCChannel`. -/
theorem encoderContrast_symmetrizeByCount (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (k : (Fin n → Bool) → ℝ) :
    encoderContrast (repeatedBSCChannel n ν hν0 hν1) (symmetrizeByCount k) =
      encoderContrast (repeatedBSCChannel n ν hν0 hν1) k := by
  let W := repeatedBSCChannel n ν hν0 hν1
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      hammingCount x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingCount_le x))
  rw [encoderContrast_def, encoderContrast_def, ← Finset.sum_fiberwise_of_maps_to hmap,
    ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let fiber := Finset.univ.filter fun x : Fin n → Bool ↦ hammingCount x = j
  let cj := ((1 - ν) ^ j * ν ^ (n - j) - ν ^ j * (1 - ν) ^ (n - j)) / 2
  have hc : ∀ x ∈ fiber, obsWeight W x * postScore W x = cj := fun x hx ↦ by
    rw [obsWeight_mul_postScore, toReal_repeatedBSCChannel_true,
      toReal_repeatedBSCChannel_false, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl fun x hx ↦ show obsWeight W x * postScore W x *
      symmetrizeByCount k x = cj * symmetrizeByCount k x by rw [hc x hx], ← Finset.mul_sum,
    sum_fiber_symmetrizeByCount, Finset.mul_sum, Finset.sum_congr rfl fun x hx ↦ show cj * k x =
      obsWeight W x * postScore W x * k x by rw [hc x hx]]

/-- Count-symmetrizing an encoder preserves its Hamming Bayes risk under `repeatedBSCChannel`. -/
theorem bayesRisk_symmetrizeByCount (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {k : (Fin n → Bool) → ℝ} (hk : IsEncoder k) :
    bayesRisk (repeatedBSCChannel n ν hν0 hν1)
        (encoderChannel (symmetrizeByCount k) (isEncoder_symmetrizeByCount hk)) =
      bayesRisk (repeatedBSCChannel n ν hν0 hν1) (encoderChannel k hk) := by
  rw [bayesRisk_encoderChannel, bayesRisk_encoderChannel, bayesRiskKernel_def,
    bayesRiskKernel_def, encoderContrast_symmetrizeByCount]

/-- Count-symmetrizing an encoder preserves its target mutual information $I(Y; M)$ under
`repeatedBSCChannel`. -/
theorem targetMI_symmetrizeByCount (n : ℕ) (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {k : (Fin n → Bool) → ℝ} (hk : IsEncoder k) :
    targetMI (repeatedBSCChannel n ν hν0 hν1)
        (encoderChannel (symmetrizeByCount k) (isEncoder_symmetrizeByCount hk)) =
      targetMI (repeatedBSCChannel n ν hν0 hν1) (encoderChannel k hk) := by
  rw [targetMI_encoderChannel, targetMI_encoderChannel, encoderMass_symmetrizeByCount,
    encoderContrast_symmetrizeByCount]

end SufficientStatistic

/-! ### Section 6.2: Same Bayes error, different transport costs -/

section SmallSampleComparison

/-- For $n = 1$ and $0 < \nu < 1 / 2$, the Bayes error floor equals $r_1 = \nu$. -/
theorem bayesFloor_repeatedBSCChannel_one {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    bayesFloor (repeatedBSCChannel 1 ν (by linarith) (by linarith)) = ν := by
  rw [bayesFloor_repeatedBSCChannel 1 hν0 hν1,
    show (Finset.range 2).filter (fun j ↦ 1 < 2 * j) = {1} by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
    show (Finset.range 2).filter (fun j ↦ 2 * j = 1) = ∅ by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      omega,
    Finset.sum_singleton, Finset.sum_empty]; norm_num

/-- For $n = 2$ and $0 < \nu < 1 / 2$, the Bayes error floor equals $r_2 = \nu$. -/
theorem bayesFloor_repeatedBSCChannel_two {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    bayesFloor (repeatedBSCChannel 2 ν (by linarith) (by linarith)) = ν := by
  rw [bayesFloor_repeatedBSCChannel 2 hν0 hν1,
    show (Finset.range 3).filter (fun j ↦ 2 < 2 * j) = {2} by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
    show (Finset.range 3).filter (fun j ↦ 2 * j = 2) = {1} by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
    Finset.sum_singleton, Finset.sum_singleton]; norm_num; ring

/-- Exact contrast frontier for $n = 1$ and $0 < \nu < 1 / 2$:
$A_*(q) = (1 - 2\nu) q$ for $q \in [0, 1/2]$. -/
theorem confidenceFrontier_repeatedBSCChannel_one {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    confidenceFrontier (repeatedBSCChannel 1 ν (by linarith) (by linarith)) q =
      (1 - 2 * ν) * q := by
  let W := repeatedBSCChannel 1 ν (by linarith) (by linarith)
  let x₁ : Fin 1 → Bool := fun _ ↦ true; let x₀ : Fin 1 → Bool := fun _ ↦ false
  have hc1 : hammingCount x₁ = 1 := by simp [hammingCount_def, x₁]
  have hc0 : hammingCount x₀ = 0 := by simp [hammingCount_def, x₀]
  have hw1 : obsWeight W x₁ = 1 / 2 := by rw [obsWeight_repeatedBSCChannel, hc1]; norm_num
  have hw0 : obsWeight W x₀ = 1 / 2 := by rw [obsWeight_repeatedBSCChannel, hc0]; norm_num
  have hs1 : postScore W x₁ = 1 - 2 * ν := by
    rw [postScore_repeatedBSCChannel hν0 (by linarith), hc1, binomCountScore_def,
      binomLikeOne_def, binomLikeZero_def]; norm_num; ring
  have hs0 : postScore W x₀ = -(1 - 2 * ν) := by
    rw [postScore_repeatedBSCChannel hν0 (by linarith), hc0, binomCountScore_def,
      binomLikeOne_def, binomLikeZero_def]; norm_num; ring
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {x₁, x₀} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hx : x 0
    · right; funext i; fin_cases i; simp [x₀, hx]
    · left; funext i; fin_cases i; simp [x₁, hx]
  have hne : x₁ ≠ x₀ := fun h ↦ by have := congrFun h 0; simp [x₁, x₀] at this
  refine le_antisymm ?_ ?_
  · rw [← encoderContrast_thresholdKernel_scoreOrder W q]
    let kStar := thresholdKernel W (scoreOrder W) q
    have hkStar := isEncoder_thresholdKernel W (scoreOrder W) q
    have hmass := encoderMass_thresholdKernel W (scoreOrder W) hq0 (hq1.trans (by norm_num))
    rw [encoderMass_def, huniv, Finset.sum_pair hne, hw1, hw0] at hmass
    rw [encoderContrast_def, huniv, Finset.sum_pair hne, hw1, hw0, hs1, hs0]
    have hk0 : 0 ≤ kStar x₀ := hkStar.nonneg x₀; have h12ν : 0 ≤ 1 - 2 * ν := by linarith
    nlinarith
  · let kZ : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 2 * q else 0
    have hkZ : IsEncoder kZ := isEncoder_iff.mpr fun x ↦ by
      dsimp [kZ]; split_ifs
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hmassZ : encoderMass W kZ = q := by
      rw [encoderMass_def, huniv, Finset.sum_pair hne, hw1, hw0]; simp [kZ, x₁, x₀]
    have hcontrZ : encoderContrast W kZ = (1 - 2 * ν) * q := by
      rw [encoderContrast_def, huniv, Finset.sum_pair hne, hw1, hw0, hs1, hs0]
      simp [kZ, x₁, x₀]; ring
    rw [← hcontrZ]; exact encoderContrast_le_confidenceFrontier W hkZ hmassZ

/-- Exact task-constrained optimal transport cost for $n = 1$, $0 < \nu < 1 / 2$, and
$\nu \le \varepsilon \le 1 / 2$: $q_{T,1}(\varepsilon) = \frac{1/2 - \varepsilon}{1 - 2\nu}$. -/
theorem taskOptTransport_repeatedBSCChannel_one {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε_lo : ν ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    taskOptTransport (repeatedBSCChannel 1 ν (by linarith) (by linarith)) ε =
      (1 / 2 - ε) / (1 - 2 * ν) := by
  let W := repeatedBSCChannel 1 ν (by linarith) (by linarith)
  have hsymm := isSymmBinaryExperiment_repeatedBSCChannel (n := 1) Nat.one_pos hν0 hν1
  have hr : bayesFloor W = ν := bayesFloor_repeatedBSCChannel_one hν0 hν1
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq hsymm (by rw [hr]; exact hε_lo) hε_hi
  rw [confidenceFrontier_repeatedBSCChannel_one hν0 hν1 hqT_mem.1 hqT_mem.2] at hqT_eq
  exact (eq_div_iff (by linarith : 1 - 2 * ν ≠ 0)).mpr (by linarith)

/-- For $n = 1$ and $0 < \nu < 1 / 2$, the transport gap vanishes at the Bayes floor
$\varepsilon = \nu$: $q_{T,1}(\nu) = q_{I,1}(\nu) = 1 / 2$. -/
theorem repeatedBSCChannel_one_floor_eq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    let W := repeatedBSCChannel 1 ν (by linarith) (by linarith)
    taskOptTransport W ν = 1 / 2 ∧ infoOptTransport W ν = 1 / 2 := by
  intro W
  have hsymm := isSymmBinaryExperiment_repeatedBSCChannel (n := 1) Nat.one_pos hν0 hν1
  have hr : bayesFloor W = ν := bayesFloor_repeatedBSCChannel_one hν0 hν1
  have hqT : taskOptTransport W ν = 1 / 2 := by
    rw [taskOptTransport_repeatedBSCChannel_one hν0 hν1 le_rfl hν1.le,
      show 1 / 2 - ν = (1 / 2) * (1 - 2 * ν) by ring,
      mul_div_cancel_right₀ _ (by linarith : 1 - 2 * ν ≠ 0)]
  have hpsi : ∀ q ∈ Icc (0 : ℝ) (1 / 2), infoFrontier W q = bscFrontier ν q := fun q hq ↦ by
    rw [infoFrontier_def, confidenceFrontier_repeatedBSCChannel_one hν0 hν1 hq.1 hq.2,
      bscFrontier_eq_miCurve]
  have hmin : minTargetInfo W ν = rateDistortion ν := by
    rw [← hr]; exact minTargetInfo_eq_rateDistortion hsymm le_rfl (bayesFloor_le_half W)
  let S := {q ∈ Icc (0 : ℝ) (1 / 2) | minTargetInfo W ν ≤ infoFrontier W q}
  have hhalf_mem : (1 / 2 : ℝ) ∈ S := ⟨⟨by norm_num, le_rfl⟩, by
    rw [hmin, hpsi (1 / 2) ⟨by norm_num, le_rfl⟩, bscFrontier_half]⟩
  have hqI : infoOptTransport W ν = 1 / 2 := by
    rw [infoOptTransport_def]
    refine le_antisymm (csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ hhalf_mem)
      (le_csInf ⟨1 / 2, hhalf_mem⟩ fun q hq ↦ ?_)
    by_contra hlt; push Not at hlt
    have hstrict := bscFrontier_strictMonoOn hν0 hν1 hq.1 ⟨by norm_num, le_rfl⟩ hlt
    rw [← hpsi q hq.1, bscFrontier_half, ← hmin] at hstrict; linarith [hq.2]
  exact ⟨hqT, hqI⟩

private lemma eq_allTrue_of_hammingCount_eq {n : ℕ} {x : Fin n → Bool} (h : hammingCount x = n) :
    x = fun _ ↦ true := by
  have hcard : (Finset.univ.filter fun i : Fin n ↦ x i = true) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [hammingCount_def] using h)
  funext i
  have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ x i = true := hcard.symm ▸ Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private lemma encoderMass_single {n : ℕ} (W : DiscreteChannel Bool (Fin n → Bool))
    (x₀ : Fin n → Bool) (c : ℝ) :
    encoderMass W (fun x ↦ if x = x₀ then c else 0) = obsWeight W x₀ * c := by
  rw [encoderMass_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1], add_zero]
  simp

private lemma encoderContrast_single {n : ℕ} (W : DiscreteChannel Bool (Fin n → Bool))
    (x₀ : Fin n → Bool) (c : ℝ) :
    encoderContrast W (fun x ↦ if x = x₀ then c else 0) =
      obsWeight W x₀ * postScore W x₀ * c := by
  rw [encoderContrast_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1], add_zero]
  simp

/-- Exact contrast frontier for $n = 2$ and $0 < \nu < 1 / 2$ on the top-score segment
$0 \le q \le \frac{(1 - \nu)^2 + \nu^2}{2}$:
$A_*(q) = \frac{1 - 2\nu}{(1 - \nu)^2 + \nu^2} q$. -/
theorem confidenceFrontier_repeatedBSCChannel_two {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ ((1 - ν) ^ 2 + ν ^ 2) / 2) :
    confidenceFrontier (repeatedBSCChannel 2 ν (by linarith) (by linarith)) q =
      ((1 - 2 * ν) / ((1 - ν) ^ 2 + ν ^ 2)) * q := by
  let W := repeatedBSCChannel 2 ν (by linarith) (by linarith)
  let xTop : Fin 2 → Bool := fun _ ↦ true
  have hcTop : hammingCount xTop = 2 := by simp [hammingCount_def, xTop]
  have hwTop : obsWeight W xTop = ((1 - ν) ^ 2 + ν ^ 2) / 2 := by
    rw [obsWeight_repeatedBSCChannel, hcTop]; norm_num; ring
  have hsTop : postScore W xTop = (1 - 2 * ν) / ((1 - ν) ^ 2 + ν ^ 2) := by
    rw [postScore_repeatedBSCChannel hν0 (by linarith), hcTop, binomCountScore_def,
      binomLikeOne_def, binomLikeZero_def]; norm_num; congr 1; ring
  have hden_pos : 0 < (1 - ν) ^ 2 + ν ^ 2 := by nlinarith
  have hwTop_pos : 0 < obsWeight W xTop := by rw [hwTop]; linarith
  have hother_nonpos : ∀ x : Fin 2 → Bool, x ≠ xTop → postScore W x ≤ 0 := fun x hx ↦ by
    have hj_lt : hammingCount x < 2 := lt_of_le_of_ne (hammingCount_le x) fun heq ↦
      hx (eq_allTrue_of_hammingCount_eq heq)
    rw [postScore_repeatedBSCChannel hν0 (by linarith), binomCountScore_def, binomLikeOne_def,
      binomLikeZero_def]
    generalize hammingCount x = j at hj_lt ⊢
    have h1ν : 0 < 1 - ν := by linarith
    have hc : (0 : ℝ) < Nat.choose 2 j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by positivity)
    interval_cases j <;> norm_num <;> nlinarith
  refine le_antisymm ?_ ?_
  · rw [← encoderContrast_thresholdKernel_scoreOrder W q]
    let kStar := thresholdKernel W (scoreOrder W) q
    have hkStar := isEncoder_thresholdKernel W (scoreOrder W) q
    have hmass := encoderMass_thresholdKernel W (scoreOrder W) hq0 (hq1.trans (by nlinarith))
    rw [encoderMass_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)] at hmass
    rw [encoderContrast_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xTop)]
    have hrest_nonpos :
        (∑ x ∈ Finset.univ.erase xTop, obsWeight W x * postScore W x * kStar x) ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (obsWeight_nonneg W x)
          (hother_nonpos x (Finset.mem_erase.mp hx).1)) (hkStar.nonneg x)
    have hrest_nonneg : 0 ≤ ∑ x ∈ Finset.univ.erase xTop, obsWeight W x * kStar x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (obsWeight_nonneg W x) (hkStar.nonneg x)
    have hsTop_nonneg : 0 ≤ postScore W xTop := by
      rw [hsTop]; exact div_nonneg (by linarith) hden_pos.le
    calc obsWeight W xTop * postScore W xTop * kStar xTop +
          ∑ x ∈ Finset.univ.erase xTop, obsWeight W x * postScore W x * kStar x
        ≤ postScore W xTop * (obsWeight W xTop * kStar xTop) := by linarith
      _ ≤ postScore W xTop * q := mul_le_mul_of_nonneg_left (by linarith) hsTop_nonneg
      _ = ((1 - 2 * ν) / ((1 - ν) ^ 2 + ν ^ 2)) * q := by rw [hsTop]
  · let kTop : (Fin 2 → Bool) → ℝ := fun x ↦ if x = xTop then q / obsWeight W xTop else 0
    have hkTop : IsEncoder kTop := isEncoder_iff.mpr fun x ↦ by
      dsimp [kTop]; split_ifs
      · exact ⟨div_nonneg hq0 hwTop_pos.le, (div_le_one hwTop_pos).mpr (by rw [hwTop]; exact hq1)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hmassTop : encoderMass W kTop = q := by
      rw [encoderMass_single, mul_div_cancel₀ _ hwTop_pos.ne']
    have hcontrTop : encoderContrast W kTop = ((1 - 2 * ν) / ((1 - ν) ^ 2 + ν ^ 2)) * q := by
      rw [encoderContrast_single, hsTop]; field_simp [hwTop_pos.ne']
    rw [← hcontrTop]; exact encoderContrast_le_confidenceFrontier W hkTop hmassTop

/-- Exact task-constrained optimal transport cost for $n = 2$, $0 < \nu < 1 / 2$, and
$\nu \le \varepsilon \le 1 / 2$:
$q_{T,2}(\varepsilon) = \frac{(1/2 - \varepsilon)((1 - \nu)^2 + \nu^2)}{1 - 2\nu}$. -/
theorem taskOptTransport_repeatedBSCChannel_two {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε_lo : ν ≤ ε) (hε_hi : ε ≤ 1 / 2) :
    taskOptTransport (repeatedBSCChannel 2 ν (by linarith) (by linarith)) ε =
      (1 / 2 - ε) * ((1 - ν) ^ 2 + ν ^ 2) / (1 - 2 * ν) := by
  let W := repeatedBSCChannel 2 ν (by linarith) (by linarith)
  have hsymm := isSymmBinaryExperiment_repeatedBSCChannel (n := 2) (by norm_num) hν0 hν1
  have hr : bayesFloor W = ν := bayesFloor_repeatedBSCChannel_two hν0 hν1
  have hden_pos : 0 < 1 - 2 * ν := by linarith
  have hsum_pos : 0 < (1 - ν) ^ 2 + ν ^ 2 := by nlinarith
  have hsum_lt1 : (1 - ν) ^ 2 + ν ^ 2 < 1 := by nlinarith
  let q₀ := (1 / 2 - ε) * ((1 - ν) ^ 2 + ν ^ 2) / (1 - 2 * ν)
  have hq₀_nonneg : 0 ≤ q₀ := by dsimp [q₀]; positivity
  have hq₀_le_w : q₀ ≤ ((1 - ν) ^ 2 + ν ^ 2) / 2 := by
    dsimp [q₀]; rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith
  have hA_q₀ : confidenceFrontier W q₀ = 1 / 2 - ε := by
    rw [confidenceFrontier_repeatedBSCChannel_two hν0 hν1 hq₀_nonneg hq₀_le_w]
    dsimp [q₀]; field_simp
  obtain ⟨hqT_mem, hqT_eq⟩ := taskOptTransport_mem_and_eq hsymm (by rw [hr]; exact hε_lo) hε_hi
  refine le_antisymm (by
    rw [taskOptTransport_def]
    exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hq₀_nonneg, by linarith⟩, by linarith⟩) ?_
  by_contra hlt; push Not at hlt
  rw [confidenceFrontier_repeatedBSCChannel_two hν0 hν1 hqT_mem.1 (by linarith [hqT_mem.2])]
    at hqT_eq
  have hmul := mul_lt_mul_of_pos_left hlt (div_pos hden_pos hsum_pos)
  have hA_q₀' : ((1 - 2 * ν) / ((1 - ν) ^ 2 + ν ^ 2)) * q₀ = 1 / 2 - ε := by
    dsimp [q₀]; field_simp
  linarith

/-- For $n = 2$ and $0 < \nu < 1 / 2$, at the Bayes floor $\varepsilon = \nu$ the task-optimal
transport cost is $q_{T,2}(\nu) = \frac{(1 - \nu)^2 + \nu^2}{2} < 1 / 2$ and the representation
gap is strictly positive ($q_{I,2}(\nu) < q_{T,2}(\nu)$). -/
theorem repeatedBSCChannel_two_floor_gap {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    let W := repeatedBSCChannel 2 ν (by linarith) (by linarith)
    taskOptTransport W ν = ((1 - ν) ^ 2 + ν ^ 2) / 2 ∧
      taskOptTransport W ν < 1 / 2 ∧
      infoOptTransport W ν < taskOptTransport W ν := by
  intro W
  have hsymm := isSymmBinaryExperiment_repeatedBSCChannel (n := 2) (by norm_num) hν0 hν1
  have hr : bayesFloor W = ν := bayesFloor_repeatedBSCChannel_two hν0 hν1
  have hqT : taskOptTransport W ν = ((1 - ν) ^ 2 + ν ^ 2) / 2 := by
    rw [taskOptTransport_repeatedBSCChannel_two hν0 hν1 le_rfl hν1.le,
      show (1 / 2 - ν) * ((1 - ν) ^ 2 + ν ^ 2) =
        (((1 - ν) ^ 2 + ν ^ 2) / 2) * (1 - 2 * ν) by ring,
      mul_div_cancel_right₀ _ (by linarith : 1 - 2 * ν ≠ 0)]
  have hqT_lt : taskOptTransport W ν < 1 / 2 := by rw [hqT]; nlinarith
  have hp_lt : posScoreMass W < 1 / 2 := by
    rw [← taskOptTransport_bayesFloor hsymm, hr]; exact hqT_lt
  have hgap :=
    (infoOptTransport_lt_taskOptTransport_bayesFloor_of_posScoreMass_lt_half hsymm hp_lt).2
  rw [hr] at hgap; exact ⟨hqT, hqT_lt, hgap⟩

/-- For every $0 < \nu < 1 / 2$ and $\nu < \varepsilon < 1 / 2$, two observations strictly improve
both optimal transport costs over a single observation:
$q_{T,2}(\varepsilon) < q_{T,1}(\varepsilon)$ and $q_{I,2}(\varepsilon) < q_{I,1}(\varepsilon)$. -/
theorem repeatedBSCChannel_two_lt_one {ν ε : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hε_lo : ν < ε) (hε_hi : ε < 1 / 2) :
    let W₁ := repeatedBSCChannel 1 ν (by linarith) (by linarith)
    let W₂ := repeatedBSCChannel 2 ν (by linarith) (by linarith)
    taskOptTransport W₂ ε < taskOptTransport W₁ ε ∧
      infoOptTransport W₂ ε < infoOptTransport W₁ ε := by
  intro W₁ W₂
  have hsymm₁ := isSymmBinaryExperiment_repeatedBSCChannel (n := 1) Nat.one_pos hν0 hν1
  have hsymm₂ := isSymmBinaryExperiment_repeatedBSCChannel (n := 2) (by norm_num) hν0 hν1
  have hr₁ : bayesFloor W₁ = ν := bayesFloor_repeatedBSCChannel_one hν0 hν1
  have hr₂ : bayesFloor W₂ = ν := bayesFloor_repeatedBSCChannel_two hν0 hν1
  have h12ν : 0 < 1 - 2 * ν := by linarith
  have hsum_pos : 0 < (1 - ν) ^ 2 + ν ^ 2 := by nlinarith
  have hsum_lt1 : (1 - ν) ^ 2 + ν ^ 2 < 1 := by nlinarith
  have hqT : taskOptTransport W₂ ε < taskOptTransport W₁ ε := by
    rw [taskOptTransport_repeatedBSCChannel_one hν0 hν1 hε_lo.le hε_hi.le,
      taskOptTransport_repeatedBSCChannel_two hν0 hν1 hε_lo.le hε_hi.le,
      div_lt_div_iff₀ h12ν h12ν]
    nlinarith [mul_pos (sub_pos.mpr hε_hi) h12ν]
  have hqI : infoOptTransport W₂ ε < infoOptTransport W₁ ε := by
    obtain ⟨hqI₁_mem, hqI₁_eq⟩ :=
      infoOptTransport_mem_and_eq hsymm₁ (by rw [hr₁]; exact hε_lo.le) hε_hi.le
    obtain ⟨_, hqT₂_lt_p, _, hqI₂_lt_qT₂⟩ :=
      strict_finite_observation_gap hsymm₂ (by rw [hr₂]; exact hε_lo) hε_hi
    have hp₂ : posScoreMass W₂ = ((1 - ν) ^ 2 + ν ^ 2) / 2 := by
      rw [← taskOptTransport_bayesFloor hsymm₂, hr₂]
      exact (repeatedBSCChannel_two_floor_gap hν0 hν1).1
    rcases le_or_gt (((1 - ν) ^ 2 + ν ^ 2) / 2) (infoOptTransport W₁ ε) with hge | hlt
    · linarith
    · have hqI₁_pos : 0 < infoOptTransport W₁ ε := by
        refine lt_of_le_of_ne hqI₁_mem.1 fun h0 ↦ ?_
        have hpsi0 : infoFrontier W₁ 0 = rateDistortion ε := by rw [h0]; exact hqI₁_eq
        rw [infoFrontier_zero] at hpsi0
        linarith [rateDistortion_pos ⟨(by linarith : 0 ≤ ε), hε_hi⟩]
      have hA_lt : |confidenceFrontier W₁ (infoOptTransport W₁ ε)| <
          |confidenceFrontier W₂ (infoOptTransport W₁ ε)| := by
        rw [confidenceFrontier_repeatedBSCChannel_one hν0 hν1 hqI₁_mem.1 hqI₁_mem.2,
          confidenceFrontier_repeatedBSCChannel_two hν0 hν1 hqI₁_mem.1 hlt.le,
          abs_of_pos (mul_pos h12ν hqI₁_pos),
          abs_of_pos (mul_pos (div_pos h12ν hsum_pos) hqI₁_pos),
          div_mul_eq_mul_div, lt_div_iff₀ hsum_pos]; nlinarith [mul_pos h12ν hqI₁_pos]
      have hqI₁_le1 : infoOptTransport W₁ ε ≤ 1 := hqI₁_mem.2.trans (by norm_num)
      have hA₂_le : |confidenceFrontier W₂ (infoOptTransport W₁ ε)| ≤
          min (infoOptTransport W₁ ε) (1 - infoOptTransport W₁ ε) := by
        rw [abs_of_nonneg (confidenceFrontier_nonneg W₂ hqI₁_mem.1 hqI₁_le1)]
        exact le_min (confidenceFrontier_le_self W₂ hqI₁_mem.1 hqI₁_le1)
          (confidenceFrontier_le_one_sub hsymm₂ hqI₁_mem.1 hqI₁_le1)
      have hpsi_lt : rateDistortion ε < infoFrontier W₂ (infoOptTransport W₁ ε) := by
        rw [← hqI₁_eq, infoFrontier_def, infoFrontier_def]; exact miCurve_lt_of_abs_lt hA_lt hA₂_le
      have h0_le : infoFrontier W₂ 0 ≤ rateDistortion ε := by
        rw [infoFrontier_zero]; exact (rateDistortion_pos ⟨by linarith, hε_hi⟩).le
      obtain ⟨q', hq'_mem, hq'_eq⟩ := intermediate_value_Icc hqI₁_mem.1
        (continuous_infoFrontier W₂).continuousOn ⟨h0_le, hpsi_lt.le⟩
      have hq'_lt : q' < infoOptTransport W₁ ε :=
        lt_of_le_of_ne hq'_mem.2 fun heq ↦ by rw [heq] at hq'_eq; linarith
      have hle : infoOptTransport W₂ ε ≤ q' := by
        rw [infoOptTransport_def]
        refine csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨⟨hq'_mem.1, hq'_mem.2.trans hqI₁_mem.2⟩, ?_⟩
        rw [minTargetInfo_eq_rateDistortion hsymm₂ (by rw [hr₂]; exact hε_lo.le) hε_hi.le, hq'_eq]
      exact hle.trans_lt hq'_lt
  exact ⟨hqT, hqI⟩

end SmallSampleComparison

/-! ### Rational logarithm bounds and concrete $\nu = 1/5$ evaluations -/

section ConcreteEvaluations

private lemma binEntropy_eq_neg_mul_log (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; dsimp [Real.negMulLog]; ring

private lemma log_bounds_of_two_pow_sub {r x : ℝ} (k : ℤ)
    (hr : r = (2 : ℝ) ^ k * (1 - x) := by norm_num) (hx : |x| ≤ 1 / 3 := by norm_num) :
    min ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808) -
        (∑ i ∈ Finset.range 18, x ^ (i + 1) / ((i : ℝ) + 1)) - 1 / 774840978 ≤ Real.log r ∧
      Real.log r ≤ max ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808) -
        (∑ i ∈ Finset.range 18, x ^ (i + 1) / ((i : ℝ) + 1)) + 1 / 774840978 := by
  have hx_lt : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h1x : 0 < 1 - x := by have := (abs_le.mp hx).2; linarith
  have hlog : Real.log r = (k : ℝ) * Real.log 2 + Real.log (1 - x) := by
    rw [hr, Real.log_mul (zpow_ne_zero k (by norm_num)) h1x.ne', Real.log_zpow]
  have htaylor := Real.abs_log_sub_add_sum_range_le hx_lt 18
  have hrem : |x| ^ 19 / (1 - |x|) ≤ 1 / 774840978 := by
    calc |x| ^ 19 / (1 - |x|) ≤ (1 / 3 : ℝ) ^ 19 / (2 / 3) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg x) hx 19)
            (by norm_num) (by linarith)
      _ = 1 / 774840978 := by norm_num
  have habs := abs_le.mp (htaylor.trans hrem)
  have hlog2_lo : 0.6931471803 ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hlog2_hi : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  rcases le_total (0 : ℝ) k with hk | hk
  · have h1 := mul_le_mul_of_nonneg_left hlog2_lo hk
    have h2 := mul_le_mul_of_nonneg_left hlog2_hi hk
    have hmin := min_le_left ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    have hmax := le_max_right ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    refine ⟨?_, ?_⟩ <;> linarith
  · have h1 := mul_le_mul_of_nonpos_left hlog2_hi hk
    have h2 := mul_le_mul_of_nonpos_left hlog2_lo hk
    have hmin := min_le_right ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    have hmax := le_max_left ((k : ℝ) * 0.6931471803) ((k : ℝ) * 0.6931471808)
    refine ⟨?_, ?_⟩ <;> linarith

private lemma rateDistortion_one_fifth_bounds :
    19274475 / 100000000 < rateDistortion (1 / 5) ∧
      rateDistortion (1 / 5) < 19274476 / 100000000 := by
  have hrd : rateDistortion (1 / 5) = (13 / 5 : ℝ) * Real.log 2 - Real.log 5 := by
    rw [rateDistortion_def, binEntropy_eq_neg_mul_log,
      show (1 : ℝ) / 5 = (5 : ℝ)⁻¹ by norm_num, show (1 : ℝ) - 5⁻¹ = 4 / 5 by norm_num,
      Real.log_inv, Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]; ring
  rw [hrd]; refine ⟨?_, ?_⟩ <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma bscFrontier_one_seventeenth_eq (q : ℝ) :
    bscFrontier (1 / 17) q =
      -q * Real.log q - (1 - q) * Real.log (1 - q) +
        (1 / 2 : ℝ) * (((2 / 17 : ℝ) * q) * Real.log ((2 / 17 : ℝ) * q) +
          (1 - (2 / 17 : ℝ) * q) * Real.log (1 - (2 / 17 : ℝ) * q) +
          ((32 / 17 : ℝ) * q) * Real.log ((32 / 17 : ℝ) * q) +
          (1 - (32 / 17 : ℝ) * q) * Real.log (1 - (32 / 17 : ℝ) * q)) := by
  rw [bscFrontier_def, binEntropy_eq_neg_mul_log, binEntropy_eq_neg_mul_log,
    binEntropy_eq_neg_mul_log]; norm_num; ring

private lemma bscFrontier_one_seventeenth_lo :
    bscFrontier (1 / 17) (300667 / 1000000) < rateDistortion (1 / 5) := by
  have h1 := log_bounds_of_two_pow_sub (r := 300667 / 1000000) (x := -202668 / 1000000) (-2)
  have h2 := log_bounds_of_two_pow_sub (r := 699333 / 1000000) (x := 300667 / 1000000) 0
  have h3 := log_bounds_of_two_pow_sub (r := 300667 / 8500000) (x := -1121344 / 8500000) (-5)
  have h4 := log_bounds_of_two_pow_sub (r := 8199333 / 8500000) (x := 300667 / 8500000) 0
  have h5 := log_bounds_of_two_pow_sub (r := 300667 / 531250) (x := -1121344 / 8500000) (-1)
  have h6 := log_bounds_of_two_pow_sub (r := 230583 / 531250) (x := 1121344 / 8500000) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6; rw [bscFrontier_one_seventeenth_eq]; norm_num
  linarith [rateDistortion_one_fifth_bounds.1, h1.1, h2.1, h3.2, h4.2, h5.2, h6.2]

private lemma bscFrontier_one_seventeenth_hi :
    rateDistortion (1 / 5) < bscFrontier (1 / 17) (300668 / 1000000) := by
  have h1 := log_bounds_of_two_pow_sub (r := 75167 / 250000) (x := -202672 / 1000000) (-2)
  have h2 := log_bounds_of_two_pow_sub (r := 174833 / 250000) (x := 300668 / 1000000) 0
  have h3 := log_bounds_of_two_pow_sub (r := 75167 / 2125000) (x := -1121376 / 8500000) (-5)
  have h4 := log_bounds_of_two_pow_sub (r := 2049833 / 2125000) (x := 300668 / 8500000) 0
  have h5 := log_bounds_of_two_pow_sub (r := 150334 / 265625) (x := -1121376 / 8500000) (-1)
  have h6 := log_bounds_of_two_pow_sub (r := 115291 / 265625) (x := 1121376 / 8500000) (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6; rw [bscFrontier_one_seventeenth_eq]; norm_num
  linarith [rateDistortion_one_fifth_bounds.2, h1.2, h2.2, h3.1, h4.1, h5.1, h6.1]

/-- **Section 6.2 numerical table ($\nu = 1/5$, $\varepsilon = 1/5$)**:
- For $n = 1$: $r_1 = 1/5$ and $q_{T,1}(1/5) = q_{I,1}(1/5) = 1/2$.
- For $n = 2$: $r_2 = 1/5$, $q_{T,2}(1/5) = 17/50$, and
  $q_{I,2}(1/5) \in (300667 / 1000000, 300668 / 1000000)$. -/
theorem repeatedBSCChannel_point_two_at_point_two :
    let W₁ := repeatedBSCChannel 1 (1 / 5) (by norm_num) (by norm_num)
    let W₂ := repeatedBSCChannel 2 (1 / 5) (by norm_num) (by norm_num)
    bayesFloor W₁ = 1 / 5 ∧ taskOptTransport W₁ (1 / 5) = 1 / 2 ∧
      infoOptTransport W₁ (1 / 5) = 1 / 2 ∧ bayesFloor W₂ = 1 / 5 ∧
      taskOptTransport W₂ (1 / 5) = 17 / 50 ∧
      infoOptTransport W₂ (1 / 5) ∈ Ioo (300667 / 1000000 : ℝ) (300668 / 1000000) := by
  intro W₁ W₂
  have hr₁ : bayesFloor W₁ = 1 / 5 := bayesFloor_repeatedBSCChannel_one (by norm_num) (by norm_num)
  have hr₂ : bayesFloor W₂ = 1 / 5 := bayesFloor_repeatedBSCChannel_two (by norm_num) (by norm_num)
  have h1 := repeatedBSCChannel_one_floor_eq (ν := 1 / 5) (by norm_num) (by norm_num)
  have hqT₂ : taskOptTransport W₂ (1 / 5) = 17 / 50 := by
    rw [(repeatedBSCChannel_two_floor_gap (ν := 1 / 5) (by norm_num) (by norm_num)).1]; norm_num
  have hsymm₂ := isSymmBinaryExperiment_repeatedBSCChannel (n := 2) (ν := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hpsi_eq : ∀ q ∈ Icc (0 : ℝ) (17 / 50), infoFrontier W₂ q = bscFrontier (1 / 17) q := by
    intro q hq; rw [infoFrontier_def, confidenceFrontier_repeatedBSCChannel_two (by norm_num)
      (by norm_num) hq.1 (by linarith [hq.2]), bscFrontier_eq_miCurve]; congr 1; norm_num
  obtain ⟨hqI₂_mem, hqI₂_eq⟩ := infoOptTransport_mem_and_eq hsymm₂ (by rw [hr₂]) (by norm_num)
  have hqI₂_le : infoOptTransport W₂ (1 / 5) ≤ 17 / 50 := by
    have hgap := (repeatedBSCChannel_two_floor_gap (ν := 1 / 5) (by norm_num) (by norm_num)).2.2
    linarith [hqT₂]
  rw [hpsi_eq (infoOptTransport W₂ (1 / 5)) ⟨hqI₂_mem.1, hqI₂_le⟩] at hqI₂_eq
  have hmono := bscFrontier_strictMonoOn (ν := 1 / 17) (by norm_num) (by norm_num)
  have hlo : 300667 / 1000000 < infoOptTransport W₂ (1 / 5) := by
    by_contra hle; push Not at hle
    have := hmono.monotoneOn hqI₂_mem ⟨by norm_num, by norm_num⟩ hle
    linarith [bscFrontier_one_seventeenth_lo]
  have hhi : infoOptTransport W₂ (1 / 5) < 300668 / 1000000 := by
    by_contra hle; push Not at hle
    have := hmono.monotoneOn ⟨by norm_num, by norm_num⟩ hqI₂_mem hle
    linarith [bscFrontier_one_seventeenth_hi]
  exact ⟨hr₁, h1.1, h1.2, hr₂, hqT₂, ⟨hlo, hhi⟩⟩

/-- **Section 6.2 interior target comparison ($\nu = 1/5$, $\varepsilon = 1/4$)**:
At $\varepsilon = 1/4$ and $\nu = 1/5$, one observation gives $q_{T,1}(1/4) = 5 / 12$, whereas two
observations give $q_{T,2}(1/4) = 17 / 60 < 5 / 12$ and $q_{I,2}(1/4) < q_{I,1}(1/4)$. -/
theorem repeatedBSCChannel_point_two_at_quarter :
    let W₁ := repeatedBSCChannel 1 (1 / 5) (by norm_num) (by norm_num)
    let W₂ := repeatedBSCChannel 2 (1 / 5) (by norm_num) (by norm_num)
    taskOptTransport W₁ (1 / 4) = 5 / 12 ∧ taskOptTransport W₂ (1 / 4) = 17 / 60 ∧
      taskOptTransport W₂ (1 / 4) < taskOptTransport W₁ (1 / 4) ∧
      infoOptTransport W₂ (1 / 4) < infoOptTransport W₁ (1 / 4) := by
  intro W₁ W₂
  have hqT₁ : taskOptTransport W₁ (1 / 4) = 5 / 12 := by
    rw [taskOptTransport_repeatedBSCChannel_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hqT₂ : taskOptTransport W₂ (1 / 4) = 17 / 60 := by
    rw [taskOptTransport_repeatedBSCChannel_two (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]; norm_num
  have hlt := repeatedBSCChannel_two_lt_one (ν := 1 / 5) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hqT₁, hqT₂, hlt.1, hlt.2⟩

end ConcreteEvaluations

end Papers.arxiv_2610_00291
