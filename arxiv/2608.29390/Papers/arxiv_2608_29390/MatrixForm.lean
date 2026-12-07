module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingjie Li, and Isaac M. Sonin,
"The Test and Find Model", arXiv:2608.29390 (v1), https://arxiv.org/abs/2608.29390v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2608_29390.Defs

/-!
# Matrix Formulation of the General Test and Find Model

This module formalizes the vector and matrix representations of the general Test and Find (TF)
model over arbitrary enumerations `eΓ : Fin M ≃ TFAllocation n k` of the allocation space and
`eS : Fin L ≃ TFSignal n` of the signal space, together with the row-stochasticity of the channel
and posterior matrices, the simultaneous matrix identities for marginal signal probabilities,
posterior probabilities, and empty-box probabilities, and the matrix-based optimal tagging
procedure.

## Main declarations

* Enumerations: `Papers.arxiv_2608_29390.card_eq_of_equiv_tfAllocation`,
  `Papers.arxiv_2608_29390.card_eq_of_equiv_tfSignal`,
  `Papers.arxiv_2608_29390.tfAllocationEnum`,
  `Papers.arxiv_2608_29390.tfSignalEnum`, `Papers.arxiv_2608_29390.nonempty_equiv_tfAllocation`,
  `Papers.arxiv_2608_29390.nonempty_equiv_tfSignal`.
* Vectors & matrices: `Papers.arxiv_2608_29390.tfPriorVec`,
`Papers.arxiv_2608_29390.tfSignalVec`,
  `Papers.arxiv_2608_29390.tfSignalInvVec`, `Papers.arxiv_2608_29390.tfAllocMatrix`,
  `Papers.arxiv_2608_29390.tfAllocComplMatrix`,
  `Papers.arxiv_2608_29390.tfAllocComplMatrix_eq_iff_zero_one`,
  `Papers.arxiv_2608_29390.tfAllocMatrix_add_tfAllocComplMatrix`,
  `Papers.arxiv_2608_29390.tfChannelMatrix`,
  `Papers.arxiv_2608_29390.tfPosteriorMatrix`, `Papers.arxiv_2608_29390.tfEmptyBoxMatrix`,
  `Papers.arxiv_2608_29390.tfRewardConstMatrix`, `Papers.arxiv_2608_29390.tfRewardMatrix`,
  `Papers.arxiv_2608_29390.tfRewardMatrix_apply`.
* Stochasticity & matrix identities: `Papers.arxiv_2608_29390.tfChannelMatrix_nonneg`,
  `Papers.arxiv_2608_29390.sum_row_tfChannelMatrix_eq_one`,
  `Papers.arxiv_2608_29390.tfPosteriorMatrix_nonneg`,
  `Papers.arxiv_2608_29390.sum_row_tfPosteriorMatrix_eq_one`,
  `Papers.arxiv_2608_29390.sum_row_tfPosteriorMatrix_eq_one_of_half_le`,
  `Papers.arxiv_2608_29390.tfSignalVec_eq_transpose_mulVec`,
  `Papers.arxiv_2608_29390.replicateCol_tfSignalVec_eq_transpose_mul`,
  `Papers.arxiv_2608_29390.tfPosteriorMatrix_eq_diagonal_mul_transpose_mul_diagonal`,
  `Papers.arxiv_2608_29390.tfEmptyBoxMatrix_eq_tfPosteriorMatrix_mul_compl`.
* Matrix-based optimal selection: `Papers.arxiv_2608_29390.IsAlgorithmTwoChoice`,
  `Papers.arxiv_2608_29390.isAlgorithmTwoChoice_iff`,
  `Papers.arxiv_2608_29390.algorithmTwoStrategy`,
  `Papers.arxiv_2608_29390.algorithmTwoStrategy_eq_algorithmOneStrategy`,
  `Papers.arxiv_2608_29390.isAlgorithmOneStrategy_iff_algorithmTwo`,
  `Papers.arxiv_2608_29390.tfStrategyExpectedReward_le_of_algorithmTwo`,
  `Papers.arxiv_2608_29390.tfRandStrategyExpectedReward_le_of_algorithmTwo`.

## Source correspondence

Formalizes Section 2 (lines 216–230) of `arXiv:2608.29390v1`: matrix notation,
Eq. (10), Algorithm 2, and its equivalence with Algorithm 1 and Theorem 1.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_29390

open ProbabilityTheory

/-! ### 1. Enumerations of Allocation and Signal Spaces -/

/-- Any enumeration `Fin M ≃ TFAllocation n k` forces $M = \binom{n}{k}$. -/
theorem card_eq_of_equiv_tfAllocation {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) :
    M = n.choose k := by
  simpa only [Fintype.card_fin, card_tfAllocation] using Fintype.card_congr eΓ

/-- Any enumeration `Fin L ≃ TFSignal n` forces $L = 2^n$. -/
theorem card_eq_of_equiv_tfSignal {n L : ℕ} (eS : Fin L ≃ TFSignal n) :
    L = 2 ^ n := by
  simpa only [Fintype.card_fin, card_tfSignal] using Fintype.card_congr eS

/-- Canonical enumeration `Fin (n.choose k) ≃ TFAllocation n k` induced by `card_tfAllocation`. -/
noncomputable def tfAllocationEnum (n k : ℕ) : Fin (n.choose k) ≃ TFAllocation n k :=
  (Fintype.equivFinOfCardEq (card_tfAllocation n k)).symm

theorem tfAllocationEnum_def (n k : ℕ) :
    tfAllocationEnum n k = (Fintype.equivFinOfCardEq (card_tfAllocation n k)).symm := by rfl

/-- Canonical enumeration `Fin (2 ^ n) ≃ TFSignal n` induced by `card_tfSignal`. -/
noncomputable def tfSignalEnum (n : ℕ) : Fin (2 ^ n) ≃ TFSignal n :=
  (Fintype.equivFinOfCardEq (card_tfSignal n)).symm

theorem tfSignalEnum_def (n : ℕ) :
    tfSignalEnum n = (Fintype.equivFinOfCardEq (card_tfSignal n)).symm := by rfl

/-- Existence of an enumeration `Fin (n.choose k) ≃ TFAllocation n k`. -/
theorem nonempty_equiv_tfAllocation (n k : ℕ) :
    Nonempty (Fin (n.choose k) ≃ TFAllocation n k) :=
  ⟨tfAllocationEnum n k⟩

/-- An enumeration `Fin M ≃ TFAllocation n k` exists if and only if $M = \binom{n}{k}$. -/
theorem nonempty_equiv_tfAllocation_iff {n k M : ℕ} :
    Nonempty (Fin M ≃ TFAllocation n k) ↔ M = n.choose k :=
  ⟨fun ⟨eΓ⟩ ↦ card_eq_of_equiv_tfAllocation eΓ, fun h ↦ h ▸ nonempty_equiv_tfAllocation n k⟩

/-- Existence of an enumeration `Fin (2 ^ n) ≃ TFSignal n`. -/
theorem nonempty_equiv_tfSignal (n : ℕ) :
    Nonempty (Fin (2 ^ n) ≃ TFSignal n) :=
  ⟨tfSignalEnum n⟩

/-- An enumeration `Fin L ≃ TFSignal n` exists if and only if $L = 2^n$. -/
theorem nonempty_equiv_tfSignal_iff {n L : ℕ} :
    Nonempty (Fin L ≃ TFSignal n) ↔ L = 2 ^ n :=
  ⟨fun ⟨eS⟩ ↦ card_eq_of_equiv_tfSignal eS, fun h ↦ h ▸ nonempty_equiv_tfSignal n⟩

/-! ### 2. Prior, Signal, Channel, Posterior, Empty-Box, and Reward Matrices -/

/-- Prior probability vector $\pi = (\pi(\gamma(1)), \dots, \pi(\gamma(M)))$ under enumeration
`eΓ : Fin M ≃ TFAllocation n k`. -/
noncomputable def tfPriorVec {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (π : PMF (TFAllocation n k)) : Fin M → ℝ :=
  fun i ↦ (π (eΓ i)).toReal

theorem tfPriorVec_def {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (π : PMF (TFAllocation n k)) :
    tfPriorVec eΓ π = fun i ↦ (π (eΓ i)).toReal := by rfl

@[simp, grind =]
theorem tfPriorVec_apply {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (π : PMF (TFAllocation n k)) (i : Fin M) :
    tfPriorVec eΓ π i = (π (eΓ i)).toReal := by rfl

/-- Entries of `tfPriorVec` are nonnegative. -/
theorem tfPriorVec_nonneg {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (π : PMF (TFAllocation n k)) (i : Fin M) :
    0 ≤ tfPriorVec eΓ π i :=
  toReal_pmf_nonneg π (eΓ i)

/-- The coordinates of `tfPriorVec` sum to `1`. -/
theorem sum_tfPriorVec_eq_one {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (π : PMF (TFAllocation n k)) :
    ∑ i : Fin M, tfPriorVec eΓ π i = 1 := by
  simp_rw [tfPriorVec_apply]
  rw [eΓ.sum_comp (fun γ ↦ (π γ).toReal), sum_toReal_pmf]

/-- Marginal signal probability vector $P_S(\pi) = (p(s(1) \mid \pi), \dots, p(s(L) \mid \pi))$
under enumeration `eS : Fin L ≃ TFSignal n`. -/
noncomputable def tfSignalVec {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) : Fin L → ℝ :=
  fun i ↦ tfMarginalProb a b π (eS i)

theorem tfSignalVec_def {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    tfSignalVec a b eS π = fun i ↦ tfMarginalProb a b π (eS i) := by rfl

@[simp, grind =]
theorem tfSignalVec_apply {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) :
    tfSignalVec a b eS π i = tfMarginalProb a b π (eS i) := by rfl

/-- Entries of `tfSignalVec` are nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfSignalVec_nonneg {n k L : ℕ} {a b : Fin n → ℝ} (ha : ∀ j, a j ∈ Set.Icc 0 1)
    (hb : ∀ j, b j ∈ Set.Icc 0 1) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k))
    (i : Fin L) : 0 ≤ tfSignalVec a b eS π i := by
  rw [tfSignalVec_apply]
  exact tfMarginalProb_nonneg ha hb π (eS i)

/-- Entries of `tfSignalVec` are strictly positive when $1/2 \le a_j, b_j < 1$ for all sites `j`. -/
theorem tfSignalVec_pos {n k L : ℕ} {a b : Fin n → ℝ} (ha : ∀ j, 1 / 2 ≤ a j ∧ a j < 1)
    (hb : ∀ j, 1 / 2 ≤ b j ∧ b j < 1) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k))
    (i : Fin L) : 0 < tfSignalVec a b eS π i := by
  rw [tfSignalVec_apply]
  exact tfMarginalProb_pos ha hb π (eS i)

/-- The coordinates of `tfSignalVec` sum to `1`. -/
theorem sum_tfSignalVec_eq_one {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    ∑ i : Fin L, tfSignalVec a b eS π i = 1 := by
  simp_rw [tfSignalVec_apply]
  rw [eS.sum_comp (tfMarginalProb a b π), sum_tfMarginalProb_eq_one]

/-- Reciprocal marginal signal probability vector
$P_S^{(-1)}(\pi) = (1 / p(s(1) \mid \pi), \dots, 1 / p(s(L) \mid \pi))$ under enumeration
`eS : Fin L ≃ TFSignal n`. -/
noncomputable def tfSignalInvVec {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) : Fin L → ℝ :=
  fun i ↦ 1 / tfMarginalProb a b π (eS i)

theorem tfSignalInvVec_def {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    tfSignalInvVec a b eS π = fun i ↦ 1 / tfMarginalProb a b π (eS i) := by rfl

@[simp, grind =]
theorem tfSignalInvVec_apply {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) :
    tfSignalInvVec a b eS π i = 1 / tfMarginalProb a b π (eS i) := by rfl

/-- Pointwise inverse identity `tfSignalInvVec a b eS π i * tfSignalVec a b eS π i = 1` when
`tfMarginalProb a b π (eS i) ≠ 0`. -/
theorem tfSignalInvVec_mul_tfSignalVec {n k L : ℕ} {a b : Fin n → ℝ} {eS : Fin L ≃ TFSignal n}
    {π : PMF (TFAllocation n k)} {i : Fin L} (hi : tfMarginalProb a b π (eS i) ≠ 0) :
    tfSignalInvVec a b eS π i * tfSignalVec a b eS π i = 1 := by
  rw [tfSignalInvVec_apply, tfSignalVec_apply]
  exact one_div_mul_cancel hi

/-- Allocation incidence matrix $G = (\gamma_j(i))$ of size $M \times n$ under enumeration
`eΓ : Fin M ≃ TFAllocation n k`. -/
def tfAllocMatrix {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ((eΓ i).1 j : ℝ)

theorem tfAllocMatrix_def {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) :
    tfAllocMatrix eΓ = Matrix.of fun i j ↦ ((eΓ i).1 j : ℝ) := by rfl

@[simp, grind =]
theorem tfAllocMatrix_apply {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) (i : Fin M)
    (j : Fin n) : tfAllocMatrix eΓ i j = ((eΓ i).1 j : ℝ) := by rfl

/-- Each row of `tfAllocMatrix` sums to the number of allocated objects `k`. -/
theorem sum_row_tfAllocMatrix {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) (i : Fin M) :
    ∑ j : Fin n, tfAllocMatrix eΓ i j = (k : ℝ) := by
  simp_rw [tfAllocMatrix_apply, ← Nat.cast_sum]
  exact_mod_cast (eΓ i).2

/-- Complementary allocation matrix $G^c = (1 - \gamma_j(i))$ of size $M \times n$ obtained by
interchanging zeroes and ones in `tfAllocMatrix eΓ`. -/
noncomputable def tfAllocComplMatrix {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) :
    Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 1 - ((eΓ i).1 j : ℝ)

theorem tfAllocComplMatrix_def {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) :
    tfAllocComplMatrix eΓ = Matrix.of fun i j ↦ 1 - ((eΓ i).1 j : ℝ) := by rfl

@[simp, grind =]
theorem tfAllocComplMatrix_apply {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) (i : Fin M)
    (j : Fin n) : tfAllocComplMatrix eΓ i j = 1 - ((eΓ i).1 j : ℝ) := by rfl

/-- Indicator form of `tfAllocComplMatrix`: entry `(i, j)` equals `1` if `(eΓ i).1 j = 0` and `0`
otherwise. -/
theorem tfAllocComplMatrix_eq_ite {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) (i : Fin M)
    (j : Fin n) : tfAllocComplMatrix eΓ i j = if (eΓ i).1 j = 0 then 1 else 0 := by
  rw [tfAllocComplMatrix_apply]
  rcases fin_two_eq_zero_or_one ((eΓ i).1 j) with h | h <;> simp [h]

/-- Entry `(i, j)` of `tfAllocComplMatrix eΓ` equals `1` iff `(eΓ i).1 j = 0`, and equals `0` iff
`(eΓ i).1 j = 1`. -/
theorem tfAllocComplMatrix_eq_iff_zero_one {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k)
    (i : Fin M) (j : Fin n) :
    (tfAllocComplMatrix eΓ i j = 1 ↔ (eΓ i).1 j = 0) ∧
      (tfAllocComplMatrix eΓ i j = 0 ↔ (eΓ i).1 j = 1) := by
  rw [tfAllocComplMatrix_apply]
  rcases fin_two_eq_zero_or_one ((eΓ i).1 j) with h | h <;> simp [h]

/-- `tfAllocMatrix eΓ` and `tfAllocComplMatrix eΓ` sum to the $M \times n$ all-ones matrix. -/
@[simp]
theorem tfAllocMatrix_add_tfAllocComplMatrix {n k M : ℕ} (eΓ : Fin M ≃ TFAllocation n k) :
    tfAllocMatrix eΓ + tfAllocComplMatrix eΓ = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp [add_sub_cancel]

/-- Channel transition matrix $P = \{p(s(j) \mid \gamma(i))\}$ of size $M \times L$ under
enumerations `eΓ : Fin M ≃ TFAllocation n k` and `eS : Fin L ≃ TFSignal n`. -/
def tfChannelMatrix {n k M L : ℕ} (a b : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k)
    (eS : Fin L ≃ TFSignal n) : Matrix (Fin M) (Fin L) ℝ :=
  Matrix.of fun i j ↦ tfCondSignalProb a b (eΓ i).1 (eS j)

theorem tfChannelMatrix_def {n k M L : ℕ} (a b : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k)
    (eS : Fin L ≃ TFSignal n) :
    tfChannelMatrix a b eΓ eS = Matrix.of fun i j ↦ tfCondSignalProb a b (eΓ i).1 (eS j) := by rfl

@[simp, grind =]
theorem tfChannelMatrix_apply {n k M L : ℕ} (a b : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k)
    (eS : Fin L ≃ TFSignal n) (i : Fin M) (j : Fin L) :
    tfChannelMatrix a b eΓ eS i j = tfCondSignalProb a b (eΓ i).1 (eS j) := by rfl

/-- Posterior probability matrix $\Theta(\pi) = \{\theta(\gamma(j) \mid s(i), \pi)\}$ of size
$L \times M$ under enumerations `eΓ : Fin M ≃ TFAllocation n k` and `eS : Fin L ≃ TFSignal n`. -/
noncomputable def tfPosteriorMatrix {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    Matrix (Fin L) (Fin M) ℝ :=
  Matrix.of fun i j ↦ tfPosteriorProb a b π (eΓ j) (eS i)

theorem tfPosteriorMatrix_def {n k M L : ℕ} (a b : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    tfPosteriorMatrix a b eΓ eS π =
      Matrix.of fun i j ↦ tfPosteriorProb a b π (eΓ j) (eS i) := by rfl

@[simp, grind =]
theorem tfPosteriorMatrix_apply {n k M L : ℕ} (a b : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (i : Fin L) (j : Fin M) :
    tfPosteriorMatrix a b eΓ eS π i j = tfPosteriorProb a b π (eΓ j) (eS i) := by rfl

/-- Posterior empty-box probability matrix $A(\pi) = \{\alpha_j(s(i), \pi)\}$ of size $L \times n$
under enumeration `eS : Fin L ≃ TFSignal n`. -/
noncomputable def tfEmptyBoxMatrix {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun i j ↦ tfEmptyBoxProb a b π j (eS i)

theorem tfEmptyBoxMatrix_def {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    tfEmptyBoxMatrix a b eS π = Matrix.of fun i j ↦ tfEmptyBoxProb a b π j (eS i) := by rfl

@[simp, grind =]
theorem tfEmptyBoxMatrix_apply {n k L : ℕ} (a b : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) (j : Fin n) :
    tfEmptyBoxMatrix a b eS π i j = tfEmptyBoxProb a b π j (eS i) := by rfl

/-- Constant column-reward matrix $C^*$ of size $L \times n$ whose $j$-th column has all entries
equal to `c j`. -/
def tfRewardConstMatrix {n : ℕ} (L : ℕ) (c : Fin n → ℝ) : Matrix (Fin L) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ c j

theorem tfRewardConstMatrix_def {n : ℕ} (L : ℕ) (c : Fin n → ℝ) :
    tfRewardConstMatrix L c = Matrix.of fun _ j ↦ c j := by rfl

@[simp, grind =]
theorem tfRewardConstMatrix_apply {n : ℕ} (L : ℕ) (c : Fin n → ℝ) (i : Fin L) (j : Fin n) :
    tfRewardConstMatrix L c i j = c j := by rfl

/-- `tfRewardConstMatrix L c` coincides with `Matrix.replicateRow (Fin L) c`. -/
theorem tfRewardConstMatrix_eq_replicateRow {n : ℕ} (L : ℕ) (c : Fin n → ℝ) :
    tfRewardConstMatrix L c = Matrix.replicateRow (Fin L) c := by rfl

/-- Site-reward matrix $R^*(\pi) = C^* - A(\pi)\,\mathrm{Diag}(c + d)$ of size $L \times n$ under
enumeration `eS : Fin L ≃ TFSignal n`. -/
noncomputable def tfRewardMatrix {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) : Matrix (Fin L) (Fin n) ℝ :=
  tfRewardConstMatrix L c - tfEmptyBoxMatrix a b eS π * Matrix.diagonal (c + d)

theorem tfRewardMatrix_def {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    tfRewardMatrix a b c d eS π =
      tfRewardConstMatrix L c - tfEmptyBoxMatrix a b eS π * Matrix.diagonal (c + d) := by rfl

/-- Entry `(i, j)` of `tfRewardMatrix a b c d eS π` equals the conditional expected site reward
`tfSiteReward a b c d π j (eS i)`. -/
@[simp, grind =]
theorem tfRewardMatrix_apply {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) (j : Fin n) :
    tfRewardMatrix a b c d eS π i j = tfSiteReward a b c d π j (eS i) := by
  rw [tfRewardMatrix_def, Matrix.sub_apply, tfRewardConstMatrix_apply, Matrix.mul_diagonal,
    tfEmptyBoxMatrix_apply, Pi.add_apply, mul_comm, ← tfSiteReward_def]

/-- The `i`-th row of `tfRewardMatrix a b c d eS π` is `fun j ↦ tfSiteReward a b c d π j (eS i)`. -/
theorem tfRewardMatrix_row_eq {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) :
    tfRewardMatrix a b c d eS π i = fun j ↦ tfSiteReward a b c d π j (eS i) := by
  ext j
  exact tfRewardMatrix_apply a b c d eS π i j

/-! ### 3. Row-Stochasticity and Simultaneous Matrix Identities -/

/-- Every entry of `tfChannelMatrix` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfChannelMatrix_nonneg {n k M L : ℕ} {a b : Fin n → ℝ} (ha : ∀ l, a l ∈ Set.Icc 0 1)
    (hb : ∀ l, b l ∈ Set.Icc 0 1) (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n)
    (i : Fin M) (j : Fin L) :
    0 ≤ tfChannelMatrix a b eΓ eS i j := by
  rw [tfChannelMatrix_apply]
  exact tfCondSignalProb_nonneg ha hb (eΓ i).1 (eS j)

/-- Every row of `tfChannelMatrix` sums to `1`. -/
theorem sum_row_tfChannelMatrix_eq_one {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (i : Fin M) :
    ∑ j : Fin L, tfChannelMatrix a b eΓ eS i j = 1 := by
  simp_rw [tfChannelMatrix_apply]
  rw [eS.sum_comp (tfCondSignalProb a b (eΓ i).1), sum_tfCondSignalProb_eq_one]

/-- Right-multiplying `tfChannelMatrix` by the all-ones vector yields the all-ones vector. -/
@[simp]
theorem tfChannelMatrix_mulVec_one {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) :
    tfChannelMatrix a b eΓ eS *ᵥ 1 = 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simpa only [Pi.one_apply, mul_one] using sum_row_tfChannelMatrix_eq_one a b eΓ eS i

/-- Every entry of `tfPosteriorMatrix` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfPosteriorMatrix_nonneg {n k M L : ℕ} {a b : Fin n → ℝ} (ha : ∀ l, a l ∈ Set.Icc 0 1)
    (hb : ∀ l, b l ∈ Set.Icc 0 1) (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (i : Fin L) (j : Fin M) :
    0 ≤ tfPosteriorMatrix a b eΓ eS π i j := by
  rw [tfPosteriorMatrix_apply]
  exact tfPosteriorProb_nonneg ha hb π (eΓ j) (eS i)

/-- Row `i` of `tfPosteriorMatrix` sums to `1` whenever `tfMarginalProb a b π (eS i) ≠ 0`. -/
theorem sum_row_tfPosteriorMatrix_eq_one {n k M L : ℕ} {a b : Fin n → ℝ}
    (eΓ : Fin M ≃ TFAllocation n k) {eS : Fin L ≃ TFSignal n} {π : PMF (TFAllocation n k)}
    {i : Fin L} (hi : tfMarginalProb a b π (eS i) ≠ 0) :
    ∑ j : Fin M, tfPosteriorMatrix a b eΓ eS π i j = 1 := by
  simp_rw [tfPosteriorMatrix_apply]
  rw [eΓ.sum_comp (fun γ ↦ tfPosteriorProb a b π γ (eS i)), sum_tfPosteriorProb_eq_one hi]

/-- Every row of `tfPosteriorMatrix` sums to `1` when $1/2 \le a_j, b_j < 1$ for all sites `j`. -/
theorem sum_row_tfPosteriorMatrix_eq_one_of_half_le {n k M L : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ j, 1 / 2 ≤ a j ∧ a j < 1) (hb : ∀ j, 1 / 2 ≤ b j ∧ b j < 1)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k))
    (i : Fin L) :
    ∑ j : Fin M, tfPosteriorMatrix a b eΓ eS π i j = 1 :=
  sum_row_tfPosteriorMatrix_eq_one eΓ (tfMarginalProb_pos ha hb π (eS i)).ne'

/-- Right-multiplying `tfPosteriorMatrix` by the all-ones vector yields `1` whenever all marginal
signal probabilities are nonzero. -/
theorem tfPosteriorMatrix_mulVec_one {n k M L : ℕ} {a b : Fin n → ℝ}
    (eΓ : Fin M ≃ TFAllocation n k) {eS : Fin L ≃ TFSignal n} {π : PMF (TFAllocation n k)}
    (h : ∀ i : Fin L, tfMarginalProb a b π (eS i) ≠ 0) :
    tfPosteriorMatrix a b eΓ eS π *ᵥ 1 = 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  simpa only [Pi.one_apply, mul_one] using sum_row_tfPosteriorMatrix_eq_one eΓ (h i)

/-- Right-multiplying `tfPosteriorMatrix` by the all-ones vector yields `1` when
$1/2 \le a_j, b_j < 1$ for all sites `j`. -/
theorem tfPosteriorMatrix_mulVec_one_of_half_le {n k M L : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ j, 1 / 2 ≤ a j ∧ a j < 1) (hb : ∀ j, 1 / 2 ≤ b j ∧ b j < 1)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    tfPosteriorMatrix a b eΓ eS π *ᵥ 1 = 1 :=
  tfPosteriorMatrix_mulVec_one eΓ fun i ↦ (tfMarginalProb_pos ha hb π (eS i)).ne'

/-- Every entry of `tfEmptyBoxMatrix` is nonnegative when all site parameters lie in $[0, 1]$. -/
theorem tfEmptyBoxMatrix_nonneg {n k L : ℕ} {a b : Fin n → ℝ} (ha : ∀ l, a l ∈ Set.Icc 0 1)
    (hb : ∀ l, b l ∈ Set.Icc 0 1) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k))
    (i : Fin L) (j : Fin n) :
    0 ≤ tfEmptyBoxMatrix a b eS π i j := by
  rw [tfEmptyBoxMatrix_apply]
  exact tfEmptyBoxProb_nonneg ha hb π j (eS i)

/-- Row `i` of `tfEmptyBoxMatrix` sums to $n - k$ whenever `tfMarginalProb a b π (eS i) ≠ 0`. -/
theorem sum_row_tfEmptyBoxMatrix_eq_sub {n k L : ℕ} {a b : Fin n → ℝ} {eS : Fin L ≃ TFSignal n}
    {π : PMF (TFAllocation n k)} {i : Fin L} (hi : tfMarginalProb a b π (eS i) ≠ 0) :
    ∑ j : Fin n, tfEmptyBoxMatrix a b eS π i j = (n : ℝ) - (k : ℝ) := by
  simp_rw [tfEmptyBoxMatrix_apply]
  exact sum_tfEmptyBoxProb_eq_sub hi

/-- Matrix-vector formula $P_S(\pi) = P^\top \pi$ expressing the marginal signal probability vector
as the transpose of `tfChannelMatrix` applied to `tfPriorVec`. -/
theorem tfSignalVec_eq_transpose_mulVec {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    tfSignalVec a b eS π = (tfChannelMatrix a b eΓ eS).transpose *ᵥ tfPriorVec eΓ π := by
  ext i
  rw [tfSignalVec_apply, tfMarginalProb_eq_sum_mul,
    ← eΓ.sum_comp (fun γ ↦ (π γ).toReal * tfCondSignalProb a b γ.1 (eS i)), Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, tfChannelMatrix_apply, tfPriorVec_apply, mul_comm]

/-- Column-matrix form of $P_S(\pi) = P^\top \pi$ using `Matrix.replicateCol (Fin 1)`. -/
theorem replicateCol_tfSignalVec_eq_transpose_mul {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    Matrix.replicateCol (Fin 1) (tfSignalVec a b eS π) =
      (tfChannelMatrix a b eΓ eS).transpose *
        Matrix.replicateCol (Fin 1) (tfPriorVec eΓ π) := by
  rw [tfSignalVec_eq_transpose_mulVec a b eΓ eS π, Matrix.replicateCol_mulVec]

/-- Matrix Bayes identity
$\Theta(\pi) = \mathrm{Diag}(P_S^{(-1)}(\pi))\, P^\top\, \mathrm{Diag}(\pi)$ expressing
`tfPosteriorMatrix` as a product of diagonal and transposed channel matrices. -/
theorem tfPosteriorMatrix_eq_diagonal_mul_transpose_mul_diagonal {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    tfPosteriorMatrix a b eΓ eS π =
      Matrix.diagonal (tfSignalInvVec a b eS π) * (tfChannelMatrix a b eΓ eS).transpose *
        Matrix.diagonal (tfPriorVec eΓ π) := by
  ext i j
  rw [tfPosteriorMatrix_apply, tfPosteriorProb_eq_div, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.transpose_apply, tfSignalInvVec_apply, tfChannelMatrix_apply, tfPriorVec_apply]
  ring

/-- Matrix identity $A(\pi) = \Theta(\pi)\, G^c$ expressing `tfEmptyBoxMatrix` as the product of
`tfPosteriorMatrix` and `tfAllocComplMatrix`. -/
theorem tfEmptyBoxMatrix_eq_tfPosteriorMatrix_mul_compl {n k M L : ℕ} (a b : Fin n → ℝ)
    (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) :
    tfEmptyBoxMatrix a b eS π = tfPosteriorMatrix a b eΓ eS π * tfAllocComplMatrix eΓ := by
  ext i j
  rw [tfEmptyBoxMatrix_apply, tfEmptyBoxProb_def, Finset.sum_filter,
    ← eΓ.sum_comp (fun γ ↦ if γ.1 j = 0 then tfPosteriorProb a b π γ (eS i) else 0),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tfPosteriorMatrix_apply, tfAllocComplMatrix_apply]
  rcases fin_two_eq_zero_or_one ((eΓ r).1 j) with h | h <;> simp [h]

/-- Expanded matrix formula $R^*(\pi) = C^* - \Theta(\pi)\, G^c\, \mathrm{Diag}(c + d)$ expressing
`tfRewardMatrix` directly via `tfPosteriorMatrix` and `tfAllocComplMatrix`. -/
theorem tfRewardMatrix_eq_sub_tfPosteriorMatrix_mul_compl_mul_diagonal {n k M L : ℕ}
    (a b c d : Fin n → ℝ) (eΓ : Fin M ≃ TFAllocation n k) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) :
    tfRewardMatrix a b c d eS π =
      tfRewardConstMatrix L c -
        tfPosteriorMatrix a b eΓ eS π * tfAllocComplMatrix eΓ * Matrix.diagonal (c + d) := by
  rw [tfRewardMatrix_def, tfEmptyBoxMatrix_eq_tfPosteriorMatrix_mul_compl a b eΓ eS π]

/-! ### 4. Matrix-Based Optimal Selection and Equivalence of Strategies -/

/-- Greedy top-positive selection predicate on the `i`-th row of `tfRewardMatrix a b c d eS π`
under tag budget `m`. -/
def IsAlgorithmTwoChoice {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (m : ℕ) (i : Fin L) (I : Finset (Fin n)) : Prop :=
  IsTopPositiveSubset (tfRewardMatrix a b c d eS π i) m I

theorem isAlgorithmTwoChoice_def {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (m : ℕ) (i : Fin L) (I : Finset (Fin n)) :
    IsAlgorithmTwoChoice a b c d eS π m i I =
      IsTopPositiveSubset (tfRewardMatrix a b c d eS π i) m I := by rfl

/-- `IsAlgorithmTwoChoice` on row `i` is equivalent to `IsTopPositiveSubset` on the conditional
site rewards `fun j ↦ tfSiteReward a b c d π j (eS i)`. -/
@[simp, grind =]
theorem isAlgorithmTwoChoice_iff {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (m : ℕ) (i : Fin L) (I : Finset (Fin n)) :
    IsAlgorithmTwoChoice a b c d eS π m i I ↔
      IsTopPositiveSubset (fun j ↦ tfSiteReward a b c d π j (eS i)) m I := by
  rw [isAlgorithmTwoChoice_def, tfRewardMatrix_row_eq]

/-- Every subset satisfying `IsAlgorithmTwoChoice` uses at most `m` tags. -/
theorem IsAlgorithmTwoChoice.card_le {n k L : ℕ} {a b c d : Fin n → ℝ} {eS : Fin L ≃ TFSignal n}
    {π : PMF (TFAllocation n k)} {m : ℕ} {i : Fin L} {I : Finset (Fin n)}
    (hI : IsAlgorithmTwoChoice a b c d eS π m i I) : I.card ≤ m :=
  IsTopPositiveSubset.card_le hI

/-- Every site in a subset satisfying `IsAlgorithmTwoChoice` has a strictly positive entry in row
`i` of `tfRewardMatrix`. -/
theorem IsAlgorithmTwoChoice.pos_of_mem {n k L : ℕ} {a b c d : Fin n → ℝ}
    {eS : Fin L ≃ TFSignal n} {π : PMF (TFAllocation n k)} {m : ℕ} {i : Fin L}
    {I : Finset (Fin n)} (hI : IsAlgorithmTwoChoice a b c d eS π m i I) {j : Fin n}
    (hj : j ∈ I) : 0 < tfRewardMatrix a b c d eS π i j :=
  IsTopPositiveSubset.pos_of_mem hI hj

/-- Canonical deterministic tagging strategy defined from `tfRewardMatrix` by selecting
`topPositiveSubset` on row `eS.symm s` for each observed signal `s`. -/
noncomputable def algorithmTwoStrategy {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ) (s : TFSignal n) :
    Finset (Fin n) :=
  topPositiveSubset (tfRewardMatrix a b c d eS π (eS.symm s)) m

theorem algorithmTwoStrategy_def {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (m : ℕ) :
    algorithmTwoStrategy a b c d eS π m =
      fun s ↦ topPositiveSubset (tfRewardMatrix a b c d eS π (eS.symm s)) m := by rfl

@[simp, grind =]
theorem algorithmTwoStrategy_apply {n k L : ℕ} (a b c d : Fin n → ℝ) (eS : Fin L ≃ TFSignal n)
    (π : PMF (TFAllocation n k)) (m : ℕ) (s : TFSignal n) :
    algorithmTwoStrategy a b c d eS π m s =
      topPositiveSubset (tfRewardMatrix a b c d eS π (eS.symm s)) m := by rfl

/-- `algorithmTwoStrategy` coincides identically with `algorithmOneStrategy`, independent of the
signal enumeration `eS`. -/
theorem algorithmTwoStrategy_eq_algorithmOneStrategy {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ) :
    algorithmTwoStrategy a b c d eS π m = algorithmOneStrategy a b c d π m := by
  ext s : 1
  rw [algorithmTwoStrategy_apply, tfRewardMatrix_row_eq, eS.apply_symm_apply,
    algorithmOneStrategy_def]

/-- `algorithmTwoStrategy` satisfies `IsAlgorithmTwoChoice` on row `i` at signal `eS i`. -/
theorem isAlgorithmTwoChoice_algorithmTwoStrategy {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ) (i : Fin L) :
    IsAlgorithmTwoChoice a b c d eS π m i (algorithmTwoStrategy a b c d eS π m (eS i)) := by
  rw [algorithmTwoStrategy_apply, eS.symm_apply_apply, isAlgorithmTwoChoice_def]
  exact isTopPositiveSubset_topPositiveSubset _ m

/-- `algorithmTwoStrategy` satisfies `IsAlgorithmOneStrategy`. -/
theorem isAlgorithmOneStrategy_algorithmTwoStrategy {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ) :
    IsAlgorithmOneStrategy a b c d π m (algorithmTwoStrategy a b c d eS π m) := by
  rw [algorithmTwoStrategy_eq_algorithmOneStrategy]
  exact isAlgorithmOneStrategy_algorithmOneStrategy a b c d π m

/-- Selecting a subset satisfying `IsAlgorithmTwoChoice` on row `eS.symm s` for every signal `s` is
equivalent to `IsAlgorithmOneStrategy`. -/
theorem isAlgorithmOneStrategy_iff_algorithmTwo {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    (∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s)) ↔
      IsAlgorithmOneStrategy a b c d π m I := by
  rw [isAlgorithmOneStrategy_iff]
  refine forall_congr' fun s ↦ ?_
  rw [isAlgorithmTwoChoice_iff, eS.apply_symm_apply]

/-- Selecting a subset satisfying `IsAlgorithmTwoChoice` on every row `i : Fin L` at signal `eS i`
is equivalent to `IsAlgorithmOneStrategy`. -/
theorem forall_isAlgorithmTwoChoice_iff_isAlgorithmOneStrategy {n k L : ℕ} (a b c d : Fin n → ℝ)
    (eS : Fin L ≃ TFSignal n) (π : PMF (TFAllocation n k)) (m : ℕ)
    (I : TFSignal n → Finset (Fin n)) :
    (∀ i : Fin L, IsAlgorithmTwoChoice a b c d eS π m i (I (eS i))) ↔
      IsAlgorithmOneStrategy a b c d π m I := by
  rw [← isAlgorithmOneStrategy_iff_algorithmTwo a b c d eS π m I]
  exact ⟨fun h s ↦ by simpa only [eS.apply_symm_apply] using h (eS.symm s),
    fun h i ↦ by simpa only [eS.symm_apply_apply] using h (eS i)⟩

/-- Any deterministic strategy `I` satisfying `IsAlgorithmTwoChoice` on row `eS.symm s` for every
signal `s` satisfies `IsAlgorithmOneStrategy`. -/
theorem isAlgorithmOneStrategy_of_algorithmTwo {n k L : ℕ} {a b c d : Fin n → ℝ}
    {eS : Fin L ≃ TFSignal n} {π : PMF (TFAllocation n k)} {m : ℕ}
    {I : TFSignal n → Finset (Fin n)}
    (hI : ∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s)) :
    IsAlgorithmOneStrategy a b c d π m I :=
  (isAlgorithmOneStrategy_iff_algorithmTwo a b c d eS π m I).mp hI

/-- Any deterministic strategy `I` satisfying `IsAlgorithmTwoChoice` on row `eS.symm s` for every
signal `s` achieves `tfOptimalReward` whenever $0 \le a_j, b_j \le 1$. -/
theorem tfStrategyExpectedReward_eq_tfOptimalReward_of_algorithmTwo {n k L : ℕ}
    {a b : Fin n → ℝ} (c d : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) {eS : Fin L ≃ TFSignal n} (π : PMF (TFAllocation n k))
    {m : ℕ} {I : TFSignal n → Finset (Fin n)}
    (hI : ∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s)) :
    tfStrategyExpectedReward a b c d π I = tfOptimalReward a b c d π m :=
  tfStrategyExpectedReward_eq_tfOptimalReward c d ha hb π
    (isAlgorithmOneStrategy_of_algorithmTwo hI)

/-- Dot-product formula expressing `tfOptimalReward` as the inner product of the row-selected sums
of `tfRewardMatrix` with `tfSignalVec`. -/
theorem tfOptimalReward_eq_dotProduct_tfSignalVec {n k L : ℕ} {a b c d : Fin n → ℝ}
    {eS : Fin L ≃ TFSignal n} {π : PMF (TFAllocation n k)} {m : ℕ}
    {I : TFSignal n → Finset (Fin n)}
    (hI : ∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s)) :
    tfOptimalReward a b c d π m =
      (fun i : Fin L ↦ ∑ j ∈ I (eS i), tfRewardMatrix a b c d eS π i j) ⬝ᵥ
        tfSignalVec a b eS π := by
  have hI1 : ∀ s : TFSignal n, IsTopPositiveSubset (fun j ↦ tfSiteReward a b c d π j s) m (I s) :=
    (isAlgorithmOneStrategy_iff a b c d π m I).mp (isAlgorithmOneStrategy_of_algorithmTwo hI)
  rw [tfOptimalReward_eq_sum_tfMarginalProb,
    ← eS.sum_comp (fun s ↦ tfSignalOptReward a b c d π m s * tfMarginalProb a b π s), dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tfSignalVec_apply, tfSignalOptReward_eq_sum_of_isTopPositiveSubset (hI1 (eS i))]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (tfRewardMatrix_apply a b c d eS π i j).symm

/-- Deterministic optimality: any strategy `I` satisfying `IsAlgorithmTwoChoice` on row `eS.symm s`
for every signal `s` maximizes `tfStrategyExpectedReward` over all deterministic strategies `J`
placing at most `m` tags whenever $0 \le a_j, b_j \le 1$. -/
theorem tfStrategyExpectedReward_le_of_algorithmTwo {n k L : ℕ} {a b : Fin n → ℝ}
    (c d : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    {eS : Fin L ≃ TFSignal n} (π : PMF (TFAllocation n k)) {m : ℕ}
    {I J : TFSignal n → Finset (Fin n)}
    (hI : ∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s))
    (hJ : ∀ s, (J s).card ≤ m) :
    tfStrategyExpectedReward a b c d π J ≤ tfStrategyExpectedReward a b c d π I :=
  tfStrategyExpectedReward_le_of_isAlgorithmOneStrategy c d ha hb π
    (isAlgorithmOneStrategy_of_algorithmTwo hI) hJ

/-- Randomized optimality: any deterministic strategy `I` satisfying `IsAlgorithmTwoChoice` on row
`eS.symm s` for every signal `s` maximizes expected total reward over all randomized strategies `μ`
respecting tag budget `m` whenever $0 \le a_j, b_j \le 1$. -/
theorem tfRandStrategyExpectedReward_le_of_algorithmTwo {n k L m : ℕ} {a b : Fin n → ℝ}
    (c d : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    {eS : Fin L ≃ TFSignal n} (π : PMF (TFAllocation n k))
    {I : TFSignal n → Finset (Fin n)}
    (hI : ∀ s : TFSignal n, IsAlgorithmTwoChoice a b c d eS π m (eS.symm s) (I s))
    (μ : TFSignal n → PMF {A : Finset (Fin n) // A.card ≤ m}) :
    tfRandStrategyExpectedReward a b c d π μ ≤ tfStrategyExpectedReward a b c d π I :=
  tfRandStrategyExpectedReward_le_of_isAlgorithmOneStrategy c d ha hb π
    (isAlgorithmOneStrategy_of_algorithmTwo hI) μ

end Papers.arxiv_2608_29390
