module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2601_17145.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Gram--Schmidt Walk Algorithm and Balance--Robustness Guarantees

Exact Lean 4 formalization of the adapted Gram--Schmidt Walk algorithm (Algorithm 2, Appendix D.2)
and a self-contained proof of its balance--robustness covariance, Schatten-norm, rectangular
expected squared-norm, and optimal trade-off parameter guarantees (Harshaw et al. 2024 Theorem 6.4
in Appendix K, and the algorithmic ingredients of Theorem 9 and Appendix K).

## Main declarations

* `gswCol`, `gswActive`, `gswSpan`, `gswStepDir`, `gswStepDir_mulVec`, `gswStepDir_norm_sq_le`,
  `gswDeltaPos`, `gswDeltaNeg`, `gswWalkPMF`, `gswStepFromPivot`, `gswPMF`, `gswMeasure`:
  exact recursive construction of Algorithm 2 by well-founded recursion on active coordinates.
* `gswPMF_mem_rademacher`, `gswPMF_mean`, `gswPMF_quadForm_le`, `gswPMF_quadForm_le_norm_sq`:
  Rademacher output, martingale mean preservation, and master quadratic potential bound.
* `gswAugmentedMatrix`, `gswAugmentedMatrix_col_norm_sq_le_one`, `gswDesignMeasure`,
  `gsw_cov_le_inv_lam`, `gsw_cov_mul_le`, `harshaw_balance_robustness`, `gsw_schatten_cov_A_le`,
  `gsw_schatten_cov_x_le`, `gsw_schatten_cov_x_le_of_ne_top`, `gsw_expected_norm_sq_le`,
  `gsw_trace_cov_le`:
  Loewner covariance, operator-norm, general Schatten-norm, and rectangular trace bounds.
* `gswOptimalLambda`, `gsw_optimal_lambda_mem`, `gsw_optimal_lambda_val`, `gsw_optimal_lambda_min`,
  `gsw_optimal_lambda_eq_iff`:
  optimal trade-off parameter `λ* = √b / (√a + √b)` and exact minimization.

## Source correspondence

* Appendix D.2, Algorithm 2: `gswActive`, `gswStepDir`, `gswDeltaPos`, `gswDeltaNeg`,
  `gswWalkPMF`, `gswPMF`, `gswMeasure`.
* Appendix K (Harshaw et al. 2024 Theorem 6.4): `gsw_cov_le_inv_lam`, `gsw_cov_mul_le`,
  `harshaw_balance_robustness`.
* Section 6.2, Theorem 9 and Appendix K (general-`p` GSW bound): `gsw_schatten_cov_A_le`,
  `gsw_schatten_cov_x_le`, `gsw_expected_norm_sq_le`, `gsw_trace_cov_le`,
  `gswOptimalLambda`, `gsw_optimal_lambda_min`.

## Formalization notes

* In Algorithm 2 (Appendix D.2 of `arXiv:2601.17145v3`), Step 3 sets `λ ← κ n^{1/q} /
  (η ω_A² n + κ n^{1/q})`, with an extraneous `η` factor and omitted square roots compared to
  the optimal `λ* = √(κ̃ n^{1/q}) / (√(ω_A² n) + √(κ̃ n^{1/q}))` in Theorem 9 and Appendix K
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

section AlgorithmConstruction

variable {ι m : Type*}

/-- Column `i` of a matrix `B : Matrix m ι ℝ` viewed in `EuclideanSpace ℝ m`. -/
@[expose] def gswCol (B : Matrix m ι ℝ) (i : ι) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun k ↦ B k i)

/-- Coordinate evaluation of `gswCol`. -/
@[simp]
theorem gswCol_apply (B : Matrix m ι ℝ) (i : ι) (k : m) : gswCol B i k = B k i := rfl

/-- Matrix-vector product `B *ᵥ v` expressed as a linear combination of `gswCol B`. -/
theorem mulVec_eq_sum_smul_gswCol [Fintype ι] (B : Matrix m ι ℝ) (v : ι → ℝ) :
    WithLp.toLp 2 (B *ᵥ v) = ∑ i : ι, v i • gswCol B i := by
  ext k; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Active coordinates `A(z) = {i | |z_i| < 1}` of a fractional assignment `z ∈ [-1, 1]^ι`. -/
@[expose] def gswActive [Fintype ι] (z : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ |z i| < 1) (Classical.decPred _) Finset.univ

/-- Membership characterization for `gswActive`. -/
@[simp]
theorem mem_gswActive [Fintype ι] {z : ι → ℝ} {i : ι} : i ∈ gswActive z ↔ |z i| < 1 := by
  simp [gswActive]

/-- A vector in `[-1, 1]^ι` has empty active set iff it is Rademacher (`z_i ∈ {-1, 1}`). -/
theorem gswActive_eq_empty_iff [Fintype ι] {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    gswActive z = ∅ ↔ IsRademacherVec z := by
  constructor
  · intro h i
    have hnot : ¬(|z i| < 1) := by simpa [h] using (mem_gswActive (z := z) (i := i)).not
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (le_antisymm (hz i) (not_lt.mp hnot)) with
      h1 | hm1
    · exact Or.inr h1
    · exact Or.inl hm1
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_gswActive] at hi
    rcases h i with hi' | hi' <;> simp [hi'] at hi

/-- Subspace of `EuclideanSpace ℝ m` spanned by columns `{gswCol B i | i ∈ S}`. -/
@[expose] def gswSpan (B : Matrix m ι ℝ) (S : Finset ι) : Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ (gswCol B '' (S : Set ι))

private lemma gswSpan_mono (B : Matrix m ι ℝ) {S T : Finset ι} (hST : S ⊆ T) :
    gswSpan B S ≤ gswSpan B T :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))

/-- Existence of a step direction `u` with `u p = 1`, zero off `gswActive z`, and `B *ᵥ u` equal
to the orthogonal projection residual of column `p` onto the remaining active columns. -/
theorem gswStepDir_exists [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (p : ι) :
    ∃ u : ι → ℝ, u p = 1 ∧ (p ∈ gswActive z → ∀ i ∉ gswActive z, u i = 0) ∧
      WithLp.toLp 2 (B *ᵥ u) =
        gswCol B p - (gswSpan B ((gswActive z).erase p)).starProjection (gswCol B p) := by
  set A' : Finset ι := (gswActive z).erase p
  have hmem : (gswSpan B A').starProjection (gswCol B p) ∈
      Submodule.span ℝ (gswCol B '' (A' : Set ι)) := Submodule.starProjection_apply_mem _ _
  rcases (Finsupp.mem_span_image_iff_linearCombination (R := ℝ) (v := gswCol B)).mp hmem with
    ⟨f, hfs, hfe⟩
  have hf0 : ∀ i ∉ A', f i = 0 := fun i hi ↦ (Finsupp.mem_supported' ℝ f).mp hfs i hi
  refine ⟨fun i ↦ if i = p then 1 else -f i, by simp, fun hp i hi ↦ ?_, ?_⟩
  · have hne : i ≠ p := fun h ↦ hi (h ▸ hp)
    simp [hne, hf0 i (fun h ↦ hi (Finset.mem_of_mem_erase h))]
  · rw [mulVec_eq_sum_smul_gswCol]
    have hsub : ∑ i : ι, (if i = p then (1 : ℝ) else -f i) • gswCol B i =
        ∑ i ∈ insert p A', (if i = p then (1 : ℝ) else -f i) • gswCol B i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hne : i ≠ p := fun h ↦ hi (h ▸ Finset.mem_insert_self p A')
        have hna : i ∉ A' := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp [hne, hf0 i hna]).symm
    rw [hsub, Finset.sum_insert (Finset.notMem_erase p _), ite_eq_left rfl, one_smul]
    have hsum : ∑ i ∈ A', (if i = p then (1 : ℝ) else -f i) • gswCol B i =
        -∑ i ∈ A', f i • gswCol B i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hsum, ← Finsupp.linearCombination_apply_of_mem_supported ℝ hfs, hfe, sub_eq_add_neg]

/-- Step direction `u` of Algorithm 2 (Appendix D.2) at state `z` and pivot `p`. -/
@[expose] def gswStepDir [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (p : ι) : ι → ℝ :=
  Classical.choose (gswStepDir_exists B z p)

/-- The step direction has value `1` at the pivot coordinate. -/
@[simp]
theorem gswStepDir_pivot [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (p : ι) :
    gswStepDir B z p p = 1 :=
  (Classical.choose_spec (gswStepDir_exists B z p)).1

/-- The step direction vanishes on all inactive coordinates whenever the pivot is active. -/
theorem gswStepDir_inactive [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z)
    {i : ι} (hi : i ∉ gswActive z) :
    gswStepDir B z p i = 0 :=
  (Classical.choose_spec (gswStepDir_exists B z p)).2.1 hp i hi

/-- Applying `B` to `gswStepDir B z p` yields the orthogonal projection residual
`gswCol B p - proj_{W'}(gswCol B p)`. -/
theorem gswStepDir_mulVec [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (p : ι) :
    WithLp.toLp 2 (B *ᵥ gswStepDir B z p) =
      gswCol B p - (gswSpan B ((gswActive z).erase p)).starProjection (gswCol B p) :=
  (Classical.choose_spec (gswStepDir_exists B z p)).2.2

/-- Variational characterization from Algorithm 2: `gswStepDir B z p` minimizes `‖B *ᵥ v‖²`
over all vectors `v` with `v p = 1` and `v i = 0` for `i ∉ gswActive z`. -/
theorem gswStepDir_norm_sq_le [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z)
    {v : ι → ℝ} (hvp : v p = 1) (hvinact : ∀ i ∉ gswActive z, v i = 0) :
    ‖WithLp.toLp 2 (B *ᵥ gswStepDir B z p)‖ ^ 2 ≤ ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 := by
  set A' : Finset ι := (gswActive z).erase p
  set W' : Submodule ℝ (EuclideanSpace ℝ m) := gswSpan B A'
  set w' : EuclideanSpace ℝ m := -∑ i ∈ A', v i • gswCol B i
  have hw'_mem : w' ∈ W' := Submodule.neg_mem _ <| Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  have hBv : WithLp.toLp 2 (B *ᵥ v) = gswCol B p - w' := by
    rw [mulVec_eq_sum_smul_gswCol]
    have hsub : ∑ i : ι, v i • gswCol B i = ∑ i ∈ gswActive z, v i • gswCol B i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hvinact i hi]).symm
    rw [hsub, ← Finset.insert_erase hp, Finset.sum_insert (Finset.notMem_erase p _), hvp, one_smul]
    simp only [w', A', sub_neg_eq_add]
  rw [gswStepDir_mulVec, hBv]
  have hdecomp : gswCol B p - w' =
      (gswCol B p - W'.starProjection (gswCol B p)) +
      (W'.starProjection (gswCol B p) - w') := by abel
  have horth : ⟪gswCol B p - W'.starProjection (gswCol B p),
      W'.starProjection (gswCol B p) - w'⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hw'_mem)
  rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖W'.starProjection (gswCol B p) - w'‖]

/-- Maximum positive feasible step size `δ⁺` such that `z + δ⁺ • u ∈ [-1, 1]^ι`. -/
@[expose] def gswDeltaPos [Fintype ι] (z u : ι → ℝ) : ℝ :=
  let S := @Finset.filter ι (fun i ↦ u i ≠ 0) (Classical.decPred _) (gswActive z)
  if h : S.Nonempty then
    S.inf' h fun i ↦ @ite ℝ (0 < u i) (Classical.dec _) ((1 - z i) / u i) ((-1 - z i) / u i)
  else 0

/-- Maximum negative feasible step size `δ⁻` such that `z - δ⁻ • u ∈ [-1, 1]^ι`. -/
@[expose] def gswDeltaNeg [Fintype ι] (z u : ι → ℝ) : ℝ :=
  gswDeltaPos z (-u)

private lemma gswActive_add_step_subset [Fintype ι] {z u : ι → ℝ}
    (hu : ∀ i ∉ gswActive z, u i = 0) (δ : ℝ) :
    gswActive (z + δ • u) ⊆ gswActive z := by
  intro i hi
  by_contra hiA
  have h0 : u i = 0 := hu i hiA
  rw [mem_gswActive] at hi hiA
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero] at hi
  exact hiA hi

/-- Maximality characterization of `gswDeltaPos`: when `u` vanishes off `gswActive z` and is
nonzero on some active coordinate, a nonnegative `δ` keeps `z + δ • u ∈ [-1, 1]^ι` iff
`δ ≤ gswDeltaPos z u`. -/
theorem gswDeltaPos_le_iff [Fintype ι] {z u : ι → ℝ} (hz : ∀ i, |z i| ≤ 1)
    (hu : ∀ i ∉ gswActive z, u i = 0) (hne : ∃ p ∈ gswActive z, u p ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (∀ i, |(z + δ • u) i| ≤ 1) ↔ δ ≤ gswDeltaPos z u := by
  set S := @Finset.filter ι (fun i ↦ u i ≠ 0) (Classical.decPred _) (gswActive z)
  have hSne : S.Nonempty := by rcases hne with ⟨p, hp, hup⟩; exact ⟨p, by simp [S, hp, hup]⟩
  have hdp : gswDeltaPos z u = S.inf' hSne
      fun i ↦ @ite ℝ (0 < u i) (Classical.dec _) ((1 - z i) / u i) ((-1 - z i) / u i) := by
    simp only [gswDeltaPos, S, hSne, ↓reduceDIte]
  rw [hdp]
  constructor
  · intro hfeas; rw [Finset.le_inf'_iff]; intro i hi
    have hui : u i ≠ 0 := (by simpa [S] using hi : i ∈ gswActive z ∧ u i ≠ 0).2
    have hfi := abs_le.mp (hfeas i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfi
    split_ifs with h
    · exact (le_div_iff₀ h).mpr (by linarith)
    · exact (le_div_iff_of_neg (lt_of_le_of_ne (not_lt.mp h) hui)).mpr (by linarith)
  · intro hδ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiA : i ∈ gswActive z
    · by_cases hui : u i = 0
      · simp [hui, hz i]
      · have hle := hδ.trans (Finset.inf'_le _ (by simp [S, hiA, hui] : i ∈ S))
        have hzi := abs_lt.mp (mem_gswActive.mp hiA)
        rw [abs_le]
        split_ifs at hle with h
        · have := (le_div_iff₀ h).mp hle; have := mul_nonneg hδ0 h.le; constructor <;> linarith
        · have hn : u i < 0 := lt_of_le_of_ne (not_lt.mp h) hui
          have := (le_div_iff_of_neg hn).mp hle
          have := mul_nonpos_of_nonneg_of_nonpos hδ0 hn.le; constructor <;> linarith
    · simp [hu i hiA, hz i]

private lemma gswDeltaPos_pos_and_card_lt [Fintype ι] {z u : ι → ℝ}
    (hu : ∀ i ∉ gswActive z, u i = 0) (hne : ∃ p ∈ gswActive z, u p ≠ 0) :
    0 < gswDeltaPos z u ∧ (gswActive (z + gswDeltaPos z u • u)).card < (gswActive z).card := by
  set S := @Finset.filter ι (fun i ↦ u i ≠ 0) (Classical.decPred _) (gswActive z)
  have hSne : S.Nonempty := by rcases hne with ⟨p, hp, hup⟩; exact ⟨p, by simp [S, hp, hup]⟩
  constructor
  · simp only [gswDeltaPos, S, hSne, ↓reduceDIte, Finset.lt_inf'_iff]
    intro i hi
    have h : |z i| < 1 ∧ u i ≠ 0 := by simpa [S] using hi
    have hzi := abs_lt.mp h.1
    split_ifs with hp
    · exact div_pos (by linarith) hp
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp hp) h.2)
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hSne
      fun i ↦ @ite ℝ (0 < u i) (Classical.dec _) ((1 - z i) / u i) ((-1 - z i) / u i)
    have hdp : gswDeltaPos z u =
        @ite ℝ (0 < u i) (Classical.dec _) ((1 - z i) / u i) ((-1 - z i) / u i) := by
      simp only [gswDeltaPos, S, hSne, ↓reduceDIte, heq]
    have hpair : i ∈ gswActive z ∧ u i ≠ 0 := by simpa [S] using hi
    have habs : |z i + gswDeltaPos z u * u i| = 1 := by
      rw [hdp]; split_ifs
      · rw [show z i + (1 - z i) / u i * u i = 1 by field_simp [hpair.2]; ring, abs_one]
      · rw [show z i + (-1 - z i) / u i * u i = -1 by field_simp [hpair.2]; ring, abs_neg, abs_one]
    have hnot : i ∉ gswActive (z + gswDeltaPos z u • u) := by
      rw [mem_gswActive]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, habs]
      exact lt_irrefl 1
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨gswActive_add_step_subset hu _, fun h ↦ hnot (h ▸ hpair.1)⟩)

/-- Positive feasible step size `gswDeltaPos z (gswStepDir B z p)` is strictly positive. -/
theorem gswDeltaPos_pos [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z) :
    0 < gswDeltaPos z (gswStepDir B z p) :=
  (gswDeltaPos_pos_and_card_lt (fun _ hi ↦ gswStepDir_inactive B hp hi) ⟨p, hp, by simp⟩).1

/-- Negative feasible step size `gswDeltaNeg z (gswStepDir B z p)` is strictly positive. -/
theorem gswDeltaNeg_pos [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z) :
    0 < gswDeltaNeg z (gswStepDir B z p) :=
  (gswDeltaPos_pos_and_card_lt (fun _ hi ↦ by simp [gswStepDir_inactive B hp hi])
    ⟨p, hp, by simp⟩).1

/-- Forward update `z + δ⁺ • u` remains in `[-1, 1]^ι`. -/
theorem gswDeltaPos_feasible [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) {p : ι} (hp : p ∈ gswActive z) :
    ∀ i, |(z + gswDeltaPos z (gswStepDir B z p) • gswStepDir B z p) i| ≤ 1 :=
  (gswDeltaPos_le_iff hz (fun _ hi ↦ gswStepDir_inactive B hp hi) ⟨p, hp, by simp⟩
    (gswDeltaPos_pos B hp).le).mpr le_rfl

/-- Backward update `z - δ⁻ • u` remains in `[-1, 1]^ι`. -/
theorem gswDeltaNeg_feasible [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) {p : ι} (hp : p ∈ gswActive z) :
    ∀ i, |(z - gswDeltaNeg z (gswStepDir B z p) • gswStepDir B z p) i| ≤ 1 := by
  have heq : z - gswDeltaNeg z (gswStepDir B z p) • gswStepDir B z p =
      z + gswDeltaPos z (-gswStepDir B z p) • (-gswStepDir B z p) := by
    simp [gswDeltaNeg, sub_eq_add_neg]
  rw [heq]
  exact (gswDeltaPos_le_iff hz (fun _ hi ↦ by simp [gswStepDir_inactive B hp hi])
    ⟨p, hp, by simp⟩ (gswDeltaNeg_pos B hp).le).mpr le_rfl

/-- Forward update strictly reduces the number of active coordinates. -/
theorem gswDeltaPos_card_lt [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z) :
    (gswActive (z + gswDeltaPos z (gswStepDir B z p) • gswStepDir B z p)).card <
      (gswActive z).card :=
  (gswDeltaPos_pos_and_card_lt (fun _ hi ↦ gswStepDir_inactive B hp hi) ⟨p, hp, by simp⟩).2

/-- Backward update strictly reduces the number of active coordinates. -/
theorem gswDeltaNeg_card_lt [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z) :
    (gswActive (z - gswDeltaNeg z (gswStepDir B z p) • gswStepDir B z p)).card <
      (gswActive z).card := by
  have heq : z - gswDeltaNeg z (gswStepDir B z p) • gswStepDir B z p =
      z + gswDeltaPos z (-gswStepDir B z p) • (-gswStepDir B z p) := by
    simp [gswDeltaNeg, sub_eq_add_neg]
  rw [heq]
  exact (gswDeltaPos_pos_and_card_lt (fun _ hi ↦ by simp [gswStepDir_inactive B hp hi])
    ⟨p, hp, by simp⟩).2

/-- Two-point Bernoulli `PMF Bool` with probability `q ∈ [0, 1]` on `true`. -/
@[expose] def gswCoinPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ cond b (ENNReal.ofReal q) (ENNReal.ofReal (1 - q))) (by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Uniform `PMF` over a nonempty finite set `S`. -/
@[expose] def gswUniformFinsetPMF [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty) : PMF ι :=
  PMF.ofFinset (fun i ↦ if i ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      rw [Finset.sum_congr rfl (fun _ hi ↦ ite_eq_left hi), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne')
        (ENNReal.natCast_ne_top S.card))
    (fun _ hi ↦ ite_eq_right hi)

/-- Support characterization for `gswUniformFinsetPMF`. -/
theorem mem_support_gswUniformFinsetPMF [DecidableEq ι] {S : Finset ι} (hS : S.Nonempty) {i : ι} :
    i ∈ (gswUniformFinsetPMF S hS).support ↔ i ∈ S := by
  rw [gswUniformFinsetPMF, PMF.mem_support_ofFinset_iff]
  exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, by
    rw [ite_eq_left hi]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top S.card)⟩⟩

/-- Recursive Gram--Schmidt Walk distribution (Algorithm 2, Appendix D.2),
defined by well-founded recursion on `(gswActive z).card`. -/
@[expose] def gswWalkPMF [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (optP : Option ι) : PMF (ι → ℝ) :=
  if hA : gswActive z = ∅ then PMF.pure z
  else
    have hne : (gswActive z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    let step : ∀ p ∈ gswActive z, PMF (ι → ℝ) := fun p hp ↦
      let u := gswStepDir B z p; let dp := gswDeltaPos z u; let dn := gswDeltaNeg z u
      have hsum : 0 < dp + dn := add_pos (gswDeltaPos_pos B hp) (gswDeltaNeg_pos B hp)
      have _hlt1 : (gswActive (z + dp • u)).card < (gswActive z).card := gswDeltaPos_card_lt B hp
      have _hlt2 : (gswActive (z - dn • u)).card < (gswActive z).card := gswDeltaNeg_card_lt B hp
      (gswCoinPMF (dn / (dp + dn)) (div_nonneg (gswDeltaNeg_pos B hp).le hsum.le)
        ((div_le_one hsum).mpr (by linarith [gswDeltaPos_pos B hp]))).bind fun b ↦
        if b then gswWalkPMF B (z + dp • u) (gswDeltaPos_feasible B hz hp) (some p)
        else gswWalkPMF B (z - dn • u) (gswDeltaNeg_feasible B hz hp) (some p)
    match optP with
    | some p =>
      if hp : p ∈ gswActive z then step p hp
      else (gswUniformFinsetPMF (gswActive z) hne).bindOnSupport fun q hq ↦
        step q ((mem_support_gswUniformFinsetPMF hne).mp hq)
    | none =>
      (gswUniformFinsetPMF (gswActive z) hne).bindOnSupport fun q hq ↦
        step q ((mem_support_gswUniformFinsetPMF hne).mp hq)
termination_by (gswActive z).card

/-- Single Gram--Schmidt Walk step from an active pivot `p ∈ gswActive z`. -/
@[expose] def gswStepFromPivot [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1)
    (p : ι) (hp : p ∈ gswActive z) : PMF (ι → ℝ) :=
  let u := gswStepDir B z p; let dp := gswDeltaPos z u; let dn := gswDeltaNeg z u
  have hsum : 0 < dp + dn := add_pos (gswDeltaPos_pos B hp) (gswDeltaNeg_pos B hp)
  (gswCoinPMF (dn / (dp + dn)) (div_nonneg (gswDeltaNeg_pos B hp).le hsum.le)
    ((div_le_one hsum).mpr (by linarith [gswDeltaPos_pos B hp]))).bind fun b ↦
    if b then gswWalkPMF B (z + dp • u) (gswDeltaPos_feasible B hz hp) (some p)
    else gswWalkPMF B (z - dn • u) (gswDeltaNeg_feasible B hz hp) (some p)

private lemma gswWalkPMF_eq_pure [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (optP : Option ι)
    (hA : gswActive z = ∅) : gswWalkPMF B z hz optP = PMF.pure z := by
  rw [gswWalkPMF]; simp [hA]

private lemma gswWalkPMF_some_mem [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) {p : ι} (hp : p ∈ gswActive z) :
    gswWalkPMF B z hz (some p) = gswStepFromPivot B z hz p hp := by
  have hne : gswActive z ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨p, hp⟩
  rw [gswWalkPMF]; simp only [hne, ↓reduceDIte, hp, gswStepFromPivot]

private lemma gswWalkPMF_resample [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (optP : Option ι)
    (hne : (gswActive z).Nonempty) (hopt : ∀ p, optP = some p → p ∉ gswActive z) :
    gswWalkPMF B z hz optP =
      (gswUniformFinsetPMF (gswActive z) hne).bindOnSupport fun q hq ↦
        gswStepFromPivot B z hz q ((mem_support_gswUniformFinsetPMF hne).mp hq) := by
  have hA : gswActive z ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
  rw [gswWalkPMF]
  cases optP with
  | none => simp only [hA, ↓reduceDIte, gswStepFromPivot]
  | some p => have hp := hopt p rfl; simp only [hA, ↓reduceDIte, hp, gswStepFromPivot]

/-- Full Gram--Schmidt Walk probability mass function initialized at `z₀ ∈ [-1, 1]^ι`. -/
@[expose] def gswPMF [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) : PMF (ι → ℝ) :=
  gswWalkPMF B z₀ hz₀ none

/-- Borel probability measure on `ι → ℝ` induced by the Gram--Schmidt Walk `gswPMF`. -/
@[expose] def gswMeasure [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) : Measure (ι → ℝ) :=
  (gswPMF B z₀ hz₀).toMeasure

/-- `gswMeasure` is a probability measure. -/
instance isProbabilityMeasure_gswMeasure [Fintype ι] [DecidableEq ι] [Fintype m]
    (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    IsProbabilityMeasure (gswMeasure B z₀ hz₀) :=
  PMF.toMeasure.isProbabilityMeasure (gswPMF B z₀ hz₀)

end AlgorithmConstruction

section CoreProperties

private lemma memLp_of_continuous_of_rademacher_support {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] {p : PMF (ι → ℝ)}
    (hp : ∀ x ∈ p.support, IsRademacherVec x) {f : (ι → ℝ) → E} (hf : Continuous f) (r : ℝ≥0∞) :
    MemLp f r p.toMeasure := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hzero : p.toMeasure Kᶜ = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ hK.isClosed.measurableSet.compl,
      Set.disjoint_compl_right_iff_subset]
    exact fun x hx i _ ↦ by rcases hp x hx i with h | h <;> simp [h]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_iff.mpr hzero).mono fun x hx ↦ hC x hx)

private lemma integrable_of_continuous_of_rademacher_support {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] {p : PMF (ι → ℝ)}
    (hp : ∀ x ∈ p.support, IsRademacherVec x) {f : (ι → ℝ) → E} (hf : Continuous f) :
    Integrable f p.toMeasure :=
  (memLp_of_continuous_of_rademacher_support hp hf 1).integrable le_rfl

private lemma integral_bind_gswCoinPMF {α : Type*} [MeasurableSpace α]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → PMF α) {g : α → ℝ}
    (hgT : Integrable g (f true).toMeasure) (hgF : Integrable g (f false).toMeasure) :
    ∫ x, g x ∂((gswCoinPMF q hq0 hq1).bind f).toMeasure =
      q * (∫ x, g x ∂(f true).toMeasure) + (1 - q) * (∫ x, g x ∂(f false).toMeasure) := by
  have hmeas : ((gswCoinPMF q hq0 hq1).bind f).toMeasure =
      ENNReal.ofReal q • (f true).toMeasure + ENNReal.ofReal (1 - q) • (f false).toMeasure := by
    ext s hs; rw [PMF.toMeasure_bind_apply _ _ _ hs, tsum_bool]; simp [gswCoinPMF, add_comm]
  rw [hmeas, integral_add_measure (hgT.smul_measure ENNReal.ofReal_ne_top)
      (hgF.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hq0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), smul_eq_mul, smul_eq_mul]

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (ν : β → Measure α) (s : Set α) :
    (∑ b ∈ t, ν b) s = ∑ b ∈ t, ν b s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih => simp [Finset.sum_insert hau, ih]

private lemma integrable_finset_sum_measure_aux {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (ν : β → Measure α) {g : α → ℝ} (hg : ∀ b ∈ t, Integrable g (ν b)) :
    Integrable g (∑ b ∈ t, ν b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
    rw [Finset.sum_insert hau]
    exact (hg a (Finset.mem_insert_self a u)).add_measure
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_measure_aux {α β : Type*} [MeasurableSpace α]
    (t : Finset β) (ν : β → Measure α) {g : α → ℝ} (hg : ∀ b ∈ t, Integrable g (ν b)) :
    ∫ x, g x ∂(∑ b ∈ t, ν b) = ∑ b ∈ t, ∫ x, g x ∂(ν b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau,
      integral_add_measure (hg a (Finset.mem_insert_self a u))
        (integrable_finset_sum_measure_aux u ν fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

private lemma integral_bindOnSupport_gswUniformFinsetPMF {ι α : Type*} [DecidableEq ι]
    [MeasurableSpace α] (S : Finset ι) (hS : S.Nonempty)
    (f : ∀ i ∈ (gswUniformFinsetPMF S hS).support, PMF α) {g : α → ℝ}
    (hg : ∀ i (hi : i ∈ S),
      Integrable g (f i ((mem_support_gswUniformFinsetPMF hS).mpr hi)).toMeasure) :
    ∫ x, g x ∂((gswUniformFinsetPMF S hS).bindOnSupport f).toMeasure =
      (S.card : ℝ)⁻¹ *
        ∑ i ∈ S.attach,
          ∫ x, g x ∂(f i.1 ((mem_support_gswUniformFinsetPMF hS).mpr i.2)).toMeasure := by
  have hmeas : ((gswUniformFinsetPMF S hS).bindOnSupport f).toMeasure =
      ∑ i ∈ S.attach,
        (S.card : ℝ≥0∞)⁻¹ • (f i.1 ((mem_support_gswUniformFinsetPMF hS).mpr i.2)).toMeasure := by
    ext s hs
    rw [PMF.toMeasure_apply _ hs, finset_sum_measure_apply]
    have h1 : ∑' x, s.indicator ((gswUniformFinsetPMF S hS).bindOnSupport f) x =
        ∑' i : ι, (gswUniformFinsetPMF S hS i) *
          if h : gswUniformFinsetPMF S hS i = 0 then 0 else (f i h).toMeasure s := by
      calc _ = ∑' x, ∑' i, (gswUniformFinsetPMF S hS i) *
              s.indicator (fun y ↦ if h : gswUniformFinsetPMF S hS i = 0 then 0 else f i h y) x :=
            tsum_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]
        _ = ∑' i, ∑' x, (gswUniformFinsetPMF S hS i) *
              s.indicator (fun y ↦ if h : gswUniformFinsetPMF S hS i = 0 then 0 else f i h y) x :=
            tsum_comm
        _ = _ := tsum_congr fun i ↦ by
            rw [ENNReal.tsum_mul_left]; congr 1
            split_ifs with h <;> simp [PMF.toMeasure_apply _ hs]
    rw [h1, tsum_eq_sum (s := S) (fun i hi ↦ by simp [gswUniformFinsetPMF, hi]),
      ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gswUniformFinsetPMF, i.2]
  have hne : (S.card : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  rw [hmeas, integral_finset_sum_measure_aux _ _ fun i _ ↦ (hg i.1 i.2).smul_measure hne,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

private lemma gswWalkPMF_support_rademacher (B : Matrix m ι ℝ) :
    ∀ n : ℕ, ∀ (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (optP : Option ι),
      (gswActive z).card = n →
      ∀ x ∈ (gswWalkPMF B z hz optP).support, IsRademacherVec x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz optP hcard x hx
    by_cases hA : gswActive z = ∅
    · rw [gswWalkPMF_eq_pure B hz optP hA, PMF.mem_support_pure_iff] at hx
      exact hx ▸ (gswActive_eq_empty_iff hz).mp hA
    · have hne : (gswActive z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hstep : ∀ p (hp : p ∈ gswActive z),
          x ∈ (gswStepFromPivot B z hz p hp).support → IsRademacherVec x := by
        intro p hp hxp
        rcases (PMF.mem_support_bind_iff _ _ _).mp hxp with ⟨b, _, hxb⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxb
          exact ih _ (hcard ▸ gswDeltaNeg_card_lt B hp) _ _ _ rfl x hxb
        · simp only [↓reduceIte] at hxb
          exact ih _ (hcard ▸ gswDeltaPos_card_lt B hp) _ _ _ rfl x hxb
      by_cases hkeep : ∃ p, optP = some p ∧ p ∈ gswActive z
      · rcases hkeep with ⟨p, rfl, hp⟩
        exact hstep p hp ((gswWalkPMF_some_mem B hz hp) ▸ hx)
      · have hopt : ∀ p, optP = some p → p ∉ gswActive z := fun p hp hm ↦ hkeep ⟨p, hp, hm⟩
        rw [gswWalkPMF_resample B hz optP hne hopt, PMF.mem_support_bindOnSupport_iff] at hx
        rcases hx with ⟨q, hq, hxq⟩
        exact hstep q ((mem_support_gswUniformFinsetPMF hne).mp hq) hxq

/-- Every output in the support of `gswPMF` is a Rademacher vector in `{-1, 1}^ι`. -/
theorem gswPMF_mem_rademacher (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    {x : ι → ℝ} (hx : x ∈ (gswPMF B z₀ hz₀).support) : IsRademacherVec x :=
  gswWalkPMF_support_rademacher B _ z₀ hz₀ none rfl x hx

private lemma gswWalkPMF_mean (B : Matrix m ι ℝ) :
    ∀ n : ℕ, ∀ (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1) (optP : Option ι),
      (gswActive z).card = n →
      ∀ i : ι, ∫ x, x i ∂(gswWalkPMF B z hz optP).toMeasure = z i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz optP hcard i
    have hcont : Continuous (fun x : ι → ℝ ↦ x i) := continuous_apply i
    by_cases hA : gswActive z = ∅
    · rw [gswWalkPMF_eq_pure B hz optP hA, PMF.toMeasure_pure, integral_dirac]
    · have hne : (gswActive z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hstep : ∀ p (hp : p ∈ gswActive z),
          ∫ x, x i ∂(gswStepFromPivot B z hz p hp).toMeasure = z i := by
        intro p hp
        set u := gswStepDir B z p; set dp := gswDeltaPos z u; set dn := gswDeltaNeg z u
        have hsum_pos : 0 < dp + dn := add_pos (gswDeltaPos_pos B hp) (gswDeltaNeg_pos B hp)
        rw [gswStepFromPivot, integral_bind_gswCoinPMF]
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [ih _ (hcard ▸ gswDeltaPos_card_lt B hp) _ _ _ rfl i,
            ih _ (hcard ▸ gswDeltaNeg_card_lt B hp) _ _ _ rfl i]
          change dn / (dp + dn) * (z i + dp * u i) + (1 - dn / (dp + dn)) * (z i - dn * u i) = z i
          field_simp [hsum_pos.ne']; ring
        · exact integrable_of_continuous_of_rademacher_support
            (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont
        · exact integrable_of_continuous_of_rademacher_support
            (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont
      by_cases hkeep : ∃ p, optP = some p ∧ p ∈ gswActive z
      · rcases hkeep with ⟨p, rfl, hp⟩; rw [gswWalkPMF_some_mem B hz hp]; exact hstep p hp
      · have hopt : ∀ p, optP = some p → p ∉ gswActive z := fun p hp hm ↦ hkeep ⟨p, hp, hm⟩
        rw [gswWalkPMF_resample B hz optP hne hopt, integral_bindOnSupport_gswUniformFinsetPMF]
        · simp_rw [fun q : {x // x ∈ gswActive z} ↦ hstep q.1 q.2]
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_mul]
        · intro q hq
          rw [← gswWalkPMF_some_mem B hz hq]
          exact integrable_of_continuous_of_rademacher_support
            (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont

/-- Martingale mean preservation: the Gram--Schmidt Walk initialized at `z₀` has expectation
`z₀`. -/
theorem gswPMF_mean (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) (i : ι) :
    ∫ x, x i ∂(gswMeasure B z₀ hz₀) = z₀ i :=
  gswWalkPMF_mean B _ z₀ hz₀ none rfl i

private lemma norm_sq_starProjection_mono {U V : Submodule ℝ (EuclideanSpace ℝ m)}
    (hUV : U ≤ V) (y : EuclideanSpace ℝ m) :
    ‖U.starProjection y‖ ^ 2 ≤ ‖V.starProjection y‖ ^ 2 := by
  have hcomp : U.starProjection (V.starProjection y) = U.starProjection y := by
    simpa using DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hUV) y
  have hpyth := U.norm_sq_eq_add_norm_sq_starProjection (V.starProjection y)
  rw [hcomp] at hpyth
  linarith [sq_nonneg ‖Uᗮ.starProjection (V.starProjection y)‖]

private lemma inner_sq_residual_eq (B : Matrix m ι ℝ) {z : ι → ℝ} {p : ι} (hp : p ∈ gswActive z)
    (y : EuclideanSpace ℝ m) :
    let W := gswSpan B (gswActive z)
    let W' := gswSpan B ((gswActive z).erase p)
    let w := gswCol B p - W'.starProjection (gswCol B p)
    ⟪y, w⟫ ^ 2 = ‖w‖ ^ 2 * (‖W.starProjection y‖ ^ 2 - ‖W'.starProjection y‖ ^ 2) := by
  intro W W' w
  have hW_ins : W = W' ⊔ (ℝ ∙ gswCol B p) := by
    dsimp only [W, W', gswSpan]
    conv_lhs => rw [← Finset.insert_erase hp]
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  have hW_eq : W = W' ⊔ (ℝ ∙ w) := by
    refine le_antisymm ?_ ?_
    · rw [hW_ins]
      refine sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      rw [show gswCol B p = W'.starProjection (gswCol B p) + w by simp [w]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
    · refine sup_le (gswSpan_mono B (Finset.erase_subset p _))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      rw [hW_ins]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
  by_cases hw : w = 0
  · have hWW' : W = W' := by rw [hW_eq, hw, Submodule.span_zero_singleton, sup_bot_eq]
    simp [hw, hWW']
  · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hw_orth : w ∈ W'ᗮ := Submodule.sub_starProjection_mem_orthogonal (gswCol B p)
    set v := W'.starProjection y + (⟪y, w⟫ / ‖w‖ ^ 2) • w
    have hv_mem : v ∈ W := by
      rw [hW_eq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
    have hv_orth : y - v ∈ Wᗮ := by
      rw [hW_eq, Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
      have hsub : y - v = (y - W'.starProjection y) - (⟪y, w⟫ / ‖w‖ ^ 2) • w := by simp [v]; abel
      have h1 : ⟪a, y - v⟫ = 0 := by
        rw [hsub, inner_sub_right, inner_smul_right, real_inner_comm (y - W'.starProjection y) a,
          Submodule.starProjection_inner_eq_zero y a ha,
          (Submodule.mem_orthogonal W' w).mp hw_orth a ha, mul_zero, sub_zero]
      have h2 : ⟪b, y - v⟫ = 0 := by
        rcases Submodule.mem_span_singleton.mp hb with ⟨t, rfl⟩
        have hwv : ⟪w, y - v⟫ = 0 := by
          rw [hsub, inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_comm w y, real_inner_comm (W'.starProjection y) w,
            (Submodule.mem_orthogonal W' w).mp hw_orth _ (Submodule.starProjection_apply_mem _ _),
            sub_zero, div_mul_cancel₀ _ (pow_ne_zero 2 hwn), sub_self]
        rw [inner_smul_left, hwv, mul_zero]
      rw [inner_add_left, h1, h2, add_zero]
    have hproj : W.starProjection y = v := by
      have hdecomp : y = v + (y - v) := by abel
      rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr hv_mem,
        W.starProjection_apply_eq_zero_iff.mpr hv_orth, add_zero]
    have horth_proj : ⟪W'.starProjection y, (⟪y, w⟫ / ‖w‖ ^ 2) • w⟫ = 0 := by
      rw [inner_smul_right,
        (Submodule.mem_orthogonal W' w).mp hw_orth _ (Submodule.starProjection_apply_mem _ _),
        mul_zero]
    have hpyth : ‖W.starProjection y‖ ^ 2 =
        ‖W'.starProjection y‖ ^ 2 + ‖(⟪y, w⟫ / ‖w‖ ^ 2) • w‖ ^ 2 := by
      rw [hproj, norm_add_sq_real, horth_proj, mul_zero, add_zero]
    have hterm : ‖(⟪y, w⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ⟪y, w⟫ ^ 2 / ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]; field_simp [hwn]
    rw [hpyth, add_sub_cancel_left, hterm]; field_simp [pow_ne_zero 2 hwn]

private lemma gswWalkPMF_quadForm_step_orth (B : Matrix m ι ℝ) {z' u : ι → ℝ}
    (hz' : ∀ i, |z' i| ≤ 1) (optP : Option ι) (δ : ℝ) (y : EuclideanSpace ℝ m) :
    let μ' := (gswWalkPMF B z' hz' optP).toMeasure
    ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - (z' - δ • u)))⟫ ^ 2 ∂μ' =
      δ ^ 2 * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫ ^ 2 +
        ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ ^ 2 ∂μ' := by
  intro μ'
  have hsupp := gswWalkPMF_support_rademacher B _ z' hz' optP rfl
  have : IsProbabilityMeasure μ' := PMF.toMeasure.isProbabilityMeasure _
  have hfn : ∀ x : ι → ℝ, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ =
      ∑ i : ι, (∑ k : m, y k * B k i) * (x i - z' i) := fun x ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Pi.sub_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hcont_lin : Continuous (fun x : ι → ℝ ↦ ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫) := by
    simp_rw [hfn]; fun_prop
  have hmean_zero : ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ ∂μ' = 0 := by
    simp_rw [hfn]
    rw [integral_finsetSum _ fun i _ ↦
      integrable_of_continuous_of_rademacher_support hsupp (by fun_prop)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_sub (integrable_of_continuous_of_rademacher_support hsupp (continuous_apply i))
        (integrable_const _),
      gswWalkPMF_mean B _ z' hz' optP rfl i, integral_const]
    simp
  have hexp : ∀ x : ι → ℝ,
      ⟪y, WithLp.toLp 2 (B *ᵥ (x - (z' - δ • u)))⟫ ^ 2 =
        (δ ^ 2 * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫ ^ 2 +
          (2 * (δ * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫)) * ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫) +
        ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ ^ 2 := fun x ↦ by
    have hlin : ⟪y, WithLp.toLp 2 (B *ᵥ (x - (z' - δ • u)))⟫ =
        ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ + δ * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫ := by
      rw [show x - (z' - δ • u) = (x - z') + δ • u by abel, Matrix.mulVec_add, Matrix.mulVec_smul,
        WithLp.toLp_add, WithLp.toLp_smul, inner_add_right, inner_smul_right]
    rw [hlin]; ring
  simp_rw [hexp]
  have hint1 : Integrable (fun _ : ι → ℝ ↦ δ ^ 2 * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫ ^ 2) μ' :=
    integrable_const _
  have hint2 : Integrable (fun x : ι → ℝ ↦
      (2 * (δ * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫)) * ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫) μ' :=
    integrable_of_continuous_of_rademacher_support hsupp (continuous_const.mul hcont_lin)
  have hint12 : Integrable (fun x : ι → ℝ ↦ δ ^ 2 * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫ ^ 2 +
      (2 * (δ * ⟪y, WithLp.toLp 2 (B *ᵥ u)⟫)) * ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫) μ' :=
    hint1.add hint2
  have hint3 : Integrable (fun x : ι → ℝ ↦ ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ ^ 2) μ' :=
    integrable_of_continuous_of_rademacher_support hsupp (hcont_lin.pow 2)
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const, integral_const_mul,
    hmean_zero, mul_zero, add_zero]
  simp

private lemma gswWalkPMF_quadForm_ind (B : Matrix m ι ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : ι, ‖gswCol B i‖ ^ 2 ≤ M) (y : EuclideanSpace ℝ m) :
    ∀ n : ℕ, ∀ (z : ι → ℝ) (hz : ∀ i, |z i| ≤ 1), (gswActive z).card = n →
      (∀ p ∈ gswActive z,
        ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂(gswWalkPMF B z hz (some p)).toMeasure ≤
          M * ((z p) ^ 2 * ‖(gswSpan B ((gswActive z).erase p)).starProjection y‖ ^ 2 +
            (1 - (z p) ^ 2) * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2)) ∧
      (∀ optP : Option ι,
        ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂(gswWalkPMF B z hz optP).toMeasure ≤
          M * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hcard
    have hcont : Continuous (fun x : ι → ℝ ↦ ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2) := by
      have hfn : (fun x : ι → ℝ ↦ ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2) =
          fun x ↦ (∑ k : m, y k * ∑ i : ι, B k i * (x i - z i)) ^ 2 := by
        funext x; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hfn]; fun_prop
    have hpart1 : ∀ p (hp : p ∈ gswActive z),
        ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂(gswWalkPMF B z hz (some p)).toMeasure ≤
          M * ((z p) ^ 2 * ‖(gswSpan B ((gswActive z).erase p)).starProjection y‖ ^ 2 +
            (1 - (z p) ^ 2) * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2) := by
      intro p hp
      set u := gswStepDir B z p; set dp := gswDeltaPos z u; set dn := gswDeltaNeg z u
      set W := gswSpan B (gswActive z); set W' := gswSpan B ((gswActive z).erase p)
      set w := gswCol B p - W'.starProjection (gswCol B p)
      set P := ‖W.starProjection y‖ ^ 2; set P' := ‖W'.starProjection y‖ ^ 2
      have hsum_pos : 0 < dp + dn := add_pos (gswDeltaPos_pos B hp) (gswDeltaNeg_pos B hp)
      have hq_nn : 0 ≤ dn / (dp + dn) := div_nonneg (gswDeltaNeg_pos B hp).le hsum_pos.le
      have h1q_nn : 0 ≤ 1 - dn / (dp + dn) :=
        sub_nonneg.mpr ((div_le_one hsum_pos).mpr (by linarith [gswDeltaPos_pos B hp]))
      have hinner_le : ⟪y, w⟫ ^ 2 ≤ M * (P - P') := by
        have hw_norm : ‖w‖ ^ 2 ≤ M := by
          have hpyth := W'.norm_sq_eq_add_norm_sq_starProjection (gswCol B p)
          rw [Submodule.starProjection_orthogonal_val] at hpyth
          linarith [hM p, sq_nonneg ‖W'.starProjection (gswCol B p)‖]
        rw [inner_sq_residual_eq B hp y]
        exact mul_le_mul_of_nonneg_right hw_norm (sub_nonneg.mpr
          (norm_sq_starProjection_mono (gswSpan_mono B (Finset.erase_subset p _)) y))
      have hchild : ∀ (z' : ι → ℝ) (hz' : ∀ i, |z' i| ≤ 1)
          (hsub : gswActive z' ⊆ gswActive z) (hlt : (gswActive z').card < (gswActive z).card),
          ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z'))⟫ ^ 2 ∂(gswWalkPMF B z' hz' (some p)).toMeasure ≤
            M * ((z' p) ^ 2 * P' + (1 - (z' p) ^ 2) * P) := by
        intro z' hz' hsub hlt
        have hih := ih _ (hcard ▸ hlt) z' hz' rfl
        by_cases hp' : p ∈ gswActive z'
        · have h1m : 0 ≤ 1 - (z' p) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg (z' p)) (hz' p) 2
            rw [sq_abs, one_pow] at this; linarith
          exact (hih.1 p hp').trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left
              (norm_sq_starProjection_mono (gswSpan_mono B (Finset.erase_subset_erase p hsub)) y)
              (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_sq_starProjection_mono (gswSpan_mono B hsub) y) h1m))
            hM0)
        · have hsub' : gswActive z' ⊆ (gswActive z).erase p := Finset.subset_erase.mpr ⟨hsub, hp'⟩
          have habs1 : |z' p| = 1 :=
            le_antisymm (hz' p) (not_lt.mp (by simpa [mem_gswActive] using hp'))
          have hsq1 : (z' p) ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
          rw [hsq1, one_mul, sub_self, zero_mul, add_zero]
          exact (hih.2 (some p)).trans (mul_le_mul_of_nonneg_left
            (norm_sq_starProjection_mono (gswSpan_mono B hsub') y) hM0)
      rw [gswWalkPMF_some_mem B hz hp, gswStepFromPivot, integral_bind_gswCoinPMF]
      · simp only [↓reduceIte, Bool.false_eq_true]
        set z_pos := z + dp • u; set z_neg := z - dn • u
        have hz_pos := gswDeltaPos_feasible B hz hp; have hz_neg := gswDeltaNeg_feasible B hz hp
        have h1 : ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂
            (gswWalkPMF B z_pos hz_pos (some p)).toMeasure =
            dp ^ 2 * ⟪y, w⟫ ^ 2 + ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z_pos))⟫ ^ 2 ∂
              (gswWalkPMF B z_pos hz_pos (some p)).toMeasure := by
          conv_lhs => rw [show z = z_pos - dp • u by simp [z_pos]]
          rw [gswWalkPMF_quadForm_step_orth B hz_pos (some p) dp y (u := u),
            show WithLp.toLp 2 (B *ᵥ u) = w from gswStepDir_mulVec B z p]
        have h2 : ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂
            (gswWalkPMF B z_neg hz_neg (some p)).toMeasure =
            dn ^ 2 * ⟪y, w⟫ ^ 2 + ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z_neg))⟫ ^ 2 ∂
              (gswWalkPMF B z_neg hz_neg (some p)).toMeasure := by
          conv_lhs => rw [show z = z_neg - (-dn) • u by simp [z_neg, sub_eq_add_neg]]
          rw [gswWalkPMF_quadForm_step_orth B hz_neg (some p) (-dn) y (u := u),
            show WithLp.toLp 2 (B *ᵥ u) = w from gswStepDir_mulVec B z p, neg_sq]
        rw [h1, h2]
        have hc1 := hchild z_pos hz_pos
          (gswActive_add_step_subset (fun _ hi ↦ gswStepDir_inactive B hp hi) dp)
          (gswDeltaPos_card_lt B hp)
        have hc2 := hchild z_neg hz_neg (by
          rw [show z_neg = z + (-dn) • u by simp [z_neg, sub_eq_add_neg]]
          exact gswActive_add_step_subset (fun _ hi ↦ gswStepDir_inactive B hp hi) (-dn))
          (gswDeltaNeg_card_lt B hp)
        rw [show z_pos p = z p + dp by simp [z_pos, u]] at hc1
        rw [show z_neg p = z p - dn by simp [z_neg, u]] at hc2
        have hbound := add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hinner_le (sq_nonneg dp)) hc1) hq_nn)
          (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hinner_le (sq_nonneg dn)) hc2) h1q_nn)
        exact hbound.trans_eq (by field_simp [hsum_pos.ne']; ring)
      · exact integrable_of_continuous_of_rademacher_support
          (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont
      · exact integrable_of_continuous_of_rademacher_support
          (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont
    refine ⟨hpart1, fun optP ↦ ?_⟩
    have hpsi_le : ∀ p (hp : p ∈ gswActive z),
        ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂(gswWalkPMF B z hz (some p)).toMeasure ≤
          M * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2 := fun p hp ↦ by
      have hP'le :=
        norm_sq_starProjection_mono (gswSpan_mono B (Finset.erase_subset p (gswActive z))) y
      have hcomb : (z p) ^ 2 * ‖(gswSpan B ((gswActive z).erase p)).starProjection y‖ ^ 2 +
            (1 - (z p) ^ 2) * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2 ≤
          ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2 := by nlinarith [sq_nonneg (z p)]
      exact (hpart1 p hp).trans (mul_le_mul_of_nonneg_left hcomb hM0)
    by_cases hA : gswActive z = ∅
    · rw [gswWalkPMF_eq_pure B hz optP hA, PMF.toMeasure_pure, integral_dirac]
      simp only [sub_self, Matrix.mulVec_zero, WithLp.toLp_zero, inner_zero_right, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have hne : (gswActive z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      by_cases hkeep : ∃ p, optP = some p ∧ p ∈ gswActive z
      · rcases hkeep with ⟨p, rfl, hp⟩; exact hpsi_le p hp
      · have hopt : ∀ p, optP = some p → p ∉ gswActive z := fun p hp hm ↦ hkeep ⟨p, hp, hm⟩
        rw [gswWalkPMF_resample B hz optP hne hopt, integral_bindOnSupport_gswUniformFinsetPMF]
        · have hle_sum : ∑ q ∈ (gswActive z).attach,
              ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z))⟫ ^ 2 ∂
                (gswStepFromPivot B z hz q.1 q.2).toMeasure ≤
              ((gswActive z).card : ℝ) *
                (M * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2) := by
            calc _ ≤ ∑ _q ∈ (gswActive z).attach,
                    (M * ‖(gswSpan B (gswActive z)).starProjection y‖ ^ 2) :=
                  Finset.sum_le_sum fun q _ ↦ by
                    rw [← gswWalkPMF_some_mem B hz q.2]; exact hpsi_le q.1 q.2
              _ = _ := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans_eq (by
            rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_mul])
        · intro q hq
          rw [← gswWalkPMF_some_mem B hz hq]
          exact integrable_of_continuous_of_rademacher_support
            (gswWalkPMF_support_rademacher B _ _ _ _ rfl) hcont

/-- Master quadratic potential bound for the Gram--Schmidt Walk: if every column of `B` has
squared Euclidean norm at most `M ≥ 0`, then for every `y : EuclideanSpace ℝ m`,
`𝔼[⟪y, B (x - z₀)⟫²] ≤ M * ‖proj_{range(B)}(y)‖²`. -/
theorem gswPMF_quadForm_le (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : ι, ‖gswCol B i‖ ^ 2 ≤ M) (y : EuclideanSpace ℝ m) :
    ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z₀))⟫ ^ 2 ∂(gswMeasure B z₀ hz₀) ≤
      M * ‖(Submodule.span ℝ (Set.range (gswCol B))).starProjection y‖ ^ 2 :=
  ((gswWalkPMF_quadForm_ind B hM0 hM y _ z₀ hz₀ rfl).2 none).trans
    (mul_le_mul_of_nonneg_left
      (norm_sq_starProjection_mono (Submodule.span_mono (Set.image_subset_range _ _)) y) hM0)

/-- Corollary of `gswPMF_quadForm_le`: `𝔼[⟪y, B (x - z₀)⟫²] ≤ M * ‖y‖²`. -/
theorem gswPMF_quadForm_le_norm_sq (B : Matrix m ι ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : ι, ‖gswCol B i‖ ^ 2 ≤ M) (y : EuclideanSpace ℝ m) :
    ∫ x, ⟪y, WithLp.toLp 2 (B *ᵥ (x - z₀))⟫ ^ 2 ∂(gswMeasure B z₀ hz₀) ≤ M * ‖y‖ ^ 2 := by
  have hproj_le : ‖(Submodule.span ℝ (Set.range (gswCol B))).starProjection y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hpyth := (Submodule.span ℝ (Set.range (gswCol B))).norm_sq_eq_add_norm_sq_starProjection y
    linarith [sq_nonneg ‖(Submodule.span ℝ (Set.range (gswCol B)))ᗮ.starProjection y‖]
  exact (gswPMF_quadForm_le B z₀ hz₀ hM0 hM y).trans (mul_le_mul_of_nonneg_left hproj_le hM0)

end CoreProperties

section AugmentedGuarantees

variable {ι m : Type*}

/-- Augmented Gram--Schmidt Walk matrix `B = [√λ I ; (√(1 - λ) / ξ) A]` from
Algorithm 2 (Appendix D.2, writing `ξ` for `ω_A`). -/
@[expose]
def gswAugmentedMatrix [DecidableEq ι] (A : Matrix m ι ℝ) (ξ lam : ℝ) : Matrix (ι ⊕ m) ι ℝ :=
  Matrix.of fun r i ↦ match r with
    | Sum.inl j => if j = i then Real.sqrt lam else 0
    | Sum.inr k => (Real.sqrt (1 - lam) / ξ) * A k i

private lemma gswAugmentedMatrix_mulVec_inl [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (ξ lam : ℝ) (v : ι → ℝ) (j : ι) :
    (gswAugmentedMatrix A ξ lam *ᵥ v) (Sum.inl j) = Real.sqrt lam * v j := by
  simp [Matrix.mulVec, dotProduct, gswAugmentedMatrix]

private lemma gswAugmentedMatrix_mulVec_inr [Fintype ι] [DecidableEq ι]
    (A : Matrix m ι ℝ) (ξ lam : ℝ) (v : ι → ℝ) (k : m) :
    (gswAugmentedMatrix A ξ lam *ᵥ v) (Sum.inr k) =
      (Real.sqrt (1 - lam) / ξ) * (A *ᵥ v) k := by
  simp [Matrix.mulVec, dotProduct, gswAugmentedMatrix, Finset.mul_sum, mul_assoc]

variable [Fintype ι] [DecidableEq ι] [Fintype m]

/-- Every column of `gswAugmentedMatrix A ξ lam` has squared Euclidean norm at most `1` when
`‖A_i‖₂ ≤ ξ` (`ξ > 0`) and `λ ∈ (0, 1)`. -/
theorem gswAugmentedMatrix_col_norm_sq_le_one {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1) (i : ι) :
    ‖gswCol (gswAugmentedMatrix A ξ lam) i‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have htop : ∑ j : ι, ‖gswCol (gswAugmentedMatrix A ξ lam) i (Sum.inl j)‖ ^ 2 = lam := by
    have hite : ∀ j : ι, ‖gswCol (gswAugmentedMatrix A ξ lam) i (Sum.inl j)‖ ^ 2 =
        if j = i then lam else 0 := fun j ↦ by
      simp only [gswCol_apply, gswAugmentedMatrix, Matrix.of_apply]
      split_ifs
      · rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hlam.1.le]
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hite j]; simp
  have hbot : ∑ k : m, ‖gswCol (gswAugmentedMatrix A ξ lam) i (Sum.inr k)‖ ^ 2 =
      ((1 - lam) / ξ ^ 2) * ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [gswCol_apply, gswAugmentedMatrix, Matrix.of_apply, Real.norm_eq_abs, sq_abs,
        mul_pow, div_pow, Real.sq_sqrt (sub_nonneg.mpr hlam.2.le)]
  rw [htop, hbot]
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA i) 2)
    (div_nonneg (sub_nonneg.mpr hlam.2.le) (sq_nonneg ξ))
  have hcancel : ((1 - lam) / ξ ^ 2) * ξ ^ 2 = 1 - lam := div_mul_cancel₀ _ (pow_ne_zero 2 hξ.ne')
  linarith

/-- Gram--Schmidt Walk design measure for matrix `A`, column norm bound `ξ`, randomization
parameter `λ`, and initial fractional assignment `z₀ ∈ [-1, 1]^ι`. -/
@[expose] def gswDesignMeasure (A : Matrix m ι ℝ) (ξ lam : ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    Measure (ι → ℝ) :=
  gswMeasure (gswAugmentedMatrix A ξ lam) z₀ hz₀

/-- `gswDesignMeasure` is a probability measure. -/
instance isProbabilityMeasure_gswDesignMeasure (A : Matrix m ι ℝ) (ξ lam : ℝ)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    IsProbabilityMeasure (gswDesignMeasure A ξ lam z₀ hz₀) :=
  isProbabilityMeasure_gswMeasure (gswAugmentedMatrix A ξ lam) z₀ hz₀

/-- Mean preservation for `gswDesignMeasure`. -/
theorem gswDesignMeasure_mean (A : Matrix m ι ℝ) (ξ lam : ℝ) (z₀ : ι → ℝ)
    (hz₀ : ∀ i, |z₀ i| ≤ 1) (i : ι) :
    ∫ x, x i ∂(gswDesignMeasure A ξ lam z₀ hz₀) = z₀ i :=
  gswPMF_mean (gswAugmentedMatrix A ξ lam) z₀ hz₀ i

private lemma memLp_gswDesignMeasure_id (A : Matrix m ι ℝ) (ξ lam : ℝ)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    MemLp (fun x : ι → ℝ ↦ WithLp.toLp 2 x) 2 (gswDesignMeasure A ξ lam z₀ hz₀) :=
  memLp_of_continuous_of_rademacher_support
    (fun _ hx ↦ gswPMF_mem_rademacher _ z₀ hz₀ hx) (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)) 2

private lemma memLp_gswDesignMeasure_mulVec (A : Matrix m ι ℝ) (ξ lam : ℝ)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    MemLp (fun x : ι → ℝ ↦ WithLp.toLp 2 (A *ᵥ x)) 2 (gswDesignMeasure A ξ lam z₀ hz₀) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ WithLp.toLp 2 (A *ᵥ x)) :=
    (PiLp.continuous_toLp 2 (fun _ : m ↦ ℝ)).comp <| continuous_pi fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
  exact memLp_of_continuous_of_rademacher_support
    (fun _ hx ↦ gswPMF_mem_rademacher _ z₀ hz₀ hx) hcont 2

private lemma designCovMatrix_le_smul_one_of_quad {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → κ → ℝ}
    (hf : MemLp (fun ω ↦ WithLp.toLp 2 (f ω)) 2 P) {μ : κ → ℝ}
    (hμ : ∀ k, ∫ ω, f ω k ∂P = μ k) {c : ℝ}
    (hquad : ∀ v : κ → ℝ, ∫ ω, (dotProduct v (f ω - μ)) ^ 2 ∂P ≤ c * dotProduct v v) :
    designCovMatrix P f ≤ c • (1 : Matrix κ κ ℝ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isSymm_one.smul c).sub
      (Matrix.isHermitian_iff_isSymm.mp (posSemidef_designCovMatrix hf).isHermitian)
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix hf (Matrix.vecMulVec v v)
    have hμ_eq : (fun k ↦ ∫ ω, f ω k ∂P) = μ := funext hμ
    dsimp only at htr; rw [hμ_eq] at htr
    have hlhs : ∀ ω, dotProduct (f ω - μ) (Matrix.vecMulVec v v *ᵥ (f ω - μ)) =
        (dotProduct v (f ω - μ)) ^ 2 := fun ω ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : (Matrix.vecMulVec v v * designCovMatrix P f).trace =
        dotProduct v (designCovMatrix P f *ᵥ v) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hrhs, ← htr]; simp_rw [hlhs]; exact hquad v

/-- Loewner covariance bound `Cov(x) ⪯ λ⁻¹ I` for the Gram--Schmidt Walk design (`thm_gsw` /
Harshaw et al. 2024 Theorem 6.4). -/
theorem gsw_cov_le_inv_lam {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) id ≤ lam⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine designCovMatrix_le_smul_one_of_quad (f := id)
    (memLp_gswDesignMeasure_id A ξ lam z₀ hz₀) (gswDesignMeasure_mean A ξ lam z₀ hz₀) fun v ↦ ?_
  let y : EuclideanSpace ℝ (ι ⊕ m) := WithLp.toLp 2 (Sum.elim v 0)
  have hquad := gswPMF_quadForm_le_norm_sq (gswAugmentedMatrix A ξ lam) z₀ hz₀ zero_le_one
    (gswAugmentedMatrix_col_norm_sq_le_one hξ hA hlam) y
  have hinner : ∀ x : ι → ℝ,
      ⟪y, WithLp.toLp 2 (gswAugmentedMatrix A ξ lam *ᵥ (x - z₀))⟫ ^ 2 =
        lam * (dotProduct v (x - z₀)) ^ 2 := fun x ↦ by
    have h1 : ⟪y, WithLp.toLp 2 (gswAugmentedMatrix A ξ lam *ᵥ (x - z₀))⟫ =
        Real.sqrt lam * dotProduct v (x - z₀) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [y, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, gswAugmentedMatrix_mulVec_inl, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, mul_pow, Real.sq_sqrt hlam.1.le]
  have hynorm : ‖y‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [y, dotProduct, sq]
  simp_rw [hinner] at hquad; rw [integral_const_mul, hynorm, one_mul] at hquad
  have hle := mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr hlam.1.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hlam.1.ne', one_mul] at hle

/-- Loewner covariance bound `Cov(A x) ⪯ (ξ² / (1 - λ)) I` for the Gram--Schmidt Walk design
(`thm_gsw` / Harshaw et al. 2024 Theorem 6.4). -/
theorem gsw_cov_mul_le [DecidableEq m] {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) (fun x ↦ A *ᵥ x) ≤
      (ξ ^ 2 / (1 - lam)) • (1 : Matrix m m ℝ) := by
  have hmean_A : ∀ k : m, ∫ x, (A *ᵥ x) k ∂(gswDesignMeasure A ξ lam z₀ hz₀) = (A *ᵥ z₀) k := by
    intro k
    have hpt : ∀ x : ι → ℝ, (A *ᵥ x) k = ∑ i : ι, A k i * x i := fun _ ↦ rfl
    simp_rw [hpt]
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun x : ι → ℝ ↦ A k i * x i) (gswDesignMeasure A ξ lam z₀ hz₀) := fun i _ ↦
      integrable_of_continuous_of_rademacher_support
        (fun _ hx ↦ gswPMF_mem_rademacher _ z₀ hz₀ hx) (by fun_prop)
    rw [integral_finsetSum Finset.univ hint]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, gswDesignMeasure_mean A ξ lam z₀ hz₀ i]
  refine designCovMatrix_le_smul_one_of_quad (memLp_gswDesignMeasure_mulVec A ξ lam z₀ hz₀)
    hmean_A fun w ↦ ?_
  simp_rw [← Matrix.mulVec_sub]
  let y : EuclideanSpace ℝ (ι ⊕ m) := WithLp.toLp 2 (Sum.elim 0 w)
  have hquad := gswPMF_quadForm_le_norm_sq (gswAugmentedMatrix A ξ lam) z₀ hz₀ zero_le_one
    (gswAugmentedMatrix_col_norm_sq_le_one hξ hA hlam) y
  have hinner : ∀ x : ι → ℝ,
      ⟪y, WithLp.toLp 2 (gswAugmentedMatrix A ξ lam *ᵥ (x - z₀))⟫ ^ 2 =
        ((1 - lam) / ξ ^ 2) * (dotProduct w (A *ᵥ (x - z₀))) ^ 2 := fun x ↦ by
    have h1 : ⟪y, WithLp.toLp 2 (gswAugmentedMatrix A ξ lam *ᵥ (x - z₀))⟫ =
        (Real.sqrt (1 - lam) / ξ) * dotProduct w (A *ᵥ (x - z₀)) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [y, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, gswAugmentedMatrix_mulVec_inr, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, mul_pow, div_pow, Real.sq_sqrt (sub_nonneg.mpr hlam.2.le)]
  have hynorm : ‖y‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [y, dotProduct, sq]
  simp_rw [hinner] at hquad; rw [integral_const_mul, hynorm, one_mul] at hquad
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hle := mul_le_mul_of_nonneg_left hquad (div_nonneg (sq_nonneg ξ) h1mlam.le)
  have hcancel : (ξ ^ 2 / (1 - lam)) * ((1 - lam) / ξ ^ 2) = 1 := by
    field_simp [h1mlam.ne', hξ.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hle

/-- General Schatten `p'`-norm covariance bound `‖Cov(A x)‖_{p'} ≤ (ξ² / (1 - λ)) ‖I‖_{p'}`
(Theorem 9, Section 6.2 and Appendix K). -/
theorem gsw_schatten_cov_A_le [DecidableEq m] (p' : ℝ≥0∞) [Fact (1 ≤ p')] {A : Matrix m ι ℝ}
    {ξ lam : ℝ} (hξ : 0 < ξ) (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ)
    (hlam : 0 < lam ∧ lam < 1) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    matrixSchattenNorm p' (designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) (fun x ↦ A *ᵥ x)) ≤
      (ξ ^ 2 / (1 - lam)) * matrixSchattenNorm p' (1 : Matrix m m ℝ) := by
  have hc : 0 ≤ ξ ^ 2 / (1 - lam) := div_nonneg (sq_nonneg ξ) (sub_pos.mpr hlam.2).le
  have hle := matrixSchattenNorm_le_of_le p'
    (posSemidef_designCovMatrix (memLp_gswDesignMeasure_mulVec A ξ lam z₀ hz₀))
    (Matrix.PosSemidef.one.smul hc) (gsw_cov_mul_le hξ hA hlam z₀ hz₀)
  rwa [matrixSchattenNorm_smul, abs_of_nonneg hc] at hle

/-- General Schatten `q`-norm covariance bound `‖Cov(x)‖_q ≤ (1 / λ) ‖I‖_q`
(Theorem 9, Section 6.2 and Appendix K). -/
theorem gsw_schatten_cov_x_le (q : ℝ≥0∞) [Fact (1 ≤ q)] {A : Matrix m ι ℝ} {ξ lam : ℝ}
    (hξ : 0 < ξ) (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    matrixSchattenNorm q (designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) id) ≤
      (1 / lam) * matrixSchattenNorm q (1 : Matrix ι ι ℝ) := by
  have hc : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.1.le
  have hle := matrixSchattenNorm_le_of_le q
    (posSemidef_designCovMatrix (memLp_gswDesignMeasure_id A ξ lam z₀ hz₀))
    (Matrix.PosSemidef.one.smul hc) (gsw_cov_le_inv_lam hξ hA hlam z₀ hz₀)
  rwa [matrixSchattenNorm_smul, abs_of_nonneg hc, ← one_div] at hle

/-- Finite-exponent Schatten `q`-norm bound `‖Cov(x)‖_q ≤ n^{1/q} / λ` (Theorem 9). -/
theorem gsw_schatten_cov_x_le_of_ne_top {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    matrixSchattenNorm q (designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) id) ≤
      (Fintype.card ι : ℝ) ^ (1 / q.toReal) / lam := by
  have hle := gsw_schatten_cov_x_le q hξ hA hlam z₀ hz₀
  rwa [matrixSchattenNorm_one_matrix hq, one_div_mul_eq_div] at hle

/-- Harshaw et al. (2024) Theorem 6.4 (Appendix K):
the Gram--Schmidt Walk design achieves operator-norm covariance bounds
`‖Cov(A x)‖_∞ ≤ ξ² / (1 - λ)` and `‖Cov(x)‖_∞ ≤ 1 / λ`. -/
theorem harshaw_balance_robustness [DecidableEq m] {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    matrixSchattenNorm ⊤ (designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) (fun x ↦ A *ᵥ x)) ≤
        ξ ^ 2 / (1 - lam) ∧
      matrixSchattenNorm ⊤ (designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) id) ≤ 1 / lam := by
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam.2
  constructor
  · rcases isEmpty_or_nonempty m with _ | _
    · rw [Subsingleton.elim (designCovMatrix _ _) (0 : Matrix m m ℝ), matrixSchattenNorm_zero]
      exact div_nonneg (sq_nonneg ξ) h1mlam.le
    · simpa [matrixSchattenNorm_top_one_matrix] using gsw_schatten_cov_A_le ⊤ hξ hA hlam z₀ hz₀
  · rcases isEmpty_or_nonempty ι with _ | _
    · rw [Subsingleton.elim (designCovMatrix _ _) (0 : Matrix ι ι ℝ), matrixSchattenNorm_zero]
      exact div_nonneg zero_le_one hlam.1.le
    · simpa [matrixSchattenNorm_top_one_matrix] using gsw_schatten_cov_x_le ⊤ hξ hA hlam z₀ hz₀

/-- Expected squared norm bound `𝔼[‖A(x - z₀)‖₂²] ≤ ξ² n / (1 - λ)` valid for arbitrary
rectangular `A : Matrix m ι ℝ` (Theorem 9 and Appendix K). -/
theorem gsw_expected_norm_sq_le {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    ∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂(gswDesignMeasure A ξ lam z₀ hz₀) ≤
      ξ ^ 2 * (Fintype.card ι : ℝ) / (1 - lam) := by
  classical
  set B := gswAugmentedMatrix A ξ lam
  set μ := gswDesignMeasure A ξ lam z₀ hz₀
  set V : Submodule ℝ (EuclideanSpace ℝ (ι ⊕ m)) := Submodule.span ℝ (Set.range (gswCol B))
  have h1mlam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hcoord : ∀ k : m, ((1 - lam) / ξ ^ 2) * ∫ x, ((A *ᵥ (x - z₀)) k) ^ 2 ∂μ ≤
      ‖V.starProjection (EuclideanSpace.single (Sum.inr k) (1 : ℝ))‖ ^ 2 := fun k ↦ by
    have hq := gswPMF_quadForm_le B z₀ hz₀ zero_le_one
      (gswAugmentedMatrix_col_norm_sq_le_one hξ hA hlam)
      (EuclideanSpace.single (Sum.inr k) (1 : ℝ))
    have hinner : ∀ x : ι → ℝ,
        ⟪EuclideanSpace.single (Sum.inr k) (1 : ℝ), WithLp.toLp 2 (B *ᵥ (x - z₀))⟫ ^ 2 =
          ((1 - lam) / ξ ^ 2) * ((A *ᵥ (x - z₀)) k) ^ 2 := fun x ↦ by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul, B,
        gswAugmentedMatrix_mulVec_inr, mul_pow, div_pow, Real.sq_sqrt h1mlam.le]
    simp_rw [hinner] at hq; rwa [integral_const_mul, one_mul] at hq
  have hnorm_int : ∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂μ =
      ∑ k : m, ∫ x, ((A *ᵥ (x - z₀)) k) ^ 2 ∂μ := by
    have hpt : ∀ x : ι → ℝ, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 =
        ∑ k : m, ((A *ᵥ (x - z₀)) k) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact integral_finsetSum (f := fun k (x : ι → ℝ) ↦ ((A *ᵥ (x - z₀)) k) ^ 2) _ fun k _ ↦
      integrable_of_continuous_of_rademacher_support
        (fun _ hx ↦ gswPMF_mem_rademacher _ z₀ hz₀ hx) <| by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]; fun_prop
  have hsum_proj : ∑ k : m, ‖V.starProjection (EuclideanSpace.single (Sum.inr k) (1 : ℝ))‖ ^ 2 ≤
      (Module.finrank ℝ V : ℝ) := by
    let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
    have hparseval : ∀ y : EuclideanSpace ℝ (ι ⊕ m),
        ‖V.starProjection y‖ ^ 2 = ∑ r, ⟪(b r : EuclideanSpace ℝ (ι ⊕ m)), y⟫ ^ 2 := fun y ↦ by
      change ‖V.orthogonalProjectionOnto y‖ ^ 2 = _
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
          Real.norm_eq_abs, sq_abs]
    simp_rw [hparseval]; rw [Finset.sum_comm]
    calc _ ≤ ∑ _r : Fin (Module.finrank ℝ V), (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hbot_eq : ∑ k : m, ⟪(b r : EuclideanSpace ℝ (ι ⊕ m)),
                EuclideanSpace.single (Sum.inr k) (1 : ℝ)⟫ ^ 2 =
              ∑ k : m, ‖(b r : EuclideanSpace ℝ (ι ⊕ m)) (Sum.inr k)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ by
              simp [EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
          have hunit : ‖(b r : EuclideanSpace ℝ (ι ⊕ m))‖ ^ 2 = 1 := by
            change ‖b r‖ ^ 2 = 1; rw [b.orthonormal.1 r, one_pow]
          rw [hbot_eq, ← hunit, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset ι))
            (f := fun j ↦ ‖(b r : EuclideanSpace ℝ (ι ⊕ m)) (Sum.inl j)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _)]
      _ = (Module.finrank ℝ V : ℝ) := by simp
  have hfinrank : Module.finrank ℝ V ≤ Fintype.card ι := by
    rw [show V = LinearMap.range (Fintype.linearCombination ℝ (gswCol B)) from
      (Fintype.range_linearCombination ℝ (gswCol B)).symm]
    exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_pi ℝ)
  have hmain : ((1 - lam) / ξ ^ 2) * ∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) := by
    rw [hnorm_int, Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hcoord k).trans
      (hsum_proj.trans (Nat.cast_le.mpr hfinrank))
  have hle := mul_le_mul_of_nonneg_left hmain (div_nonneg (sq_nonneg ξ) h1mlam.le)
  have hcancel : (ξ ^ 2 / (1 - lam)) * ((1 - lam) / ξ ^ 2) = 1 := by
    field_simp [h1mlam.ne', hξ.ne']
  rwa [← mul_assoc, hcancel, one_mul, div_mul_eq_mul_div] at hle

/-- Trace covariance bound `Tr((Aᵀ * A) Cov(x)) ≤ ξ² n / (1 - λ)` valid for arbitrary
rectangular `A : Matrix m ι ℝ` (Theorem 9 and Appendix K). -/
theorem gsw_trace_cov_le {A : Matrix m ι ℝ} {ξ lam : ℝ} (hξ : 0 < ξ)
    (hA : ∀ i, ‖WithLp.toLp 2 (fun k ↦ A k i)‖ ≤ ξ) (hlam : 0 < lam ∧ lam < 1)
    (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    ((Aᵀ * A) * designCovMatrix (gswDesignMeasure A ξ lam z₀ hz₀) id).trace ≤
      ξ ^ 2 * (Fintype.card ι : ℝ) / (1 - lam) := by
  have htr := integral_quadForm_centered_eq_trace_designCovMatrix (x := id)
    (memLp_gswDesignMeasure_id A ξ lam z₀ hz₀) (Aᵀ * A)
  have hμ_eq : (fun i ↦ ∫ x, x i ∂(gswDesignMeasure A ξ lam z₀ hz₀)) = z₀ :=
    funext (gswDesignMeasure_mean A ξ lam z₀ hz₀)
  simp only [id_eq] at htr; rw [hμ_eq] at htr; rw [← htr]
  have hpt : ∀ x : ι → ℝ, dotProduct (x - z₀) ((Aᵀ * A) *ᵥ (x - z₀)) =
      ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      sq, Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : ι, ∑ j : ι, ∑ k : m, (x - z₀) i * (A k i * A k j * (x - z₀) j)
        = ∑ i : ι, ∑ k : m, ∑ j : ι, (x - z₀) i * (A k i * A k j * (x - z₀) j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : m, ∑ i : ι, ∑ j : ι, (x - z₀) i * (A k i * A k j * (x - z₀) j) := Finset.sum_comm
      _ = ∑ k : m, ∑ j : ι, ∑ i : ι, (x - z₀) i * (A k i * A k j * (x - z₀) j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : m, ∑ j : ι, ∑ i : ι, A k i * (x - z₀) i * (A k j * (x - z₀) j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]
  exact gsw_expected_norm_sq_le hξ hA hlam z₀ hz₀

end AugmentedGuarantees

section OptimalLambda

/-- Optimal trade-off parameter `λ* = √b / (√a + √b)` minimizing `a / (1 - λ) + b / λ` on `(0, 1)`
(Theorem 9 and Appendix K). -/
@[expose] def gswOptimalLambda (a b : ℝ) : ℝ :=
  Real.sqrt b / (Real.sqrt a + Real.sqrt b)

/-- For `a > 0` and `b > 0`, `gswOptimalLambda a b ∈ (0, 1)`. -/
theorem gsw_optimal_lambda_mem {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < gswOptimalLambda a b ∧ gswOptimalLambda a b < 1 := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  refine ⟨div_pos hsb (add_pos hsa hsb), ?_⟩
  rw [gswOptimalLambda, div_lt_one (add_pos hsa hsb)]; linarith

/-- Objective value at `λ* = gswOptimalLambda a b`:
`a / (1 - λ*) + b / λ* = (√a + √b)²`. -/
theorem gsw_optimal_lambda_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / (1 - gswOptimalLambda a b) + b / gswOptimalLambda a b =
      (Real.sqrt a + Real.sqrt b) ^ 2 := by
  set sa := Real.sqrt a; set sb := Real.sqrt b
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha; have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsum : sa + sb ≠ 0 := (add_pos hsa hsb).ne'
  have h1m : 1 - gswOptimalLambda a b = sa / (sa + sb) := by
    rw [gswOptimalLambda]; change 1 - sb / (sa + sb) = sa / (sa + sb); field_simp [hsum]; ring
  rw [h1m, gswOptimalLambda]
  change a / (sa / (sa + sb)) + b / (sb / (sa + sb)) = (sa + sb) ^ 2
  rw [show a = sa ^ 2 from (Real.sq_sqrt ha.le).symm,
    show b = sb ^ 2 from (Real.sq_sqrt hb.le).symm]
  field_simp [hsa.ne', hsb.ne', hsum]

private lemma gsw_lambda_excess_eq {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    a / (1 - lam) + b / lam - (Real.sqrt a + Real.sqrt b) ^ 2 =
      (Real.sqrt a * lam - Real.sqrt b * (1 - lam)) ^ 2 / (lam * (1 - lam)) := by
  set sa := Real.sqrt a; set sb := Real.sqrt b
  rw [show a = sa ^ 2 from (Real.sq_sqrt ha.le).symm,
    show b = sb ^ 2 from (Real.sq_sqrt hb.le).symm]
  field_simp [hlam.1.ne', (sub_pos.mpr hlam.2).ne']; ring

/-- Global optimality of `λ* = gswOptimalLambda a b` for `a / (1 - λ) + b / λ` on `(0, 1)`
(Theorem 9 and Appendix K). -/
theorem gsw_optimal_lambda_min {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    a / (1 - gswOptimalLambda a b) + b / gswOptimalLambda a b ≤
      a / (1 - lam) + b / lam := by
  rw [gsw_optimal_lambda_val ha hb]
  have hdiff := gsw_lambda_excess_eq ha hb hlam
  have hnn : 0 ≤ (Real.sqrt a * lam - Real.sqrt b * (1 - lam)) ^ 2 / (lam * (1 - lam)) :=
    div_nonneg (sq_nonneg _) (mul_pos hlam.1 (sub_pos.mpr hlam.2)).le
  linarith

/-- Uniqueness of the minimizer `gswOptimalLambda a b` on `(0, 1)`. -/
theorem gsw_optimal_lambda_eq_iff {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    a / (1 - lam) + b / lam = a / (1 - gswOptimalLambda a b) + b / gswOptimalLambda a b ↔
      lam = gswOptimalLambda a b := by
  rw [gsw_optimal_lambda_val ha hb, ← sub_eq_zero, gsw_lambda_excess_eq ha hb hlam]
  have hden : lam * (1 - lam) ≠ 0 := (mul_pos hlam.1 (sub_pos.mpr hlam.2)).ne'
  have hsum : Real.sqrt a + Real.sqrt b ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)).ne'
  rw [div_eq_zero_iff, or_iff_left hden, sq_eq_zero_iff, sub_eq_zero, gswOptimalLambda]
  constructor
  · intro h; exact eq_div_of_mul_eq hsum (by linarith)
  · intro h
    have h1 : (Real.sqrt a + Real.sqrt b) * lam = Real.sqrt b := by rw [h]; field_simp [hsum]
    linarith

end OptimalLambda

end Papers.arxiv_2601_17145
