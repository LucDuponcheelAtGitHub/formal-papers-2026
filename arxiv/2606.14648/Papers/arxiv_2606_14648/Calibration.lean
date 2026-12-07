module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2606_14648.GreedySelection
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample Directional Calibration and Post-Selection Integration (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of Sections 3.2–3.4 (`content/1_Method.tex`,
Equation (8), Theorem 3.3) and Appendix D.4 (`content/0_appendix_theo_1.tex`) of Chumpitaz-Flores,
Duong, Borrero, and Hua (`arXiv:2606.14648v1`). Uniform DKW calibration uses
`ProbabilityTheory.massart_birnbaumTingeyExact_le_exp` from
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`, which—together with the combinatorial
identities, empirical quantile bounds, and distribution-free split-conformal coverage—is proved
under standard Lean axioms.

## Main declarations

- `budgetFamily`, `budgetFamilyCard`, `card_budgetFamily_eq`, `exactBudgetFamily`,
  `card_exactBudgetFamily_eq`: combinatorial budget families `{|S| ≤ B}` and `{|S| = B}`.
- `dkwDeviation`, `budgetDkwDeviation`, `two_mul_exp_neg_two_mul_dkwDeviation_sq`,
  `empiricalDirQuantile`, `le_empiricalCdf_empiricalDirQuantile`, `calibratedRadius`,
  `fixedCardCalibratedRadius`: DKW deviation, empirical quantile, and calibrated radii.
- `finite_family_directional_calibration_iid`, `finite_sample_directional_calibration_iid`,
  `finite_sample_directional_calibration`, `finite_sample_directional_calibration_exact_card_iid`,
  `finite_sample_directional_calibration_exact_card`, `post_selection_calibration_and_certificate`,
  `adaptiveGreedy_calibration_and_certificate`, `greedyCoverage_calibration_and_certificate`,
  `splitConformalIndex`, `splitConformalRadius`, `splitConformal_marginal_coverage_iid`,
  `splitConformal_marginal_coverage`, `exists_fin_two_calibration_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_14648

/-! ### Combinatorial Budget Families -/

section BudgetFamilies

/-- Finite family `{S ⊆ [N] : |S| ≤ B}` of dictionary subsets of cardinality at most `B`. -/
def budgetFamily (N B : ℕ) : Finset (Finset (Fin N)) := Finset.univ.filter fun S ↦ S.card ≤ B
lemma budgetFamily_def (N B : ℕ) :
    budgetFamily N B = Finset.univ.filter fun S ↦ S.card ≤ B := by rfl
@[simp, grind =] lemma mem_budgetFamily_iff {N B : ℕ} {S : Finset (Fin N)} :
    S ∈ budgetFamily N B ↔ S.card ≤ B := by simp [budgetFamily_def]
lemma empty_mem_budgetFamily (N B : ℕ) : ∅ ∈ budgetFamily N B := by simp
@[simp] lemma budgetFamily_nonempty (N B : ℕ) : (budgetFamily N B).Nonempty :=
  ⟨∅, empty_mem_budgetFamily N B⟩

/-- Combinatorial budget count `M_B = ∑_{k = 0}^B N.choose k`. -/
def budgetFamilyCard (N B : ℕ) : ℕ := ∑ k ∈ Finset.range (B + 1), Nat.choose N k
lemma budgetFamilyCard_def (N B : ℕ) :
    budgetFamilyCard N B = ∑ k ∈ Finset.range (B + 1), Nat.choose N k := by rfl

/-- Unconditional cardinality identity `|(budgetFamily N B)| = ∑_{k = 0}^B N.choose k`. -/
theorem card_budgetFamily_eq (N B : ℕ) : (budgetFamily N B).card = budgetFamilyCard N B := by
  have hpart : budgetFamily N B =
      (Finset.range (B + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin N)).powersetCard k := by
    ext S; simp only [mem_budgetFamily_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, hc⟩ ↦ hc ▸ Nat.lt_succ_iff.mp hk⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (B + 1)) : Set ℕ)
      (fun k ↦ (Finset.univ : Finset (Fin N)).powersetCard k) := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun S h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hpart, Finset.card_biUnion hdisj, budgetFamilyCard_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Finset.card_powersetCard]
lemma one_le_budgetFamilyCard (N B : ℕ) : 1 ≤ budgetFamilyCard N B := by
  rw [← card_budgetFamily_eq N B]; exact (budgetFamily_nonempty N B).card_pos

/-- Exact-cardinality family `{S ⊆ [N] : |S| = B}` of dictionary subsets of size `B`. -/
def exactBudgetFamily (N B : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard B
lemma exactBudgetFamily_def (N B : ℕ) :
    exactBudgetFamily N B = (Finset.univ : Finset (Fin N)).powersetCard B := by rfl
@[simp, grind =] lemma mem_exactBudgetFamily_iff {N B : ℕ} {S : Finset (Fin N)} :
    S ∈ exactBudgetFamily N B ↔ S.card = B := by simp [exactBudgetFamily_def]
@[simp] lemma card_exactBudgetFamily_eq (N B : ℕ) :
    (exactBudgetFamily N B).card = Nat.choose N B := by
  simp [exactBudgetFamily_def, Finset.card_powersetCard]
lemma exactBudgetFamily_nonempty {N B : ℕ} (hB : B ≤ N) : (exactBudgetFamily N B).Nonempty := by
  rw [← Finset.card_pos, card_exactBudgetFamily_eq]; exact Nat.choose_pos hB

end BudgetFamilies

/-! ### DKW Deviation, Empirical Quantile of Directional Score, and Calibrated Radius -/

section CalibratedRadius

/-- Borel measurability of the directional score `Z_S(u) = dirSupport d S u`. -/
lemma measurable_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) : Measurable (dirSupport d S) := (continuous_dirSupport d S).measurable

/-- Uniform DKW deviation `η(M, m, δ) = √((1 / (2 m)) * log (2 M / δ))`. -/
def dkwDeviation (M m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (2 * (M : ℝ) / δ))
lemma dkwDeviation_def (M m : ℕ) (δ : ℝ) :
    dkwDeviation M m δ = Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (2 * (M : ℝ) / δ)) := by rfl
@[simp] lemma dkwDeviation_nonneg (M m : ℕ) (δ : ℝ) : 0 ≤ dkwDeviation M m δ := Real.sqrt_nonneg _

/-- Budget-constrained DKW deviation `η = dkwDeviation (budgetFamilyCard N B) m δ`. -/
def budgetDkwDeviation (N B m : ℕ) (δ : ℝ) : ℝ := dkwDeviation (budgetFamilyCard N B) m δ
lemma budgetDkwDeviation_def (N B m : ℕ) (δ : ℝ) :
    budgetDkwDeviation N B m δ = dkwDeviation (budgetFamilyCard N B) m δ := by rfl
@[simp] lemma budgetDkwDeviation_nonneg (N B m : ℕ) (δ : ℝ) : 0 ≤ budgetDkwDeviation N B m δ :=
  dkwDeviation_nonneg _ _ _

/-- Exact exponential inversion `2 * exp (-2 m η²) = δ / M` when `1 ≤ M`, `1 ≤ m`, `0 < δ ≤ 2 M`. -/
theorem two_mul_exp_neg_two_mul_dkwDeviation_sq {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 2 * (M : ℝ)) :
    2 * Real.exp (-2 * (m : ℝ) * (dkwDeviation M m δ) ^ 2) = δ / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv_ge : 1 ≤ 2 * (M : ℝ) / δ := (one_le_div hδ₀).mpr hδ₁
  rw [dkwDeviation_def, Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg hdiv_ge))]
  have hexp_arg : -2 * (m : ℝ) * (1 / (2 * (m : ℝ)) * Real.log (2 * (M : ℝ) / δ)) =
      -Real.log (2 * (M : ℝ) / δ) := by field_simp
  rw [hexp_arg, Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one hdiv_ge)]; field_simp

/-- Strict positivity `0 < dkwDeviation M m δ` whenever `1 ≤ M`, `1 ≤ m`, and `0 < δ ≤ 1`. -/
lemma dkwDeviation_pos {M m : ℕ} (hM : 1 ≤ M) (hm : 1 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    0 < dkwDeviation M m δ := by
  have hM₁ : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [dkwDeviation_def]
  exact Real.sqrt_pos.mpr (mul_pos (by positivity)
    (Real.log_pos ((one_lt_div hδ₀).mpr (by linarith))))
lemma budgetDkwDeviation_pos {N B m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    0 < budgetDkwDeviation N B m δ := dkwDeviation_pos (one_le_budgetFamilyCard N B) hm hδ₀ hδ₁

/-- Empirical `β`-quantile `Q̂_β(Z_S)` of `{dirSupport d S (u j)}_{j ∈ Fin m}` via the canonical
quantile of the empirical measure on `Fin m` (matching `empiricalMeasureOfFintype` for `1 ≤ m`). -/
def empiricalDirQuantile {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (u : Fin m → EuclideanSpace ℝ (Fin p)) (β : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalFiniteMeasure
    (fun j : Fin m ↦ dirSupport d S (u j)) : Measure ℝ).quantile β
lemma empiricalDirQuantile_def {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (u : Fin m → EuclideanSpace ℝ (Fin p)) (β : ℝ) :
    empiricalDirQuantile d S u β = (TauCeti.Probability.empiricalFiniteMeasure
      (fun j : Fin m ↦ dirSupport d S (u j)) : Measure ℝ).quantile β := by rfl
private lemma empiricalMeasureOfFintype_coe_eq {m : ℕ} [Nonempty (Fin m)] (z : Fin m → ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ) =
      (TauCeti.Probability.empiricalFiniteMeasure z : Measure ℝ) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]
lemma empiricalDirQuantile_eq_empiricalMeasureOfFintype {p N m : ℕ} [Nonempty (Fin m)]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (u : Fin m → EuclideanSpace ℝ (Fin p)) (β : ℝ) : empiricalDirQuantile d S u β =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun j : Fin m ↦ dirSupport d S (u j)) : Measure ℝ).quantile β := by
  rw [empiricalDirQuantile_def, empiricalMeasureOfFintype_coe_eq]

private lemma empiricalCdfOfFintype_sup'_eq_one {m : ℕ} [Nonempty (Fin m)] (z : Fin m → ℝ) :
    empiricalCdfOfFintype z (Finset.univ.sup' Finset.univ_nonempty z) = 1 := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hall : ∀ j : Fin m,
      (Set.Iic (Finset.univ.sup' Finset.univ_nonempty z)).indicator (1 : ℝ → ℝ) (z j) = 1 :=
    fun j ↦ Set.indicator_of_mem (Finset.le_sup' z (Finset.mem_univ j)) _
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_fin m ▸ Fintype.card_ne_zero)
  simp [hall, inv_mul_cancel₀ hm_ne]
private lemma empiricalCdfOfFintype_eq_zero_of_lt_nonneg {m : ℕ} [Nonempty (Fin m)]
    {z : Fin m → ℝ} (hz : ∀ j, 0 ≤ z j) {x : ℝ} (hx : x < 0) : empiricalCdfOfFintype z x = 0 := by
  rw [empiricalCdfOfFintype_apply, Finset.sum_eq_zero fun j _ ↦
    Set.indicator_of_notMem (not_le.mpr (hx.trans_le (hz j))) _, mul_zero]
private lemma quantile_one_empiricalMeasureOfFintype_eq_sup' {m : ℕ} [Nonempty (Fin m)]
    (z : Fin m → ℝ) : (TauCeti.Probability.empiricalMeasureOfFintype z : Measure ℝ).quantile 1 =
      Finset.univ.sup' Finset.univ_nonempty z := by
  let Q : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype z
  have hset : {x : ℝ | 1 ≤ cdf Q x} = Set.Ici (Finset.univ.sup' Finset.univ_nonempty z) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Finset.sup'_le_iff, Finset.mem_univ,
      forall_const]; refine ⟨fun h1 j ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hj
      have hm_pos : 1 ≤ m := Fintype.card_fin m ▸ Fintype.card_pos
      have hle : ∑ i : Fin m, (Set.Iic x).indicator (1 : ℝ → ℝ) (z i) ≤ (m : ℝ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          Set.indicator_of_notMem (not_le.mpr (not_le.mp hj)), zero_add]
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦
          by by_cases hi : z i ≤ x <;> simp [hi]).trans ?_
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub hm_pos]
      have hcdf : cdf Q x < 1 := by
        rw [show cdf Q x = empiricalCdfOfFintype z x from rfl, empiricalCdfOfFintype_apply,
          Fintype.card_fin, inv_mul_lt_iff₀ (Nat.cast_pos.mpr hm_pos), mul_one]; linarith
      linarith
    · have hmono := monotone_cdf Q ((Finset.sup'_le_iff Finset.univ_nonempty z).mpr
        fun j _ ↦ hall j)
      rwa [show cdf Q (Finset.univ.sup' Finset.univ_nonempty z) =
        empiricalCdfOfFintype z (Finset.univ.sup' Finset.univ_nonempty z) from rfl,
        empiricalCdfOfFintype_sup'_eq_one] at hmono
  rw [Measure.quantile_def, hset, csInf_Ici]

/-- Nonnegativity of `empiricalDirQuantile d S u β` for all `m`, all `u`, and all `β ≤ 1`. -/
theorem empiricalDirQuantile_nonneg {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (u : Fin m → EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : β ≤ 1) :
    0 ≤ empiricalDirQuantile d S u β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [empiricalDirQuantile_def, TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty,
      FiniteMeasure.toMeasure_zero, Measure.quantile_zero]
  · let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    rw [empiricalDirQuantile_eq_empiricalMeasureOfFintype]
    rcases le_or_gt β 0 with hβ₀ | hβ₀
    · rw [Measure.quantile_of_nonpos _ hβ₀]
    · let z : Fin m → ℝ := fun j ↦ dirSupport d S (u j)
      let Q : Measure ℝ := TauCeti.Probability.empiricalMeasureOfFintype z
      have hne : ({x : ℝ | β ≤ cdf Q x}).Nonempty := ⟨Finset.univ.sup' Finset.univ_nonempty z, by
        change β ≤ empiricalCdfOfFintype z _; rwa [empiricalCdfOfFintype_sup'_eq_one]⟩
      rw [Measure.quantile_def]; refine le_csInf hne fun x hx ↦ ?_
      by_contra hx_neg
      have h0 : cdf Q x = 0 := empiricalCdfOfFintype_eq_zero_of_lt_nonneg
        (fun j ↦ dirSupport_nonneg d S (u j)) (not_le.mp hx_neg)
      linarith [show β ≤ cdf Q x from hx]

/-- Empirical CDF super-quantile inequality on `Fin m` for all `0 < β ≤ 1` (including `β = 1`). -/
theorem le_empiricalCdf_empiricalDirQuantile {p N m : ℕ} [Nonempty (Fin m)]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (u : Fin m → EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    β ≤ empiricalCdfOfFintype (fun j : Fin m ↦ dirSupport d S (u j))
      (empiricalDirQuantile d S u β) := by
  rw [empiricalDirQuantile_eq_empiricalMeasureOfFintype, empiricalCdfOfFintype_def]
  rcases hβ₁.lt_or_eq with hlt | rfl
  · exact Measure.le_cdf_quantile _ hlt
  · rw [quantile_one_empiricalMeasureOfFintype_eq_sup', ← empiricalCdfOfFintype_def,
      empiricalCdfOfFintype_sup'_eq_one]

/-- Uniformly DKW-calibrated radius `r̂(S) = Q̂_{1 - α + η}(Z_S)` (Equation (8)). -/
def calibratedRadius {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) (δ α : ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) : ℝ :=
  empiricalDirQuantile d S u (1 - α + budgetDkwDeviation N B m δ)
lemma calibratedRadius_def {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) (δ α : ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) : calibratedRadius d B δ α u S =
      empiricalDirQuantile d S u (1 - α + budgetDkwDeviation N B m δ) := by rfl
lemma calibratedRadius_nonneg {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) {δ α : ℝ}
    (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (hη : budgetDkwDeviation N B m δ ≤ α) : 0 ≤ calibratedRadius d B δ α u S :=
  empiricalDirQuantile_nonneg d S u (by linarith)

/-- Fixed-cardinality DKW-calibrated radius using `Nat.choose N B` when `|S| = B`. -/
def fixedCardCalibratedRadius {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) (δ α : ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) : ℝ :=
  empiricalDirQuantile d S u (1 - α + dkwDeviation (Nat.choose N B) m δ)
lemma fixedCardCalibratedRadius_def {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ)
    (δ α : ℝ) (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) :
    fixedCardCalibratedRadius d B δ α u S =
      empiricalDirQuantile d S u (1 - α + dkwDeviation (Nat.choose N B) m δ) := by rfl
lemma fixedCardCalibratedRadius_nonneg {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ)
    {δ α : ℝ} (u : Fin m → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (hη : dkwDeviation (Nat.choose N B) m δ ≤ α) : 0 ≤ fixedCardCalibratedRadius d B δ α u S :=
  empiricalDirQuantile_nonneg d S u (by linarith)

end CalibratedRadius

/-! ### Uniform Finite-Sample Directional Calibration (Theorem 3.3 & Appendix D.4) -/

section UniformCalibration

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset ι) (f : ι → Set Ω) :
    P.real (⋃ i ∈ A, f i) ≤ ∑ i ∈ A, P.real (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    linarith [measureReal_union_le (μ := P) (f a) (⋃ i ∈ s, f i)]
private lemma measureReal_dirSupport_gt_eq_one_sub_cdf {p N : ℕ}
    (μU : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) (r : ℝ) :
    μU.real {v | r < dirSupport d S v} = 1 - cdf (μU.map (dirSupport d S)) r := by
  let Q : Measure ℝ := μU.map (dirSupport d S)
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_map_of_measurable μU (measurable_dirSupport d S)
  rw [show {v | r < dirSupport d S v} = (dirSupport d S) ⁻¹' Set.Ioi r from rfl,
    ← map_measureReal_apply (measurable_dirSupport d S) measurableSet_Ioi,
    show μU.map (dirSupport d S) = Q from rfl, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- General finite-family uniform DKW directional quantile calibration on `(Ω, P)` across any
finite family `ℱ` of dictionary subsets with `ℱ.card ≤ M` (`1 ≤ M`). -/
theorem finite_family_directional_calibration_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (ℱ : Finset (Finset (Fin N))) {M m : ℕ}
    (hcard : ℱ.card ≤ M) (hM : 1 ≤ M) (hm : 1 ≤ m) {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ j, Measurable (U j)) (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P)
    {δ α : ℝ} (hδ : 0 < δ) (hη : dkwDeviation M m δ ≤ α) :
    1 - δ ≤ P.real {ω | ∀ S ∈ ℱ, μU.real {v |
      empiricalDirQuantile d S (fun j ↦ U j ω) (1 - α + dkwDeviation M m δ) <
        dirSupport d S v} ≤ α} := by
  let target : Set Ω := {ω | ∀ S ∈ ℱ, μU.real {v |
    empiricalDirQuantile d S (fun j ↦ U j ω) (1 - α + dkwDeviation M m δ) < dirSupport d S v} ≤ α}
  change 1 - δ ≤ P.real target
  rcases lt_or_ge 1 δ with hδ₁ | hδ₁
  · linarith [measureReal_nonneg (μ := P) (s := target)]
  · rcases le_or_gt 1 α with hα₁ | hα₁
    · rw [Set.eq_univ_of_forall (s := target) fun _ _ _ ↦ measureReal_le_one.trans hα₁,
        probReal_univ]; linarith
    · let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      set η : ℝ := dkwDeviation M m δ
      have hη_pos : 0 < η := dkwDeviation_pos hM hm hδ hδ₁
      have hM_ge_one : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
      have hexp := two_mul_exp_neg_two_mul_dkwDeviation_sq hM hm hδ (by linarith)
      let bad : Finset (Fin N) → Set Ω := fun S ↦ {ω | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun j : Fin m ↦ dirSupport d S (U j ω)) : Measure ℝ) (μU.map (dirSupport d S))}
      have hbad_meas : ∀ S, MeasurableSet (bad S) := fun S ↦ measurableSet_lt measurable_const
        ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype (μU.map (dirSupport d S))).comp
          (measurable_pi_iff.mpr fun j ↦ (measurable_dirSupport d S).comp (hU j)))
      have hbad_prob : ∀ S, P.real (bad S) ≤ δ / (M : ℝ) := fun S ↦ by
        have : IsProbabilityMeasure (μU.map (dirSupport d S)) :=
          isProbabilityMeasure_map_of_measurable μU (measurable_dirSupport d S)
        have hXS_map : ∀ j : Fin m,
            P.map (fun ω ↦ dirSupport d S (U j ω)) = μU.map (dirSupport d S) := fun j ↦ by
          change P.map ((dirSupport d S) ∘ (U j)) = _
          rw [← Measure.map_map (measurable_dirSupport d S) (hU j), hmap j]
        have hdkw := measureReal_kolmogorovSmirnovDist_gt_le
          (fun j ↦ (measurable_dirSupport d S).comp (hU j)) hXS_map
          (hindep.comp (fun _ ↦ dirSupport d S) (fun _ ↦ measurable_dirSupport d S)) hη_pos.le
        rwa [Fintype.card_fin, hexp] at hdkw
      let badUnion : Set Ω := ⋃ S ∈ ℱ, bad S
      have hbadUnion_prob : P.real badUnion ≤ δ := calc
        P.real badUnion ≤ ∑ S ∈ ℱ, P.real (bad S) := measureReal_biUnion_finset_le P ℱ bad
        _ ≤ ∑ _S ∈ ℱ, δ / (M : ℝ) := Finset.sum_le_sum fun S _ ↦ hbad_prob S
        _ = (ℱ.card : ℝ) * (δ / (M : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ (M : ℝ) * (δ / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
      have hgood_sub : badUnionᶜ ⊆ target := fun ω hω S hS ↦ by
        have hks : kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype
            (fun j : Fin m ↦ dirSupport d S (U j ω)) : Measure ℝ) (μU.map (dirSupport d S)) ≤ η :=
          by by_contra hgt; exact hω (Set.mem_biUnion hS (not_le.mp hgt))
        set r : ℝ := empiricalDirQuantile d S (fun j ↦ U j ω) (1 - α + η)
        have hcdf_emp := le_empiricalCdf_empiricalDirQuantile d S (fun j ↦ U j ω)
          (β := 1 - α + η) (by linarith) (by linarith)
        have habs := (abs_cdf_sub_le_kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun j : Fin m ↦ dirSupport d S (U j ω)) : Measure ℝ)
          (μU.map (dirSupport d S)) r).trans hks
        rw [← empiricalCdfOfFintype_def] at habs
        rw [measureReal_dirSupport_gt_eq_one_sub_cdf μU d S r]
        linarith [(le_abs_self _).trans habs]
      calc
        1 - δ ≤ 1 - P.real badUnion := by linarith
        _ = P.real badUnionᶜ :=
          (probReal_compl_eq_one_sub (Finset.measurableSet_biUnion ℱ fun S _ ↦ hbad_meas S)).symm
        _ ≤ P.real target := measureReal_mono hgood_sub

/-- **Theorem 3.3 (general probability-space i.i.d. form)**. -/
theorem finite_sample_directional_calibration_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P)
    {δ α : ℝ} (hδ : 0 < δ) (hη : budgetDkwDeviation N B m δ ≤ α) :
    1 - δ ≤ P.real {ω | ∀ S : Finset (Fin N), S.card ≤ B →
      μU.real {v | calibratedRadius d B δ α (fun j ↦ U j ω) S < dirSupport d S v} ≤ α} := by
  have hη' : dkwDeviation (budgetFamilyCard N B) m δ ≤ α := by rwa [← budgetDkwDeviation_def]
  refine (finite_family_directional_calibration_iid d (budgetFamily N B)
    (card_budgetFamily_eq N B).le (one_le_budgetFamilyCard N B) hm hU hmap hindep hδ hη').trans_eq
    (congr_arg P.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, mem_budgetFamily_iff, calibratedRadius_def,
    budgetDkwDeviation_def]

/-- **Theorem 3.3 (product-measure form)** on `Measure.pi`. -/
theorem finite_sample_directional_calibration
    {p N : ℕ} (μU : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (B : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {δ α : ℝ} (hδ : 0 < δ) (hη : budgetDkwDeviation N B m δ ≤ α) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μU).real {u : Fin m → EuclideanSpace ℝ (Fin p) |
      ∀ S : Finset (Fin N), S.card ≤ B →
        μU.real {v | calibratedRadius d B δ α u S < dirSupport d S v} ≤ α} :=
  finite_sample_directional_calibration_iid d B hm
    (U := fun j (u : Fin m → EuclideanSpace ℝ (Fin p)) ↦ u j) measurable_pi_apply
    (fun j ↦ (measurePreserving_eval (fun _ : Fin m ↦ μU) j).map_eq)
    (iIndepFun_pi fun _ ↦ aemeasurable_id) hδ hη

end UniformCalibration

/-! ### Section 3.3: Fixed-Size Calibration, Post-Selection Integration, and Split Conformal -/

section IntegrationAndConformal

/-- **Exact-cardinality calibration (`1_Method.tex`, Section 3.3, i.i.d. form)** for `|S| = B`. -/
theorem finite_sample_directional_calibration_exact_card_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {B : ℕ} (hB : B ≤ N) {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P)
    {δ α : ℝ} (hδ : 0 < δ) (hη : dkwDeviation (Nat.choose N B) m δ ≤ α) :
    1 - δ ≤ P.real {ω | ∀ S : Finset (Fin N), S.card = B → μU.real
      {v | fixedCardCalibratedRadius d B δ α (fun j ↦ U j ω) S < dirSupport d S v} ≤ α} := by
  refine (finite_family_directional_calibration_iid d (exactBudgetFamily N B)
    (card_exactBudgetFamily_eq N B).le (Nat.choose_pos hB) hm hU hmap hindep hδ hη).trans_eq
    (congr_arg P.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, mem_exactBudgetFamily_iff, fixedCardCalibratedRadius_def]

/-- **Exact-cardinality calibration (`1_Method.tex`, Section 3.3, product-measure form)**. -/
theorem finite_sample_directional_calibration_exact_card
    {p N : ℕ} (μU : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {B : ℕ} (hB : B ≤ N) {m : ℕ} (hm : 1 ≤ m)
    {δ α : ℝ} (hδ : 0 < δ) (hη : dkwDeviation (Nat.choose N B) m δ ≤ α) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μU).real {u : Fin m → EuclideanSpace ℝ (Fin p) |
      ∀ S : Finset (Fin N), S.card = B →
        μU.real {v | fixedCardCalibratedRadius d B δ α u S < dirSupport d S v} ≤ α} :=
  finite_sample_directional_calibration_exact_card_iid d hB hm
    (U := fun j (u : Fin m → EuclideanSpace ℝ (Fin p)) ↦ u j) measurable_pi_apply
    (fun j ↦ (measurePreserving_eval (fun _ : Fin m ↦ μU) j).map_eq)
    (iIndepFun_pi fun _ ↦ aemeasurable_id) hδ hη

/-- **Post-selection calibration and deterministic certificate (`1_Method.tex`, Section 3.3 &
Appendix D.4)**: for *any* data-dependent selector `select : Ω → Finset (Fin N)` obeying
`(select ω).card ≤ B`, with probability `≥ 1 - δ`, `r = calibratedRadius d B δ α (U · ω) (select ω)`
simultaneously gives `0 ≤ r`, OOS feasibility `≤ α`, the Theorem 3.1 gap bound, and a minimizer. -/
theorem post_selection_calibration_and_certificate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {T : Finset (EuclideanSpace ℝ (Fin p))} {eps : ℝ}
    (hnet : IsENet d eps (q '' X) T) (B : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P) (select : Ω → Finset (Fin N))
    (hselect : ∀ ω, (select ω).card ≤ B) {δ α : ℝ} (hδ : 0 < δ)
    (hη : budgetDkwDeviation N B m δ ≤ α) :
    1 - δ ≤ P.real {ω | let S := select ω; let r := calibratedRadius d B δ α (fun j ↦ U j ω) S
      0 ≤ r ∧ μU.real {v | r < dirSupport d S v} ≤ α ∧ optValGapFun b q d r X S ≤
        r * (T.sup' (hnet.nonempty_of_nonempty (hX_ne.image q)) (alignDeficit d S) + 2 * eps) ∧
      ∃ xStar ∈ X, IsMinOn (robustObjFun b q d r S) X xStar} := by
  refine (finite_sample_directional_calibration_iid d B hm hU hmap hindep hδ hη).trans
    (measureReal_mono fun ω hω ↦ ?_)
  set S : Finset (Fin N) := select ω; set r : ℝ := calibratedRadius d B δ α (fun j ↦ U j ω) S
  have hr : 0 ≤ r := calibratedRadius_nonneg d B (fun j ↦ U j ω) S hη
  exact ⟨hr, hω S (hselect ω), enet_bridge_optGapFun hX_ne hX_comp hb hq d hr S T eps hnet,
    exists_isMinOn_robustObjFun hX_ne hX_comp hb hq d r S⟩

/-- **End-to-end Algorithm 1 (`adaptiveGreedyRun`) post-selection calibration and certificate**. -/
theorem adaptiveGreedy_calibration_and_certificate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {T : Finset (EuclideanSpace ℝ (Fin p))} {eps : ℝ}
    (hnet : IsENet d eps (q '' X) T) (B : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P) (prob : Ω → AffineRobustProblem n p N)
    (solve : Ω → Finset (Fin N) → EuclideanSpace ℝ (Fin n)) {δ α : ℝ} (hδ : 0 < δ)
    (hη : budgetDkwDeviation N B m δ ≤ α) :
    1 - δ ≤ P.real {ω | let S := (adaptiveGreedyRun (prob ω) (solve ω) B).S
      let r := calibratedRadius d B δ α (fun j ↦ U j ω) S
      0 ≤ r ∧ μU.real {v | r < dirSupport d S v} ≤ α ∧ optValGapFun b q d r X S ≤
        r * (T.sup' (hnet.nonempty_of_nonempty (hX_ne.image q)) (alignDeficit d S) + 2 * eps) ∧
      ∃ xStar ∈ X, IsMinOn (robustObjFun b q d r S) X xStar} :=
  post_selection_calibration_and_certificate hX_ne hX_comp hb hq d hnet B hm hU hmap hindep
    (fun ω ↦ (adaptiveGreedyRun (prob ω) (solve ω) B).S)
    (fun ω ↦ card_adaptiveGreedy_le (prob ω) (solve ω) B) hδ hη

/-- **End-to-end surrogate greedy (`greedyCoverageSet`) post-selection calibration and
certificate**. -/
theorem greedyCoverage_calibration_and_certificate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p N : ℕ}
    {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {T : Finset (EuclideanSpace ℝ (Fin p))} {eps : ℝ}
    (hnet : IsENet d eps (q '' X) T) (B : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, P.map (U j) = μU) (hindep : iIndepFun U P)
    (T_train : Ω → Finset (EuclideanSpace ℝ (Fin p))) {δ α : ℝ} (hδ : 0 < δ)
    (hη : budgetDkwDeviation N B m δ ≤ α) :
    1 - δ ≤ P.real {ω | let S := greedyCoverageSet d (T_train ω) B
      let r := calibratedRadius d B δ α (fun j ↦ U j ω) S
      0 ≤ r ∧ μU.real {v | r < dirSupport d S v} ≤ α ∧ optValGapFun b q d r X S ≤
        r * (T.sup' (hnet.nonempty_of_nonempty (hX_ne.image q)) (alignDeficit d S) + 2 * eps) ∧
      ∃ xStar ∈ X, IsMinOn (robustObjFun b q d r S) X xStar} :=
  post_selection_calibration_and_certificate hX_ne hX_comp hb hq d hnet B hm hU hmap hindep
    (fun ω ↦ greedyCoverageSet d (T_train ω) B)
    (fun ω ↦ card_greedyCoverageSet_le d (T_train ω) B) hδ hη

/-- Zero-based order-statistic index `⌈(1 - α)(m + 1)⌉ - 1` for split-conformal calibration. -/
def splitConformalIndex (m : ℕ) (α : ℝ) : ℕ := Nat.ceil ((1 - α) * (m + 1 : ℝ)) - 1
lemma splitConformalIndex_def (m : ℕ) (α : ℝ) :
    splitConformalIndex m α = Nat.ceil ((1 - α) * (m + 1 : ℝ)) - 1 := by rfl
lemma splitConformalIndex_lt {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α * (m + 1 : ℝ)) :
    splitConformalIndex m α < m := by
  have hceil : Nat.ceil ((1 - α) * (m + 1 : ℝ)) ≤ m := Nat.ceil_le.mpr (by linarith)
  rw [splitConformalIndex_def]; omega
lemma sub_splitConformalIndex_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα₁ : α ≤ 1)
    (hαm : 1 ≤ α * (m + 1 : ℝ)) : ((m - splitConformalIndex m α : ℕ) : ℝ) ≤ α * (m + 1 : ℝ) := by
  rw [Nat.cast_sub (splitConformalIndex_lt hm hαm).le]
  rcases hα₁.lt_or_eq with hlt | rfl
  · have hceil_pos : 1 ≤ Nat.ceil ((1 - α) * (m + 1 : ℝ)) :=
      Nat.ceil_pos.mpr (mul_pos (by linarith) (by positivity))
    have hcast : (splitConformalIndex m α : ℝ) + 1 = (Nat.ceil ((1 - α) * (m + 1 : ℝ)) : ℝ) := by
      rw [splitConformalIndex_def, Nat.cast_sub hceil_pos, Nat.cast_one, sub_add_cancel]
    linarith [Nat.le_ceil ((1 - α) * (m + 1 : ℝ))]
  · rw [splitConformalIndex_def]; norm_num

/-- Split-conformal calibrated radius (`1_Method.tex`, Section 3.3, *Conformal alternative*). -/
def splitConformalRadius {p N m : ℕ} (hm : 1 ≤ m) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (α : ℝ) (hα : 1 ≤ α * (m + 1 : ℝ))
    (u : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  TauCeti.orderStatistic ⟨splitConformalIndex m α, splitConformalIndex_lt hm hα⟩
    (fun j : Fin m ↦ dirSupport d S (u j))
lemma splitConformalRadius_def {p N m : ℕ} (hm : 1 ≤ m) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (α : ℝ) (hα : 1 ≤ α * (m + 1 : ℝ))
    (u : Fin m → EuclideanSpace ℝ (Fin p)) : splitConformalRadius hm d S α hα u =
      TauCeti.orderStatistic ⟨splitConformalIndex m α, splitConformalIndex_lt hm hα⟩
        (fun j : Fin m ↦ dirSupport d S (u j)) := by rfl
lemma splitConformalRadius_nonneg {p N m : ℕ} (hm : 1 ≤ m) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (α : ℝ) (hα : 1 ≤ α * (m + 1 : ℝ))
    (u : Fin m → EuclideanSpace ℝ (Fin p)) : 0 ≤ splitConformalRadius hm d S α hα u := by
  rw [splitConformalRadius_def, TauCeti.orderStatistic_def]; exact dirSupport_nonneg d S _

private lemma orderStatistic_le_succAbove_orderStatistic {m k : ℕ} (hk : k < m)
    (w : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    TauCeti.orderStatistic ⟨k, Nat.lt_succ_of_lt hk⟩ w ≤
      TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w (r.succAbove j)) := by
  set t : ℝ := TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w (r.succAbove j))
  have hk_lt : k < (Finset.univ.filter fun j : Fin m ↦ w (r.succAbove j) ≤ t).card :=
    (TauCeti.orderStatistic_le_iff ⟨k, hk⟩ (fun j ↦ w (r.succAbove j)) t).mp le_rfl
  have hcard_le : (Finset.univ.filter fun j : Fin m ↦ w (r.succAbove j) ≤ t).card ≤
      (Finset.univ.filter fun i : Fin (m + 1) ↦ w i ≤ t).card := by
    rw [← Finset.card_map (Fin.succAboveEmb r)]; refine Finset.card_le_card fun i hi ↦ ?_
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  exact (TauCeti.orderStatistic_le_iff ⟨k, Nat.lt_succ_of_lt hk⟩ w t).mpr (hk_lt.trans_le hcard_le)
private lemma sum_indicator_succAbove_exceedance_le {m k : ℕ} (hk : k < m) (w : Fin (m + 1) → ℝ) :
    (∑ r : Fin (m + 1), ({u : Fin (m + 1) → ℝ | TauCeti.orderStatistic ⟨k, hk⟩
      (fun j : Fin m ↦ u (r.succAbove j)) < u r}).indicator
      (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) w) ≤ ((m - k : ℕ) : ℝ≥0∞) := by
  classical
  set q : ℝ := TauCeti.orderStatistic ⟨k, Nat.lt_succ_of_lt hk⟩ w
  let E : Finset (Fin (m + 1)) := Finset.univ.filter fun r : Fin (m + 1) ↦
    TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w (r.succAbove j)) < w r
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun r : Fin (m + 1) ↦ ¬ w r ≤ q
  have hsub : E ⊆ A := fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, not_le.mpr
    ((orderStatistic_le_succAbove_orderStatistic hk w r).trans_lt (Finset.mem_filter.mp hr).2)⟩
  have hB : k + 1 ≤ (Finset.univ.filter fun r : Fin (m + 1) ↦ w r ≤ q).card :=
    Nat.succ_le_of_lt ((TauCeti.orderStatistic_le_iff ⟨k, Nat.lt_succ_of_lt hk⟩ w q).mp le_rfl)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1)))) (fun r : Fin (m + 1) ↦ w r ≤ q)
  rw [Finset.card_fin] at hpart
  have hE_card : E.card ≤ m - k := (Finset.card_le_card hsub).trans (by dsimp only [A]; omega)
  have hcongr : (∑ r : Fin (m + 1), ({u : Fin (m + 1) → ℝ | TauCeti.orderStatistic ⟨k, hk⟩
      (fun j : Fin m ↦ u (r.succAbove j)) < u r}).indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) w) =
      ∑ _r ∈ E, (1 : ℝ≥0∞) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : TauCeti.orderStatistic ⟨k, hk⟩ (fun j ↦ w (r.succAbove j)) < w r
    · simp only [hr, ↓reduceIte]; exact Set.indicator_of_mem hr _
    · simp only [hr, ↓reduceIte]; exact Set.indicator_of_notMem hr _
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]; exact Nat.cast_le.mpr hE_card
private lemma sum_measure_eq_lintegral_indicator {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Finset ι) {S : ι → Set α} (hS : ∀ i, MeasurableSet (S i)) :
    ∑ i ∈ A, μ (S i) = ∫⁻ x, (∑ i ∈ A, (S i).indicator (1 : α → ℝ≥0∞) x) ∂μ := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (μ := μ) (measurable_one.indicator (hS a)) _,
      lintegral_indicator_one (hS a), ih]
private lemma succAbove_swap_perm {m : ℕ} (r : Fin (m + 1)) : ∃ τ : Equiv.Perm (Fin m),
    ∀ j : Fin m, Fin.castSucc (τ j) = Equiv.swap r (Fin.last m) (r.succAbove j) := by
  let f : Fin m → Fin m := fun j ↦
    let y := Equiv.swap r (Fin.last m) (r.succAbove j)
    have hy : y ≠ Fin.last m := fun hlast ↦ Fin.succAbove_ne r j
      ((Equiv.swap r (Fin.last m)).injective
        (hlast.trans (Equiv.swap_apply_left r (Fin.last m)).symm))
    ⟨y.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.2) (Fin.val_ne_of_ne hy)⟩
  have hcast : ∀ j : Fin m, Fin.castSucc (f j) = Equiv.swap r (Fin.last m) (r.succAbove j) :=
    fun _ ↦ Fin.ext rfl
  have hinj : Function.Injective f := fun _ _ hj ↦ by simpa [hcast] using congr_arg Fin.castSucc hj
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩), hcast⟩
private lemma measureReal_pi_orderStatistic_castSucc_lt_last_le
    {m k : ℕ} (hk : k < m) (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (Measure.pi fun _ : Fin (m + 1) ↦ Q).real {w : Fin (m + 1) → ℝ |
      TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w j.castSucc) < w (Fin.last m)} ≤
      ((m - k : ℕ) : ℝ) / (m + 1 : ℝ) := by
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ Q
  let S : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun r ↦
    {w | TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w (r.succAbove j)) < w r}
  have hSm : ∀ r, MeasurableSet (S r) := fun r ↦
    measurableSet_lt ((TauCeti.measurable_orderStatistic ⟨k, hk⟩).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r.succAbove j))) (measurable_pi_apply r)
  have hSl : S (Fin.last m) = {w : Fin (m + 1) → ℝ |
      TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w j.castSucc) < w (Fin.last m)} := by
    ext w; simp [S, Fin.succAbove_last]
  have hsymm : ∀ r : Fin (m + 1), P (S r) = P (S (Fin.last m)) := fun r ↦ by
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap r (Fin.last m)
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ) P P :=
      measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ Q) σ
    obtain ⟨τ, hτ⟩ := succAbove_swap_perm r
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ) ⁻¹' S r =
        S (Fin.last m) := by
      rw [hSl]; ext w
      have hval : ∀ i : Fin (m + 1),
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ w) i = w (σ i) := fun i ↦ by
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, σ, Equiv.symm_swap]
      have hord : TauCeti.orderStatistic ⟨k, hk⟩
          (fun j : Fin m ↦ (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ w)
            (r.succAbove j)) = TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w j.castSucc) := by
        have hfun : (fun j : Fin m ↦
            (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ w) (r.succAbove j)) =
            (fun j : Fin m ↦ w j.castSucc) ∘ τ := by
          ext j; dsimp only [Function.comp_apply]; rw [hval, hτ j]
        rw [hfun, TauCeti.orderStatistic_comp_perm]
      change TauCeti.orderStatistic ⟨k, hk⟩ _ <
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) σ w) r ↔
        TauCeti.orderStatistic ⟨k, hk⟩ (fun j : Fin m ↦ w j.castSucc) < w (Fin.last m)
      rw [hord, hval r, show σ r = Fin.last m from Equiv.swap_apply_left r (Fin.last m)]
    rw [← hpre, ← Measure.map_apply hmp.measurable (hSm r), hmp.map_eq]
  have hsum_enn : ((m + 1 : ℕ) : ℝ≥0∞) * P (S (Fin.last m)) ≤ ((m - k : ℕ) : ℝ≥0∞) := calc
    ((m + 1 : ℕ) : ℝ≥0∞) * P (S (Fin.last m)) = ∑ r : Fin (m + 1), P (S r) := by simp [hsymm]
    _ = ∫⁻ w, (∑ r : Fin (m + 1), (S r).indicator (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) w) ∂P :=
          sum_measure_eq_lintegral_indicator P Finset.univ hSm
    _ ≤ ∫⁻ _w, ((m - k : ℕ) : ℝ≥0∞) ∂P := lintegral_mono (sum_indicator_succAbove_exceedance_le hk)
    _ = ((m - k : ℕ) : ℝ≥0∞) := by simp
  have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top (m - k)) hsum_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_natCast, ← Measure.real] at hto
  rw [← hSl, le_div_iff₀' (by positivity)]; exact hto

/-- **Split-conformal marginal coverage (`1_Method.tex`, Section 3.3, general `(Ω, P)` i.i.d.
form — proved under standard Lean axioms alone)** without continuity or tie-breaking on `μU`. -/
theorem splitConformal_marginal_coverage_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p N m : ℕ}
    (hm : 1 ≤ m) {μU : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) {α : ℝ} (hα₁ : α ≤ 1)
    (hαm : 1 ≤ α * (m + 1 : ℝ)) {U : Fin (m + 1) → Ω → EuclideanSpace ℝ (Fin p)}
    (hU : ∀ i, Measurable (U i)) (hmap : ∀ i, P.map (U i) = μU) (hindep : iIndepFun U P) :
    P.real {ω | splitConformalRadius hm d S α hαm (fun j : Fin m ↦ U j.castSucc ω) <
        dirSupport d S (U (Fin.last m) ω)} ≤ α ∧
      1 - α ≤ P.real {ω | dirSupport d S (U (Fin.last m) ω) ≤
        splitConformalRadius hm d S α hαm (fun j : Fin m ↦ U j.castSucc ω)} := by
  let Q : Measure ℝ := μU.map (dirSupport d S)
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_map_of_measurable μU (measurable_dirSupport d S)
  let W : Fin (m + 1) → Ω → ℝ := fun i ω ↦ dirSupport d S (U i ω)
  have hWm : ∀ i, Measurable (W i) := fun i ↦ (measurable_dirSupport d S).comp (hU i)
  have hWmap : ∀ i, P.map (W i) = Q := fun i ↦ by
    change P.map ((dirSupport d S) ∘ (U i)) = Q
    rw [← Measure.map_map (measurable_dirSupport d S) (hU i), hmap i]
  let kFin : Fin m := ⟨splitConformalIndex m α, splitConformalIndex_lt hm hαm⟩
  let E : Set (Fin (m + 1) → ℝ) :=
    {w | TauCeti.orderStatistic kFin (fun j : Fin m ↦ w j.castSucc) < w (Fin.last m)}
  have hEm : MeasurableSet E := measurableSet_lt ((TauCeti.measurable_orderStatistic kFin).comp
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc))
    (measurable_pi_apply (Fin.last m))
  let φ : Ω → Fin (m + 1) → ℝ := fun ω i ↦ W i ω
  have hφm : Measurable φ := measurable_pi_iff.mpr hWm
  have hφ_map : P.map φ = Measure.pi (fun _ : Fin (m + 1) ↦ Q) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hWm i).aemeasurable).mp
      (hindep.comp (fun _ ↦ dirSupport d S) (fun _ ↦ measurable_dirSupport d S)),
      show (fun i : Fin (m + 1) ↦ P.map (W i)) = fun _ ↦ Q from funext hWmap]
  have hexc : P.real (φ ⁻¹' E) ≤ α := by
    rw [← map_measureReal_apply hφm hEm, hφ_map]
    exact (measureReal_pi_orderStatistic_castSucc_lt_last_le
      (splitConformalIndex_lt hm hαm) Q).trans
      ((div_le_iff₀ (by positivity)).mpr (sub_splitConformalIndex_le hm hα₁ hαm))
  have hcov_eq : {ω | dirSupport d S (U (Fin.last m) ω) ≤
      splitConformalRadius hm d S α hαm (fun j : Fin m ↦ U j.castSucc ω)} = (φ ⁻¹' E)ᶜ := by
    ext ω; exact (@not_lt ℝ _ _ _).symm
  refine ⟨hexc, ?_⟩; rw [hcov_eq, probReal_compl_eq_one_sub (hEm.preimage hφm)]; linarith

/-- **Split-conformal marginal coverage (`1_Method.tex`, Section 3.3, product-measure form —
proved under standard Lean axioms alone)** on `Measure.pi (fun _ : Fin (m + 1) ↦ μU)`. -/
theorem splitConformal_marginal_coverage
    {p N m : ℕ} (hm : 1 ≤ m) (μU : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μU]
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) {α : ℝ} (hα₁ : α ≤ 1)
    (hαm : 1 ≤ α * (m + 1 : ℝ)) :
    (Measure.pi fun _ : Fin (m + 1) ↦ μU).real {u : Fin (m + 1) → EuclideanSpace ℝ (Fin p) |
        splitConformalRadius hm d S α hαm (fun j : Fin m ↦ u j.castSucc) <
          dirSupport d S (u (Fin.last m))} ≤ α ∧
      1 - α ≤ (Measure.pi fun _ : Fin (m + 1) ↦ μU).real
        {u : Fin (m + 1) → EuclideanSpace ℝ (Fin p) | dirSupport d S (u (Fin.last m)) ≤
          splitConformalRadius hm d S α hαm (fun j : Fin m ↦ u j.castSucc)} :=
  splitConformal_marginal_coverage_iid hm d S hα₁ hαm
    (U := fun i (u : Fin (m + 1) → EuclideanSpace ℝ (Fin p)) ↦ u i) measurable_pi_apply
    (fun i ↦ (measurePreserving_eval (fun _ : Fin (m + 1) ↦ μU) i).map_eq)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)

end IntegrationAndConformal

/-! ### Concrete 2D Non-Vacuity Witness -/

section Witness

private lemma dkwDeviation_hundred_le_half_of_le_three {M : ℕ} (hM0 : 1 ≤ M) (hM : M ≤ 3) :
    dkwDeviation M 100 (1 / 10) ≤ 1 / 2 := by
  rw [dkwDeviation_def]
  have hpos : (0 : ℝ) < 2 * (M : ℝ) / (1 / 10 : ℝ) := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hM0; positivity
  have hle60 : 2 * (M : ℝ) / (1 / 10 : ℝ) ≤ 4 * 15 := by
    have : (M : ℝ) ≤ 3 := Nat.cast_le.mpr hM; linarith
  have h1 := Real.log_le_log hpos hle60; rw [Real.log_mul (by norm_num) (by norm_num)] at h1
  have hlog : Real.log (2 * (M : ℝ) / (1 / 10 : ℝ)) ≤ 50 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num),
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 by norm_num)]
  rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num at *; linarith
private lemma isENet_witnessProb_twoPoint :
    IsENet witnessProb.d (9 / 5) (witnessProb.q '' witnessProb.X)
      ({!₂[-3 / 5, 0], !₂[2 / 5, 0]} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  let tNeg : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 5, 0]
  let tPos : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, 0]
  have hin (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      ⟪witnessDict i, x⟫_ℝ = if i = 0 then 3 * x 0 else -3 * x 0 := by
    fin_cases i <;> [change ⟪WithLp.toLp 2 ![3, 0], x⟫_ℝ = _;
      change ⟪WithLp.toLp 2 ![-3, 0], x⟫_ℝ = _] <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hd_pm (s s' : EuclideanSpace ℝ (Fin 2)) :
      dictPseudometric witnessDict s s' = 3 * |s 0 - s' 0| := by
    refine le_antisymm ((dictPseudometric_le_iff _ _ _ _).mpr ⟨by positivity, fun i ↦ ?_⟩) ?_
    · fin_cases i <;> (rw [hin]; simp [abs_mul])
    · simpa [hin, abs_mul] using abs_inner_sub_le_dictPseudometric witnessDict s s' 0
  rw [isENet_image_iff]; intro x hx
  change x ∈ Metric.closedBall 0 1 at hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact hsq ▸ pow_le_one₀ (norm_nonneg x) hx
  obtain ⟨hx_lo, hx_hi⟩ :=
    abs_le.mp ((sq_le_one_iff_abs_le_one (x 0)).mp (by nlinarith [sq_nonneg (x 1)]))
  rcases le_total (x 0) 0 with hx0 | hx0
  · refine ⟨tNeg, Finset.mem_insert_self tNeg _, ?_⟩
    change dictPseudometric witnessDict x tNeg ≤ 9 / 5; rw [hd_pm]
    linarith [(abs_le.mpr ⟨by norm_num [tNeg]; linarith, by norm_num [tNeg]; linarith⟩ :
      |x 0 - tNeg 0| ≤ 3 / 5)]
  · refine ⟨tPos, Finset.mem_insert_of_mem (Finset.mem_singleton_self tPos), ?_⟩
    change dictPseudometric witnessDict x tPos ≤ 9 / 5; rw [hd_pm]
    linarith [(abs_le.mpr ⟨by norm_num [tPos]; linarith, by norm_num [tPos]; linarith⟩ :
      |x 0 - tPos 0| ≤ 3 / 5)]

/-- Concrete 2D unit-disk non-vacuity witness (`n = 2, p = 2, N = 2, B = 1, m = 100, δ = 1 / 10,
α = 1 / 2`) on `witnessProb` with uniform law on `[0, 1]^2 ⊆ ℝ^2`, jointly instantiating uniform,
exact-cardinality, Algorithm 1 post-selection, and split-conformal calibration. -/
theorem exists_fin_two_calibration_witness :
    ∃ (μU : Measure (EuclideanSpace ℝ (Fin 2))) (T : Finset (EuclideanSpace ℝ (Fin 2)))
      (hnet : IsENet witnessProb.d (9 / 5) (witnessProb.q '' witnessProb.X) T),
      IsProbabilityMeasure μU ∧ budgetDkwDeviation 2 1 100 (1 / 10) ≤ 1 / 2 ∧
        (9 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin 100 ↦ μU).real
          {u : Fin 100 → EuclideanSpace ℝ (Fin 2) | ∀ S : Finset (Fin 2), S.card ≤ 1 →
            μU.real {v | calibratedRadius witnessProb.d 1 (1 / 10) (1 / 2) u S <
              dirSupport witnessProb.d S v} ≤ 1 / 2} ∧
        (9 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin 100 ↦ μU).real
          {u : Fin 100 → EuclideanSpace ℝ (Fin 2) | ∀ S : Finset (Fin 2), S.card = 1 →
            μU.real {v | fixedCardCalibratedRadius witnessProb.d 1 (1 / 10) (1 / 2) u S <
              dirSupport witnessProb.d S v} ≤ 1 / 2} ∧
        (9 / 10 : ℝ) ≤ (Measure.pi fun _ : Fin 100 ↦ μU).real
          {u : Fin 100 → EuclideanSpace ℝ (Fin 2) |
            let S := (adaptiveGreedyRun witnessProb (canonicalRobustMinimizer witnessProb) 1).S
            let r := calibratedRadius witnessProb.d 1 (1 / 10) (1 / 2) u S
            0 ≤ r ∧ μU.real {v | r < dirSupport witnessProb.d S v} ≤ 1 / 2 ∧
              optValGapFun witnessProb.b witnessProb.q witnessProb.d r witnessProb.X S ≤
                r * (T.sup' (hnet.nonempty_of_nonempty
                  (witnessProb.nonempty_X.image witnessProb.q)) (alignDeficit witnessProb.d S) +
                  2 * (9 / 5)) ∧
              ∃ xStar ∈ witnessProb.X, IsMinOn
                (robustObjFun witnessProb.b witnessProb.q witnessProb.d r S) witnessProb.X xStar} ∧
        (Measure.pi fun _ : Fin 101 ↦ μU).real {u : Fin 101 → EuclideanSpace ℝ (Fin 2) |
          splitConformalRadius (by omega : 1 ≤ 100) witnessProb.d {1} (1 / 2)
            (by norm_num : 1 ≤ (1 / 2 : ℝ) * (100 + 1 : ℝ)) (fun j : Fin 100 ↦ u j.castSucc) <
            dirSupport witnessProb.d {1} (u (Fin.last 100))} ≤ 1 / 2 := by
  let μ₀ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
  let μU : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map (WithLp.toLp 2)
  have hprob : IsProbabilityMeasure μU :=
    isProbabilityMeasure_map_of_measurable μ₀ (WithLp.measurable_toLp 2 (Fin 2 → ℝ))
  have hη : budgetDkwDeviation 2 1 100 (1 / 10) ≤ 1 / 2 := by
    rw [budgetDkwDeviation_def]
    exact dkwDeviation_hundred_le_half_of_le_three (by decide) (by decide)
  have hη_ex := dkwDeviation_hundred_le_half_of_le_three (M := Nat.choose 2 1)
    (by decide) (by decide)
  have h910 : (9 / 10 : ℝ) = 1 - (1 / 10 : ℝ) := by norm_num
  refine ⟨μU, {!₂[-3 / 5, 0], !₂[2 / 5, 0]}, isENet_witnessProb_twoPoint, hprob, hη, ?_, ?_, ?_,
    (splitConformal_marginal_coverage (m := 100) (by omega) μU witnessProb.d {1}
      (by norm_num) (by norm_num)).1⟩
  · rw [h910]; exact finite_sample_directional_calibration μU witnessProb.d 1 (by omega)
      (by norm_num) hη
  · rw [h910]; exact finite_sample_directional_calibration_exact_card μU witnessProb.d (by omega)
      (by omega) (by norm_num) hη_ex
  · rw [h910]; exact adaptiveGreedy_calibration_and_certificate witnessProb.nonempty_X
      witnessProb.isCompact_X witnessProb.continuousOn_b witnessProb.continuousOn_q witnessProb.d
      isENet_witnessProb_twoPoint 1 (by omega)
      (U := fun j (u : Fin 100 → EuclideanSpace ℝ (Fin 2)) ↦ u j) measurable_pi_apply
      (fun j ↦ (measurePreserving_eval (fun _ : Fin 100 ↦ μU) j).map_eq)
      (iIndepFun_pi fun _ ↦ aemeasurable_id) (fun _ ↦ witnessProb)
      (fun _ ↦ canonicalRobustMinimizer witnessProb) (by norm_num) hη

end Witness
end Papers.arxiv_2606_14648
