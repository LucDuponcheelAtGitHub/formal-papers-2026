module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Dataset Formulation, Confusion Matrices, and Downstream Score Functions

This module formalizes the finite-population categorical label-auditing setup and downstream score
functions from `arXiv:2610.33262v2`:

- **Labeled populations and confusion matrices**: records partitioned into strata with known
  submitted labels `y_i` and unknown verified labels `v_i`, confusion matrix counts `C⋆_{rs}`,
  row totals `N_r`, column abundances `m_s(C)`, and corrected label proportions `p(C)`.
- **Linear scores and ratios**: contribution-matrix linear scores `θ⋆ = N⁻¹ ∑ D_{y_i,v_i}` with
  confusion-matrix identity, the binary mislabel rate, and ratio scores `⟨U, C⟩ / ⟨W, C⟩`.
- **Biodiversity multimetric and CIFAR-10N tail metrics**: richness `P₁`, Shannon entropy `H(p)`
  and Hill–Shannon diversity `P₂ = exp H(p)`, taxonomic diversity `P₃`, worst-`k` classwise
  precision `g_prec`, and worst-`k` taxonomic risk `g_tax`.
- **Minimax relative-error reporting (`ent:prop:report`) and bounded curvature**: optimal harmonic
  point report `2 P̲ P̄ / (P̲ + P̄)` and equivalence of relative half-width `≤ ρ` with
  log-width `U - L ≤ log ((1 + ρ) / (1 - ρ))`, plus second-order Taylor remainder bounds and
  unboundedness of the second derivative of Shannon entropy near zero.

## Main declarations

- `Papers.arxiv_2610_33262.LabeledPopulation`
- `Papers.arxiv_2610_33262.confusionMatrix`, `Papers.arxiv_2610_33262.correctedProp`,
  `Papers.arxiv_2610_33262.correctedProp_mem_stdSimplex`
- `Papers.arxiv_2610_33262.linearScore`,
  `Papers.arxiv_2610_33262.linearScore_eq_confusion_sum`
- `Papers.arxiv_2610_33262.BiodiversityGroups`,
  `Papers.arxiv_2610_33262.richnessPillar`, `Papers.arxiv_2610_33262.shannonVec`,
  `Papers.arxiv_2610_33262.hillShannonDiversity`,
  `Papers.arxiv_2610_33262.taxonomicDiversityPillar`
- `Papers.arxiv_2610_33262.worstKPrecision`,
  `Papers.arxiv_2610_33262.worstKTaxonomicRisk`
- `Papers.arxiv_2610_33262.harmonicReport_minimax_relError`,
  `Papers.arxiv_2610_33262.relMarginOfError_exp_eq_tanh`,
  `Papers.arxiv_2610_33262.relMarginOfError_exp_le_iff`
- `Papers.arxiv_2610_33262.ratioScore_eq_iff_linear_zero`,
  `Papers.arxiv_2610_33262.taylor_firstOrder_bound_of_abs_deriv2_le`,
  `Papers.arxiv_2610_33262.taylor_firstOrder_bound_vec`,
  `Papers.arxiv_2610_33262.shannon_secondDeriv_unbounded`

## Source correspondence

- `sections/problem.tex`: `LabeledPopulation`, `confusionMatrix`,
  `rowCount`, `submittedLabels`.
- `sections/auditing_linear.tex`: `mislabelMatrix`, `linearScore`,
  `linearScore_eq_confusion_sum`.
- `appendices/top_of_appendix.tex`: `BiodiversityGroups`,
  `colAbundance`, `correctedProp`, `withinGroupAbundance`, `richnessPillar`,
  `hillShannonDiversity`, `taxonomicDiversityPillar`.
- `appendices/algos_experiments.tex`: `classPrecision`,
  `worstKPrecision`, `classTaxonomicRisk`, `worstKTaxonomicRisk`.
- `appendices/confidence_sequences_appendices.tex`:
  `relMarginOfError`, `harmonicReport`, `harmonicReport_minimax_relError`,
  `relMarginOfError_exp_eq_tanh`, `relMarginOfError_exp_le_iff`.
- `appendices/confidence_sequences_appendices.tex`: `ratioScore`,
  `ratioScore_eq_iff_linear_zero`, `taylor_firstOrder_bound_of_abs_deriv2_le`,
  `taylor_firstOrder_bound_vec`, `shannon_secondDeriv_unbounded`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2610_33262

/-! ### Finite-population dataset, strata, and confusion matrix -/

/-- A finite labeled dataset with `N` records, full label vocabulary `L`, submitted labels
`submitted : I → L`, and audit strata `stratum : I → G` refining the submitted-label partition
via `stratumRow : G → L`. -/
structure LabeledPopulation (I L G : Type*) [Fintype I] [Fintype L] [Fintype G] where
  /-- Nonemptiness of the dataset records (`N ≥ 1`). -/
  nonemptyRecords : Nonempty I
  /-- Nonemptiness of the label vocabulary (`|L| ≥ 1`). -/
  nonemptyLabels : Nonempty L
  /-- Known submitted label `y_i ∈ L` of each record `i ∈ I`. -/
  submitted : I → L
  /-- Audit stratum `g_i ∈ G` containing record `i ∈ I`. -/
  stratum : I → G
  /-- Submitted label `r(g) ∈ L` shared by all records in stratum `g`. -/
  stratumRow : G → L
  /-- Every record in stratum `g` shares the submitted label `r(g)`. -/
  submitted_eq_stratumRow : ∀ i, submitted i = stratumRow (stratum i)

section ConfusionAndLinear

variable {I L G : Type*} [Fintype I] [Fintype L] [Fintype G]

/-- Total dataset size `N = Fintype.card I`. -/
def popSize (_pop : LabeledPopulation I L G) : ℕ := Fintype.card I

lemma popSize_def (pop : LabeledPopulation I L G) : popSize pop = Fintype.card I := by rfl

lemma popSize_pos (pop : LabeledPopulation I L G) : 0 < popSize pop :=
  @Fintype.card_pos I _ pop.nonemptyRecords

/-- Number of labels `|L| = Fintype.card L`. -/
def labelCard (_pop : LabeledPopulation I L G) : ℕ := Fintype.card L

lemma labelCard_def (pop : LabeledPopulation I L G) : labelCard pop = Fintype.card L := by rfl

lemma labelCard_pos (pop : LabeledPopulation I L G) : 0 < labelCard pop :=
  @Fintype.card_pos L _ pop.nonemptyLabels

/-- Active set `ℛ ⊆ ℒ` of submitted labels appearing in `pop`. -/
def submittedLabels [DecidableEq L] (pop : LabeledPopulation I L G) : Finset L :=
  Finset.univ.image pop.submitted

lemma mem_submittedLabels_iff [DecidableEq L] (pop : LabeledPopulation I L G) (r : L) :
    r ∈ submittedLabels pop ↔ ∃ i : I, pop.submitted i = r := by
  simp [submittedLabels]

/-- Known row count `N_r = #{i : y_i = r}` of records submitted with label `r`. -/
def rowCount [DecidableEq L] (pop : LabeledPopulation I L G) (r : L) : ℕ :=
  #{i : I | pop.submitted i = r}

lemma rowCount_def [DecidableEq L] (pop : LabeledPopulation I L G) (r : L) :
    rowCount pop r = #{i : I | pop.submitted i = r} := by rfl

lemma rowCount_pos_of_mem [DecidableEq L] {pop : LabeledPopulation I L G} {r : L}
    (hr : r ∈ submittedLabels pop) : 0 < rowCount pop r := by
  obtain ⟨i, hi⟩ := (mem_submittedLabels_iff pop r).mp hr
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- True submitted-to-verified confusion matrix `C⋆_{rs} = #{i : y_i = r ∧ v_i = s}`. -/
def confusionMatrix [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (r s : L) : ℕ :=
  #{i : I | pop.submitted i = r ∧ v i = s}

lemma confusionMatrix_def [DecidableEq L] (pop : LabeledPopulation I L G) (v : I → L)
    (r s : L) :
    confusionMatrix pop v r s = #{i : I | pop.submitted i = r ∧ v i = s} := by rfl

/-- Row sums of `confusionMatrix` recover the known submitted-label counts `N_r`. -/
@[simp]
theorem sum_confusionMatrix_row [DecidableEq L] (pop : LabeledPopulation I L G)
    (v : I → L) (r : L) :
    ∑ s : L, confusionMatrix pop v r s = rowCount pop r := by
  classical
  simp only [confusionMatrix, rowCount]
  have hpart : (Finset.univ.filter fun i : I ↦ pop.submitted i = r) =
      Finset.univ.biUnion (fun s : L ↦ Finset.univ.filter
        fun i : I ↦ pop.submitted i = r ∧ v i = s) := by
    ext i; simp
  rw [hpart, Finset.card_biUnion]
  intro s₁ _ s₂ _ hne
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  exact hne (hi₁.2.symm.trans hi₂.2)

/-- Total sum of row counts equals the dataset size `N`. -/
@[simp]
theorem sum_rowCount [DecidableEq L] (pop : LabeledPopulation I L G) :
    ∑ r : L, rowCount pop r = Fintype.card I := by
  classical
  simp only [rowCount]
  have hpart : (Finset.univ : Finset I) = Finset.univ.biUnion
      (fun r : L ↦ Finset.univ.filter fun i : I ↦ pop.submitted i = r) := by
    ext i; simp
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset L), ∀ r₂ ∈ (Finset.univ : Finset L), r₁ ≠ r₂ →
      Disjoint (Finset.univ.filter fun i : I ↦ pop.submitted i = r₁)
        (Finset.univ.filter fun i : I ↦ pop.submitted i = r₂) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)
  calc ∑ r : L, #{i : I | pop.submitted i = r}
      = (Finset.univ.biUnion fun r : L ↦
          Finset.univ.filter fun i : I ↦ pop.submitted i = r).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset I).card := by rw [← hpart]
    _ = Fintype.card I := Finset.card_univ

/-- Total sum of all confusion-matrix entries equals the dataset size `N`. -/
theorem sum_confusionMatrix_all [DecidableEq L] (pop : LabeledPopulation I L G)
    (v : I → L) :
    ∑ r : L, ∑ s : L, confusionMatrix pop v r s = Fintype.card I := by
  simp only [sum_confusionMatrix_row, sum_rowCount]

/-- Contribution matrix for the scalar mislabel rate: `D_{rs} = 1` iff `r ≠ s`. -/
def mislabelMatrix (L : Type*) [DecidableEq L] : L → L → ℝ :=
  fun r s ↦ if r ≠ s then 1 else 0

lemma mislabelMatrix_apply {L : Type*} [DecidableEq L] (r s : L) :
    mislabelMatrix L r s = if r ≠ s then 1 else 0 := by rfl

lemma mislabelMatrix_mem_Icc {L : Type*} [DecidableEq L] (r s : L) :
    mislabelMatrix L r s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : r = s <;> simp [mislabelMatrix, h]

/-- True finite-population linear score `θ⋆ = N⁻¹ ∑_{i ∈ I} D_{y_i, v_i}`. -/
noncomputable def linearScore (pop : LabeledPopulation I L G) (D : L → L → ℝ)
    (v : I → L) : ℝ :=
  (∑ i : I, D (pop.submitted i) (v i)) / (Fintype.card I : ℝ)

lemma linearScore_def (pop : LabeledPopulation I L G) (D : L → L → ℝ) (v : I → L) :
    linearScore pop D v = (∑ i : I, D (pop.submitted i) (v i)) / (Fintype.card I : ℝ) := by rfl

/-- Confusion-matrix representation of a linear score:
`θ⋆ = N⁻¹ ∑_{r, s} C⋆_{rs} D_{rs}` (`sections/auditing_linear.tex`). -/
theorem linearScore_eq_confusion_sum [DecidableEq L] (pop : LabeledPopulation I L G)
    (D : L → L → ℝ) (v : I → L) :
    linearScore pop D v =
      (∑ r : L, ∑ s : L, (confusionMatrix pop v r s : ℝ) * D r s) /
        (Fintype.card I : ℝ) := by
  classical
  rw [linearScore_def]
  congr 1
  have hrow : ∀ r s : L, (confusionMatrix pop v r s : ℝ) * D r s =
      ∑ i ∈ Finset.univ.filter (fun i : I ↦ pop.submitted i = r ∧ v i = s),
        D (pop.submitted i) (v i) := fun r s ↦ by
    rw [confusionMatrix_def, Finset.sum_congr rfl (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hi.1, hi.2]), Finset.sum_const, nsmul_eq_mul]
  simp_rw [hrow]
  rw [← Finset.sum_product']
  refine (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (L × L)))
    (g := fun i : I ↦ (pop.submitted i, v i))
    (fun _ _ ↦ Finset.mem_univ _) _).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- A linear score with contributions `D r s ∈ [0, 1]` lies in `[0, 1]`. -/
theorem linearScore_mem_Icc (pop : LabeledPopulation I L G) {D : L → L → ℝ}
    (hD : ∀ r s, D r s ∈ Set.Icc (0 : ℝ) 1) (v : I → L) :
    linearScore pop D v ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr (popSize_pos pop)
  rw [linearScore_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hD _ _).1) hN.le, ?_⟩
  rw [div_le_one hN]
  calc ∑ i : I, D (pop.submitted i) (v i)
      ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hD _ _).2
    _ = Fintype.card I := by simp

end ConfusionAndLinear

/-! ### Biodiversity multimetric pillars and Shannon entropy -/

section BiodiversityAndEntropy

variable {L : Type*} [Fintype L]

/-- Corrected species abundance `m_s(C) = ∑_r C_{rs}` for a real-valued confusion matrix `C`. -/
def colAbundance (C : L → L → ℝ) (s : L) : ℝ := ∑ r : L, C r s

lemma colAbundance_def (C : L → L → ℝ) (s : L) :
    colAbundance C s = ∑ r : L, C r s := by rfl

/-- Total count `∑_{r, s} C_{rs}` of a confusion matrix `C`. -/
def matrixTotal (C : L → L → ℝ) : ℝ := ∑ r : L, ∑ s : L, C r s

lemma matrixTotal_def (C : L → L → ℝ) : matrixTotal C = ∑ r : L, ∑ s : L, C r s := by rfl

/-- Corrected population proportion vector `p(C)_s = m_s(C) / (∑_{r, s'} C_{r s'})`. -/
noncomputable def correctedProp (C : L → L → ℝ) (s : L) : ℝ :=
  colAbundance C s / matrixTotal C

lemma correctedProp_def (C : L → L → ℝ) (s : L) :
    correctedProp C s = colAbundance C s / matrixTotal C := by rfl

/-- If `C` is nonnegative with positive total mass, `correctedProp C` lies in the standard
probability simplex `Convexity.StdSimplex ℝ L`. -/
theorem correctedProp_mem_stdSimplex {C : L → L → ℝ} (hC : ∀ r s, 0 ≤ C r s)
    (htot : 0 < matrixTotal C) :
    correctedProp C ∈ Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun s ↦ div_nonneg (Finset.sum_nonneg fun r _ ↦ hC r s) htot.le, ?_⟩
  simp only [correctedProp_def, ← Finset.sum_div]
  have hsum : ∑ s : L, colAbundance C s = matrixTotal C := by
    simp only [colAbundance_def, matrixTotal_def]
    exact Finset.sum_comm
  rw [hsum, div_self htot.ne']

/-- Corrected population proportion for a genuine integer confusion matrix agrees with
`(∑ r, C⋆_{rs}) / N`. -/
theorem correctedProp_confusionMatrix {I G : Type*} [Fintype I] [Fintype G] [DecidableEq L]
    (pop : LabeledPopulation I L G) (v : I → L) (s : L) :
    correctedProp (fun r t ↦ (confusionMatrix pop v r t : ℝ)) s =
      (∑ r : L, (confusionMatrix pop v r s : ℝ)) / (Fintype.card I : ℝ) := by
  simp only [correctedProp_def, colAbundance_def, matrixTotal_def]
  have htot : (∑ r : L, ∑ t : L, (confusionMatrix pop v r t : ℝ)) = (Fintype.card I : ℝ) := by
    exact_mod_cast sum_confusionMatrix_all pop v
  rw [htot]

/-- Shannon entropy `H(p) = - ∑_{s ∈ L} p_s log p_s`
(using `Real.negMulLog`, so `0 * log 0 = 0`). -/
noncomputable def shannonVec (p : L → ℝ) : ℝ := ∑ s : L, Real.negMulLog (p s)

lemma shannonVec_def (p : L → ℝ) : shannonVec p = ∑ s : L, Real.negMulLog (p s) := by rfl

lemma shannonVec_eq_neg_sum_mul_log (p : L → ℝ) :
    shannonVec p = - ∑ s : L, p s * Real.log (p s) := by
  simp [shannonVec_def, Real.negMulLog, Finset.sum_neg_distrib]

/-- Bridge connecting `shannonVec` on a `PMF L` to `InformationTheory.pmfShannonEntropyReal`. -/
theorem shannonVec_pmf_eq (p : PMF L) :
    shannonVec (fun s ↦ (p s).toReal) = InformationTheory.pmfShannonEntropyReal p := by
  rw [shannonVec_def, InformationTheory.pmfShannonEntropyReal_def]

/-- Nonnegativity and logarithmic upper bound `0 ≤ H(p) ≤ log |L|` on the simplex. -/
theorem shannonVec_bounds {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s : L, p s = 1) :
    0 ≤ shannonVec p ∧ shannonVec p ≤ Real.log (Fintype.card L) := by
  classical
  have hle1 : ∀ s, p s ≤ 1 := fun s ↦ hp₁ ▸
    Finset.single_le_sum (fun x _ ↦ hp₀ x) (Finset.mem_univ s)
  have hnn : 0 ≤ shannonVec p := by
    rw [shannonVec_def]
    exact Finset.sum_nonneg fun s _ ↦ Real.negMulLog_nonneg (hp₀ s) (hle1 s)
  let pmfP : PMF L := PMF.ofFintype (fun s ↦ ENNReal.ofReal (p s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp₀ s), hp₁, ENNReal.ofReal_one])
  have hpmf : (fun s ↦ (pmfP s).toReal) = p := funext fun s ↦ by
    simp [pmfP, ENNReal.toReal_ofReal (hp₀ s)]
  have hup : shannonVec p ≤ Real.log (Fintype.card L) := by
    rw [← hpmf, shannonVec_pmf_eq]
    exact InformationTheory.pmfShannonEntropyReal_le_log_card pmfP
  exact ⟨hnn, hup⟩

/-- Nonnegativity and logarithmic upper bound for `shannonVec p` on `Convexity.StdSimplex ℝ L`. -/
theorem shannonVec_bounds_of_mem_stdSimplex {p : L → ℝ}
    (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ L ↦ ⇑t.weights)) :
    0 ≤ shannonVec p ∧ shannonVec p ≤ Real.log (Fintype.card L) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hp
  exact shannonVec_bounds hp.1 hp.2

/-- Nonnegativity and logarithmic upper bound for `shannonVec` on `p : Convexity.StdSimplex ℝ L`. -/
theorem shannonVec_bounds_stdSimplex (p : Convexity.StdSimplex ℝ L) :
    0 ≤ shannonVec p.weights ∧ shannonVec p.weights ≤ Real.log (Fintype.card L) :=
  shannonVec_bounds p.weights_nonneg p.total_of_fintype

/-- Pooled Hill–Shannon diversity `P₂(p) = exp (H(p))` (`appendices/top_of_appendix.tex`). -/
noncomputable def hillShannonDiversity (p : L → ℝ) : ℝ := Real.exp (shannonVec p)

lemma hillShannonDiversity_def (p : L → ℝ) :
    hillShannonDiversity p = Real.exp (shannonVec p) := by rfl

theorem hillShannonDiversity_bounds [Nonempty L] {p : L → ℝ} (hp₀ : ∀ s, 0 ≤ p s)
    (hp₁ : ∑ s : L, p s = 1) :
    1 ≤ hillShannonDiversity p ∧ hillShannonDiversity p ≤ Fintype.card L := by
  obtain ⟨h0, hlog⟩ := shannonVec_bounds hp₀ hp₁
  have hcard : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  rw [hillShannonDiversity_def]
  exact ⟨Real.one_le_exp h0, (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hcard)⟩

/-- Partition of the species vocabulary `L` into disjoint taxonomic groups `G_k` together with
symmetric pairwise taxonomic distances `ω_{ij} ∈ [0, Ω]` (`sec:biodiversity-setting`). -/
structure BiodiversityGroups (L K : Type*) where
  /-- Group assignment partitioning `L` into disjoint subsets `G_k`. -/
  groupOf : L → K
  /-- Pairwise taxonomic distance `ω_{ij}`. -/
  taxDist : L → L → ℝ
  /-- Upper bound `Ω` on taxonomic distance. -/
  maxDist : ℝ
  taxDist_nonneg : ∀ i j, 0 ≤ taxDist i j
  taxDist_symm : ∀ i j, taxDist i j = taxDist j i
  taxDist_le_max : ∀ i j, taxDist i j ≤ maxDist

/-- Species presence indicator `z_s(C) = 1` iff `m_s(C) > 0`. -/
noncomputable def speciesPresent (C : L → L → ℝ) (s : L) : ℝ :=
  by classical exact if 0 < colAbundance C s then 1 else 0

lemma speciesPresent_apply (C : L → L → ℝ) (s : L) :
    speciesPresent C s = by classical exact if 0 < colAbundance C s then 1 else 0 := by rfl

/-- Within-group richness `S_k(C) = ∑_{s ∈ G_k} z_s(C)`. -/
noncomputable def groupRichness {K : Type*} [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) (k : K) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : L ↦ bg.groupOf s = k), speciesPresent C s

lemma groupRichness_def {K : Type*} [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) (k : K) :
    groupRichness bg C k =
      ∑ s ∈ Finset.univ.filter (fun s : L ↦ bg.groupOf s = k), speciesPresent C s := by rfl

/-- Pillar 1: total species richness `P₁(C) = ∑_{G_k ∈ 𝒢} S_k(C)` (`eq:P1`). -/
noncomputable def richnessPillar {K : Type*} [Fintype K] [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) : ℝ :=
  ∑ k : K, groupRichness bg C k

lemma richnessPillar_def {K : Type*} [Fintype K] [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) :
    richnessPillar bg C = ∑ k : K, groupRichness bg C k := by rfl

theorem richnessPillar_eq_sum_present {K : Type*} [Fintype K] [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) :
    richnessPillar bg C = ∑ s : L, speciesPresent C s := by
  simp only [richnessPillar_def, groupRichness_def]
  exact Finset.sum_fiberwise (Finset.univ : Finset L) bg.groupOf (speciesPresent C)

/-- Within-group relative abundance `p^{(G_k)}_s(C) = m_s(C) / ∑_{j ∈ G_k} m_j(C)`
(`eq:groupcomp`). -/
noncomputable def withinGroupAbundance {K : Type*} [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) (k : K) (s : L) : ℝ :=
  if bg.groupOf s = k then
    colAbundance C s /
      ∑ j ∈ Finset.univ.filter (fun j : L ↦ bg.groupOf j = k), colAbundance C j
  else 0

lemma withinGroupAbundance_apply {K : Type*} [DecidableEq K]
    (bg : BiodiversityGroups L K) (C : L → L → ℝ) (k : K) (s : L) :
    withinGroupAbundance bg C k s =
      if bg.groupOf s = k then
        colAbundance C s /
          ∑ j ∈ Finset.univ.filter (fun j : L ↦ bg.groupOf j = k), colAbundance C j
      else 0 := by rfl

/-- Pairwise taxonomic dissimilarity
`Δ(p) = (∑_{i < j} ω_{ij} p_i p_j) / (∑_{i < j} p_i p_j)`
over ordered pairs with a linear order on `L` (`sec:biodiversity-setting`). -/
noncomputable def withinGroupDissimilarity [LinearOrder L] (ω : L → L → ℝ) (p : L → ℝ) : ℝ :=
  (∑ i : L, ∑ j ∈ Finset.univ.filter (fun j : L ↦ i < j), ω i j * p i * p j) /
    (∑ i : L, ∑ j ∈ Finset.univ.filter (fun j : L ↦ i < j), p i * p j)

lemma withinGroupDissimilarity_def [LinearOrder L] (ω : L → L → ℝ) (p : L → ℝ) :
    withinGroupDissimilarity ω p =
      (∑ i : L, ∑ j ∈ Finset.univ.filter (fun j : L ↦ i < j), ω i j * p i * p j) /
        (∑ i : L, ∑ j ∈ Finset.univ.filter (fun j : L ↦ i < j), p i * p j) := by rfl

/-- Pillar 3: taxonomic diversity `P₃(C)` (`eq:P3`). -/
noncomputable def taxonomicDiversityPillar {K : Type*} [Fintype K] [DecidableEq K]
    [LinearOrder L] (bg : BiodiversityGroups L K) (C : L → L → ℝ) : ℝ :=
  withinGroupDissimilarity bg.taxDist (speciesPresent C) +
    ∑ k : K, (groupRichness bg C k / richnessPillar bg C) *
      withinGroupDissimilarity bg.taxDist (withinGroupAbundance bg C k)

lemma taxonomicDiversityPillar_def {K : Type*} [Fintype K] [DecidableEq K]
    [LinearOrder L] (bg : BiodiversityGroups L K) (C : L → L → ℝ) :
    taxonomicDiversityPillar bg C =
      withinGroupDissimilarity bg.taxDist (speciesPresent C) +
        ∑ k : K, (groupRichness bg C k / richnessPillar bg C) *
          withinGroupDissimilarity bg.taxDist (withinGroupAbundance bg C k) := by rfl

/-- Aggregated biodiversity multimetric `M(C) = Φ(P₁(C), P₂(C), P₃(C))`
(`sec:biodiversity-setting`). -/
noncomputable def biodiversityMultimetric {K : Type*} [Fintype K] [DecidableEq K]
    [LinearOrder L] (bg : BiodiversityGroups L K) (Φ : ℝ → ℝ → ℝ → ℝ) (C : L → L → ℝ) : ℝ :=
  Φ (richnessPillar bg C)
    (hillShannonDiversity (correctedProp C))
    (taxonomicDiversityPillar bg C)

lemma biodiversityMultimetric_def {K : Type*} [Fintype K] [DecidableEq K]
    [LinearOrder L] (bg : BiodiversityGroups L K) (Φ : ℝ → ℝ → ℝ → ℝ) (C : L → L → ℝ) :
    biodiversityMultimetric bg Φ C =
      Φ (richnessPillar bg C)
        (hillShannonDiversity (correctedProp C))
        (taxonomicDiversityPillar bg C) := by rfl

end BiodiversityAndEntropy

/-! ### CIFAR-10N worst-k tail metrics -/

section TailScores

variable {L : Type*} [Fintype L]

/-- Classwise precision `p_r(C) = C_{rr} / N_r` for submitted class `r` with `N_r = ∑_s C_{rs}`. -/
noncomputable def classPrecision (C : L → L → ℝ) (r : L) : ℝ :=
  C r r / ∑ s : L, C r s

lemma classPrecision_def (C : L → L → ℝ) (r : L) :
    classPrecision C r = C r r / ∑ s : L, C r s := by rfl

/-- Classwise taxonomic risk `τ_r(C) = N_r⁻¹ ∑_s C_{rs} d_{rs}`. -/
noncomputable def classTaxonomicRisk (d : L → L → ℝ) (C : L → L → ℝ) (r : L) : ℝ :=
  (∑ s : L, C r s * d r s) / ∑ s : L, C r s

lemma classTaxonomicRisk_def (d : L → L → ℝ) (C : L → L → ℝ) (r : L) :
    classTaxonomicRisk d C r = (∑ s : L, C r s * d r s) / ∑ s : L, C r s := by rfl

/-- Worst-`k` classwise precision over active submitted classes `R` with `k ≤ #R`:
`g_prec(C) = min_{S ⊆ R, |S| = k} k⁻¹ ∑_{r ∈ S} p_r(C)` (`app:cifar-tail-settings`). -/
noncomputable def worstKPrecision (R : Finset L) (k : ℕ) (_hk : 0 < k)
    (hR : k ≤ R.card) (C : L → L → ℝ) : ℝ :=
  (R.powersetCard k).inf' (Finset.powersetCard_nonempty.mpr hR)
    fun S ↦ (∑ r ∈ S, classPrecision C r) / (k : ℝ)

lemma worstKPrecision_def (R : Finset L) (k : ℕ) (hk : 0 < k)
    (hR : k ≤ R.card) (C : L → L → ℝ) :
    worstKPrecision R k hk hR C =
      (R.powersetCard k).inf' (Finset.powersetCard_nonempty.mpr hR)
        fun S ↦ (∑ r ∈ S, classPrecision C r) / (k : ℝ) := by rfl

lemma worstKPrecision_le {R : Finset L} {k : ℕ} (hk : 0 < k) (hR : k ≤ R.card)
    (C : L → L → ℝ) {S : Finset L} (hSR : S ⊆ R) (hSc : S.card = k) :
    worstKPrecision R k hk hR C ≤ (∑ r ∈ S, classPrecision C r) / (k : ℝ) := by
  rw [worstKPrecision_def]
  exact Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨hSR, hSc⟩)

/-- Worst-`k` taxonomic risk over active submitted classes `R` with `k ≤ #R`:
`g_tax(C) = max_{S ⊆ R, |S| = k} k⁻¹ ∑_{r ∈ S} τ_r(C)` (`app:cifar-tail-settings`). -/
noncomputable def worstKTaxonomicRisk (R : Finset L) (k : ℕ) (_hk : 0 < k)
    (hR : k ≤ R.card) (d : L → L → ℝ) (C : L → L → ℝ) : ℝ :=
  (R.powersetCard k).sup' (Finset.powersetCard_nonempty.mpr hR)
    fun S ↦ (∑ r ∈ S, classTaxonomicRisk d C r) / (k : ℝ)

lemma worstKTaxonomicRisk_def (R : Finset L) (k : ℕ) (hk : 0 < k)
    (hR : k ≤ R.card) (d : L → L → ℝ) (C : L → L → ℝ) :
    worstKTaxonomicRisk R k hk hR d C =
      (R.powersetCard k).sup' (Finset.powersetCard_nonempty.mpr hR)
        fun S ↦ (∑ r ∈ S, classTaxonomicRisk d C r) / (k : ℝ) := by rfl

lemma le_worstKTaxonomicRisk {R : Finset L} {k : ℕ} (hk : 0 < k)
    (hR : k ≤ R.card) (d : L → L → ℝ) (C : L → L → ℝ) {S : Finset L} (hSR : S ⊆ R)
    (hSc : S.card = k) :
    (∑ r ∈ S, classTaxonomicRisk d C r) / (k : ℝ) ≤ worstKTaxonomicRisk R k hk hR d C := by
  rw [worstKTaxonomicRisk_def]
  exact Finset.le_sup' (fun S ↦ (∑ r ∈ S, classTaxonomicRisk d C r) / (k : ℝ))
    (Finset.mem_powersetCard.mpr ⟨hSR, hSc⟩)

end TailScores

/-! ### Minimax relative-error point reporting (`ent:prop:report`) -/

section PointReport

/-- Relative margin of error `(b - a) / (a + b)` of an interval `[a, b]` (`sec:nonlinear-results`).
-/
noncomputable def relMarginOfError (a b : ℝ) : ℝ := (b - a) / (a + b)

lemma relMarginOfError_def (a b : ℝ) : relMarginOfError a b = (b - a) / (a + b) := by rfl

/-- Harmonic midpoint report `x⋆ = 2 P̲ P̄ / (P̲ + P̄)` minimizing worst-case relative error on
`[P̲, P̄]` (`ent:prop:report`). -/
noncomputable def harmonicReport (l u : ℝ) : ℝ := 2 * l * u / (l + u)

lemma harmonicReport_def (l u : ℝ) : harmonicReport l u = 2 * l * u / (l + u) := by rfl

/-- Worst-case relative error on `[P̲, P̄]` of a candidate point report `x`, realized at the
endpoints `P̲` and `P̄`. -/
noncomputable def worstRelError (l u x : ℝ) : ℝ := max (|x - l| / l) (|x - u| / u)

lemma worstRelError_def (l u x : ℝ) :
    worstRelError l u x = max (|x - l| / l) (|x - u| / u) := by rfl

/-- For `P ∈ [P̲, P̄]`, `|x - P| / P` is bounded by `worstRelError P̲ P̄ x`. -/
theorem abs_sub_div_le_worstRelError {l u x P : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hPl : l ≤ P) (hPu : P ≤ u) :
    |x - P| / P ≤ worstRelError l u x := by
  have hu : 0 < u := hl.trans_le hlu
  have hP : 0 < P := hl.trans_le hPl
  rw [worstRelError_def, le_max_iff]
  rcases le_or_gt x 0 with hx0 | hx0
  · left
    have h1 : |x - P| = P - x := by
      rw [abs_of_nonpos (by linarith), neg_sub]
    have h2 : |x - l| = l - x := by
      rw [abs_of_nonpos (by linarith), neg_sub]
    rw [h1, h2, div_le_div_iff₀ hP hl]
    nlinarith
  · rcases le_total x P with hle | hge
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have h1 : (P - x) / P ≤ (u - x) / u := by
        rw [div_le_div_iff₀ hP hu]
        nlinarith
      have h2 : (u - x) / u ≤ |x - u| / u := by
        refine div_le_div_of_nonneg_right ?_ hu.le
        rw [abs_sub_comm]
        exact le_abs_self (u - x)
      exact h1.trans h2
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 : (x - P) / P ≤ (x - l) / l := by
        rw [div_le_div_iff₀ hP hl]
        nlinarith
      exact h1.trans (div_le_div_of_nonneg_right (le_abs_self _) hl.le)

/-- **Proposition `ent:prop:report` (Minimax point value)**: For `0 < P̲ ≤ P̄`, the report
`x⋆ = 2 P̲ P̄ / (P̲ + P̄)` achieves worst-case relative error `(P̄ - P̲) / (P̄ + P̲)`, and no real
report achieves strictly smaller worst-case relative error. -/
theorem harmonicReport_minimax_relError {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    worstRelError l u (harmonicReport l u) = relMarginOfError l u ∧
      ∀ x : ℝ, relMarginOfError l u ≤ worstRelError l u x := by
  have hu : 0 < u := hl.trans_le hlu
  have hsum : 0 < l + u := add_pos hl hu
  have hl_diff : harmonicReport l u - l = l * (u - l) / (l + u) := by
    rw [harmonicReport_def]; field_simp [hsum.ne']; ring
  have hu_diff : u - harmonicReport l u = u * (u - l) / (l + u) := by
    rw [harmonicReport_def]; field_simp [hsum.ne']; ring
  have hval : worstRelError l u (harmonicReport l u) = relMarginOfError l u := by
    rw [worstRelError_def, relMarginOfError_def]
    have h1 : |harmonicReport l u - l| / l = (u - l) / (l + u) := by
      rw [hl_diff, abs_of_nonneg (div_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hlu)) hsum.le)]
      field_simp [hl.ne', hsum.ne']
    have h2 : |harmonicReport l u - u| / u = (u - l) / (l + u) := by
      rw [abs_sub_comm, hu_diff,
        abs_of_nonneg (div_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hlu)) hsum.le)]
      field_simp [hu.ne', hsum.ne']
    rw [h1, h2, max_self]
  refine ⟨hval, fun x ↦ ?_⟩
  rw [worstRelError_def, relMarginOfError_def, le_max_iff]
  by_contra hnot
  push Not at hnot
  have hxl_abs : |x - l| < l * ((u - l) / (l + u)) := (div_lt_iff₀' hl).mp hnot.1
  have hxl : x - l < l * (u - l) / (l + u) := by
    simpa only [mul_div_assoc] using (le_abs_self (x - l)).trans_lt hxl_abs
  have hux_abs : |u - x| < u * ((u - l) / (l + u)) := by
    rw [abs_sub_comm]
    exact (div_lt_iff₀' hu).mp hnot.2
  have hux : u - x < u * (u - l) / (l + u) := by
    simpa only [mul_div_assoc] using (le_abs_self (u - x)).trans_lt hux_abs
  have hsum_lt : (u - l) < (l + u) * (u - l) / (l + u) := by
    calc u - l = (x - l) + (u - x) := by ring
      _ < l * (u - l) / (l + u) + u * (u - l) / (l + u) := add_lt_add hxl hux
      _ = (l + u) * (u - l) / (l + u) := by ring
  rw [mul_div_cancel_left₀ _ hsum.ne'] at hsum_lt
  exact (lt_irrefl _) hsum_lt

/-- On exponential endpoints `[exp L, exp U]`, the relative margin of error equals
`tanh ((U - L) / 2)`. -/
theorem relMarginOfError_exp_eq_tanh (L U : ℝ) :
    relMarginOfError (Real.exp L) (Real.exp U) = Real.tanh ((U - L) / 2) := by
  rw [relMarginOfError_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have heL : Real.exp L ≠ 0 := Real.exp_ne_zero L
  have hep : 0 < Real.exp ((U - L) / 2) := Real.exp_pos _
  have hhalf : Real.exp ((U - L) / 2) * Real.exp ((U - L) / 2) = Real.exp (U - L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-((U - L) / 2)) = (Real.exp ((U - L) / 2))⁻¹ := Real.exp_neg _
  have hnum : Real.exp U - Real.exp L = Real.exp L * (Real.exp (U - L) - 1) := by
    rw [Real.exp_sub]; field_simp [heL]
  have hden : Real.exp L + Real.exp U = Real.exp L * (Real.exp (U - L) + 1) := by
    rw [Real.exp_sub]; field_simp [heL]; ring
  rw [hnum, hden, mul_div_mul_left _ _ heL, hneg, ← hhalf]
  field_simp [hep.ne']

/-- Log-width threshold characterization (`ent:prop:report`): for `ρ ∈ (0, 1)`,
`(exp U - exp L) / (exp L + exp U) ≤ ρ ↔ U - L ≤ 2 * Real.artanh ρ`
(and at `ρ = 0.05`, `2 * Real.artanh 0.05 = Real.log (21 / 19)`). -/
theorem relMarginOfError_exp_le_iff {L U ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    relMarginOfError (Real.exp L) (Real.exp U) ≤ ρ ↔
      U - L ≤ Real.log ((1 + ρ) / (1 - ρ)) := by
  have heL : 0 < Real.exp L := Real.exp_pos L
  have heU : 0 < Real.exp U := Real.exp_pos U
  have hsum : 0 < Real.exp L + Real.exp U := add_pos heL heU
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1pρ : 0 < 1 + ρ := by linarith
  rw [relMarginOfError_def, div_le_iff₀ hsum]
  have hlin : Real.exp U - Real.exp L ≤ ρ * (Real.exp L + Real.exp U) ↔
      Real.exp (U - L) ≤ (1 + ρ) / (1 - ρ) := by
    rw [Real.exp_sub, div_le_div_iff₀ heL h1mρ]
    constructor <;> intro h <;> nlinarith
  refine hlin.trans ?_
  nth_rw 1 [← Real.exp_log (div_pos h1pρ h1mρ)]
  exact Real.exp_le_exp

/-- Exact 5% relative-accuracy threshold from `ent:prop:report`: `U - L ≤ log (21 / 19)`. -/
theorem relMarginOfError_exp_le_five_pct_iff (L U : ℝ) :
    relMarginOfError (Real.exp L) (Real.exp U) ≤ (5 / 100 : ℝ) ↔
      U - L ≤ Real.log (21 / 19 : ℝ) := by
  have h := relMarginOfError_exp_le_iff (L := L) (U := U) (ρ := 5 / 100)
    (by norm_num) (by norm_num)
  have hnum : (1 + (5 / 100 : ℝ)) / (1 - (5 / 100 : ℝ)) = 21 / 19 := by norm_num
  rwa [hnum] at h

end PointReport

/-! ### Ratio scores and bounded-curvature approximations (`app:scores`) -/

section RatioAndCurvature

variable {L : Type*} [Fintype L]

/-- Entrywise Frobenius inner product `⟨A, B⟩ = ∑_{r, s} A_{rs} B_{rs}` (`app:scores`). -/
def matrixInner (A B : L → L → ℝ) : ℝ := ∑ r : L, ∑ s : L, A r s * B r s

lemma matrixInner_def (A B : L → L → ℝ) :
    matrixInner A B = ∑ r : L, ∑ s : L, A r s * B r s := by rfl

/-- Ratio score `g(C) = ⟨U, C⟩ / ⟨W, C⟩` (`app:scores`), covering recall and `F₁`. -/
noncomputable def ratioScore (U W C : L → L → ℝ) : ℝ := matrixInner U C / matrixInner W C

lemma ratioScore_def (U W C : L → L → ℝ) :
    ratioScore U W C = matrixInner U C / matrixInner W C := by rfl

/-- Zero-mean linear reformulation for ratio scores (`app:scores`): whenever `⟨W, C⋆⟩ > 0`,
`ρ = g(C⋆)` iff `⟨U - ρ W, C⋆⟩ = 0`. -/
theorem ratioScore_eq_iff_linear_zero {U W C : L → L → ℝ} (hW : 0 < matrixInner W C) (ρ : ℝ) :
    ratioScore U W C = ρ ↔ matrixInner (fun r s ↦ U r s - ρ * W r s) C = 0 := by
  have hlin : matrixInner (fun r s ↦ U r s - ρ * W r s) C =
      matrixInner U C - ρ * matrixInner W C := by
    simp only [matrixInner_def, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [ratioScore_def, hlin, div_eq_iff hW.ne', sub_eq_zero]

/-- Second-order Taylor remainder bound along `[0, 1]`: if `φ` has derivative `φ'` and `φ'` has
derivative `φ''` on `[0, 1]` with `|φ'' t| ≤ γ`, then `|φ 1 - (φ 0 + φ' 0)| ≤ γ / 2`. -/
theorem taylor_firstOrder_bound_of_abs_deriv2_le {φ φ' φ'' : ℝ → ℝ} {γ : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ γ) :
    |φ 1 - (φ 0 + φ' 0)| ≤ γ / 2 := by
  have hdiff' : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t - φ' 0| ≤ γ * t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · have hcont' : ContinuousOn φ' (Set.Icc 0 t) :=
        fun s hs ↦ (h2 s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' ht0 hcont'
        (fun s hs ↦ h2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      have hcb : |φ'' c| ≤ γ := hbd c ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hsub : φ' t - φ' 0 = φ'' c * t := by
        rw [hslope, sub_zero, div_mul_cancel₀ _ ht0.ne']
      rw [hsub, abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_right hcb ht0.le
  let g₁ : ℝ → ℝ := fun t ↦ φ t - (φ 0 + t * φ' 0) - (γ / 2) * t ^ 2
  let g₂ : ℝ → ℝ := fun t ↦ φ t - (φ 0 + t * φ' 0) + (γ / 2) * t ^ 2
  have hg₁ : AntitoneOn g₁ (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · refine fun t ht ↦ ?_
      exact ((h1 t ht).continuousAt.sub
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) |>.sub
        (continuousAt_const.mul (continuous_pow 2).continuousAt)).continuousWithinAt
    · intro t ht
      have hderiv : HasDerivAt g₁ (φ' t - φ' 0 - γ * t) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + s * φ' 0) (φ' 0) t := by
          simpa using ((hasDerivAt_id t).mul_const (φ' 0)).const_add (φ 0)
        have hquad : HasDerivAt (fun s : ℝ ↦ (γ / 2) * s ^ 2) (γ * t) t := by
          have := ((hasDerivAt_pow 2 t).const_mul (γ / 2))
          convert this using 1; ring
        exact ((h1 t (interior_subset ht)).sub hlin).sub hquad
      exact hderiv.hasDerivWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hle := (le_abs_self (φ' t - φ' 0)).trans (hdiff' t ht_mem)
      linarith
  have hg₂ : MonotoneOn g₂ (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    · refine fun t ht ↦ ?_
      exact ((h1 t ht).continuousAt.sub
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) |>.add
        (continuousAt_const.mul (continuous_pow 2).continuousAt)).continuousWithinAt
    · intro t ht
      have hderiv : HasDerivAt g₂ (φ' t - φ' 0 + γ * t) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + s * φ' 0) (φ' 0) t := by
          simpa using ((hasDerivAt_id t).mul_const (φ' 0)).const_add (φ 0)
        have hquad : HasDerivAt (fun s : ℝ ↦ (γ / 2) * s ^ 2) (γ * t) t := by
          have := ((hasDerivAt_pow 2 t).const_mul (γ / 2))
          convert this using 1; ring
        exact ((h1 t (interior_subset ht)).sub hlin).add hquad
      exact hderiv.hasDerivWithinAt
    · intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
      have hle := (neg_le_abs (φ' t - φ' 0)).trans (hdiff' t ht_mem)
      linarith
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hub : g₁ 1 ≤ g₁ 0 := hg₁ h01 h11 zero_le_one
  have hlb : g₂ 0 ≤ g₂ 1 := hg₂ h01 h11 zero_le_one
  simp only [g₁, g₂, one_mul, one_pow, mul_one, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, sub_self] at hub hlb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Multivariate bounded-curvature Taylor remainder bound (`app:scores`): along the segment
`t ↦ r + t • (p - r)`, if `g` has directional derivative `∑ s, grad r s * (p s - r s)` at `0`
and directional second derivative bounded in magnitude by `γ * ∑ s, (p s - r s)^2`, then
`|g p - (g r + ∑ s, grad r s * (p s - r s))| ≤ (γ / 2) * ∑ s, (p s - r s)^2`. -/
theorem taylor_firstOrder_bound_vec {g : (L → ℝ) → ℝ} {grad : (L → ℝ) → L → ℝ}
    {p r : L → ℝ} {γ : ℝ} {φ' φ'' : ℝ → ℝ}
    (hφ'0 : φ' 0 = ∑ s : L, grad r s * (p s - r s))
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ g (fun s ↦ r s + u * (p s - r s))) (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ'' t| ≤ γ * ∑ s : L, (p s - r s) ^ 2) :
    |g p - (g r + ∑ s : L, grad r s * (p s - r s))| ≤
      (γ / 2) * ∑ s : L, (p s - r s) ^ 2 := by
  have hres := taylor_firstOrder_bound_of_abs_deriv2_le h1 h2 hbd
  have hev0 : (fun s : L ↦ r s + 0 * (p s - r s)) = r := funext fun s ↦ by ring
  have hev1 : (fun s : L ↦ r s + 1 * (p s - r s)) = p := funext fun s ↦ by ring
  rw [hev0, hev1, hφ'0] at hres
  linarith

/-- Unboundedness of the second derivative of Shannon entropy (`app:scores`): `p ↦ -1/p` is
unbounded on `(0, 1]`, so Shannon entropy does not have globally bounded curvature. -/
theorem shannon_secondDeriv_unbounded (M : ℝ) :
    ∃ p ∈ Set.Ioc (0 : ℝ) 1, M < |deriv (deriv (fun x : ℝ ↦ -x * Real.log x)) p| := by
  let p : ℝ := min (1 / 2) (1 / (|M| + 2))
  have hp_pos : 0 < p := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hp_le1 : p ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h1 : deriv (fun x : ℝ ↦ -x * Real.log x) =ᶠ[𝓝 p] fun x ↦ -(Real.log x + 1) := by
    filter_upwards [eventually_ne_nhds hp_pos.ne'] with x hx
    have hd : HasDerivAt (fun y : ℝ ↦ -y * Real.log y) (-(Real.log x + 1)) x := by
      convert (Real.hasDerivAt_mul_log hx).const_mul (-1 : ℝ) using 1 <;> ring
    exact hd.deriv
  have hd2 : deriv (deriv (fun x : ℝ ↦ -x * Real.log x)) p = -p⁻¹ := by
    rw [Filter.EventuallyEq.deriv_eq h1]
    have hd : HasDerivAt (fun x : ℝ ↦ -(Real.log x + 1)) (-p⁻¹) p := by
      convert ((Real.hasDerivAt_log hp_pos.ne').add_const (1 : ℝ)).neg using 1
    exact hd.deriv
  refine ⟨p, ⟨hp_pos, hp_le1⟩, ?_⟩
  rw [hd2, abs_neg, abs_of_pos (inv_pos.mpr hp_pos)]
  have hp_le : p ≤ 1 / (|M| + 2) := min_le_right _ _
  have hinv : |M| + 2 ≤ p⁻¹ := by
    rw [one_div] at hp_le
    exact (le_inv_comm₀ (by positivity) hp_pos).mpr hp_le
  linarith [le_abs_self M]

end RatioAndCurvature

end Papers.arxiv_2610_33262
