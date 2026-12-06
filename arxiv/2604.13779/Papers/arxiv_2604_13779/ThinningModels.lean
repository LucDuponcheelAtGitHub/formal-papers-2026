

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelika Silbernagel, Christian H. Weiß,
   "The Integer-valued Moving-Average Random Field", arXiv:2604.13779,
   https://arxiv.org/abs/2604.13779, DOI: https://doi.org/10.1007/s11009-026-10321-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13779.BinomialThinning
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Independence and Multinomial Spread Thinning Models

This module develops the two canonical single-trial cross-dependence models for multivariate
binomial thinning on a finite index type `ι` (`arXiv:2604.13779v3`, Section 4):

1. **Independence thinning model**: coordinates of a single thinning trial are mutually independent
   Bernoulli variables with parameters `β i`, realized by `indepThinMeasure` and
   characterized by `Papers.arxiv_2604_13779.IsIndepThinningModel`.
2. **Multinomial spread thinning model**: when `∑ i, (β i : ℝ) ≤ 1`, a single individual activates
   at most one coordinate via a one-trial multinomial law on `Option ι`
   (`spreadThinMeasure`). Under a Poisson count `N`, the thinned count vector
   `thinSum N Z` has mutually independent Poisson coordinates.

## Main declarations

* **Independence model**: `Papers.arxiv_2604_13779.indepThinMeasure`,
  `Papers.arxiv_2604_13779.IsIndepThinningModel`,
  `Papers.arxiv_2604_13779.isIndepThinningModel_indepThinMeasure`,
  `Papers.arxiv_2604_13779.IsIndepThinningModel.eq_indepThinMeasure`,
  `Papers.arxiv_2604_13779.isIndepThinningModel_iff_eq`,
  `Papers.arxiv_2604_13779.indepThinMeasure_real_both_one_of_ne`,
  `Papers.arxiv_2604_13779.indepThinMeasure_real_both_one_self`,
  `Papers.arxiv_2604_13779.indepThinMeasure_real_both_one_self_gt_sq`,
  `Papers.arxiv_2604_13779.jointPGF_indepThinMeasure`,
  `Papers.arxiv_2604_13779.jointPGF_indepThinMeasure_prod_fin`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_indepThinMeasure_of_abs_le_one`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_indepThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.covariance_thinSum_indepThinMeasure_of_ne`.
* **Spread model and Poisson spread independence**: `Papers.arxiv_2604_13779.spreadSimplex`,
  `Papers.arxiv_2604_13779.IsSpreadThinningModel`,
  `Papers.arxiv_2604_13779.isSpreadThinningModel_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.IsSpreadThinningModel.eq_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.spreadThinMeasure`, `Papers.arxiv_2604_13779.map_eval_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.ae_sum_le_one_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_both_one_of_ne`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_zero`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_single`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_eq_zero_of_ne`,
  `Papers.arxiv_2604_13779.jointPGF_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.jointPGF_spreadThinMeasure_prod_fin`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_spreadThinMeasure_eq_prod_exp`,
  `Papers.arxiv_2604_13779.jointPGF_pi_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.hasLaw_thinSum_spreadThinMeasure_pi_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.iIndepFun_thinSum_spreadThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.hasLaw_eval_thinSum_spreadThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.covariance_thinSum_spreadThinMeasure_of_ne`.

## Source correspondence

* Section 4, Example 4.3 and Equation (4.3): `Papers.arxiv_2604_13779.indepThinMeasure`,
  `Papers.arxiv_2604_13779.IsIndepThinningModel`,
  `Papers.arxiv_2604_13779.IsIndepThinningModel.eq_indepThinMeasure`,
  `Papers.arxiv_2604_13779.indepThinMeasure_real_both_one_of_ne`,
  `Papers.arxiv_2604_13779.indepThinMeasure_real_both_one_self`,
  `Papers.arxiv_2604_13779.covariance_thinSum_indepThinMeasure_of_ne`,
  `Papers.arxiv_2604_13779.jointPGF_indepThinMeasure`,
  `Papers.arxiv_2604_13779.jointPGF_indepThinMeasure_prod_fin`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_indepThinMeasure_of_abs_le_one`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_indepThinMeasure_poissonMeasure`.
* Section 4, Example 4.4, Equation (4.4), and Equation (4.5):
  `Papers.arxiv_2604_13779.IsSpreadThinningModel`,
  `Papers.arxiv_2604_13779.IsSpreadThinningModel.eq_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.spreadSimplex`, `Papers.arxiv_2604_13779.spreadThinMeasure`,
  `Papers.arxiv_2604_13779.map_eval_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.ae_sum_le_one_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_both_one_of_ne`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_zero`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_single`,
  `Papers.arxiv_2604_13779.spreadThinMeasure_real_singleton_eq_zero_of_ne`,
  `Papers.arxiv_2604_13779.covariance_thinSum_spreadThinMeasure_of_ne`,
  `Papers.arxiv_2604_13779.jointPGF_spreadThinMeasure`,
  `Papers.arxiv_2604_13779.jointPGF_spreadThinMeasure_prod_fin`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_spreadThinMeasure_eq_prod_exp`,
  `Papers.arxiv_2604_13779.jointPGF_thinSum_spreadThinMeasure_prod_fin`,
  `Papers.arxiv_2604_13779.iIndepFun.hasLaw_thinSum_spreadThinMeasure_pi_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.iIndepFun_thinSum_spreadThinMeasure_poissonMeasure`,
  `Papers.arxiv_2604_13779.iIndepFun.hasLaw_eval_thinSum_spreadThinMeasure_poissonMeasure`.

-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### Coordinate projections of vector counting sums and cross-covariance -/

section CoordThinSum

@[simp, grind =]
theorem thinSum_pi_apply {Ω ι M : Type*} [AddCommMonoid M] (N : Ω → ℕ)
    (Z : ℕ → Ω → ι → M) (ω : Ω) (i : ι) :
    thinSum N Z ω i = thinSum N (fun r ω' ↦ Z r ω' i) ω := by
  simp [thinSum_apply]

private lemma bernoulliMeasure_nat_real_singleton_one (α : unitInterval) :
    (Ber((1 : ℕ), 0, α)).real {1} = (α : ℝ) := by
  rw [measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem α (measurableSet_singleton 1) rfl (by simp)]
  simp

private lemma ae_le_one_of_bernoulli_eval {ι : Type*} [Countable ι] {ζ : Measure (ι → ℕ)}
    {β : ι → unitInterval} (hmap : ∀ i : ι, ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i)) :
    ∀ᵐ z ∂ζ, ∀ i : ι, z i ≤ 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hcompl : Ber((1 : ℕ), 0, β i) {k : ℕ | k ≤ 1}ᶜ = 0 := by
    rw [bernoulliMeasure_apply_of_notMem_of_notMem (β i) MeasurableSet.of_discrete] <;> simp
  have hpre : ζ ((fun z : ι → ℕ ↦ z i) ⁻¹' {k : ℕ | k ≤ 1}ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete, hmap i, hcompl]
  exact hpre

/-- Cross-covariance between coordinates `i` and `j` of a vector counting sum `thinSum N Z` driven
by an i.i.d. sequence `Z` with common law `ζ` whose `i`-th and `j`-th marginals are `Ber(α₁)` and
`Ber(α₂)`, independent of a square-integrable count `N`. -/
theorem covariance_thinSum_coord {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {Z : ℕ → Ω → ι → ℕ} {ζ : Measure (ι → ℕ)} {i j : ι} {α₁ α₂ : unitInterval}
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) ζ P)
    (hEval₁ : ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, α₁))
    (hEval₂ : ζ.map (fun z ↦ z j) = Ber((1 : ℕ), 0, α₂))
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    (hMem : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (Nat.cast (thinSum N Z ω i) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z ω j) : ℝ); P] =
      (∫ ω, (N ω : ℝ) ∂P) * ζ.real {z | z i = 1 ∧ z j = 1} +
        (Var[fun ω ↦ (N ω : ℝ); P] - ∫ ω, (N ω : ℝ) ∂P) * (α₁ : ℝ) * (α₂ : ℝ) := by
  let pairProj : (ι → ℕ) → ℕ × ℕ := fun z ↦ (z i, z j)
  have hpair : Measurable pairProj := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hIndep_pair : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z (r + 1) ω i, Z (r + 1) ω j)) P := by
    simpa only [pairProj, Function.comp_def] using
      hIndep.comp (fun _ ↦ pairProj) (fun _ ↦ hpair)
  have hIdent_pair : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z r ω i, Z r ω j)) (fun ω ↦ (Z 1 ω i, Z 1 ω j)) P P :=
    fun r hr ↦ ((hLaw r hr).identDistrib (hLaw 1 le_rfl)).comp hpair
  have hLaw₁ : HasLaw (fun ω ↦ Z 1 ω i) Ber((1 : ℕ), 0, α₁) P :=
    HasLaw.comp ⟨(measurable_pi_apply i).aemeasurable, hEval₁⟩ (hLaw 1 le_rfl)
  have hLaw₂ : HasLaw (fun ω ↦ Z 1 ω j) Ber((1 : ℕ), 0, α₂) P :=
    HasLaw.comp ⟨(measurable_pi_apply j).aemeasurable, hEval₂⟩ (hLaw 1 le_rfl)
  have hCount_pair : IndepFun N (fun ω (r : ℕ) ↦ (Z (r + 1) ω i, Z (r + 1) ω j)) P := by
    have hm : Measurable fun (p : ℕ → ι → ℕ) (r : ℕ) ↦ pairProj (p r) :=
      measurable_pi_iff.mpr fun r ↦ hpair.comp (measurable_pi_apply r)
    simpa only [pairProj, Function.comp_def, id_eq] using hCount.comp measurable_id hm
  have hmeas_both : MeasurableSet {z : ι → ℕ | z i = 1 ∧ z j = 1} :=
    ((measurable_pi_apply i) (measurableSet_singleton 1)).inter
      ((measurable_pi_apply j) (measurableSet_singleton 1))
  have hboth : P.real {ω | Z 1 ω i = 1 ∧ Z 1 ω j = 1} = ζ.real {z | z i = 1 ∧ z j = 1} :=
    (hLaw 1 le_rfl).measureReal_eq (p := fun z : ι → ℕ ↦ z i = 1 ∧ z j = 1) hmeas_both
  simp_rw [thinSum_pi_apply]
  rw [covariance_thinSum_eq_add_sub_mul hIndep_pair hIdent_pair hLaw₁ hLaw₂ hCount_pair hMem,
    hboth]

end CoordThinSum

/-! ### Independence thinning model -/

section IndependenceModelPredicate

variable {ι : Type*}

/-- `IsIndepThinningModel ζ β` states that a measure `ζ` on `ι → ℕ` has mutually independent
coordinates with marginal distributions `Ber(β i)`. -/
structure IsIndepThinningModel (ζ : Measure (ι → ℕ)) (β : ι → unitInterval) : Prop where
  /-- Mutual independence of the coordinate evaluations `z ↦ z i` under `ζ`. -/
  indep_coords : iIndepFun (fun i (z : ι → ℕ) ↦ z i) ζ
  /-- Marginal `Ber(β i)` distribution of each coordinate evaluation `z ↦ z i`. -/
  map_eval : ∀ i : ι, ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i)

@[simp, grind =]
theorem isIndepThinningModel_iff (ζ : Measure (ι → ℕ)) (β : ι → unitInterval) :
    IsIndepThinningModel ζ β ↔
      iIndepFun (fun i (z : ι → ℕ) ↦ z i) ζ ∧
      ∀ i : ι, ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Any measure satisfying `IsIndepThinningModel` is a probability measure. -/
theorem IsIndepThinningModel.isProbabilityMeasure {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsIndepThinningModel ζ β) : IsProbabilityMeasure ζ :=
  h.indep_coords.isProbabilityMeasure

/-- Under `IsIndepThinningModel ζ β`, coordinate `i` has law `Ber(β i)`. -/
theorem IsIndepThinningModel.hasLaw_eval {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsIndepThinningModel ζ β) (i : ι) :
    HasLaw (fun z : ι → ℕ ↦ z i) Ber((1 : ℕ), 0, β i) ζ :=
  ⟨(measurable_pi_apply i).aemeasurable, h.map_eval i⟩

/-- Under `IsIndepThinningModel ζ β`, coordinate `i` equals `1` with probability `(β i : ℝ)`. -/
theorem IsIndepThinningModel.measureReal_eq_one {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsIndepThinningModel ζ β) (i : ι) :
    ζ.real {z | z i = 1} = (β i : ℝ) := by
  have hlaw := (h.hasLaw_eval i).measureReal_eq (p := fun k : ℕ ↦ k = 1)
    (measurableSet_singleton 1)
  simpa only [Set.ofPred_eq_eq_singleton, bernoulliMeasure_nat_real_singleton_one] using hlaw

/-- Under `IsIndepThinningModel ζ β`, distinct coordinates `i ≠ j` succeed jointly with probability
`(β i : ℝ) * (β j : ℝ)`. -/
theorem IsIndepThinningModel.measureReal_both_one_of_ne {ζ : Measure (ι → ℕ)}
    {β : ι → unitInterval} (h : IsIndepThinningModel ζ β) {i j : ι} (hij : i ≠ j) :
    ζ.real {z | z i = 1 ∧ z j = 1} = (β i : ℝ) * (β j : ℝ) := by
  have hind : IndepFun (fun z : ι → ℕ ↦ z i) (fun z : ι → ℕ ↦ z j) ζ :=
    h.indep_coords.indepFun hij
  have hset : ({z : ι → ℕ | z i = 1 ∧ z j = 1} : Set (ι → ℕ)) =
      (fun z : ι → ℕ ↦ z i) ⁻¹' {1} ∩ (fun z : ι → ℕ ↦ z j) ⁻¹' {1} := by
    ext z; simp
  rw [hset, measureReal_def,
    hind.measure_inter_preimage_eq_mul {1} {1} (measurableSet_singleton 1)
      (measurableSet_singleton 1),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  exact congrArg₂ (· * ·) (h.measureReal_eq_one i) (h.measureReal_eq_one j)

/-- Under `IsIndepThinningModel ζ β`, the diagonal event `{z | z i = 1 ∧ z i = 1}` has probability
`(β i : ℝ)`. -/
theorem IsIndepThinningModel.measureReal_both_one_self {ζ : Measure (ι → ℕ)}
    {β : ι → unitInterval} (h : IsIndepThinningModel ζ β) (i : ι) :
    ζ.real {z | z i = 1 ∧ z i = 1} = (β i : ℝ) := by
  simpa only [and_self] using h.measureReal_eq_one i

end IndependenceModelPredicate

section IndependenceModel

variable {ι : Type*} [Fintype ι]

/-- Canonical single-trial independence thinning law
$\bigotimes_{i \in \iota} \mathrm{Ber}(\beta_i)$ on `ι → ℕ` with mutually independent Bernoulli
coordinates of parameters `β i`. -/
@[nolint defsWithUnderscore]
def indepThinMeasure (β : ι → unitInterval) : Measure (ι → ℕ) :=
  Measure.pi fun i ↦ Ber((1 : ℕ), 0, β i)

/-- Unfolded product-measure definition of `indepThinMeasure`. -/
theorem indepThinMeasure_def (β : ι → unitInterval) :
    indepThinMeasure β = Measure.pi fun i ↦ Ber((1 : ℕ), 0, β i) :=
  (rfl)

/-- For any parameter family `β : ι → unitInterval`, `indepThinMeasure β` is a probability
measure. -/
instance instIsProbabilityMeasureIndepThinMeasure (β : ι → unitInterval) :
    IsProbabilityMeasure (indepThinMeasure β) := by
  rw [indepThinMeasure_def]
  infer_instance

@[simp]
theorem map_eval_indepThinMeasure (β : ι → unitInterval) (i : ι) :
    (indepThinMeasure β).map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i) := by
  rw [indepThinMeasure_def]
  exact (measurePreserving_eval (fun j ↦ Ber((1 : ℕ), 0, β j)) i).map_eq

/-- Under `indepThinMeasure β`, evaluating at coordinate `i` has law `Ber(β i)`. -/
theorem hasLaw_eval_indepThinMeasure (β : ι → unitInterval) (i : ι) :
    HasLaw (fun z : ι → ℕ ↦ z i) Ber((1 : ℕ), 0, β i) (indepThinMeasure β) :=
  ⟨(measurable_pi_apply i).aemeasurable, map_eval_indepThinMeasure β i⟩

/-- Under `indepThinMeasure β`, the coordinate projections `z ↦ z i` are mutually independent. -/
theorem iIndepFun_eval_indepThinMeasure (β : ι → unitInterval) :
    iIndepFun (fun i (z : ι → ℕ) ↦ z i) (indepThinMeasure β) := by
  rw [indepThinMeasure_def]
  exact iIndepFun_pi (μ := fun i ↦ Ber((1 : ℕ), 0, β i)) fun _ ↦ aemeasurable_id

/-- `indepThinMeasure β` satisfies `IsIndepThinningModel · β`. -/
theorem isIndepThinningModel_indepThinMeasure (β : ι → unitInterval) :
    IsIndepThinningModel (indepThinMeasure β) β :=
  ⟨iIndepFun_eval_indepThinMeasure β, map_eval_indepThinMeasure β⟩

/-- Mutual coordinate independence together with `Ber(β i)` marginals uniquely characterizes
`indepThinMeasure β`. -/
theorem IsIndepThinningModel.eq_indepThinMeasure {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsIndepThinningModel ζ β) : ζ = indepThinMeasure β := by
  have hpi := (h.indep_coords.hasLaw_pi h.hasLaw_eval).map_eq
  have hid : (fun (z : ι → ℕ) (i : ι) ↦ z i) = id := rfl
  rwa [hid, Measure.map_id, ← indepThinMeasure_def] at hpi

/-- A measure on `ι → ℕ` satisfies `IsIndepThinningModel ζ β` if and only if it equals
`indepThinMeasure β`. -/
theorem isIndepThinningModel_iff_eq {ζ : Measure (ι → ℕ)} {β : ι → unitInterval} :
    IsIndepThinningModel ζ β ↔ ζ = indepThinMeasure β :=
  ⟨IsIndepThinningModel.eq_indepThinMeasure, fun h ↦ h ▸ isIndepThinningModel_indepThinMeasure β⟩

/-- Under `indepThinMeasure β`, every coordinate almost surely takes values in `{0, 1}`. -/
theorem ae_le_one_indepThinMeasure (β : ι → unitInterval) :
    ∀ᵐ z ∂indepThinMeasure β, ∀ i : ι, z i ≤ 1 :=
  ae_le_one_of_bernoulli_eval (map_eval_indepThinMeasure β)

@[simp]
theorem indepThinMeasure_real_eq_one (β : ι → unitInterval) (i : ι) :
    (indepThinMeasure β).real {z | z i = 1} = (β i : ℝ) :=
  (isIndepThinningModel_indepThinMeasure β).measureReal_eq_one i

/-- Distinct coordinates `i ≠ j` under `indepThinMeasure β` succeed jointly with probability
`(β i : ℝ) * (β j : ℝ)`. -/
theorem indepThinMeasure_real_both_one_of_ne {β : ι → unitInterval} {i j : ι} (hij : i ≠ j) :
    (indepThinMeasure β).real {z | z i = 1 ∧ z j = 1} = (β i : ℝ) * (β j : ℝ) :=
  (isIndepThinningModel_indepThinMeasure β).measureReal_both_one_of_ne hij

/-- Diagonal joint success probability under `indepThinMeasure β`: when the two coordinates
coincide, `{z | z i = 1 ∧ z i = 1}` has probability `(β i : ℝ)` rather than `(β i : ℝ) ^ 2`. -/
theorem indepThinMeasure_real_both_one_self (β : ι → unitInterval) (i : ι) :
    (indepThinMeasure β).real {z | z i = 1 ∧ z i = 1} = (β i : ℝ) :=
  (isIndepThinningModel_indepThinMeasure β).measureReal_both_one_self i

/-- Whenever `0 < (β i : ℝ)` and `(β i : ℝ) < 1`, the diagonal probability
`(indepThinMeasure β).real {z | z i = 1 ∧ z i = 1}` strictly exceeds `(β i : ℝ) ^ 2`. -/
theorem indepThinMeasure_real_both_one_self_gt_sq {β : ι → unitInterval} {i : ι}
    (h0 : 0 < (β i : ℝ)) (h1 : (β i : ℝ) < 1) :
    (β i : ℝ) ^ 2 < (indepThinMeasure β).real {z | z i = 1 ∧ z i = 1} := by
  rw [indepThinMeasure_real_both_one_self]
  nlinarith

/-- Whenever `0 < (β i : ℝ)` and `(β i : ℝ) < 1`, the diagonal probability
`(indepThinMeasure β).real {z | z i = 1 ∧ z i = 1}` differs from `(β i : ℝ) ^ 2`. -/
theorem indepThinMeasure_real_both_one_self_ne_sq {β : ι → unitInterval} {i : ι}
    (h0 : 0 < (β i : ℝ)) (h1 : (β i : ℝ) < 1) :
    (indepThinMeasure β).real {z | z i = 1 ∧ z i = 1} ≠ (β i : ℝ) ^ 2 :=
  (indepThinMeasure_real_both_one_self_gt_sq h0 h1).ne'

/-- Multivariate probability-generating function of `indepThinMeasure β`: for every `u : ι → ℝ`,
$\mathrm{pgf}_{\mathbf{Z}}(u) = \prod_{i \in \iota} (1 - \beta_i + \beta_i u_i)$. -/
@[simp]
theorem jointPGF_indepThinMeasure (β : ι → unitInterval) (u : ι → ℝ) :
    jointPGF id (indepThinMeasure β) u = ∏ i : ι, (1 - (β i : ℝ) + (β i : ℝ) * u i) := by
  let F : ι → (ι → ℕ) → ℝ := fun i z ↦ u i ^ z i
  have hF_indep : iIndepFun F (indepThinMeasure β) := by
    simpa only [F, Function.comp_def] using
      (iIndepFun_eval_indepThinMeasure β).comp (fun i k ↦ u i ^ k)
        (fun i ↦ measurable_id.const_pow (u i))
  have hF_meas : ∀ i : ι, AEStronglyMeasurable (F i) (indepThinMeasure β) := fun i ↦
    ((measurable_id.const_pow (u i)).comp (measurable_pi_apply i)).aestronglyMeasurable
  rw [jointPGF_def]
  simp only [id_eq]
  change ∫ z, ∏ i : ι, F i z ∂indepThinMeasure β = _
  rw [hF_indep.integral_fun_prod_eq_prod_integral hF_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [F]
  rw [← TauCeti.Probability.pgf_def,
    TauCeti.Probability.HasLaw.pgf_eq (hasLaw_eval_indepThinMeasure β i),
    TauCeti.Probability.pgf_bernoulliMeasure]

/-- Multivariate probability-generating function of any measure satisfying
`IsIndepThinningModel ζ β`. -/
theorem IsIndepThinningModel.jointPGF_eq {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsIndepThinningModel ζ β) (u : ι → ℝ) :
    jointPGF id ζ u = ∏ i : ι, (1 - (β i : ℝ) + (β i : ℝ) * u i) := by
  rw [h.eq_indepThinMeasure, jointPGF_indepThinMeasure]

/-- Double-product specialization of `jointPGF_indepThinMeasure` on the rectangular grid
`Fin (q₁ + 1) × Fin (q₂ + 1)`. -/
theorem jointPGF_indepThinMeasure_prod_fin {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF id (indepThinMeasure β) u =
      ∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
        (1 - (β (i, j) : ℝ) + (β (i, j) : ℝ) * u (i, j)) := by
  rw [jointPGF_indepThinMeasure, Fintype.prod_prod_type]

/-- Random-sum multivariate probability-generating function on `[-1, 1]^ι` when the single-trial
thinning sequence has law `indepThinMeasure β`. -/
theorem iIndepFun.jointPGF_thinSum_indepThinMeasure_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → ℕ} {Z : ℕ → Ω → ι → ℕ} {β : ι → unitInterval}
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P) (hN : AEMeasurable N P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) (indepThinMeasure β) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    jointPGF (thinSum N Z) P u =
      TauCeti.Probability.pgf N P (∏ i : ι, (1 - (β i : ℝ) + (β i : ℝ) * u i)) := by
  rw [iIndepFun.jointPGF_thinSum_of_abs_le_one hIndep hN hLaw hCount hu,
    HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_indepThinMeasure]

/-- All-`u` multivariate probability-generating function of `thinSum N Z` for a `Poi(r)` count `N`
and an independent i.i.d. sequence `Z` with law `indepThinMeasure β`. -/
theorem iIndepFun.jointPGF_thinSum_indepThinMeasure_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (indepThinMeasure β) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) (u : ι → ℝ) :
    jointPGF (thinSum N Z) P u =
      Real.exp ((r : ℝ) * ((∏ i : ι, (1 - (β i : ℝ) + (β i : ℝ) * u i)) - 1)) := by
  rw [iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure hIndep hN hLaw hCount
      (ae_le_one_indepThinMeasure β) u,
    HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_indepThinMeasure]

/-- Under independence thinning (`indepThinMeasure β`), distinct coordinates `i ≠ j` of
`thinSum N Z` have cross-covariance $\mathrm{Var}(N)\,\beta_i \beta_j$. -/
theorem covariance_thinSum_indepThinMeasure_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {Z : ℕ → Ω → ι → ℕ} {β : ι → unitInterval} {i j : ι} (hij : i ≠ j)
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) (indepThinMeasure β) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    (hMem : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (Nat.cast (thinSum N Z ω i) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z ω j) : ℝ); P] =
      Var[fun ω ↦ (N ω : ℝ); P] * (β i : ℝ) * (β j : ℝ) := by
  rw [covariance_thinSum_coord hIndep hLaw (map_eval_indepThinMeasure β i)
      (map_eval_indepThinMeasure β j) hCount hMem,
    indepThinMeasure_real_both_one_of_ne hij]
  ring

end IndependenceModel

/-! ### Multinomial spread thinning model and Poisson spread independence -/

section SpreadModel

variable {ι : Type*} [Fintype ι]

/-- Standard simplex parameter on `Option ι` assigning weight `β i` to each active cell `some i`
and residual weight `1 - ∑ i, (β i : ℝ)` to the inactive cell `none`. -/
@[nolint defsWithUnderscore]
def spreadSimplex (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    StdSimplex ℝ≥0 (Option ι) where
  weights := Finsupp.equivFunOnFinite.symm fun o ↦
    o.elim ⟨1 - ∑ i : ι, (β i : ℝ), sub_nonneg.mpr hβ⟩ fun i ↦ ⟨(β i : ℝ), (β i).2.1⟩
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply NNReal.eq
    rw [Fintype.sum_option, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one]
    exact sub_add_cancel 1 _

/-- Defining `Finsupp`-weight formula for `spreadSimplex`. -/
theorem spreadSimplex_def (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    (spreadSimplex β hβ).weights = Finsupp.equivFunOnFinite.symm fun o ↦
      o.elim ⟨1 - ∑ i : ι, (β i : ℝ), sub_nonneg.mpr hβ⟩ fun i ↦ ⟨(β i : ℝ), (β i).2.1⟩ :=
  (rfl)

@[simp, grind =]
theorem spreadSimplex_weights_some (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadSimplex β hβ).weights (some i) = ⟨(β i : ℝ), (β i).2.1⟩ :=
  (rfl)

@[simp, grind =]
theorem spreadSimplex_weights_none (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    (spreadSimplex β hβ).weights none = ⟨1 - ∑ i : ι, (β i : ℝ), sub_nonneg.mpr hβ⟩ :=
  (rfl)

private lemma multinomialCellProbability_spreadSimplex_some (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadSimplex β hβ).multinomialCellProbability (some i) = β i := by
  apply Subtype.ext
  rw [StdSimplex.coe_multinomialCellProbability, spreadSimplex_weights_some]
  rfl

/-- Single-trial multinomial spread thinning law on `ι → ℕ`, defined by projecting the one-trial
multinomial measure on `Option ι` with parameter `spreadSimplex β hβ` onto the active cells
`some i`. -/
@[nolint defsWithUnderscore]
def spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) : Measure (ι → ℕ) :=
  (TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)).map (fun k i ↦ k (some i))

/-- Unfolded definition of `spreadThinMeasure`. -/
theorem spreadThinMeasure_def (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    spreadThinMeasure β hβ =
      (TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)).map
        (fun k i ↦ k (some i)) :=
  (rfl)

/-- For any parameter family `β` satisfying `∑ i, (β i : ℝ) ≤ 1`, `spreadThinMeasure β hβ` is a
probability measure. -/
instance instIsProbabilityMeasureSpreadThinMeasure (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) : IsProbabilityMeasure (spreadThinMeasure β hβ) := by
  have : IsProbabilityMeasure
      (TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 (spreadSimplex β hβ)
  refine ⟨?_⟩
  rw [spreadThinMeasure_def,
    Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (some i))
      MeasurableSet.univ,
    preimage_univ, measure_univ]

@[simp]
theorem map_eval_spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadThinMeasure β hβ).map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i) := by
  have hm : Measurable fun (k : Option ι → ℕ) (j : ι) ↦ k (some j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (some j)
  rw [spreadThinMeasure_def, Measure.map_map (measurable_pi_apply i) hm]
  change (TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)).map
      (fun k ↦ k (some i)) = Ber((1 : ℕ), 0, β i)
  rw [TauCeti.Probability.map_eval_multinomialMeasure,
    multinomialCellProbability_spreadSimplex_some, binomial_one_eq_bernoulliMeasure]

/-- Under `spreadThinMeasure β hβ`, evaluating at coordinate `i` has law `Ber(β i)`. -/
theorem hasLaw_eval_spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1)
    (i : ι) :
    HasLaw (fun z : ι → ℕ ↦ z i) Ber((1 : ℕ), 0, β i) (spreadThinMeasure β hβ) :=
  ⟨(measurable_pi_apply i).aemeasurable, map_eval_spreadThinMeasure β hβ i⟩

/-- Almost-sure single-cell activation: under `spreadThinMeasure β hβ`, at most one coordinate is
nonzero (`∑ i, z i ≤ 1`). -/
theorem ae_sum_le_one_spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    ∀ᵐ z ∂spreadThinMeasure β hβ, ∑ i : ι, z i ≤ 1 := by
  let μ := TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 (spreadSimplex β hβ)
  have hm_proj : Measurable fun (k : Option ι → ℕ) (i : ι) ↦ k (some i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (some i)
  have hm_set : MeasurableSet {z : ι → ℕ | ∑ i : ι, z i ≤ 1} :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      (measurableSet_Iic)
  rw [spreadThinMeasure_def, ae_map_iff hm_proj.aemeasurable hm_set]
  have hae_sum : ∀ᵐ k ∂μ, ∑ x : Option ι, k x = 1 :=
    ae_iff.mpr ((prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr
      (TauCeti.Probability.multinomialMeasure_sum_eq 1 (spreadSimplex β hβ)))
  filter_upwards [hae_sum] with k hk
  rw [Fintype.sum_option] at hk
  omega

/-- Under `spreadThinMeasure β hβ`, every coordinate almost surely takes values in `{0, 1}`. -/
theorem ae_le_one_spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    ∀ᵐ z ∂spreadThinMeasure β hβ, ∀ i : ι, z i ≤ 1 := by
  filter_upwards [ae_sum_le_one_spreadThinMeasure β hβ] with z hz i
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hz

/-- Distinct coordinates `i ≠ j` cannot be simultaneously active under `spreadThinMeasure β hβ`
(`ℝ≥0∞`-valued measure form). -/
theorem spreadThinMeasure_both_one_of_ne {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    {i j : ι} (hij : i ≠ j) :
    spreadThinMeasure β hβ {z | z i = 1 ∧ z j = 1} = 0 := by
  classical
  refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp (ae_sum_le_one_spreadThinMeasure β hβ))
  simp only [Set.mem_ofPred_eq] at hz ⊢
  have hpair_le : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k : ι, z k :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hij, hz.1, hz.2] at hpair_le
  omega

/-- Vanishing cross-activation for distinct cells (`i ≠ j`): under `spreadThinMeasure β hβ`,
`(spreadThinMeasure β hβ).real {z | z i = 1 ∧ z j = 1} = 0`. -/
theorem spreadThinMeasure_real_both_one_of_ne {β : ι → unitInterval}
    {hβ : ∑ i : ι, (β i : ℝ) ≤ 1} {i j : ι} (hij : i ≠ j) :
    (spreadThinMeasure β hβ).real {z | z i = 1 ∧ z j = 1} = 0 := by
  rw [measureReal_def, spreadThinMeasure_both_one_of_ne hij, ENNReal.toReal_zero]

@[simp]
theorem spreadThinMeasure_real_eq_one (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadThinMeasure β hβ).real {z | z i = 1} = (β i : ℝ) := by
  have h := (hasLaw_eval_spreadThinMeasure β hβ i).measureReal_eq (p := fun k : ℕ ↦ k = 1)
    (measurableSet_singleton 1)
  simpa only [Set.ofPred_eq_eq_singleton, bernoulliMeasure_nat_real_singleton_one] using h

/-- Diagonal activation probability under `spreadThinMeasure β hβ`:
`(spreadThinMeasure β hβ).real {z | z i = 1 ∧ z i = 1} = (β i : ℝ)`. -/
theorem spreadThinMeasure_real_both_one_self (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadThinMeasure β hβ).real {z | z i = 1 ∧ z i = 1} = (β i : ℝ) := by
  simp only [and_self, spreadThinMeasure_real_eq_one]

private def liftSpreadCount (z : ι → ℕ) : Option ι → ℕ :=
  fun x ↦ match x with
    | none => 1 - ∑ i : ι, z i
    | some i => z i

private lemma spreadThinMeasure_singleton_eq_ite (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (z : ι → ℕ) :
    spreadThinMeasure β hβ {z} =
      if ∑ i : ι, z i ≤ 1 then
        TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ) {liftSpreadCount z}
      else 0 := by
  let μ := TauCeti.Probability.multinomialMeasure 1 (spreadSimplex β hβ)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 (spreadSimplex β hβ)
  let proj : (Option ι → ℕ) → (ι → ℕ) := fun k i ↦ k (some i)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (some i)
  let S : Set (Option ι → ℕ) := {k | ∑ x : Option ι, k x = 1}
  have hS_compl : μ Sᶜ = 0 :=
    (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr
      (TauCeti.Probability.multinomialMeasure_sum_eq 1 (spreadSimplex β hβ))
  rw [spreadThinMeasure_def, Measure.map_apply hproj (measurableSet_singleton z),
    ← measure_inter_conull hS_compl]
  split_ifs with hz
  · congr 1
    ext k
    simp only [S, proj, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, hk⟩
      rw [Fintype.sum_option] at hk
      ext (_ | i)
      · simp only [liftSpreadCount]
        omega
      · rfl
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp only [liftSpreadCount, Fintype.sum_option]
      omega
  · convert measure_empty (μ := μ)
    ext k
    simp only [S, proj, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl hk
    rw [Fintype.sum_option] at hk
    exact hz (Nat.le.intro (add_comm (k none) _ ▸ hk))

/-- Real singleton mass of the zero vector under `spreadThinMeasure β hβ`:
`(spreadThinMeasure β hβ).real {0} = 1 - ∑ i, (β i : ℝ)`. -/
@[simp]
theorem spreadThinMeasure_real_singleton_zero (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    (spreadThinMeasure β hβ).real {0} = 1 - ∑ i : ι, (β i : ℝ) := by
  rw [measureReal_def, spreadThinMeasure_singleton_eq_ite]
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_le, ↓reduceIte, ← measureReal_def]
  rw [TauCeti.Probability.multinomialMeasure_real_singleton]
  have hsum : ∑ x : Option ι, liftSpreadCount (0 : ι → ℕ) x = 1 := by
    simp [liftSpreadCount, Fintype.sum_option]
  rw [ite_eq_left hsum]
  simp only [liftSpreadCount, Pi.zero_apply, Finset.sum_const_zero, tsub_zero,
    Fintype.prod_option, Nat.factorial_one, Nat.cast_one, Nat.factorial_zero,
    Finset.prod_const_one, mul_one, div_one, pow_one, spreadSimplex_weights_none, pow_zero,
    one_mul]
  rfl

/-- `ℝ≥0∞`-valued singleton mass of the zero vector under `spreadThinMeasure β hβ`. -/
@[simp]
theorem spreadThinMeasure_singleton_zero (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    spreadThinMeasure β hβ {0} = ENNReal.ofReal (1 - ∑ i : ι, (β i : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spreadThinMeasure β hβ) {0}),
    ← measureReal_def, spreadThinMeasure_real_singleton_zero]

/-- Real singleton mass of the standard basis vector `Pi.single i 1` under
`spreadThinMeasure β hβ`: `(spreadThinMeasure β hβ).real {Pi.single i 1} = (β i : ℝ)`. -/
@[simp]
theorem spreadThinMeasure_real_singleton_single [DecidableEq ι] (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    (spreadThinMeasure β hβ).real {Pi.single i 1} = (β i : ℝ) := by
  rw [measureReal_def, spreadThinMeasure_singleton_eq_ite]
  have hsum_i : ∑ j : ι, (Pi.single i 1 : ι → ℕ) j = 1 := by simp
  rw [ite_eq_left hsum_i.le, ← measureReal_def,
    TauCeti.Probability.multinomialMeasure_real_singleton]
  have hsum_opt : ∑ x : Option ι, liftSpreadCount (Pi.single i 1) x = 1 := by
    simp [liftSpreadCount, Fintype.sum_option, hsum_i]
  rw [ite_eq_left hsum_opt]
  have hfac : ∏ x : Option ι, ((liftSpreadCount (Pi.single i 1) x).factorial : ℝ) = 1 := by
    rw [Fintype.prod_option]
    simp only [liftSpreadCount, hsum_i, tsub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j = i <;> simp [hj]
  have hpow : ∏ x : Option ι,
      ((spreadSimplex β hβ).weights x : ℝ) ^ liftSpreadCount (Pi.single i 1) x = (β i : ℝ) := by
    rw [Fintype.prod_option]
    simp only [liftSpreadCount, hsum_i, tsub_self, pow_zero, one_mul, spreadSimplex_weights_some]
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same, pow_one]
      rfl
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [hfac, hpow]
  simp

/-- `ℝ≥0∞`-valued singleton mass of the standard basis vector `Pi.single i 1` under
`spreadThinMeasure β hβ`. -/
@[simp]
theorem spreadThinMeasure_singleton_single [DecidableEq ι] (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (i : ι) :
    spreadThinMeasure β hβ {Pi.single i 1} = ENNReal.ofReal (β i : ℝ) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top (spreadThinMeasure β hβ) {Pi.single i 1}),
    ← measureReal_def, spreadThinMeasure_real_singleton_single]

/-- Any count vector with coordinate sum strictly exceeding `1` has zero mass under
`spreadThinMeasure β hβ`. -/
theorem spreadThinMeasure_singleton_of_one_lt_sum (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) {z : ι → ℕ} (hz : 1 < ∑ i : ι, z i) :
    spreadThinMeasure β hβ {z} = 0 := by
  rw [spreadThinMeasure_singleton_eq_ite, ite_eq_right (not_le_of_gt hz)]

/-- Any count vector with coordinate sum strictly exceeding `1` has zero real singleton mass under
`spreadThinMeasure β hβ`. -/
theorem spreadThinMeasure_real_singleton_of_one_lt_sum (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) {z : ι → ℕ} (hz : 1 < ∑ i : ι, z i) :
    (spreadThinMeasure β hβ).real {z} = 0 := by
  rw [measureReal_def, spreadThinMeasure_singleton_of_one_lt_sum β hβ hz, ENNReal.toReal_zero]

/-- Any count vector `z` different from `0` and from every standard basis vector `Pi.single i 1`
has zero mass under `spreadThinMeasure β hβ`. -/
theorem spreadThinMeasure_singleton_eq_zero_of_ne [DecidableEq ι] (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) {z : ι → ℕ} (hz0 : z ≠ 0)
    (hz1 : ∀ i : ι, z ≠ Pi.single i 1) :
    spreadThinMeasure β hβ {z} = 0 := by
  apply spreadThinMeasure_singleton_of_one_lt_sum β hβ
  by_contra hle
  push Not at hle
  interval_cases hsum : ∑ i : ι, z i
  · apply hz0
    ext i
    exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  · have hex : ∃ i : ι, z i ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : ι, z i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨i, hi⟩ := hex
    apply hz1 i
    have hzi_le : z i ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
    have hzi : z i = 1 := by omega
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hzi]
    · simp only [Pi.single_eq_of_ne hji]
      have hpair : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k : ι, z k :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair (Ne.symm hji), hzi, hsum] at hpair
      omega

/-- Any count vector `z` different from `0` and from every standard basis vector `Pi.single i 1`
has zero real singleton mass under `spreadThinMeasure β hβ`. -/
theorem spreadThinMeasure_real_singleton_eq_zero_of_ne [DecidableEq ι] (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) {z : ι → ℕ} (hz0 : z ≠ 0)
    (hz1 : ∀ i : ι, z ≠ Pi.single i 1) :
    (spreadThinMeasure β hβ).real {z} = 0 := by
  rw [measureReal_def, spreadThinMeasure_singleton_eq_zero_of_ne β hβ hz0 hz1,
    ENNReal.toReal_zero]

/-- Multivariate probability-generating function of `spreadThinMeasure β hβ`: for every
`u : ι → ℝ`, $\mathrm{pgf}_{\mathbf{Z}}(u) = 1 - \sum_{i \in \iota} \beta_i +
\sum_{i \in \iota} \beta_i u_i$. -/
@[simp]
theorem jointPGF_spreadThinMeasure (β : ι → unitInterval) (hβ : ∑ i : ι, (β i : ℝ) ≤ 1)
    (u : ι → ℝ) :
    jointPGF id (spreadThinMeasure β hβ) u =
      1 - (∑ i : ι, (β i : ℝ)) + ∑ i : ι, (β i : ℝ) * u i := by
  classical
  let proj : (Option ι → ℕ) → (ι → ℕ) := fun k i ↦ k (some i)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (some i)
  have hg : Measurable fun z : ι → ℕ ↦ ∏ i : ι, u i ^ z i :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  let v : Option ι → ℝ := fun x ↦ match x with
    | none => 1
    | some i => u i
  rw [jointPGF_def, spreadThinMeasure_def]
  simp only [id_eq]
  rw [integral_map hproj.aemeasurable hg.aestronglyMeasurable,
    TauCeti.Probability.integral_multinomialMeasure]
  simp only [proj, smul_eq_mul]
  have hterm (k : Option ι → ℕ) :
      TauCeti.Probability.multinomialWeightReal (spreadSimplex β hβ).weights k *
          (∏ i : ι, u i ^ k (some i)) =
        (Nat.multinomial Finset.univ k : ℝ) *
          ∏ x : Option ι, (((spreadSimplex β hβ).weights x : ℝ) * v x) ^ k x := by
    have hv (k' : Option ι → ℕ) : (∏ i : ι, u i ^ k' (some i)) = ∏ x : Option ι, v x ^ k' x := by
      simp [v, Fintype.prod_option]
    rw [hv, TauCeti.Probability.multinomialWeightReal_def, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun x _ ↦ (mul_pow _ _ _).symm
  trans ((∑ x : Option ι, ((spreadSimplex β hβ).weights x : ℝ) * v x) ^ 1)
  · rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr ?_ fun k _ ↦ hterm k
    congr 1
    exact Subsingleton.elim _ _
  · rw [pow_one, Fintype.sum_option]
    simp only [v, spreadSimplex_weights_none, mul_one, spreadSimplex_weights_some]
    rfl

/-- Equivalent centered form of `jointPGF_spreadThinMeasure`:
$\mathrm{pgf}_{\mathbf{Z}}(u) = 1 + \sum_{i \in \iota} \beta_i (u_i - 1)$. -/
theorem jointPGF_spreadThinMeasure_eq_one_add (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) (u : ι → ℝ) :
    jointPGF id (spreadThinMeasure β hβ) u = 1 + ∑ i : ι, (β i : ℝ) * (u i - 1) := by
  rw [jointPGF_spreadThinMeasure]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- Double-sum specialization of `jointPGF_spreadThinMeasure` on the rectangular grid
`Fin (q₁ + 1) × Fin (q₂ + 1)`. -/
theorem jointPGF_spreadThinMeasure_prod_fin {q₁ q₂ : ℕ}
    (β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval)
    (hβ : ∑ p : Fin (q₁ + 1) × Fin (q₂ + 1), (β p : ℝ) ≤ 1)
    (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF id (spreadThinMeasure β hβ) u =
      1 - (∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ)) +
        ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) * u (i, j) := by
  rw [jointPGF_spreadThinMeasure, Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Random-sum multivariate probability-generating function on `[-1, 1]^ι` when the single-trial
thinning sequence has law `spreadThinMeasure β hβ`. -/
theorem iIndepFun.jointPGF_thinSum_spreadThinMeasure_of_abs_le_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P) (hN : AEMeasurable N P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    jointPGF (thinSum N Z) P u =
      TauCeti.Probability.pgf N P
        (1 - (∑ i : ι, (β i : ℝ)) + ∑ i : ι, (β i : ℝ) * u i) := by
  rw [iIndepFun.jointPGF_thinSum_of_abs_le_one hIndep hN hLaw hCount hu,
    HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_spreadThinMeasure]

/-- Under a `Poi(r)` count `N` and an independent i.i.d. sequence `Z` with law
`spreadThinMeasure β hβ`, the multivariate probability-generating function of `thinSum N Z` equals
$\exp\!\big(r \sum_{i \in \iota} \beta_i (u_i - 1)\big)$ at every `u : ι → ℝ`. -/
theorem iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) (u : ι → ℝ) :
    jointPGF (thinSum N Z) P u =
      Real.exp ((r : ℝ) * ∑ i : ι, (β i : ℝ) * (u i - 1)) := by
  rw [iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure hIndep hN hLaw hCount
      (ae_le_one_spreadThinMeasure β hβ) u,
    HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_spreadThinMeasure_eq_one_add, add_sub_cancel_left]

/-- Factored product-of-exponentials form of the multivariate probability-generating function of
`thinSum N Z` under Poisson spread thinning, valid at every `u : ι → ℝ`. -/
theorem iIndepFun.jointPGF_thinSum_spreadThinMeasure_eq_prod_exp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) (u : ι → ℝ) :
    jointPGF (thinSum N Z) P u =
      ∏ i : ι, Real.exp ((r : ℝ) * (β i : ℝ) * (u i - 1)) := by
  rw [iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure hIndep hN hLaw hCount u,
    Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by ring_nf

/-- Rectangular-grid `Fin (q₁ + 1) × Fin (q₂ + 1)` specialization of the Poisson spread thinning
probability-generating function in both double-sum and double-product forms. -/
theorem jointPGF_thinSum_spreadThinMeasure_prod_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q₁ q₂ : ℕ} {N : Ω → ℕ} {r : ℝ≥0}
    {Z : ℕ → Ω → Fin (q₁ + 1) × Fin (q₂ + 1) → ℕ}
    {β : Fin (q₁ + 1) × Fin (q₂ + 1) → unitInterval}
    {hβ : ∑ p : Fin (q₁ + 1) × Fin (q₂ + 1), (β p : ℝ) ≤ 1}
    (hN : HasLaw N (poissonMeasure r) P)
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P)
    (u : Fin (q₁ + 1) × Fin (q₂ + 1) → ℝ) :
    jointPGF (thinSum N Z) P u =
        Real.exp
          ((r : ℝ) * ∑ i : Fin (q₁ + 1), ∑ j : Fin (q₂ + 1), (β (i, j) : ℝ) * (u (i, j) - 1)) ∧
      jointPGF (thinSum N Z) P u =
        ∏ i : Fin (q₁ + 1), ∏ j : Fin (q₂ + 1),
          Real.exp ((r : ℝ) * (β (i, j) : ℝ) * (u (i, j) - 1)) := by
  refine ⟨?_, ?_⟩
  · rw [iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure hIndep hN hLaw hCount u,
      Fintype.sum_prod_type]
  · rw [iIndepFun.jointPGF_thinSum_spreadThinMeasure_eq_prod_exp hIndep hN hLaw hCount u,
      Fintype.prod_prod_type]

private lemma hasLaw_eval_pi_poissonMeasure (s : ι → ℝ≥0) (i : ι) :
    HasLaw (fun z : ι → ℕ ↦ z i) (poissonMeasure (s i))
      (Measure.pi fun j : ι ↦ poissonMeasure (s j)) :=
  (measurePreserving_eval (fun j : ι ↦ poissonMeasure (s j)) i).hasLaw

/-- Multivariate probability-generating function of a finite product of Poisson laws: for every
`u : ι → ℝ`, $\mathrm{pgf}_{\bigotimes_i \mathrm{Poi}(s_i)}(u) =
\prod_{i \in \iota} \exp(s_i (u_i - 1))$. -/
@[simp]
theorem jointPGF_pi_poissonMeasure (s : ι → ℝ≥0) (u : ι → ℝ) :
    jointPGF id (Measure.pi fun i : ι ↦ poissonMeasure (s i)) u =
      ∏ i : ι, Real.exp ((s i : ℝ) * (u i - 1)) := by
  let π : Measure (ι → ℕ) := Measure.pi fun i : ι ↦ poissonMeasure (s i)
  let F : ι → (ι → ℕ) → ℝ := fun i z ↦ u i ^ z i
  have hF_indep : iIndepFun F π := by
    have hpi : iIndepFun (fun i (z : ι → ℕ) ↦ z i) π :=
      iIndepFun_pi (μ := fun i : ι ↦ poissonMeasure (s i)) fun _ ↦ aemeasurable_id
    simpa only [F, Function.comp_def] using
      hpi.comp (fun i k ↦ u i ^ k) (fun i ↦ measurable_id.const_pow (u i))
  have hF_meas : ∀ i : ι, AEStronglyMeasurable (F i) π := fun i ↦
    ((measurable_id.const_pow (u i)).comp (measurable_pi_apply i)).aestronglyMeasurable
  rw [jointPGF_def]
  simp only [id_eq]
  change ∫ z, ∏ i : ι, F i z ∂π = _
  rw [hF_indep.integral_fun_prod_eq_prod_integral hF_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [F]
  rw [← TauCeti.Probability.pgf_def,
    TauCeti.Probability.HasLaw.pgf_eq (hasLaw_eval_pi_poissonMeasure s i),
    TauCeti.Probability.pgf_poissonMeasure]

/-- Poisson spread product-law theorem: for a `Poi(r)` count `N` and an independent i.i.d.
sequence `Z` with law `spreadThinMeasure β hβ`, the vector counting sum `thinSum N Z` has joint
product-Poisson law $\bigotimes_{i \in \iota} \mathrm{Poi}(r \beta_i)$. -/
theorem iIndepFun.hasLaw_thinSum_spreadThinMeasure_pi_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) :
    HasLaw (thinSum N Z)
      (Measure.pi fun i : ι ↦ poissonMeasure (r * ⟨(β i : ℝ), (β i).2.1⟩)) P := by
  have := hIndep.isProbabilityMeasure
  have hThin_meas : AEMeasurable (thinSum N Z) P :=
    AEMeasurable.thinSum hN.aemeasurable fun m hm ↦ (hLaw m hm).aemeasurable
  have : IsFiniteMeasure (P.map (thinSum N Z)) := P.isFiniteMeasure_map (thinSum N Z)
  refine ⟨hThin_meas, measure_eq_of_jointPGF_eqOn fun u _ ↦ ?_⟩
  rw [jointPGF_map hThin_meas,
    iIndepFun.jointPGF_thinSum_spreadThinMeasure_eq_prod_exp hIndep hN hLaw hCount u,
    jointPGF_pi_poissonMeasure]
  rfl

/-- Under Poisson spread thinning, each coordinate `ω ↦ thinSum N Z ω i` has marginal law
`Poi(r * β i)`. -/
theorem iIndepFun.hasLaw_eval_thinSum_spreadThinMeasure_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) (i : ι) :
    HasLaw (fun ω ↦ thinSum N Z ω i) (poissonMeasure (r * ⟨(β i : ℝ), (β i).2.1⟩)) P := by
  classical
  have := hIndep.isProbabilityMeasure
  have hMeas : AEMeasurable (fun ω ↦ thinSum N Z ω i) P := by
    simp_rw [thinSum_pi_apply]
    exact AEMeasurable.thinSum hN.aemeasurable fun m hm ↦
      (measurable_pi_apply i).comp_aemeasurable (hLaw m hm).aemeasurable
  have : IsFiniteMeasure (P.map (fun ω ↦ thinSum N Z ω i)) := P.isFiniteMeasure_map _
  refine ⟨hMeas, TauCeti.Probability.measure_eq_of_pgf_eqOn fun u _ ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hMeas, ← jointPGF_update_one,
    iIndepFun.jointPGF_thinSum_spreadThinMeasure_poissonMeasure hIndep hN hLaw hCount,
    TauCeti.Probability.pgf_poissonMeasure]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [Function.update_self]
    change (r : ℝ) * ((β i : ℝ) * (u - 1)) = ((r : ℝ) * (β i : ℝ)) * (u - 1)
    ring
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

/-- Poisson spread independence theorem: for a `Poi(r)` count `N` and an independent i.i.d.
sequence `Z` with law `spreadThinMeasure β hβ`, all coordinates `ω ↦ thinSum N Z ω i` are
mutually independent. -/
theorem iIndepFun.iIndepFun_thinSum_spreadThinMeasure_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ} {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ}
    {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P) :
    iIndepFun (fun i ω ↦ thinSum N Z ω i) P := by
  have := hIndep.isProbabilityMeasure
  have hPi := iIndepFun.hasLaw_thinSum_spreadThinMeasure_pi_poissonMeasure hIndep hN hLaw hCount
  have hEval := iIndepFun.hasLaw_eval_thinSum_spreadThinMeasure_poissonMeasure hIndep hN hLaw hCount
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hEval i).aemeasurable)]
  exact hPi.map_eq.trans (congrArg Measure.pi (funext fun i ↦ (hEval i).map_eq.symm))

/-- Under multinomial spread thinning (`spreadThinMeasure β hβ`), distinct coordinates `i ≠ j` of
`thinSum N Z` have cross-covariance $(\mathrm{Var}(N) - \mathbb{E}[N])\,\beta_i \beta_j$. -/
theorem covariance_thinSum_spreadThinMeasure_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {Z : ℕ → Ω → ι → ℕ} {β : ι → unitInterval} {hβ : ∑ i : ι, (β i : ℝ) ≤ 1}
    {i j : ι} (hij : i ≠ j)
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) (spreadThinMeasure β hβ) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    (hMem : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (Nat.cast (thinSum N Z ω i) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z ω j) : ℝ); P] =
      (Var[fun ω ↦ (N ω : ℝ); P] - ∫ ω, (N ω : ℝ) ∂P) * (β i : ℝ) * (β j : ℝ) := by
  rw [covariance_thinSum_coord hIndep hLaw (map_eval_spreadThinMeasure β hβ i)
      (map_eval_spreadThinMeasure β hβ j) hCount hMem,
    spreadThinMeasure_real_both_one_of_ne hij]
  ring

end SpreadModel

/-! ### Abstract multinomial spread thinning predicate and uniqueness -/

section SpreadModelPredicate

variable {ι : Type*} [Fintype ι]

/-- `IsSpreadThinningModel ζ β` states that a probability measure `ζ` on `ι → ℕ` concentrates
almost surely on vectors with at most one active entry (`∑ i, z i ≤ 1`, i.e., at most one
coordinate equals `1` and all others equal `0`) and has marginal distributions `Ber(β i)`. -/
structure IsSpreadThinningModel (ζ : Measure (ι → ℕ)) (β : ι → unitInterval) : Prop where
  /-- `ζ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure ζ
  /-- Almost surely under `ζ`, at most one coordinate equals `1` and all others equal `0`. -/
  ae_sum_le_one : ∀ᵐ z ∂ζ, ∑ i : ι, z i ≤ 1
  /-- Marginal `Ber(β i)` distribution of each coordinate evaluation `z ↦ z i`. -/
  map_eval : ∀ i : ι, ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i)

@[simp, grind =]
theorem isSpreadThinningModel_iff (ζ : Measure (ι → ℕ)) (β : ι → unitInterval) :
    IsSpreadThinningModel ζ β ↔
      IsProbabilityMeasure ζ ∧
      (∀ᵐ z ∂ζ, ∑ i : ι, z i ≤ 1) ∧
      ∀ i : ι, ζ.map (fun z ↦ z i) = Ber((1 : ℕ), 0, β i) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Under `IsSpreadThinningModel ζ β`, coordinate `i` has law `Ber(β i)`. -/
theorem IsSpreadThinningModel.hasLaw_eval {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) (i : ι) :
    HasLaw (fun z : ι → ℕ ↦ z i) Ber((1 : ℕ), 0, β i) ζ :=
  ⟨(measurable_pi_apply i).aemeasurable, h.map_eval i⟩

/-- Under `IsSpreadThinningModel ζ β`, coordinate `i` equals `1` with probability `(β i : ℝ)`. -/
theorem IsSpreadThinningModel.measureReal_eq_one {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) (i : ι) :
    ζ.real {z | z i = 1} = (β i : ℝ) := by
  have := h.isProbabilityMeasure
  have hlaw := (h.hasLaw_eval i).measureReal_eq (p := fun k : ℕ ↦ k = 1)
    (measurableSet_singleton 1)
  simpa only [Set.ofPred_eq_eq_singleton, bernoulliMeasure_nat_real_singleton_one] using hlaw

/-- Under `IsSpreadThinningModel ζ β`, every coordinate almost surely takes values in `{0, 1}`. -/
theorem IsSpreadThinningModel.ae_le_one {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) :
    ∀ᵐ z ∂ζ, ∀ i : ι, z i ≤ 1 := by
  filter_upwards [h.ae_sum_le_one] with z hz i
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hz

/-- Under `IsSpreadThinningModel ζ β`, distinct coordinates `i ≠ j` cannot be simultaneously active:
`ζ.real {z | z i = 1 ∧ z j = 1} = 0`. -/
theorem IsSpreadThinningModel.measureReal_both_one_of_ne {ζ : Measure (ι → ℕ)}
    {β : ι → unitInterval} (h : IsSpreadThinningModel ζ β) {i j : ι} (hij : i ≠ j) :
    ζ.real {z | z i = 1 ∧ z j = 1} = 0 := by
  classical
  have hnull : ζ {z | z i = 1 ∧ z j = 1} = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp h.ae_sum_le_one)
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hpair_le : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k : ι, z k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hij, hz.1, hz.2] at hpair_le
    omega
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Any `IsSpreadThinningModel ζ β` automatically satisfies $\sum_{i \in \iota} \beta_i \le 1$. -/
theorem IsSpreadThinningModel.sum_le_one {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) :
    ∑ i : ι, (β i : ℝ) ≤ 1 := by
  have := h.isProbabilityMeasure
  let S : Set (ι → ℕ) := {z | ∑ i : ι, z i ≤ 1}
  have hS_meas : MeasurableSet S :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i) measurableSet_Iic
  have hS_compl : ζ Sᶜ = 0 := ae_iff.mp h.ae_sum_le_one
  let E : ι → Set (ι → ℕ) := fun i ↦ {z | z i = 1} ∩ S
  have hE_meas : ∀ i : ι, MeasurableSet (E i) := fun i ↦
    (measurable_pi_apply i (measurableSet_singleton 1)).inter hS_meas
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    classical
    have hpair : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k : ι, z k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    simp only [E, S, Set.mem_inter_iff, Set.mem_ofPred_eq] at hzi hzj
    rw [Finset.sum_pair hij, hzi.1, hzj.1] at hpair
    omega
  have hE_real (i : ι) : ζ.real (E i) = (β i : ℝ) := by
    rw [← h.measureReal_eq_one i, measureReal_def, measureReal_def,
      measure_inter_conull hS_compl]
  calc
    ∑ i : ι, (β i : ℝ) = ∑ i ∈ Finset.univ, ζ.real (E i) :=
      Finset.sum_congr rfl fun i _ ↦ (hE_real i).symm
    _ = ζ.real (⋃ i ∈ Finset.univ, E i) := by
      rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij) fun i _ ↦ hE_meas i]
    _ ≤ ζ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

/-- `spreadThinMeasure β hβ` satisfies `IsSpreadThinningModel · β`. -/
theorem isSpreadThinningModel_spreadThinMeasure (β : ι → unitInterval)
    (hβ : ∑ i : ι, (β i : ℝ) ≤ 1) :
    IsSpreadThinningModel (spreadThinMeasure β hβ) β :=
  ⟨inferInstance, ae_sum_le_one_spreadThinMeasure β hβ, map_eval_spreadThinMeasure β hβ⟩

/-- Uniqueness of the spread thinning model: `IsSpreadThinningModel ζ β` uniquely determines
`ζ = spreadThinMeasure β h.sum_le_one`. -/
theorem IsSpreadThinningModel.eq_spreadThinMeasure {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) :
    ζ = spreadThinMeasure β h.sum_le_one := by
  classical
  have := h.isProbabilityMeasure
  let hβ := h.sum_le_one
  let μ := spreadThinMeasure β hβ
  let S : Set (ι → ℕ) := {z | ∑ i : ι, z i ≤ 1}
  have hS_meas : MeasurableSet S :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i) measurableSet_Iic
  have hS_compl : ζ Sᶜ = 0 := ae_iff.mp h.ae_sum_le_one
  have hμS_compl : μ Sᶜ = 0 := ae_iff.mp (ae_sum_le_one_spreadThinMeasure β hβ)
  have hsingle (i : ι) : ζ {Pi.single i 1} = μ {Pi.single i 1} := by
    have hset : ({Pi.single i 1} : Set (ι → ℕ)) = {w | w i = 1} ∩ S := by
      ext w
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
      constructor
      · rintro rfl
        refine ⟨by simp, ?_⟩
        simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, le_refl]
      · rintro ⟨hwi, hsum⟩
        ext j
        by_cases hji : j = i
        · subst hji; simpa using hwi
        · simp only [Pi.single_eq_of_ne hji]
          have hpair : ∑ k ∈ ({i, j} : Finset ι), w k ≤ ∑ k : ι, w k :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_pair (Ne.symm hji), hwi] at hpair
          omega
    have hL : ζ {Pi.single i 1} = ζ {w | w i = 1} := by
      rw [hset, measure_inter_conull hS_compl]
    have h1 : ζ.real {w | w i = 1} = μ.real {Pi.single i 1} := by
      rw [h.measureReal_eq_one i, spreadThinMeasure_real_singleton_single]
    rw [hL, ← ENNReal.ofReal_toReal (measure_ne_top ζ {w | w i = 1}),
      ← ENNReal.ofReal_toReal (measure_ne_top μ {Pi.single i 1}),
      ← measureReal_def, ← measureReal_def, h1]
  have hzero : ζ {0} = μ {0} := by
    let T : Set (ι → ℕ) := {0} ∪ ⋃ i : ι, {Pi.single i 1}
    have hT_eq : S = T := by
      ext w
      simp only [S, T, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
      constructor
      · intro hw
        interval_cases hsum : ∑ i : ι, w i
        · left; ext i; exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        · right
          have hex : ∃ i : ι, w i ≠ 0 := by
            by_contra hall
            push Not at hall
            have : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
            omega
          obtain ⟨i, hi⟩ := hex
          refine ⟨i, ?_⟩
          have hwi_le : w i ≤ 1 :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
          have hwi : w i = 1 := by omega
          ext j
          by_cases hji : j = i
          · subst hji; simpa using hwi
          · simp only [Pi.single_eq_of_ne hji]
            have hpair : ∑ k ∈ ({i, j} : Finset ι), w k ≤ ∑ k : ι, w k :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [Finset.sum_pair (Ne.symm hji), hwi, hsum] at hpair
            omega
      · rintro (rfl | ⟨i, rfl⟩)
        · simp
        · simp
    have hdisj_zero : Disjoint ({0} : Set (ι → ℕ)) (⋃ i : ι, {Pi.single i 1}) := by
      rw [Set.disjoint_left]
      rintro w hw hU
      rw [Set.mem_singleton_iff] at hw
      rw [Set.mem_iUnion] at hU
      rcases hU with ⟨i, hi⟩
      rw [Set.mem_singleton_iff] at hi
      have := congrFun (hw.symm.trans hi) i
      simp at this
    have hdisj_pi :
        Pairwise fun i j ↦ Disjoint ({Pi.single i 1} : Set (ι → ℕ)) {Pi.single j 1} := by
      intro i j hij
      rw [Set.disjoint_singleton]
      intro heq
      have := congrFun heq i
      simp [hij] at this
    have hS_real (ν : Measure (ι → ℕ)) [IsProbabilityMeasure ν] (hν : ν Sᶜ = 0) :
        ν.real S = 1 := by
      rw [measureReal_def, prob_compl_eq_zero_iff hS_meas |>.mp hν, ENNReal.toReal_one]
    have hsum_real (ν : Measure (ι → ℕ)) [IsProbabilityMeasure ν] (hν : ν Sᶜ = 0) :
        ν.real {0} + ∑ i : ι, ν.real {Pi.single i 1} = 1 := by
      have hU : (⋃ i ∈ (Finset.univ : Finset ι), ({Pi.single i 1} : Set (ι → ℕ))) =
          ⋃ i : ι, {Pi.single i 1} := by simp
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj_pi hij)
        (fun i _ ↦ measurableSet_singleton _), hU,
        ← measureReal_union (μ := ν) hdisj_zero
          (MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _)]
      change ν.real T = 1
      rw [← hT_eq, hS_real ν hν]
    have hz := hsum_real ζ hS_compl
    have hm := hsum_real μ hμS_compl
    have hsingle_real : ∀ i : ι, ζ.real {Pi.single i 1} = μ.real {Pi.single i 1} := fun i ↦ by
      rw [measureReal_def, measureReal_def, hsingle i]
    have hzero_real : ζ.real {0} = μ.real {0} := by
      simp_rw [hsingle_real] at hz
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top ζ {0}),
      ← ENNReal.ofReal_toReal (measure_ne_top μ {0}),
      ← measureReal_def, ← measureReal_def, hzero_real]
  refine Measure.ext_of_singleton fun z ↦ ?_
  by_cases hlt : 1 < ∑ i : ι, z i
  · have hz_null : ζ {z} = 0 :=
      measure_mono_null (fun w hw ↦ by
        simp only [Set.mem_singleton_iff] at hw; subst hw
        exact not_le.mpr hlt) hS_compl
    rw [hz_null, spreadThinMeasure_singleton_of_one_lt_sum β hβ hlt]
  · have hle : ∑ i : ι, z i ≤ 1 := Nat.le_of_not_lt hlt
    interval_cases hsum : ∑ i : ι, z i
    · have hz0 : z = 0 := by ext i; exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
      rw [hz0]; exact hzero
    · have hex : ∃ i : ι, z i ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i : ι, z i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨i, hi⟩ := hex
      have hzi_le : z i ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le
      have hzi : z i = 1 := by omega
      have hz_eq : z = Pi.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simpa using hzi
        · simp only [Pi.single_eq_of_ne hji]
          have hpair : ∑ k ∈ ({i, j} : Finset ι), z k ≤ ∑ k : ι, z k :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_pair (Ne.symm hji), hzi, hsum] at hpair
          omega
      rw [hz_eq]; exact hsingle i

/-- A measure on `ι → ℕ` satisfies `IsSpreadThinningModel ζ β` if and only if
`∑ i, (β i : ℝ) ≤ 1` and `ζ = spreadThinMeasure β hβ`. -/
theorem isSpreadThinningModel_iff_exists (ζ : Measure (ι → ℕ)) (β : ι → unitInterval) :
    IsSpreadThinningModel ζ β ↔ ∃ hβ : ∑ i : ι, (β i : ℝ) ≤ 1, ζ = spreadThinMeasure β hβ :=
  ⟨fun h ↦ ⟨h.sum_le_one, h.eq_spreadThinMeasure⟩,
   fun ⟨hβ, hζ⟩ ↦ hζ ▸ isSpreadThinningModel_spreadThinMeasure β hβ⟩

/-- Under `IsSpreadThinningModel ζ β`, the zero vector has mass `1 - ∑ i, (β i : ℝ)`. -/
theorem IsSpreadThinningModel.measureReal_singleton_zero {ζ : Measure (ι → ℕ)}
    {β : ι → unitInterval} (h : IsSpreadThinningModel ζ β) :
    ζ.real {0} = 1 - ∑ i : ι, (β i : ℝ) := by
  rw [h.eq_spreadThinMeasure, spreadThinMeasure_real_singleton_zero]

/-- Multivariate probability-generating function of any `IsSpreadThinningModel ζ β`:
$\mathrm{pgf}_{\mathbf{Z}}(u) = 1 - \sum_{i \in \iota} \beta_i + \sum_{i \in \iota} \beta_i u_i$. -/
theorem IsSpreadThinningModel.jointPGF_eq {ζ : Measure (ι → ℕ)} {β : ι → unitInterval}
    (h : IsSpreadThinningModel ζ β) (u : ι → ℝ) :
    jointPGF id ζ u = 1 - (∑ i : ι, (β i : ℝ)) + ∑ i : ι, (β i : ℝ) * u i := by
  rw [h.eq_spreadThinMeasure, jointPGF_spreadThinMeasure]

end SpreadModelPredicate

end Papers.arxiv_2604_13779
