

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

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.ConvolutionPower
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.Moments.Mixture

/-!
# Steutel–van Harn Binomial Thinning and Multivariate Probability-Generating Functions

This module develops the measure-theoretic theory of the Steutel–van Harn binomial thinning
operator, its Poisson and compound Poisson invariance laws, multivariate probability-generating
functions on finite index types, random-count vector sum compositions, and bivariate
cross-thinning generating functions and covariances underlying integer-valued moving-average
random fields (`arXiv:2604.13779v3`).

## Main declarations

* `thinSum`: 1-based random counting sum $\sum_{r=1}^{N(\omega)} Z_r(\omega)$
  valued in an additive commutative monoid, together with measurability and range-sum APIs.
* `Papers.arxiv_2604_13779.IsBinomialThinning`: Steutel–van Harn binomial thinning predicate for a
  count variable $X$ and a 1-based i.i.d. Bernoulli sequence $(Z_r)_{r \ge 1}$ independent of $X$.
* `Papers.arxiv_2604_13779.binomialThinningMeasure`,
  `isBinomialThinning_binomialThinningMeasure`: canonical product-infinite-product
  probability space realizing binomial thinning for an arbitrary count distribution.
* `Papers.arxiv_2604_13779.IsBinomialThinning.thinSum_ae_eq_zero`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.thinSum_ae_eq_self`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_cond`: boundary laws at
  $\alpha \in \{0, 1\}$, unconditional binomial-mixture law, and conditional
  $\mathrm{Bin}(n, \alpha)$ law given $X = n$.
* `Papers.arxiv_2604_13779.IsBinomialThinning.integral_thinSum`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.variance_thinSum`,
  `IsBinomialThinning.pgf_thinSum`: mean, variance, and probability-generating
  function of a binomially thinned count variable.
* `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_compoundPoissonMeasure`,
  `Papers.arxiv_2604_13779.IndepFun.hasLaw_add_compoundPoissonMeasure_of_pos`,
  `IndepFun.exists_hasLaw_add_compoundPoissonMeasure`: closure of Poisson and
  compound Poisson count families under binomial thinning and independent addition.
* `Papers.arxiv_2604_13779.jointPGF`, `Papers.arxiv_2604_13779.measure_eq_of_jointPGF_eqOn`,
  `identDistrib_of_jointPGF_eqOn`: multivariate probability-generating function
  and uniqueness of finite laws on $\mathbb{N}^\iota$ from values on $(0, 1]^\iota$.
* `Papers.arxiv_2604_13779.iIndepFun.hasLaw_thinSum`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_of_abs_le_one`,
  `iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure`: random-count vector sum
  mixture law and composition formula $\mathrm{pgf}_{\mathbf{Y}} = \mathrm{pgf}_N \circ
  \mathrm{pgf}_{\mathbf{Z}}$.
* `Papers.arxiv_2604_13779.integral_pow_mul_pow_of_hasLaw_bernoulli`,
  `Papers.arxiv_2604_13779.integral_pow_thinSum_mul_pow_thinSum_of_abs_le_one`,
  `Papers.arxiv_2604_13779.integral_pow_thinSum_mul_pow_thinSum_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2604_13779.covariance_thinSum_eq_add_sub_mul`,
  `Papers.arxiv_2604_13779.covariance_thinSum_eq_mul_cov_add`: bivariate cross-thinning generating
  function and cross-covariance identities for jointly thinned counts sharing an innovation.

## Source correspondence

* Section 1 (Eqs. (1.1)–(1.2)) and Section 2 (Proposition 2.1, Appendix A.1 Eq. (A.1)):
  `Papers.arxiv_2604_13779.thinSum`, `Papers.arxiv_2604_13779.IsBinomialThinning`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.thinSum_ae_eq_zero`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.thinSum_ae_eq_self`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_cond`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.integral_thinSum`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.variance_thinSum`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.pgf_thinSum`.
* Section 3 (Eq. (3.2)): `Papers.arxiv_2604_13779.jointPGF`,
  `Papers.arxiv_2604_13779.measure_eq_of_jointPGF_eqOn`,
  `Papers.arxiv_2604_13779.iIndepFun.hasLaw_thinSum`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_of_abs_le_one`,
  `Papers.arxiv_2604_13779.iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure`.
* Section 4 (Example 4.1, Eq. (4.1)):
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.pgf_thinSum_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2604_13779.IsBinomialThinning.hasLaw_thinSum_compoundPoissonMeasure`,
  `Papers.arxiv_2604_13779.IndepFun.hasLaw_add_compoundPoissonMeasure_of_pos`,
  `Papers.arxiv_2604_13779.IndepFun.exists_hasLaw_add_compoundPoissonMeasure`.
* Appendix A.2 (Proof of Theorem 3.1):
  `Papers.arxiv_2604_13779.integral_pow_mul_pow_of_hasLaw_bernoulli`,
  `Papers.arxiv_2604_13779.integral_pow_thinSum_mul_pow_thinSum_of_abs_le_one`,
  `Papers.arxiv_2604_13779.integral_pow_thinSum_mul_pow_thinSum_of_hasLaw_poissonMeasure`,
  `Papers.arxiv_2604_13779.covariance_thinSum_eq_add_sub_mul`,
  `Papers.arxiv_2604_13779.covariance_thinSum_eq_mul_cov_add`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### 1-based random counting sums -/

section ThinSum

variable {Ω M : Type*} [AddCommMonoid M]

/-- The 1-based random counting sum $\sum_{r=1}^{N(\omega)} Z_r(\omega)$ of a sequence `Z` up to a
natural-number-valued count `N`. -/
@[nolint defsWithUnderscore]
def thinSum (N : Ω → ℕ) (Z : ℕ → Ω → M) (ω : Ω) : M :=
  ∑ r ∈ Finset.Icc 1 (N ω), Z r ω

/-- Unfolded function-level definition of `thinSum`. -/
theorem thinSum_def (N : Ω → ℕ) (Z : ℕ → Ω → M) :
    thinSum N Z = fun ω ↦ ∑ r ∈ Finset.Icc 1 (N ω), Z r ω :=
  (rfl)

@[simp, grind =]
theorem thinSum_apply (N : Ω → ℕ) (Z : ℕ → Ω → M) (ω : Ω) :
    thinSum N Z ω = ∑ r ∈ Finset.Icc 1 (N ω), Z r ω :=
  (rfl)

@[simp]
theorem thinSum_zero_count (Z : ℕ → Ω → M) :
    thinSum (0 : Ω → ℕ) Z = 0 := by
  ext ω
  simp

/-- Re-indexing `thinSum` from `Finset.Icc 1 (N ω)` to `Finset.range (N ω)` shifts the sequence
index by one. -/
theorem thinSum_eq_sum_range (N : Ω → ℕ) (Z : ℕ → Ω → M) (ω : Ω) :
    thinSum N Z ω = ∑ r ∈ Finset.range (N ω), Z (r + 1) ω := by
  rw [thinSum_apply]
  induction N ω with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

/-- A 1-based random counting sum is measurable when the count and positive-index summands are
measurable. -/
theorem Measurable.thinSum [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableAdd₂ M]
    {N : Ω → ℕ} {Z : ℕ → Ω → M} (hN : Measurable N) (hZ : ∀ r, 1 ≤ r → Measurable (Z r)) :
    Measurable (thinSum N Z) := by
  have hpair : Measurable fun p : ℕ × Ω ↦ ∑ r ∈ Finset.Icc 1 p.1, Z r p.2 :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.Icc 1 n) fun r hr ↦ hZ r (Finset.mem_Icc.mp hr).1
  exact hpair.comp (hN.prodMk measurable_id)

/-- A 1-based random counting sum is almost-everywhere measurable when the count and
positive-index summands are almost-everywhere measurable. -/
theorem AEMeasurable.thinSum [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableAdd₂ M]
    {μ : Measure Ω} {N : Ω → ℕ} {Z : ℕ → Ω → M} (hN : AEMeasurable N μ)
    (hZ : ∀ r, 1 ≤ r → AEMeasurable (Z r) μ) :
    AEMeasurable (thinSum N Z) μ := by
  let Z' : ℕ → Ω → M := fun r ↦ if hr : 1 ≤ r then (hZ r hr).mk (Z r) else 0
  have hZ'_meas : ∀ r, 1 ≤ r → Measurable (Z' r) := fun r hr ↦ by
    dsimp only [Z']
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    exact (hZ r hr).measurable_mk
  refine ⟨Papers.arxiv_2604_13779.thinSum (hN.mk N) Z',
    Measurable.thinSum hN.measurable_mk hZ'_meas, ?_⟩
  have hZ_ae : ∀ᵐ ω ∂μ, ∀ r : ℕ, 1 ≤ r → Z r ω = Z' r ω := by
    rw [ae_all_iff]
    intro r
    by_cases hr : 1 ≤ r
    · filter_upwards [(hZ r hr).ae_eq_mk] with ω hω _
      simpa only [Z', dite_eq_left_of_eq_true (eq_true hr)] using hω
    · exact Filter.Eventually.of_forall fun _ h ↦ (hr h).elim
  filter_upwards [hN.ae_eq_mk, hZ_ae] with ω hNω hZω
  simp only [thinSum_apply, hNω]
  exact Finset.sum_congr rfl fun r hr ↦ hZω r (Finset.mem_Icc.mp hr).1

end ThinSum

/-! ### Steutel–van Harn binomial thinning -/

section BinomialThinning

/-- `IsBinomialThinning P α X Z` states that `(Z r)_{r ≥ 1}` is an i.i.d. sequence of
`Ber(α)`-distributed `{0, 1}`-valued random variables under `P` that is independent of the
count variable `X`, so that `thinSum X Z` realizes the Steutel–van Harn binomial thinning
$\alpha \circ X = \sum_{r=1}^X Z_r$. -/
structure IsBinomialThinning {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → ℕ) (Z : ℕ → Ω → ℕ) : Prop where
  /-- Almost-everywhere measurability of the count variable `X`. -/
  aemeasurable_count : AEMeasurable X P
  /-- Mutual independence of the positive-index counting sequence `r ↦ Z (r + 1)`. -/
  indep_seq : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P
  /-- Common `Ber(α)` marginal distribution of each `Z r` for `1 ≤ r`. -/
  hasLaw_seq : ∀ r, 1 ≤ r → HasLaw (Z r) Ber((1 : ℕ), 0, α) P
  /-- Independence between the count `X` and the entire counting sequence `r ↦ Z (r + 1)`. -/
  indep_count_seq : IndepFun X (fun ω (r : ℕ) ↦ Z (r + 1) ω) P

@[simp, grind =]
theorem isBinomialThinning_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → ℕ) (Z : ℕ → Ω → ℕ) :
    IsBinomialThinning P α X Z ↔
      AEMeasurable X P ∧
      iIndepFun (fun r : ℕ ↦ Z (r + 1)) P ∧
      (∀ r, 1 ≤ r → HasLaw (Z r) Ber((1 : ℕ), 0, α) P) ∧
      IndepFun X (fun ω (r : ℕ) ↦ Z (r + 1) ω) P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Any measure supporting a binomial thinning is a probability measure. -/
theorem IsBinomialThinning.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (h : IsBinomialThinning P α X Z) : IsProbabilityMeasure P :=
  h.indep_seq.isProbabilityMeasure

/-- A binomially thinned random variable is almost-everywhere measurable. -/
theorem IsBinomialThinning.aemeasurable_thinSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (h : IsBinomialThinning P α X Z) : AEMeasurable (thinSum X Z) P :=
  AEMeasurable.thinSum h.aemeasurable_count fun r hr ↦ (h.hasLaw_seq r hr).aemeasurable

/-- The canonical product probability measure `ρ × ∏_{r ∈ ℕ} Ber(α)` carrying a count variable
with law `ρ` and an independent i.i.d. Bernoulli counting sequence. -/
@[nolint defsWithUnderscore]
def binomialThinningMeasure (ρ : Measure ℕ) (α : unitInterval) : Measure (ℕ × (ℕ → ℕ)) :=
  ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α))

/-- Unfolded definition of `binomialThinningMeasure`. -/
theorem binomialThinningMeasure_def (ρ : Measure ℕ) (α : unitInterval) :
    binomialThinningMeasure ρ α =
      ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α)) :=
  (rfl)

/-- For any probability measure `ρ` on `ℕ`, `binomialThinningMeasure ρ α` is a probability
measure. -/
instance instIsProbabilityMeasureBinomialThinningMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (α : unitInterval) : IsProbabilityMeasure (binomialThinningMeasure ρ α) := by
  rw [binomialThinningMeasure_def]
  infer_instance

/-- On `ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber(α))`, `Prod.fst` has law `ρ`. -/
theorem hasLaw_fst_prod_infinitePi_bernoulli (ρ : Measure ℕ) (α : unitInterval) :
    HasLaw Prod.fst ρ (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α))) :=
  (measurePreserving_fst (μ := ρ)
    (ν := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α))).hasLaw

/-- On `binomialThinningMeasure ρ α`, `Prod.fst` has law `ρ`. -/
theorem hasLaw_fst_binomialThinningMeasure (ρ : Measure ℕ) (α : unitInterval) :
    HasLaw Prod.fst ρ (binomialThinningMeasure ρ α) :=
  hasLaw_fst_prod_infinitePi_bernoulli ρ α

/-- Canonical construction of a Steutel–van Harn binomial thinning on the product space
`ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber(α))` for any count law `ρ` and parameter `α`. -/
theorem isBinomialThinning_prod_infinitePi (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (α : unitInterval) :
    IsBinomialThinning (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α)))
      α Prod.fst (fun r ω ↦ ω.2 (r - 1)) := by
  set π : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, α)
  refine ⟨measurable_fst.aemeasurable, ?_, ?_, ?_⟩
  · have hiid : iIndepFun (fun (r : ℕ) (z : ℕ → ℕ) ↦ z r) π :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ Ber((1 : ℕ), 0, α))
        (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    have hmp : MeasurePreserving Prod.snd (ρ.prod π) π :=
      measurePreserving_snd (μ := ρ) (ν := π)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpre_inter :
        (⋂ r ∈ S, (fun ω : ℕ × (ℕ → ℕ) ↦ ω.2 (r + 1 - 1)) ⁻¹' sets r) =
          Prod.snd ⁻¹' (⋂ r ∈ S, (fun z : ℕ → ℕ ↦ z r) ⁻¹' sets r) := by
      ext ω; simp
    have hmeas_inter : MeasurableSet (⋂ r ∈ S, (fun z : ℕ → ℕ ↦ z r) ⁻¹' sets r) :=
      MeasurableSet.biInter S.countable_toSet fun r hr ↦ measurable_pi_apply r (hsets r hr)
    rw [hpre_inter, hmp.measure_preimage hmeas_inter.nullMeasurableSet,
      hiid.measure_inter_preimage_eq_mul S hsets]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp only [Nat.add_sub_cancel]
    exact (hmp.measure_preimage (measurable_pi_apply r (hsets r hr)).nullMeasurableSet).symm
  · intro r _
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, α)) (r - 1)).comp
      (measurePreserving_snd (μ := ρ) (ν := π))).hasLaw
  · simp only [Nat.add_sub_cancel]
    exact indepFun_prod (μ := ρ) (ν := π) measurable_id measurable_id

/-- Canonical witness that `binomialThinningMeasure ρ α` satisfies `IsBinomialThinning` for every
count probability measure `ρ` and thinning parameter `α`. -/
theorem isBinomialThinning_binomialThinningMeasure (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (α : unitInterval) :
    IsBinomialThinning (binomialThinningMeasure ρ α) α Prod.fst (fun r ω ↦ ω.2 (r - 1)) :=
  isBinomialThinning_prod_infinitePi ρ α

private lemma ae_le_one_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℕ} {α : unitInterval} (hY : HasLaw Y Ber((1 : ℕ), 0, α) P) :
    ∀ᵐ ω ∂P, Y ω ≤ 1 := by
  have hcompl : Ber((1 : ℕ), 0, α) {k : ℕ | k ≤ 1}ᶜ = 0 := by
    rw [bernoulliMeasure_apply_of_notMem_of_notMem α MeasurableSet.of_discrete] <;> simp
  rw [ae_iff]
  have hpre : P (Y ⁻¹' {k : ℕ | k ≤ 1}ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.of_discrete,
      hY.map_eq, hcompl]
  exact hpre

/-- Under `IsBinomialThinning`, the thinned count almost surely does not exceed `X`. -/
theorem IsBinomialThinning.thinSum_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z) :
    ∀ᵐ ω ∂P, thinSum X Z ω ≤ X ω := by
  have hall : ∀ᵐ ω ∂P, ∀ r : ℕ, Z (r + 1) ω ≤ 1 :=
    ae_all_iff.mpr fun r ↦ ae_le_one_of_hasLaw_bernoulli (h.hasLaw_seq (r + 1) (by omega))
  filter_upwards [hall] with ω hω
  rw [thinSum_eq_sum_range]
  exact (Finset.sum_le_sum fun r _ ↦ hω r).trans_eq (by simp)

/-- Boundary law `0 ∘ X = 0` almost surely when the thinning parameter is `0`. -/
theorem IsBinomialThinning.thinSum_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P 0 X Z) :
    thinSum X Z =ᵐ[P] 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ r : ℕ, Z (r + 1) ω = 0 := by
    rw [ae_all_iff]
    intro r
    have hlaw := h.hasLaw_seq (r + 1) (by omega)
    rw [ae_iff]
    have hpre : P (Z (r + 1) ⁻¹' {0}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.of_discrete,
        hlaw.map_eq, bernoulliMeasure_zero]
      simp
    exact hpre
  filter_upwards [hall] with ω hω
  rw [thinSum_eq_sum_range, Pi.zero_apply]
  exact Finset.sum_eq_zero fun r _ ↦ hω r

/-- Boundary law `1 ∘ X = X` almost surely when the thinning parameter is `1`. -/
theorem IsBinomialThinning.thinSum_ae_eq_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P 1 X Z) :
    thinSum X Z =ᵐ[P] X := by
  have hall : ∀ᵐ ω ∂P, ∀ r : ℕ, Z (r + 1) ω = 1 := by
    rw [ae_all_iff]
    intro r
    have hlaw := h.hasLaw_seq (r + 1) (by omega)
    rw [ae_iff]
    have hpre : P (Z (r + 1) ⁻¹' {1}ᶜ) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.of_discrete,
        hlaw.map_eq, bernoulliMeasure_one]
      simp
    exact hpre
  filter_upwards [hall] with ω hω
  rw [thinSum_eq_sum_range]
  exact (Finset.sum_congr rfl fun r _ ↦ hω r).trans (by simp)

/-- The `n`-fold additive convolution power of `Ber(α)` on `ℕ` is the binomial law `Bin(n, α)`. -/
theorem convolutionPower_bernoulliMeasure_eq_binomial (n : ℕ) (α : unitInterval) :
    (Ber((1 : ℕ), 0, α)).convolutionPower n = Bin(n, α) := by
  induction n with
  | zero => simp [binomial_zero]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, ih, ← binomial_one_eq_bernoulliMeasure,
        TauCeti.Probability.binomial_conv_binomial]

/-- Unconditional mixture law of binomial thinning: if `X` has law `ρ`, then `thinSum X Z` has
law `ρ.bind (fun n ↦ Bin(n, α))`. -/
theorem IsBinomialThinning.hasLaw_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {ρ : Measure ℕ}
    (h : IsBinomialThinning P α X Z) (hX : HasLaw X ρ P) :
    HasLaw (thinSum X Z) (ρ.bind fun n ↦ Bin(n, α)) P := by
  have hsum := h.indep_seq.hasLaw_sum_range_bind
    (fun r ↦ h.hasLaw_seq (r + 1) (Nat.le_add_left 1 r)) hX h.indep_count_seq
  have hconv : (Ber((1 : ℕ), 0, α)).convolutionPower = fun n ↦ Bin(n, α) :=
    funext fun n ↦ convolutionPower_bernoulliMeasure_eq_binomial n α
  have hfun : (fun ω ↦ ∑ r ∈ Finset.range (X ω), Z (r + 1) ω) = thinSum X Z :=
    funext fun ω ↦ (thinSum_eq_sum_range X Z ω).symm
  rwa [hconv, hfun] at hsum

private lemma IndepFun.hasLaw_cond {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Y : Ω → β}
    {ν : Measure β} (hXY : IndepFun X Y P) (hY : HasLaw Y ν P) {s : Set α}
    (hs : MeasurableSet s) (hc : P (X ⁻¹' s) ≠ 0) :
    HasLaw Y ν P[|X in s] := by
  let Y' : Ω → β := hY.aemeasurable.mk Y
  have hY'_meas : Measurable Y' := hY.aemeasurable.measurable_mk
  have hYY' : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hXY' : IndepFun X Y' P := hXY.congr Filter.EventuallyEq.rfl hYY'
  have hY'_law : HasLaw Y' ν P := hY.congr hYY'.symm
  have hcond_law : HasLaw Y' ν P[|X in s] := by
    refine ⟨hY'_meas.aemeasurable, Measure.ext fun t ht ↦ ?_⟩
    rw [Measure.map_apply hY'_meas ht, cond_apply' (hY'_meas ht),
      hXY'.measure_inter_preimage_eq_mul s t hs ht, ← mul_assoc,
      ENNReal.inv_mul_cancel hc (measure_ne_top P _), one_mul,
      ← Measure.map_apply hY'_meas ht, hY'_law.map_eq]
  exact hcond_law.congr (ae_iff.mpr (cond_absolutelyContinuous (ae_iff.mp hYY')))

/-- Conditional law of binomial thinning: given `{X = n}` of positive probability,
`thinSum X Z` has conditional law `Bin(n, α)` under `P[|X ← n]`. -/
theorem IsBinomialThinning.hasLaw_thinSum_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    {n : ℕ} (hc : P (X ⁻¹' {n}) ≠ 0) :
    HasLaw (thinSum X Z) Bin(n, α) P[|X ← n] := by
  have := h.isProbabilityMeasure
  let Sn : Ω → ℕ := fun ω ↦ ∑ r ∈ Finset.range n, Z (r + 1) ω
  have hSn_law : HasLaw Sn Bin(n, α) P := by
    have hpow := h.indep_seq.hasLaw_finset_sum_convolutionPower
      (fun r ↦ h.hasLaw_seq (r + 1) (Nat.le_add_left 1 r)) (Finset.range n)
    simpa only [Sn, Finset.sum_fn, Finset.card_range,
      convolutionPower_bernoulliMeasure_eq_binomial] using hpow
  have hSn_indep : IndepFun X Sn P := by
    have hm : Measurable fun z : ℕ → ℕ ↦ ∑ r ∈ Finset.range n, z r :=
      Finset.measurable_sum (Finset.range n) fun r _ ↦ measurable_pi_apply r
    exact h.indep_count_seq.comp measurable_id hm
  have hSn_cond : HasLaw Sn Bin(n, α) P[|X ← n] :=
    IndepFun.hasLaw_cond hSn_indep hSn_law (measurableSet_singleton n) hc
  have hae_X : ∀ᵐ ω ∂P[|X ← n], X ω = n :=
    ae_cond_mem₀ (h.aemeasurable_count.nullMeasurable (measurableSet_singleton n))
  refine hSn_cond.congr ?_
  filter_upwards [hae_X] with ω hω
  simp only [Sn, thinSum_eq_sum_range, hω]

/-- Binomial thinning preserves first-moment integrability. -/
theorem IsBinomialThinning.integrable_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    (hX : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    Integrable (fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ)) P :=
    (Measurable.of_discrete.comp_aemeasurable h.aemeasurable_thinSum).aestronglyMeasurable
  refine hX.mono' hm ?_
  filter_upwards [h.thinSum_le_ae] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

private lemma integral_natCast_binomial (n : ℕ) (α : unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(n, α) = (α : ℝ) * (n : ℝ) := by
  have h := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, α)))
  rw [integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id] at h
  simpa only [id_eq] using h

/-- Expectation formula $\mathbb{E}[\alpha \circ X] = \alpha\,\mathbb{E}[X]$ for binomial
thinning of an integrable count variable. -/
theorem IsBinomialThinning.integral_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    (hX : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    ∫ ω, (Nat.cast (thinSum X Z ω) : ℝ) ∂P = (α : ℝ) * ∫ ω, (X ω : ℝ) ∂P := by
  let ρ : Measure ℕ := P.map X
  have hX_law : HasLaw X ρ P := ⟨h.aemeasurable_count, rfl⟩
  have hThin_law : HasLaw (thinSum X Z) (ρ.bind fun n ↦ Bin(n, α)) P := h.hasLaw_thinSum hX_law
  have hint_bind : Integrable (fun k : ℕ ↦ (k : ℝ)) (ρ.bind fun n ↦ Bin(n, α)) := by
    rw [← hThin_law.map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      hThin_law.aemeasurable]
    exact h.integrable_thinSum hX
  calc
    ∫ ω, (Nat.cast (thinSum X Z ω) : ℝ) ∂P = ∫ k : ℕ, (k : ℝ) ∂(ρ.bind fun n ↦ Bin(n, α)) := by
      rw [← hThin_law.map_eq, integral_map hThin_law.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    _ = ∫ n : ℕ, ∫ k : ℕ, (k : ℝ) ∂Bin(n, α) ∂ρ :=
      Measure.integral_bind Measurable.of_discrete.aemeasurable hint_bind
    _ = (α : ℝ) * ∫ n : ℕ, (n : ℝ) ∂ρ := by
      simp_rw [integral_natCast_binomial]
      exact integral_const_mul _ _
    _ = (α : ℝ) * ∫ ω, (X ω : ℝ) ∂P := by
      rw [integral_map h.aemeasurable_count Measurable.of_discrete.aestronglyMeasurable]

/-- Binomial thinning preserves square-integrability (`MemLp · 2`). -/
theorem IsBinomialThinning.memLp_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    (hX : MemLp (fun ω ↦ (X ω : ℝ)) 2 P) :
    MemLp (fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ)) 2 P := by
  have hm : AEStronglyMeasurable (fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ)) P :=
    (Measurable.of_discrete.comp_aemeasurable h.aemeasurable_thinSum).aestronglyMeasurable
  refine hX.mono' hm ?_
  filter_upwards [h.thinSum_le_ae] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

/-- Variance formula $\mathrm{Var}(\alpha \circ X) = \alpha^2 \mathrm{Var}(X) + \alpha(1-\alpha)
\mathbb{E}[X]$ for a square-integrable count variable `X`. -/
theorem IsBinomialThinning.variance_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    (hX : MemLp (fun ω ↦ (X ω : ℝ)) 2 P) :
    Var[fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ); P] =
      (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); P] +
        (α : ℝ) * (1 - (α : ℝ)) * ∫ ω, (X ω : ℝ) ∂P := by
  have := h.isProbabilityMeasure
  let ρ : Measure ℕ := P.map X
  have hX_law : HasLaw X ρ P := ⟨h.aemeasurable_count, rfl⟩
  have : IsProbabilityMeasure ρ := hX_law.isProbabilityMeasure_iff.mp inferInstance
  have hThin_law : HasLaw (thinSum X Z) (ρ.bind fun n ↦ Bin(n, α)) P := h.hasLaw_thinSum hX_law
  have hMem_bind : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (ρ.bind fun n ↦ Bin(n, α)) := by
    rw [← hThin_law.map_eq]
    exact (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable
      hThin_law.aemeasurable).mpr (h.memLp_thinSum hX)
  have hvar_bin (n : ℕ) : Var[fun k : ℕ ↦ (k : ℝ); Bin(n, α)] =
      (α : ℝ) * (1 - (α : ℝ)) * (n : ℝ) := by
    have hv := TauCeti.Probability.variance_id_map_cast_binomial n α
    rwa [variance_map aemeasurable_id Measurable.of_discrete.aemeasurable,
      Function.id_comp] at hv
  calc
    Var[fun ω ↦ (Nat.cast (thinSum X Z ω) : ℝ); P] =
        Var[fun k : ℕ ↦ (k : ℝ); ρ.bind fun n ↦ Bin(n, α)] := by
      rw [← hThin_law.map_eq,
        variance_map Measurable.of_discrete.aemeasurable hThin_law.aemeasurable]
      rfl
    _ = (∫ n : ℕ, Var[fun k : ℕ ↦ (k : ℝ); Bin(n, α)] ∂ρ) +
          Var[fun n : ℕ ↦ ∫ k : ℕ, (k : ℝ) ∂Bin(n, α); ρ] :=
      TauCeti.Probability.variance_bind Measurable.of_discrete
        (Filter.Eventually.of_forall fun _ ↦ inferInstance) hMem_bind
    _ = (α : ℝ) * (1 - (α : ℝ)) * (∫ n : ℕ, (n : ℝ) ∂ρ) +
          (α : ℝ) ^ 2 * Var[fun n : ℕ ↦ (n : ℝ); ρ] := by
      simp_rw [hvar_bin, integral_natCast_binomial]
      rw [integral_const_mul, variance_const_mul]
    _ = (α : ℝ) ^ 2 * Var[fun ω ↦ (X ω : ℝ); P] +
          (α : ℝ) * (1 - (α : ℝ)) * ∫ ω, (X ω : ℝ) ∂P := by
      rw [integral_map h.aemeasurable_count Measurable.of_discrete.aestronglyMeasurable,
        variance_map Measurable.of_discrete.aemeasurable h.aemeasurable_count]
      simp only [Function.comp_def]
      ring

private lemma abs_one_add_mul_sub_one_le_one (α : unitInterval) {u : ℝ} (hu : |u| ≤ 1) :
    |1 + (α : ℝ) * (u - 1)| ≤ 1 := by
  have hu' := abs_le.mp hu
  rw [abs_le]
  constructor <;> nlinarith [α.2.1, α.2.2]

/-- Probability-generating function of a binomially thinned variable on `[-1, 1]`, written as
$\mathrm{pgf}_{\alpha \circ X}(u) = \mathrm{pgf}_X(1 + \alpha(u - 1))$. -/
theorem IsBinomialThinning.pgf_thinSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (thinSum X Z) P u =
      TauCeti.Probability.pgf X P (1 + (α : ℝ) * (u - 1)) := by
  have := h.isProbabilityMeasure
  let ρ : Measure ℕ := P.map X
  have hX_law : HasLaw X ρ P := ⟨h.aemeasurable_count, rfl⟩
  have : IsProbabilityMeasure ρ := hX_law.isProbabilityMeasure_iff.mp inferInstance
  have hThin_law : HasLaw (thinSum X Z) (ρ.bind fun n ↦ Bin(n, α)) P := h.hasLaw_thinSum hX_law
  have : IsProbabilityMeasure (ρ.bind fun n ↦ Bin(n, α)) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  have hint : Integrable (fun k : ℕ ↦ u ^ k) (ρ.bind fun n ↦ Bin(n, α)) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hu
  rw [TauCeti.Probability.HasLaw.pgf_eq hThin_law, TauCeti.Probability.HasLaw.pgf_eq hX_law,
    TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [← TauCeti.Probability.pgf_def (fun k : ℕ ↦ k) (Bin(_, α)) u,
    show (fun k : ℕ ↦ k) = id from rfl, TauCeti.Probability.pgf_binomial]
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]
  congr 1; funext n; ring

/-- Probability-generating function of a binomially thinned variable on `[-1, 1]`, written in the
equivalent form $\mathrm{pgf}_{\alpha \circ X}(u) = \mathrm{pgf}_X(1 - \alpha(1 - u))$. -/
theorem IsBinomialThinning.pgf_thinSum_eq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} (h : IsBinomialThinning P α X Z)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (thinSum X Z) P u =
      TauCeti.Probability.pgf X P (1 - (α : ℝ) * (1 - u)) := by
  rw [h.pgf_thinSum hu]; congr 1; ring

end BinomialThinning

/-! ### Poisson and compound Poisson thinning invariance -/

section PoissonAndCompoundPoisson

/-- Binomial thinning of a `Poi(r)` count variable has law `Poi(α * r)`. -/
theorem IsBinomialThinning.hasLaw_thinSum_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {r : ℝ≥0}
    (h : IsBinomialThinning P α X Z) (hX : HasLaw X (poissonMeasure r) P) :
    HasLaw (thinSum X Z) (poissonMeasure (⟨(α : ℝ), α.2.1⟩ * r)) P := by
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure (P.map (thinSum X Z)) := P.isFiniteMeasure_map (thinSum X Z)
  refine ⟨h.aemeasurable_thinSum, TauCeti.Probability.measure_eq_of_pgf_eqOn fun u hu ↦ ?_⟩
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  rw [TauCeti.Probability.pgf_map h.aemeasurable_thinSum, h.pgf_thinSum hu_abs,
    TauCeti.Probability.HasLaw.pgf_eq hX, TauCeti.Probability.pgf_poissonMeasure,
    TauCeti.Probability.pgf_poissonMeasure]
  congr 1
  change (r : ℝ) * (1 + (α : ℝ) * (u - 1) - 1) = (α : ℝ) * (r : ℝ) * (u - 1)
  ring

/-- For a Poisson-distributed count variable `X`, the probability-generating function of
`thinSum X Z` equals $\exp(\alpha r (u - 1))$ at every real argument `u`. -/
theorem IsBinomialThinning.pgf_thinSum_of_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ} {r : ℝ≥0}
    (h : IsBinomialThinning P α X Z) (hX : HasLaw X (poissonMeasure r) P) (u : ℝ) :
    TauCeti.Probability.pgf (thinSum X Z) P u = Real.exp (((α : ℝ) * (r : ℝ)) * (u - 1)) := by
  rw [TauCeti.Probability.HasLaw.pgf_eq (h.hasLaw_thinSum_poissonMeasure hX),
    TauCeti.Probability.pgf_poissonMeasure]
  rfl

/-- On `[-1, 1]`, the probability-generating function of an `n`-fold convolution power on `ℕ` is
the `n`-th power of the single-jump probability-generating function. -/
theorem pgf_convolutionPower_of_abs_le_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf id (ν.convolutionPower n) u =
      TauCeti.Probability.pgf id ν u ^ n := by
  induction n with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.pgf_conv_of_abs_le_one _ _ hu, ih, pow_succ]

/-- On `[-1, 1]`, the probability-generating function of a compound Poisson law on `ℕ` is
$\exp(r(\mathrm{pgf}_\nu(u) - 1))$. -/
theorem pgf_compoundPoissonMeasure_of_abs_le_one (r : ℝ≥0) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf id (TauCeti.Probability.compoundPoissonMeasure r ν) u =
      Real.exp ((r : ℝ) * (TauCeti.Probability.pgf id ν u - 1)) := by
  have hint : Integrable (fun k : ℕ ↦ u ^ k)
      (TauCeti.Probability.compoundPoissonMeasure r ν) := by
    simpa only [id_eq] using
      TauCeti.Probability.integrable_pow_of_abs_le_one (X := id) aemeasurable_id hu
  rw [TauCeti.Probability.compoundPoissonMeasure_def] at hint ⊢
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [← TauCeti.Probability.pgf_def (fun k : ℕ ↦ k) (ν.convolutionPower _) u,
    show (fun k : ℕ ↦ k) = id from rfl, pgf_convolutionPower_of_abs_le_one ν _ hu]
  simpa only [TauCeti.Probability.pgf_def, id_eq] using
    TauCeti.Probability.pgf_poissonMeasure r (TauCeti.Probability.pgf id ν u)

/-- Compound Poisson thinning invariance: binomial thinning of a compound Poisson count with rate
`r` and jump law `ν` is compound Poisson with rate `r` and binomially thinned jump law
`ν.bind (fun n ↦ Bin(n, α))`. -/
theorem IsBinomialThinning.hasLaw_thinSum_compoundPoissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval} {X : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    {r : ℝ≥0} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hX : HasLaw X (TauCeti.Probability.compoundPoissonMeasure r ν) P)
    (h : IsBinomialThinning P α X Z) :
    HasLaw (thinSum X Z)
      (TauCeti.Probability.compoundPoissonMeasure r (ν.bind fun n ↦ Bin(n, α))) P := by
  have := h.isProbabilityMeasure
  have : IsFiniteMeasure (P.map (thinSum X Z)) := P.isFiniteMeasure_map (thinSum X Z)
  have : IsProbabilityMeasure (ν.bind fun n ↦ Bin(n, α)) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  refine ⟨h.aemeasurable_thinSum, TauCeti.Probability.measure_eq_of_pgf_eqOn fun u hu ↦ ?_⟩
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  have hu'_abs : |1 + (α : ℝ) * (u - 1)| ≤ 1 := abs_one_add_mul_sub_one_le_one α hu_abs
  rw [TauCeti.Probability.pgf_map h.aemeasurable_thinSum, h.pgf_thinSum hu_abs,
    TauCeti.Probability.HasLaw.pgf_eq hX,
    pgf_compoundPoissonMeasure_of_abs_le_one r ν hu'_abs,
    pgf_compoundPoissonMeasure_of_abs_le_one r _ hu_abs]
  congr 3
  have hint : Integrable (fun k : ℕ ↦ u ^ k) (ν.bind fun n ↦ Bin(n, α)) := by
    simpa only [id_eq] using
      TauCeti.Probability.integrable_pow_of_abs_le_one (X := id) aemeasurable_id hu_abs
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [← TauCeti.Probability.pgf_def (fun k : ℕ ↦ k) (Bin(_, α)) u,
    show (fun k : ℕ ↦ k) = id from rfl, TauCeti.Probability.pgf_binomial]
  refine integral_congr_ae (G := ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
  ring

/-- The rate-weighted convex combination of two probability jump measures is a probability
measure whenever the total rate `r₁ + r₂` is strictly positive. -/
theorem isProbabilityMeasure_compoundPoisson_sum_jump {r₁ r₂ : ℝ≥0} (hr : 0 < r₁ + r₂)
    (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsProbabilityMeasure
      (ENNReal.ofReal ((r₁ : ℝ) / (r₁ + r₂ : ℝ)) • ν₁ +
        ENNReal.ofReal ((r₂ : ℝ) / (r₁ + r₂ : ℝ)) • ν₂) := by
  have hr' : 0 < (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr
  have hw1 : 0 ≤ (r₁ : ℝ) / (r₁ + r₂ : ℝ) := div_nonneg r₁.2 hr'.le
  have hw2 : 0 ≤ (r₂ : ℝ) / (r₁ + r₂ : ℝ) := div_nonneg r₂.2 hr'.le
  constructor
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add hw1 hw2]
  have hsum : (r₁ : ℝ) / (r₁ + r₂ : ℝ) + (r₂ : ℝ) / (r₁ + r₂ : ℝ) = 1 := by
    rw [← add_div, div_self hr'.ne']
  rw [hsum, ENNReal.ofReal_one]

/-- Explicit independent-sum closure of compound Poisson count variables at positive total rate:
if `X₁` and `X₂` are independent compound Poisson counts with rates `r₁`, `r₂` (`0 < r₁ + r₂`)
and probability jump laws `ν₁`, `ν₂`, then `X₁ + X₂` is compound Poisson with rate `r₁ + r₂` and
convex-combination jump law `(r₁ / (r₁ + r₂)) ν₁ + (r₂ / (r₁ + r₂)) ν₂`. -/
theorem IndepFun.hasLaw_add_compoundPoissonMeasure_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r₁ r₂ : ℝ≥0} {ν₁ ν₂ : Measure ℕ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {X₁ X₂ : Ω → ℕ}
    (hIndep : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (TauCeti.Probability.compoundPoissonMeasure r₁ ν₁) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.compoundPoissonMeasure r₂ ν₂) P)
    (hr : 0 < r₁ + r₂) :
    HasLaw (X₁ + X₂)
      (TauCeti.Probability.compoundPoissonMeasure (r₁ + r₂)
        (ENNReal.ofReal ((r₁ : ℝ) / (r₁ + r₂ : ℝ)) • ν₁ +
          ENNReal.ofReal ((r₂ : ℝ) / (r₁ + r₂ : ℝ)) • ν₂)) P := by
  have : IsProbabilityMeasure P := hX₁.isProbabilityMeasure_iff.mpr inferInstance
  let μ : Measure ℕ :=
    ENNReal.ofReal ((r₁ : ℝ) / (r₁ + r₂ : ℝ)) • ν₁ +
      ENNReal.ofReal ((r₂ : ℝ) / (r₁ + r₂ : ℝ)) • ν₂
  have : IsProbabilityMeasure μ := isProbabilityMeasure_compoundPoisson_sum_jump hr ν₁ ν₂
  have hsum_meas : AEMeasurable (X₁ + X₂) P := hX₁.aemeasurable.add hX₂.aemeasurable
  have : IsFiniteMeasure (P.map (X₁ + X₂)) := P.isFiniteMeasure_map (X₁ + X₂)
  refine ⟨hsum_meas, TauCeti.Probability.measure_eq_of_pgf_eqOn fun u hu ↦ ?_⟩
  have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  have hr' : 0 < (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr
  have hw1 : 0 ≤ (r₁ : ℝ) / (r₁ + r₂ : ℝ) := div_nonneg r₁.2 hr'.le
  have hw2 : 0 ≤ (r₂ : ℝ) / (r₁ + r₂ : ℝ) := div_nonneg r₂.2 hr'.le
  have hint₁ : Integrable (fun k : ℕ ↦ u ^ k)
      (ENNReal.ofReal ((r₁ : ℝ) / (r₁ + r₂ : ℝ)) • ν₁) := by
    simpa only [id_eq] using
      (TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν₁) (X := id)
        aemeasurable_id hu_abs).smul_measure ENNReal.ofReal_ne_top
  have hint₂ : Integrable (fun k : ℕ ↦ u ^ k)
      (ENNReal.ofReal ((r₂ : ℝ) / (r₁ + r₂ : ℝ)) • ν₂) := by
    simpa only [id_eq] using
      (TauCeti.Probability.integrable_pow_of_abs_le_one (μ := ν₂) (X := id)
        aemeasurable_id hu_abs).smul_measure ENNReal.ofReal_ne_top
  have hpgf_μ : TauCeti.Probability.pgf id μ u =
      ((r₁ : ℝ) / (r₁ + r₂ : ℝ)) * TauCeti.Probability.pgf id ν₁ u +
        ((r₂ : ℝ) / (r₁ + r₂ : ℝ)) * TauCeti.Probability.pgf id ν₂ u := by
    simp only [μ, TauCeti.Probability.pgf_def, id_eq]
    rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, smul_eq_mul, smul_eq_mul]
  rw [TauCeti.Probability.pgf_map hsum_meas,
    TauCeti.Probability.IndepFun.pgf_add_of_abs_le_one hIndep hX₁.aemeasurable
      hX₂.aemeasurable hu_abs,
    TauCeti.Probability.HasLaw.pgf_eq hX₁, TauCeti.Probability.HasLaw.pgf_eq hX₂,
    pgf_compoundPoissonMeasure_of_abs_le_one r₁ ν₁ hu_abs,
    pgf_compoundPoissonMeasure_of_abs_le_one r₂ ν₂ hu_abs,
    ← Real.exp_add,
    pgf_compoundPoissonMeasure_of_abs_le_one (r₁ + r₂) μ hu_abs, hpgf_μ]
  congr 1
  push_cast
  have hne : (r₁ : ℝ) + (r₂ : ℝ) ≠ 0 := hr'.ne'
  field_simp [hne]
  ring

/-- Closure of compound Poisson distributions on `ℕ` under independent addition at arbitrary
nonnegative rates (including `r₁ + r₂ = 0`). -/
theorem IndepFun.exists_hasLaw_add_compoundPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r₁ r₂ : ℝ≥0} {ν₁ ν₂ : Measure ℕ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {X₁ X₂ : Ω → ℕ}
    (hIndep : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ (TauCeti.Probability.compoundPoissonMeasure r₁ ν₁) P)
    (hX₂ : HasLaw X₂ (TauCeti.Probability.compoundPoissonMeasure r₂ ν₂) P) :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      HasLaw (X₁ + X₂) (TauCeti.Probability.compoundPoissonMeasure (r₁ + r₂) μ) P := by
  by_cases hr : 0 < r₁ + r₂
  · exact ⟨_, isProbabilityMeasure_compoundPoisson_sum_jump hr ν₁ ν₂,
      IndepFun.hasLaw_add_compoundPoissonMeasure_of_pos hIndep hX₁ hX₂ hr⟩
  · have hr0 : r₁ + r₂ = 0 := le_antisymm (not_lt.mp hr) zero_le
    have hr₁ : r₁ = 0 := add_eq_zero.mp hr0 |>.1
    have hr₂ : r₂ = 0 := add_eq_zero.mp hr0 |>.2
    subst hr₁ hr₂
    have : IsProbabilityMeasure P := hX₁.isProbabilityMeasure_iff.mpr inferInstance
    refine ⟨ν₁, inferInstance, ?_⟩
    simp only [add_zero, TauCeti.Probability.compoundPoissonMeasure_zero] at hX₁ hX₂ ⊢
    simpa only [Measure.dirac_zero_conv] using hIndep.hasLaw_add hX₁ hX₂

end PoissonAndCompoundPoisson

/-! ### Multivariate probability-generating functions and uniqueness -/

section JointPGF

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The multivariate probability-generating function
$\mathrm{pgf}_{\mathbf{Y}}(u) = \int \prod_i u_i^{Y_i(\omega)} \, d\mu(\omega)$ of a
finite-index count vector `Y : Ω → ι → ℕ`. -/
@[nolint defsWithUnderscore]
def jointPGF (Y : Ω → ι → ℕ) (μ : Measure Ω) (u : ι → ℝ) : ℝ :=
  ∫ ω, ∏ i, u i ^ Y ω i ∂μ

/-- Unfolded integral definition of `jointPGF`. -/
theorem jointPGF_def (Y : Ω → ι → ℕ) (μ : Measure Ω) (u : ι → ℝ) :
    jointPGF Y μ u = ∫ ω, ∏ i, u i ^ Y ω i ∂μ :=
  (rfl)

@[simp]
theorem jointPGF_ones (Y : Ω → ι → ℕ) (μ : Measure Ω) :
    jointPGF Y μ 1 = μ.real Set.univ := by
  simp [jointPGF_def]

/-- Almost-everywhere equal count vectors have identical multivariate probability-generating
functions. -/
theorem jointPGF_congr_ae {μ : Measure Ω} {Y₁ Y₂ : Ω → ι → ℕ} (h : Y₁ =ᵐ[μ] Y₂) :
    jointPGF Y₁ μ = jointPGF Y₂ μ := by
  funext u
  rw [jointPGF_def, jointPGF_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- Pushing forward the measure along `Y` computes `jointPGF` on the coordinate space `ι → ℕ`. -/
theorem jointPGF_map {μ : Measure Ω} {Y : Ω → ι → ℕ} (hY : AEMeasurable Y μ) (u : ι → ℝ) :
    jointPGF id (μ.map Y) u = jointPGF Y μ u := by
  have hm : Measurable fun k : ι → ℕ ↦ ∏ i, u i ^ k i :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  rw [jointPGF_def, jointPGF_def]
  simp only [id_eq]
  exact integral_map hY hm.aestronglyMeasurable

/-- Random count vectors with law `ν` share the multivariate probability-generating function of
`ν`. -/
theorem HasLaw.jointPGF_eq {μ : Measure Ω} {Y : Ω → ι → ℕ} {ν : Measure (ι → ℕ)}
    (hY : HasLaw Y ν μ) (u : ι → ℝ) :
    jointPGF Y μ u = jointPGF id ν u := by
  rw [← hY.map_eq, jointPGF_map hY.aemeasurable]

/-- On `[-1, 1]^ι`, the monomial integrand of `jointPGF` is integrable under any finite
measure. -/
theorem integrable_prod_pow_of_abs_le_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ι → ℕ} (hY : AEMeasurable Y μ) {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    Integrable (fun ω ↦ ∏ i, u i ^ Y ω i) μ := by
  have hm : AEMeasurable (fun ω ↦ ∏ i, u i ^ Y ω i) μ :=
    Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦
      ((measurable_pi_apply i).comp_aemeasurable hY).const_pow (u i)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, Finset.abs_prod]
  simp_rw [abs_pow]
  exact Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦
    pow_le_one₀ (abs_nonneg _) (hu i)

/-- On `[-1, 1]^ι`, `jointPGF` turns the sum of two independent count vectors into the product of
their multivariate probability-generating functions. -/
theorem IndepFun.jointPGF_add_of_abs_le_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ι → ℕ} (hXY : IndepFun X Y μ) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    jointPGF (X + Y) μ u = jointPGF X μ u * jointPGF Y μ u := by
  have hg : Measurable fun k : ι → ℕ ↦ ∏ i, u i ^ k i :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  have hindep := hXY.comp hg hg
  have hX_int := integrable_prod_pow_of_abs_le_one hX hu
  have hY_int := integrable_prod_pow_of_abs_le_one hY hu
  simp_rw [jointPGF_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  exact hindep.integral_mul_eq_mul_integral hX_int.aestronglyMeasurable
    hY_int.aestronglyMeasurable

/-- On `[-1, 1]^ι`, `jointPGF` turns a finite sum of mutually independent count vectors into the
product of their multivariate probability-generating functions. -/
theorem iIndepFun.jointPGF_sum_of_abs_le_one {κ : Type*} {μ : Measure Ω}
    {Y : κ → Ω → ι → ℕ} (h_indep : iIndepFun Y μ) (s : Finset κ)
    (h_meas : ∀ k ∈ s, AEMeasurable (Y k) μ) {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    jointPGF (∑ k ∈ s, Y k) μ u = ∏ k ∈ s, jointPGF (Y k) μ u := by
  classical
  have := h_indep.isProbabilityMeasure
  let g : (ι → ℕ) → ℝ := fun x ↦ ∏ i, u i ^ x i
  have hg : Measurable g :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  let F : s → Ω → ℝ := fun k ω ↦ g (Y k ω)
  have hF_indep : iIndepFun F μ := by
    have hYs : iIndepFun (fun k : s ↦ Y k) μ :=
      iIndepFun.precomp Subtype.val_injective h_indep
    simpa only [F, Function.comp_def] using hYs.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hF_meas : ∀ k : s, AEStronglyMeasurable (F k) μ := fun k ↦
    (integrable_prod_pow_of_abs_le_one (h_meas k k.2) hu).aestronglyMeasurable
  calc
    jointPGF (∑ k ∈ s, Y k) μ u = ∫ ω, ∏ k : s, F k ω ∂μ := by
      rw [jointPGF_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [F, g, Finset.sum_apply]
      rw [← Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (fun n : ℕ ↦ u i ^ n) (Finset.sum_coe_sort s fun k ↦ Y k ω i).symm
    _ = ∏ k : s, ∫ ω, F k ω ∂μ := hF_indep.integral_fun_prod_eq_prod_integral hF_meas
    _ = ∏ k ∈ s, jointPGF (Y k) μ u := by
      simpa only [F, g, jointPGF_def] using
        Finset.prod_coe_sort s fun k ↦ jointPGF (Y k) μ u

@[simp]
theorem jointPGF_update_one [DecidableEq ι] (Y : Ω → ι → ℕ) (μ : Measure Ω) (i : ι) (t : ℝ) :
    jointPGF Y μ (Function.update 1 i t) = TauCeti.Probability.pgf (fun ω ↦ Y ω i) μ t := by
  rw [jointPGF_def, TauCeti.Probability.pgf_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

/-- Multivariate probability-generating function uniqueness: two finite measures on `ι → ℕ`
whose `jointPGF`s agree on `(0, 1]^ι` are equal. -/
theorem measure_eq_of_jointPGF_eqOn {μ ν : Measure (ι → ℕ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : ι → ℝ, (∀ i, u i ∈ Set.Ioc 0 1) → jointPGF id μ u = jointPGF id ν u) :
    μ = ν := by
  let castVec : (ι → ℕ) → (ι → ℝ≥0∞) := fun k i ↦ (k i : ℝ≥0∞)
  let uncastVec : (ι → ℝ≥0∞) → (ι → ℕ) := fun x i ↦ Nat.floor (x i).toReal
  have hcast : Measurable castVec :=
    measurable_pi_iff.mpr fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have huncast : Measurable uncastVec :=
    measurable_pi_iff.mpr fun i ↦
      measurable_id.nat_floor.comp (ENNReal.measurable_toReal.comp (measurable_pi_apply i))
  have hleft : uncastVec ∘ castVec = id := by
    funext k
    ext i
    simp [castVec, uncastVec]
  have hmap_eq : μ.map castVec = ν.map castVec := by
    refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun m ↦ ?_
    let u : ι → ℝ := fun i ↦ Real.exp (-(m i : ℝ))
    have hu_Ioc : ∀ i, u i ∈ Set.Ioc 0 1 := fun i ↦
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
    have hu_abs : ∀ i, |u i| ≤ 1 := fun i ↦ by
      rw [abs_of_pos (hu_Ioc i).1]
      exact (hu_Ioc i).2
    have hterm (k : ι → ℕ) :
        (∏ i, EReal.exp (-((castVec k i : ℝ≥0∞) : EReal)) ^ m i) =
          ENNReal.ofReal (∏ i, u i ^ k i) := by
      have hexp (i : ι) :
          EReal.exp (-((castVec k i : ℝ≥0∞) : EReal)) ^ m i =
            ENNReal.ofReal (u i ^ k i) := by
        have hcoe : -((castVec k i : ℝ≥0∞) : EReal) = (((-(k i : ℝ)) : ℝ) : EReal) := by
          simp [castVec]
        rw [hcoe, EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_nonneg _)]
        congr 1
        simp only [u, ← Real.exp_nat_mul]
        ring_nf
      simp_rw [hexp]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (hu_Ioc i).1.le _).symm
    have hlint (ρ : Measure (ι → ℕ)) [IsFiniteMeasure ρ] :
        ∫⁻ x, ∏ i, EReal.exp (-(x i : EReal)) ^ m i ∂ρ.map castVec =
          ENNReal.ofReal (jointPGF id ρ u) := by
      have hm : Measurable fun x : ι → ℝ≥0∞ ↦ ∏ i, EReal.exp (-(x i : EReal)) ^ m i := by
        fun_prop
      rw [lintegral_map hm hcast]
      simp_rw [hterm]
      have hint := integrable_prod_pow_of_abs_le_one (μ := ρ) (Y := id) aemeasurable_id hu_abs
      simp only [id_eq] at hint
      rw [jointPGF_def]
      simp only [id_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun k ↦
          Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu_Ioc i).1.le _)).symm
    rw [hlint μ, hlint ν, h u hu_Ioc]
  calc
    μ = μ.map (uncastVec ∘ castVec) := by rw [hleft, Measure.map_id]
    _ = (μ.map castVec).map uncastVec := (Measure.map_map huncast hcast).symm
    _ = (ν.map castVec).map uncastVec := by rw [hmap_eq]
    _ = ν.map (uncastVec ∘ castVec) := Measure.map_map huncast hcast
    _ = ν := by rw [hleft, Measure.map_id]

/-- Two finite measures on `ι → ℕ` whose `jointPGF`s agree on `[-1, 1]^ι` are equal. -/
theorem measure_eq_of_jointPGF_eq_of_abs_le_one {μ ν : Measure (ι → ℕ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : ι → ℝ, (∀ i, |u i| ≤ 1) → jointPGF id μ u = jointPGF id ν u) :
    μ = ν :=
  measure_eq_of_jointPGF_eqOn fun u hu ↦ h u fun i ↦ by
    rw [abs_of_pos (hu i).1]
    exact (hu i).2

/-- Two almost-everywhere measurable count vectors whose `jointPGF`s agree on `(0, 1]^ι` are
identically distributed. -/
theorem identDistrib_of_jointPGF_eqOn {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → ι → ℕ} {Y : Ω' → ι → ℕ} (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ u : ι → ℝ, (∀ i, u i ∈ Set.Ioc 0 1) → jointPGF X P u = jointPGF Y Q u) :
    IdentDistrib X Y P Q := by
  have : IsFiniteMeasure (P.map X) := P.isFiniteMeasure_map X
  have : IsFiniteMeasure (Q.map Y) := Q.isFiniteMeasure_map Y
  refine ⟨hX, hY, measure_eq_of_jointPGF_eqOn fun u hu ↦ ?_⟩
  rw [jointPGF_map hX, jointPGF_map hY, h u hu]

/-- Two almost-everywhere measurable count vectors whose `jointPGF`s agree on `[-1, 1]^ι` are
identically distributed. -/
theorem identDistrib_of_jointPGF_eq_of_abs_le_one {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {X : Ω → ι → ℕ} {Y : Ω' → ι → ℕ} (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ u : ι → ℝ, (∀ i, |u i| ≤ 1) → jointPGF X P u = jointPGF Y Q u) :
    IdentDistrib X Y P Q :=
  identDistrib_of_jointPGF_eqOn hX hY fun u hu ↦ h u fun i ↦ by
    rw [abs_of_pos (hu i).1]
    exact (hu i).2

/-! ### Random-count vector sum law and joint PGF composition -/

omit [Fintype ι] in
/-- A 1-based random sum `thinSum N Z` of i.i.d. count vectors with common law `ζ`, stopped at an
independent count `N` with law `ρ`, has mixture law `ρ.bind ζ.convolutionPower`. -/
theorem iIndepFun.hasLaw_thinSum {P : Measure Ω} {N : Ω → ℕ} {ρ : Measure ℕ}
    {Z : ℕ → Ω → ι → ℕ} {ζ : Measure (ι → ℕ)}
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) ζ P) (hN : HasLaw N ρ P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P) :
    HasLaw (thinSum N Z) (ρ.bind ζ.convolutionPower) P := by
  have hsum := hIndep.hasLaw_sum_range_bind
    (fun r ↦ hLaw (r + 1) (Nat.le_add_left 1 r)) hN hCount
  have hfun : (fun ω ↦ ∑ r ∈ Finset.range (N ω), Z (r + 1) ω) = thinSum N Z :=
    funext fun ω ↦ (thinSum_eq_sum_range N Z ω).symm
  rwa [hfun] at hsum

private lemma integrable_and_jointPGF_convolutionPower {ζ : Measure (ι → ℕ)} {u : ι → ℝ}
    (hg : Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i) ζ) (n : ℕ) :
    Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i) (ζ.convolutionPower n) ∧
      jointPGF id (ζ.convolutionPower n) u = jointPGF id ζ u ^ n ∧
      (∫ k : ι → ℕ, ‖∏ i, u i ^ k i‖ ∂ζ.convolutionPower n) =
        (∫ k : ι → ℕ, ‖∏ i, u i ^ k i‖ ∂ζ) ^ n := by
  let g : (ι → ℕ) → ℝ := fun k ↦ ∏ i, u i ^ k i
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  have hg_add (x y : ι → ℕ) : g (x + y) = g x * g y := by
    simp only [g, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  induction n with
  | zero =>
      rw [Measure.convolutionPower_zero]
      refine ⟨integrable_dirac (by simp), ?_, ?_⟩
      · simp [jointPGF_def]
      · simp
  | succ n ih =>
      rcases ih with ⟨ih_int, ih_pgf, ih_norm⟩
      have hconv_int : Integrable g (ζ.convolutionPower n ∗ ζ) := by
        rw [Measure.conv,
          integrable_map_measure hg_meas.aestronglyMeasurable measurable_add.aemeasurable]
        convert ih_int.mul_prod hg using 1
        ext p
        exact hg_add p.1 p.2
      rw [Measure.convolutionPower_succ]
      refine ⟨hconv_int, ?_, ?_⟩
      · rw [jointPGF_def]
        simp only [id_eq]
        change ∫ k, g k ∂(ζ.convolutionPower n ∗ ζ) = _
        rw [integral_conv hconv_int]
        simp_rw [hg_add, integral_const_mul]
        rw [integral_mul_const]
        change jointPGF id (ζ.convolutionPower n) u * jointPGF id ζ u = _
        rw [ih_pgf, pow_succ]
      · change ∫ k, ‖g k‖ ∂(ζ.convolutionPower n ∗ ζ) = _
        rw [integral_conv hconv_int.norm]
        have hnorm_add (x y : ι → ℕ) : ‖g (x + y)‖ = ‖g x‖ * ‖g y‖ := by
          rw [hg_add, norm_mul]
        simp_rw [hnorm_add, integral_const_mul]
        rw [integral_mul_const, ih_norm, pow_succ]

/-- Multivariate probability-generating function composition on `[-1, 1]^ι`:
for an i.i.d. sequence `Z` independent of the count `N`,
$\mathrm{pgf}_{\mathrm{thinSum}\,N\,Z}(u) = \mathrm{pgf}_N(\mathrm{pgf}_{Z_1}(u))$. -/
theorem iIndepFun.jointPGF_thinSum_of_abs_le_one {P : Measure Ω} {N : Ω → ℕ}
    {Z : ℕ → Ω → ι → ℕ} {ζ : Measure (ι → ℕ)}
    (hIndep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P) (hN : AEMeasurable N P)
    (hLaw : ∀ r, 1 ≤ r → HasLaw (Z r) ζ P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P)
    {u : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) :
    jointPGF (thinSum N Z) P u = TauCeti.Probability.pgf N P (jointPGF (Z 1) P u) := by
  have := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure ζ := (hLaw 1 le_rfl).isProbabilityMeasure_iff.mp inferInstance
  let ρ : Measure ℕ := P.map N
  have hN_law : HasLaw N ρ P := ⟨hN, rfl⟩
  have : IsProbabilityMeasure ρ := hN_law.isProbabilityMeasure_iff.mp inferInstance
  have hThin_law := iIndepFun.hasLaw_thinSum hIndep hLaw hN_law hCount
  have : IsProbabilityMeasure (ρ.bind ζ.convolutionPower) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  have hint_bind : Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i) (ρ.bind ζ.convolutionPower) := by
    simpa only [id_eq] using integrable_prod_pow_of_abs_le_one (Y := id) aemeasurable_id hu
  have hint_ζ : Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i) ζ := by
    simpa only [id_eq] using integrable_prod_pow_of_abs_le_one (Y := id) aemeasurable_id hu
  rw [HasLaw.jointPGF_eq hThin_law, TauCeti.Probability.HasLaw.pgf_eq hN_law,
    HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_def]
  simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint_bind]
  simp_rw [← jointPGF_def (fun k : ι → ℕ ↦ k) (ζ.convolutionPower _) u,
    show (fun k : ι → ℕ ↦ k) = id from rfl,
    (integrable_and_jointPGF_convolutionPower hint_ζ _).2.1]
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]

/-- All-`u` multivariate probability-generating function composition for a Poisson count `N` and
`{0, 1}`-valued vector jumps: for every `u : ι → ℝ`,
$\mathrm{pgf}_{\mathrm{thinSum}\,N\,Z}(u) = \exp(r(\mathrm{pgf}_{Z_1}(u) - 1))$. -/
theorem iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure {P : Measure Ω} {N : Ω → ℕ}
    {r : ℝ≥0} {Z : ℕ → Ω → ι → ℕ} {ζ : Measure (ι → ℕ)}
    (hIndep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P)
    (hN : HasLaw N (poissonMeasure r) P)
    (hLaw : ∀ m, 1 ≤ m → HasLaw (Z m) ζ P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P)
    (hζ01 : ∀ᵐ k ∂ζ, ∀ i, k i ≤ 1) (u : ι → ℝ) :
    jointPGF (thinSum N Z) P u = Real.exp ((r : ℝ) * (jointPGF (Z 1) P u - 1)) := by
  have := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure ζ := (hLaw 1 le_rfl).isProbabilityMeasure_iff.mp inferInstance
  have hThin_law := iIndepFun.hasLaw_thinSum hIndep hLaw hN hCount
  have hg_meas : Measurable fun k : ι → ℕ ↦ ∏ i, u i ^ k i :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_id.const_pow (u i)).comp (measurable_pi_apply i)
  have hg_ζ : Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i) ζ := by
    refine (integrable_const (∏ i, max 1 |u i|)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hζ01] with k hk
    rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hki := hk i
    interval_cases k i <;> simp
  have hpow := integrable_and_jointPGF_convolutionPower hg_ζ
  have hg_bind : Integrable (fun k : ι → ℕ ↦ ∏ i, u i ^ k i)
      ((poissonMeasure r).bind ζ.convolutionPower) := by
    rw [Measure.integrable_bind_iff Measurable.of_discrete hg_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun n ↦ (hpow n).1, ?_⟩
    simp_rw [(hpow _).2.2]
    let C : ℝ := ∫ k : ι → ℕ, ‖∏ i, u i ^ k i‖ ∂ζ
    have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
    rw [integrable_poissonMeasure_iff]
    simpa only [C, Real.norm_of_nonneg (pow_nonneg hC_nonneg _)] using
      (TauCeti.Probability.hasSum_pow_poissonMeasure r C).summable
  rw [HasLaw.jointPGF_eq hThin_law, HasLaw.jointPGF_eq (hLaw 1 le_rfl), jointPGF_def]
  simp only [id_eq]
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hg_bind]
  simp_rw [← jointPGF_def (fun k : ι → ℕ ↦ k) (ζ.convolutionPower _) u,
    show (fun k : ι → ℕ ↦ k) = id from rfl, (hpow _).2.1]
  simpa only [TauCeti.Probability.pgf_def, id_eq] using
    TauCeti.Probability.pgf_poissonMeasure r (jointPGF id ζ u)

end JointPGF

/-! ### Bivariate cross-thinning generating functions and cross-covariance -/

section BivariateCrossThinning

private def pairToFin2 (p : ℕ × ℕ) : Fin 2 → ℕ := ![p.1, p.2]

private lemma measurable_pairToFin2 : Measurable pairToFin2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private lemma thinSum_pairToFin2 {Ω : Type*} (N : Ω → ℕ) (Z₁ Z₂ : ℕ → Ω → ℕ) (ω : Ω) :
    thinSum N (fun r ω' ↦ pairToFin2 (Z₁ r ω', Z₂ r ω')) ω =
      ![thinSum N Z₁ ω, thinSum N Z₂ ω] := by
  ext i
  fin_cases i <;> simp [pairToFin2, thinSum_apply]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Extracting the first-coordinate `IsBinomialThinning` witness from a jointly i.i.d. bivariate
Bernoulli thinning sequence independent of `N`. -/
theorem isBinomialThinning_left_of_bivariate {N : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    {α₁ : unitInterval} (hN : AEMeasurable N P)
    (hIndep : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hIdent : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₁ : HasLaw (Z₁ 1) Ber((1 : ℕ), 0, α₁) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P) :
    IsBinomialThinning P α₁ N Z₁ := by
  refine ⟨hN, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  · intro r hr
    have hid : IdentDistrib (Z₁ r) (Z₁ 1) P P := (hIdent r hr).comp measurable_fst
    exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hLaw₁.map_eq⟩
  · have hm : Measurable fun (p : ℕ → ℕ × ℕ) (r : ℕ) ↦ (p r).1 :=
      measurable_pi_iff.mpr fun r ↦ measurable_fst.comp (measurable_pi_apply r)
    simpa only [Function.comp_def, id_eq] using hCount.comp measurable_id hm

/-- Extracting the second-coordinate `IsBinomialThinning` witness from a jointly i.i.d. bivariate
Bernoulli thinning sequence independent of `N`. -/
theorem isBinomialThinning_right_of_bivariate {N : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    {α₂ : unitInterval} (hN : AEMeasurable N P)
    (hIndep : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hIdent : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₂ : HasLaw (Z₂ 1) Ber((1 : ℕ), 0, α₂) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P) :
    IsBinomialThinning P α₂ N Z₂ := by
  refine ⟨hN, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      hIndep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  · intro r hr
    have hid : IdentDistrib (Z₂ r) (Z₂ 1) P P := (hIdent r hr).comp measurable_snd
    exact ⟨hid.aemeasurable_fst, hid.map_eq.trans hLaw₂.map_eq⟩
  · have hm : Measurable fun (p : ℕ → ℕ × ℕ) (r : ℕ) ↦ (p r).2 :=
      measurable_pi_iff.mpr fun r ↦ measurable_snd.comp (measurable_pi_apply r)
    simpa only [Function.comp_def, id_eq] using hCount.comp measurable_id hm

private lemma memLp_natCast_of_hasLaw_bernoulli {Y : Ω → ℕ} {α : unitInterval}
    [IsProbabilityMeasure P] (hLaw : HasLaw Y Ber((1 : ℕ), 0, α) P) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (Y ω : ℝ)) p P := by
  refine (memLp_const (1 : ℝ)).mono'
    (Measurable.of_discrete.comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_le_one_of_hasLaw_bernoulli hLaw] with ω hω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hω

private lemma integral_mul_natCast_of_hasLaw_bernoulli {Y₁ Y₂ : Ω → ℕ} {α₁ α₂ : unitInterval}
    (hLaw₁ : HasLaw Y₁ Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw Y₂ Ber((1 : ℕ), 0, α₂) P) :
    ∫ ω, (Y₁ ω : ℝ) * (Y₂ ω : ℝ) ∂P = P.real {ω | Y₁ ω = 1 ∧ Y₂ ω = 1} := by
  have : IsProbabilityMeasure P := hLaw₁.isProbabilityMeasure_iff.mpr inferInstance
  let Y₁' : Ω → ℕ := hLaw₁.aemeasurable.mk Y₁
  let Y₂' : Ω → ℕ := hLaw₂.aemeasurable.mk Y₂
  let s' : Set Ω := {ω | Y₁' ω = 1 ∧ Y₂' ω = 1}
  have hs'_meas : MeasurableSet s' :=
    (hLaw₁.aemeasurable.measurable_mk (measurableSet_singleton 1)).inter
      (hLaw₂.aemeasurable.measurable_mk (measurableSet_singleton 1))
  have hs_ae : ({ω | Y₁ ω = 1 ∧ Y₂ ω = 1} : Set Ω) =ᵐ[P] s' := by
    filter_upwards [hLaw₁.aemeasurable.ae_eq_mk, hLaw₂.aemeasurable.ae_eq_mk] with ω h₁ h₂
    simp only [s', Y₁', Y₂', Set.mem_ofPred_eq, h₁, h₂]
  have hprod_ae : (fun ω ↦ (Y₁ ω : ℝ) * (Y₂ ω : ℝ)) =ᵐ[P] s'.indicator 1 := by
    filter_upwards [ae_le_one_of_hasLaw_bernoulli hLaw₁, ae_le_one_of_hasLaw_bernoulli hLaw₂,
      hLaw₁.aemeasurable.ae_eq_mk, hLaw₂.aemeasurable.ae_eq_mk] with ω hle₁ hle₂ h₁ h₂
    have h₁' : Y₁' ω = Y₁ ω := h₁.symm
    have h₂' : Y₂' ω = Y₂ ω := h₂.symm
    interval_cases Y₁ ω <;> interval_cases Y₂ ω <;> simp [s', h₁', h₂']
  rw [integral_congr_ae hprod_ae, integral_indicator_one hs'_meas,
    measureReal_congr hs_ae]

/-- Single-pair bivariate Bernoulli probability-generating function identity, valid at all
`(u₁, u₂) ∈ ℝ²`:
$\mathbb{E}[u_1^{Y_1} u_2^{Y_2}] = 1 + \alpha_1(u_1 - 1) + \alpha_2(u_2 - 1) +
\mathbb{P}(Y_1 = 1 \wedge Y_2 = 1)(u_1 - 1)(u_2 - 1)$. -/
theorem integral_pow_mul_pow_of_hasLaw_bernoulli {Y₁ Y₂ : Ω → ℕ} {α₁ α₂ : unitInterval}
    (hLaw₁ : HasLaw Y₁ Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw Y₂ Ber((1 : ℕ), 0, α₂) P) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ Y₁ ω * u₂ ^ Y₂ ω ∂P =
      1 + (α₁ : ℝ) * (u₁ - 1) + (α₂ : ℝ) * (u₂ - 1) +
        P.real {ω | Y₁ ω = 1 ∧ Y₂ ω = 1} * (u₁ - 1) * (u₂ - 1) := by
  have : IsProbabilityMeasure P := hLaw₁.isProbabilityMeasure_iff.mpr inferInstance
  have h₁_real : HasLaw (fun ω ↦ (Y₁ ω : ℝ)) Ber((1 : ℝ), 0, α₁) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₁).comp hLaw₁
  have h₂_real : HasLaw (fun ω ↦ (Y₂ ω : ℝ)) Ber((1 : ℝ), 0, α₂) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₂).comp hLaw₂
  have hmem₁ := memLp_natCast_of_hasLaw_bernoulli hLaw₁ 2
  have hmem₂ := memLp_natCast_of_hasLaw_bernoulli hLaw₂ 2
  have hint₁ : Integrable (fun ω ↦ (Y₁ ω : ℝ) * (u₁ - 1)) P :=
    (hmem₁.integrable one_le_two).mul_const _
  have hint₂ : Integrable (fun ω ↦ (Y₂ ω : ℝ) * (u₂ - 1)) P :=
    (hmem₂.integrable one_le_two).mul_const _
  have hint₁₂ : Integrable (fun ω ↦ (Y₁ ω : ℝ) * (Y₂ ω : ℝ) * ((u₁ - 1) * (u₂ - 1))) P :=
    (hmem₁.integrable_mul hmem₂).mul_const _
  have hint_tail : Integrable (fun ω ↦ (Y₂ ω : ℝ) * (u₂ - 1) +
      (Y₁ ω : ℝ) * (Y₂ ω : ℝ) * ((u₁ - 1) * (u₂ - 1))) P := hint₂.add hint₁₂
  have hint_mid : Integrable (fun ω ↦ (Y₁ ω : ℝ) * (u₁ - 1) + ((Y₂ ω : ℝ) * (u₂ - 1) +
      (Y₁ ω : ℝ) * (Y₂ ω : ℝ) * ((u₁ - 1) * (u₂ - 1)))) P := hint₁.add hint_tail
  have hlin : (fun ω ↦ u₁ ^ Y₁ ω * u₂ ^ Y₂ ω) =ᵐ[P]
      fun ω ↦ (1 : ℝ) + ((Y₁ ω : ℝ) * (u₁ - 1) + ((Y₂ ω : ℝ) * (u₂ - 1) +
        ((Y₁ ω : ℝ) * (Y₂ ω : ℝ)) * ((u₁ - 1) * (u₂ - 1)))) := by
    filter_upwards [ae_le_one_of_hasLaw_bernoulli hLaw₁,
      ae_le_one_of_hasLaw_bernoulli hLaw₂] with ω hω₁ hω₂
    interval_cases Y₁ ω <;> interval_cases Y₂ ω <;> simp; ring
  rw [integral_congr_ae hlin, integral_add (integrable_const 1) hint_mid,
    integral_add hint₁ hint_tail, integral_add hint₂ hint₁₂,
    integral_const, probReal_univ, one_smul,
    integral_mul_const, integral_mul_const, integral_mul_const,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h₁_real,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h₂_real,
    integral_mul_natCast_of_hasLaw_bernoulli hLaw₁ hLaw₂]
  ring

/-- Covariance of two `{0, 1}`-valued Bernoulli variables on a common sample space in terms of
their joint success probability:
$\mathrm{Cov}(Y_1, Y_2) = \mathbb{P}(Y_1 = 1 \wedge Y_2 = 1) - \alpha_1 \alpha_2$. -/
theorem covariance_natCast_of_hasLaw_bernoulli {Y₁ Y₂ : Ω → ℕ} {α₁ α₂ : unitInterval}
    (hLaw₁ : HasLaw Y₁ Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw Y₂ Ber((1 : ℕ), 0, α₂) P) :
    cov[fun ω ↦ (Y₁ ω : ℝ), fun ω ↦ (Y₂ ω : ℝ); P] =
      P.real {ω | Y₁ ω = 1 ∧ Y₂ ω = 1} - (α₁ : ℝ) * (α₂ : ℝ) := by
  have : IsProbabilityMeasure P := hLaw₁.isProbabilityMeasure_iff.mpr inferInstance
  have h₁_real : HasLaw (fun ω ↦ (Y₁ ω : ℝ)) Ber((1 : ℝ), 0, α₁) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₁).comp hLaw₁
  have h₂_real : HasLaw (fun ω ↦ (Y₂ ω : ℝ)) Ber((1 : ℝ), 0, α₂) P :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₂).comp hLaw₂
  rw [covariance_eq_sub (memLp_natCast_of_hasLaw_bernoulli hLaw₁ 2)
      (memLp_natCast_of_hasLaw_bernoulli hLaw₂ 2),
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h₁_real,
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure h₂_real]
  simp only [Pi.mul_apply, integral_mul_natCast_of_hasLaw_bernoulli hLaw₁ hLaw₂]

private lemma jointPGF_pairToFin2 (Y₁ Y₂ : Ω → ℕ) (u₁ u₂ : ℝ) :
    jointPGF (fun ω ↦ pairToFin2 (Y₁ ω, Y₂ ω)) P ![u₁, u₂] =
      ∫ ω, u₁ ^ Y₁ ω * u₂ ^ Y₂ ω ∂P := by
  rw [jointPGF_def]
  refine integral_congr_ae (G := ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Fin.prod_univ_two]
  simp [pairToFin2]

/-- Bivariate cross-thinning probability-generating function identity on `[-1, 1]²` for two
thinnings of a common count variable `N`. -/
theorem integral_pow_thinSum_mul_pow_thinSum_of_abs_le_one {N : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    {α₁ α₂ : unitInterval} (hN : AEMeasurable N P)
    (hIndep : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hIdent : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₁ : HasLaw (Z₁ 1) Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw (Z₂ 1) Ber((1 : ℕ), 0, α₂) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    ∫ ω, u₁ ^ thinSum N Z₁ ω * u₂ ^ thinSum N Z₂ ω ∂P =
      TauCeti.Probability.pgf N P
        (1 + (α₁ : ℝ) * (u₁ - 1) + (α₂ : ℝ) * (u₂ - 1) +
          P.real {ω | Z₁ 1 ω = 1 ∧ Z₂ 1 ω = 1} * (u₁ - 1) * (u₂ - 1)) := by
  let Z : ℕ → Ω → Fin 2 → ℕ := fun r ω ↦ pairToFin2 (Z₁ r ω, Z₂ r ω)
  let ζ : Measure (Fin 2 → ℕ) := P.map (Z 1)
  have hZ_indep : iIndepFun (fun r : ℕ ↦ Z (r + 1)) P := by
    simpa only [Z, Function.comp_def] using
      hIndep.comp (fun _ ↦ pairToFin2) (fun _ ↦ measurable_pairToFin2)
  have hZ_law : ∀ r, 1 ≤ r → HasLaw (Z r) ζ P := fun r hr ↦ by
    have hid := (hIdent r hr).comp measurable_pairToFin2
    exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
  have hZ_count : IndepFun N (fun ω (r : ℕ) ↦ Z (r + 1) ω) P := by
    have hm : Measurable fun (p : ℕ → ℕ × ℕ) (r : ℕ) ↦ pairToFin2 (p r) :=
      measurable_pi_iff.mpr fun r ↦ measurable_pairToFin2.comp (measurable_pi_apply r)
    simpa only [Z, Function.comp_def, id_eq] using hCount.comp measurable_id hm
  have hu : ∀ i : Fin 2, |(![u₁, u₂] : Fin 2 → ℝ) i| ≤ 1 := fun i ↦ by fin_cases i <;> simpa
  have hthin : thinSum N Z = fun ω ↦ pairToFin2 (thinSum N Z₁ ω, thinSum N Z₂ ω) :=
    funext fun ω ↦ thinSum_pairToFin2 N Z₁ Z₂ ω
  rw [← jointPGF_pairToFin2 (thinSum N Z₁) (thinSum N Z₂) u₁ u₂, ← hthin,
    iIndepFun.jointPGF_thinSum_of_abs_le_one hZ_indep hN hZ_law hZ_count hu,
    jointPGF_pairToFin2 (Z₁ 1) (Z₂ 1) u₁ u₂,
    integral_pow_mul_pow_of_hasLaw_bernoulli hLaw₁ hLaw₂ u₁ u₂]

/-- All-`(u₁, u₂)` bivariate cross-thinning probability-generating function identity for a
Poisson-distributed count variable `N`, stated in terms of `pgf N P`. -/
theorem integral_pow_thinSum_mul_pow_thinSum_of_hasLaw_poissonMeasure {N : Ω → ℕ} {r : ℝ≥0}
    {Z₁ Z₂ : ℕ → Ω → ℕ} {α₁ α₂ : unitInterval} (hN : HasLaw N (poissonMeasure r) P)
    (hIndep : iIndepFun (fun m : ℕ ↦ fun ω ↦ (Z₁ (m + 1) ω, Z₂ (m + 1) ω)) P)
    (hIdent : ∀ m, 1 ≤ m →
      IdentDistrib (fun ω ↦ (Z₁ m ω, Z₂ m ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₁ : HasLaw (Z₁ 1) Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw (Z₂ 1) Ber((1 : ℕ), 0, α₂) P)
    (hCount : IndepFun N (fun ω (m : ℕ) ↦ (Z₁ (m + 1) ω, Z₂ (m + 1) ω)) P)
    (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ thinSum N Z₁ ω * u₂ ^ thinSum N Z₂ ω ∂P =
      TauCeti.Probability.pgf N P
        (1 + (α₁ : ℝ) * (u₁ - 1) + (α₂ : ℝ) * (u₂ - 1) +
          P.real {ω | Z₁ 1 ω = 1 ∧ Z₂ 1 ω = 1} * (u₁ - 1) * (u₂ - 1)) := by
  let Z : ℕ → Ω → Fin 2 → ℕ := fun m ω ↦ pairToFin2 (Z₁ m ω, Z₂ m ω)
  let ζ : Measure (Fin 2 → ℕ) := P.map (Z 1)
  have hZ_indep : iIndepFun (fun m : ℕ ↦ Z (m + 1)) P := by
    simpa only [Z, Function.comp_def] using
      hIndep.comp (fun _ ↦ pairToFin2) (fun _ ↦ measurable_pairToFin2)
  have hZ_law : ∀ m, 1 ≤ m → HasLaw (Z m) ζ P := fun m hm ↦ by
    have hid := (hIdent m hm).comp measurable_pairToFin2
    exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
  have hZ_count : IndepFun N (fun ω (m : ℕ) ↦ Z (m + 1) ω) P := by
    have hm : Measurable fun (p : ℕ → ℕ × ℕ) (m : ℕ) ↦ pairToFin2 (p m) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pairToFin2.comp (measurable_pi_apply m)
    simpa only [Z, Function.comp_def, id_eq] using hCount.comp measurable_id hm
  have hζ01 : ∀ᵐ k ∂ζ, ∀ i : Fin 2, k i ≤ 1 := by
    rw [ae_map_iff (hZ_law 1 le_rfl).aemeasurable MeasurableSet.of_discrete]
    filter_upwards [ae_le_one_of_hasLaw_bernoulli hLaw₁,
      ae_le_one_of_hasLaw_bernoulli hLaw₂] with ω hω₁ hω₂ i
    fin_cases i <;> simpa [Z, pairToFin2]
  have hthin : thinSum N Z = fun ω ↦ pairToFin2 (thinSum N Z₁ ω, thinSum N Z₂ ω) :=
    funext fun ω ↦ thinSum_pairToFin2 N Z₁ Z₂ ω
  rw [← jointPGF_pairToFin2 (thinSum N Z₁) (thinSum N Z₂) u₁ u₂, ← hthin,
    iIndepFun.jointPGF_thinSum_of_hasLaw_poissonMeasure hZ_indep hN hZ_law hZ_count hζ01 ![u₁, u₂],
    jointPGF_pairToFin2 (Z₁ 1) (Z₂ 1) u₁ u₂,
    integral_pow_mul_pow_of_hasLaw_bernoulli hLaw₁ hLaw₂ u₁ u₂,
    TauCeti.Probability.HasLaw.pgf_eq hN, TauCeti.Probability.pgf_poissonMeasure]

/-- Bivariate cross-thinning covariance formula in terms of the single-trial Bernoulli
cross-covariance and the variance of the shared count `N`:
$\mathrm{Cov}(\alpha_1 \circ N, \alpha_2 \circ N) = \mathbb{E}[N]\,\mathrm{Cov}(Z_{1,1}, Z_{2,1})
+ \mathrm{Var}(N)\,\alpha_1 \alpha_2$. -/
theorem covariance_thinSum_eq_mul_cov_add {N : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    {α₁ α₂ : unitInterval}
    (hIndep : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hIdent : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₁ : HasLaw (Z₁ 1) Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw (Z₂ 1) Ber((1 : ℕ), 0, α₂) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hMem : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (Nat.cast (thinSum N Z₁ ω) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z₂ ω) : ℝ); P] =
      (∫ ω, (N ω : ℝ) ∂P) * cov[fun ω ↦ (Z₁ 1 ω : ℝ), fun ω ↦ (Z₂ 1 ω : ℝ); P] +
        Var[fun ω ↦ (N ω : ℝ); P] * (α₁ : ℝ) * (α₂ : ℝ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hN : AEMeasurable N P := by
    have hcomp := measurable_id.nat_floor.comp_aemeasurable hMem.aestronglyMeasurable.aemeasurable
    simpa only [Function.comp_def, id_eq, Nat.floor_natCast] using hcomp
  have hBT₁ := isBinomialThinning_left_of_bivariate hN hIndep hIdent hLaw₁ hCount
  have hBT₂ := isBinomialThinning_right_of_bivariate hN hIndep hIdent hLaw₂ hCount
  let castPair : ℕ × ℕ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ), (p.2 : ℝ))
  have hcast_meas : Measurable castPair :=
    (Measurable.of_discrete.comp measurable_fst).prodMk
      (Measurable.of_discrete.comp measurable_snd)
  let W : ℕ → Ω → ℝ × ℝ := fun r ω ↦ castPair (Z₁ r ω, Z₂ r ω)
  let ζ : Measure (ℝ × ℝ) := P.map (W 1)
  let ρ : Measure ℕ := P.map N
  have hN_law : HasLaw N ρ P := ⟨hN, rfl⟩
  have : IsProbabilityMeasure ρ := hN_law.isProbabilityMeasure_iff.mp inferInstance
  have hW_indep : iIndepFun (fun r : ℕ ↦ W (r + 1)) P := by
    simpa only [W, Function.comp_def] using
      hIndep.comp (fun _ ↦ castPair) (fun _ ↦ hcast_meas)
  have hW_law : ∀ r, 1 ≤ r → HasLaw (W r) ζ P := fun r hr ↦ by
    have hid := (hIdent r hr).comp hcast_meas
    exact ⟨hid.aemeasurable_fst, hid.map_eq⟩
  have : IsProbabilityMeasure ζ := (hW_law 1 le_rfl).isProbabilityMeasure_iff.mp inferInstance
  have hW_count : IndepFun N (fun ω (r : ℕ) ↦ W (r + 1) ω) P := by
    have hm : Measurable fun (p : ℕ → ℕ × ℕ) (r : ℕ) ↦ castPair (p r) :=
      measurable_pi_iff.mpr fun r ↦ hcast_meas.comp (measurable_pi_apply r)
    simpa only [W, Function.comp_def, id_eq] using hCount.comp measurable_id hm
  have hSum_law : HasLaw (thinSum N W) (ρ.bind ζ.convolutionPower) P := by
    have hsum := hW_indep.hasLaw_sum_range_bind
      (fun r ↦ hW_law (r + 1) (Nat.le_add_left 1 r)) hN_law hW_count
    have hfun : (fun ω ↦ ∑ r ∈ Finset.range (N ω), W (r + 1) ω) = thinSum N W :=
      funext fun ω ↦ (thinSum_eq_sum_range N W ω).symm
    rwa [hfun] at hsum
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst_thin (ω : Ω) : L₁ (thinSum N W ω) = (Nat.cast (thinSum N Z₁ ω) : ℝ) := by
    simp [L₁, W, castPair, thinSum_apply]
  have hsnd_thin (ω : Ω) : L₂ (thinSum N W ω) = (Nat.cast (thinSum N Z₂ ω) : ℝ) := by
    simp [L₂, W, castPair, thinSum_apply]
  have hMem_L₁_ζ : MemLp L₁ 2 ζ := by
    rw [memLp_map_measure_iff L₁.continuous.aestronglyMeasurable (hW_law 1 le_rfl).aemeasurable]
    exact memLp_natCast_of_hasLaw_bernoulli hLaw₁ 2
  have hMem_L₂_ζ : MemLp L₂ 2 ζ := by
    rw [memLp_map_measure_iff L₂.continuous.aestronglyMeasurable (hW_law 1 le_rfl).aemeasurable]
    exact memLp_natCast_of_hasLaw_bernoulli hLaw₂ 2
  have hMem_L₁_bind : MemLp L₁ 2 (ρ.bind ζ.convolutionPower) := by
    rw [← hSum_law.map_eq,
      memLp_map_measure_iff L₁.continuous.aestronglyMeasurable hSum_law.aemeasurable]
    simpa only [Function.comp_def, hfst_thin] using hBT₁.memLp_thinSum hMem
  have hMem_L₂_bind : MemLp L₂ 2 (ρ.bind ζ.convolutionPower) := by
    rw [← hSum_law.map_eq,
      memLp_map_measure_iff L₂.continuous.aestronglyMeasurable hSum_law.aemeasurable]
    simpa only [Function.comp_def, hsnd_thin] using hBT₂.memLp_thinSum hMem
  have hmean₁ : ∫ x, L₁ x ∂ζ = (α₁ : ℝ) := by
    rw [integral_map (hW_law 1 le_rfl).aemeasurable L₁.continuous.aestronglyMeasurable]
    exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      ((TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₁).comp hLaw₁)
  have hmean₂ : ∫ x, L₂ x ∂ζ = (α₂ : ℝ) := by
    rw [integral_map (hW_law 1 le_rfl).aemeasurable L₂.continuous.aestronglyMeasurable]
    exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      ((TauCeti.Probability.hasLaw_natCast_bernoulliMeasure α₂).comp hLaw₂)
  have hcov_ζ : covariance L₁ L₂ ζ = cov[fun ω ↦ (Z₁ 1 ω : ℝ), fun ω ↦ (Z₂ 1 ω : ℝ); P] := by
    rw [covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
      (hW_law 1 le_rfl).aemeasurable]
    rfl
  calc
    cov[fun ω ↦ (Nat.cast (thinSum N Z₁ ω) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z₂ ω) : ℝ); P] =
        covariance L₁ L₂ (ρ.bind ζ.convolutionPower) := by
      rw [← hSum_law.map_eq,
        covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
          hSum_law.aemeasurable]
      simp only [Function.comp_def, hfst_thin, hsnd_thin]
    _ = (∫ n : ℕ, covariance L₁ L₂ (ζ.convolutionPower n) ∂ρ) +
          covariance (fun n : ℕ ↦ ∫ x, L₁ x ∂ζ.convolutionPower n)
            (fun n : ℕ ↦ ∫ x, L₂ x ∂ζ.convolutionPower n) ρ :=
      TauCeti.Probability.covariance_bind Measurable.of_discrete
        (Filter.Eventually.of_forall fun _ ↦ inferInstance) hMem_L₁_bind hMem_L₂_bind
    _ = (∫ n : ℕ, (n : ℝ) * covariance L₁ L₂ ζ ∂ρ) +
          covariance (fun n : ℕ ↦ (n : ℝ) * (α₁ : ℝ)) (fun n : ℕ ↦ (n : ℝ) * (α₂ : ℝ)) ρ := by
      simp_rw [ζ.covariance_convolutionPower L₁ L₂ hMem_L₁_ζ hMem_L₂_ζ,
        ζ.integral_continuousLinearMap_convolutionPower L₁ (hMem_L₁_ζ.integrable one_le_two),
        ζ.integral_continuousLinearMap_convolutionPower L₂ (hMem_L₂_ζ.integrable one_le_two),
        hmean₁, hmean₂]
    _ = (∫ ω, (N ω : ℝ) ∂P) * cov[fun ω ↦ (Z₁ 1 ω : ℝ), fun ω ↦ (Z₂ 1 ω : ℝ); P] +
          Var[fun ω ↦ (N ω : ℝ); P] * (α₁ : ℝ) * (α₂ : ℝ) := by
      rw [integral_mul_const, covariance_mul_const_left, covariance_mul_const_right,
        covariance_self Measurable.of_discrete.aemeasurable, hcov_ζ,
        integral_map hN Measurable.of_discrete.aestronglyMeasurable,
        variance_map Measurable.of_discrete.aemeasurable hN]
      simp only [Function.comp_def]
      ring

/-- Bivariate cross-thinning covariance formula in terms of the joint Bernoulli success
probability $\mathbb{P}(Z_{1,1} = 1 \wedge Z_{2,1} = 1)$:
$\mathrm{Cov}(\alpha_1 \circ N, \alpha_2 \circ N) = \mathbb{E}[N]\,
\mathbb{P}(Z_{1,1} = 1 \wedge Z_{2,1} = 1) + (\mathrm{Var}(N) - \mathbb{E}[N])\alpha_1 \alpha_2$. -/
theorem covariance_thinSum_eq_add_sub_mul {N : Ω → ℕ} {Z₁ Z₂ : ℕ → Ω → ℕ}
    {α₁ α₂ : unitInterval}
    (hIndep : iIndepFun (fun r : ℕ ↦ fun ω ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hIdent : ∀ r, 1 ≤ r →
      IdentDistrib (fun ω ↦ (Z₁ r ω, Z₂ r ω)) (fun ω ↦ (Z₁ 1 ω, Z₂ 1 ω)) P P)
    (hLaw₁ : HasLaw (Z₁ 1) Ber((1 : ℕ), 0, α₁) P)
    (hLaw₂ : HasLaw (Z₂ 1) Ber((1 : ℕ), 0, α₂) P)
    (hCount : IndepFun N (fun ω (r : ℕ) ↦ (Z₁ (r + 1) ω, Z₂ (r + 1) ω)) P)
    (hMem : MemLp (fun ω ↦ (N ω : ℝ)) 2 P) :
    cov[fun ω ↦ (Nat.cast (thinSum N Z₁ ω) : ℝ),
        fun ω ↦ (Nat.cast (thinSum N Z₂ ω) : ℝ); P] =
      (∫ ω, (N ω : ℝ) ∂P) * P.real {ω | Z₁ 1 ω = 1 ∧ Z₂ 1 ω = 1} +
        (Var[fun ω ↦ (N ω : ℝ); P] - ∫ ω, (N ω : ℝ) ∂P) * (α₁ : ℝ) * (α₂ : ℝ) := by
  rw [covariance_thinSum_eq_mul_cov_add hIndep hIdent hLaw₁ hLaw₂ hCount hMem,
    covariance_natCast_of_hasLaw_bernoulli hLaw₁ hLaw₂]
  ring

end BivariateCrossThinning

end Papers.arxiv_2604_13779
