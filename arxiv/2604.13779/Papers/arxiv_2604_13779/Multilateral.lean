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

public import Papers.arxiv_2604_13779.RandomField

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Multilateral Integer-Valued Moving-Average Random Fields (Remark 3.2)

This module formalizes the multilateral generalization (`arXiv:2604.13779v3`, Remark 2.2 Eq. (2.2)
and Remark 3.2) of Proposition 2.1 and Theorem 3.1 to moving-average index windows
$[-p_1, q_1] \times [-p_2, q_2]$ and shifted index sets
$\mathcal{S}^\ast_{kl} = \{(i + k, j + l) : -p_1 \le i \le q_1,\ -p_2 \le j \le q_2\}$.

## Main declarations

* `Papers.arxiv_2604_13779.multilateralS`, `Papers.arxiv_2604_13779.multilateralInmaBetaSum`:
  shifted multilateral index set $\mathcal{S}^\ast_{kl}$ and total thinning weight
  $\beta_\bullet = \sum_{i=-p_1}^{q_1}\sum_{j=-p_2}^{q_2}\beta_{i,j}$.
* `Papers.arxiv_2604_13779.IsMultilateralINMARandomField`,
  `Papers.arxiv_2604_13779.multilateralInmaSampleMeasure`,
  `Papers.arxiv_2604_13779.isMultilateralINMARandomField_sampleMeasure`: measure-theoretic
  specification of a stationary multilateral $\mathrm{INMA}$ random field and its canonical
  infinite-product realization.
* `Papers.arxiv_2604_13779.IsMultilateralINMARandomField.integral_multilateralInmaField`,
  `Papers.arxiv_2604_13779.IsMultilateralINMARandomField.variance_multilateralInmaField`,
  `Papers.arxiv_2604_13779.IsMultilateralINMARandomField.pgf_multilateralInmaField`:
  multilateral generalization of Proposition 2.1 (mean, variance, marginal PGF, and zero mass).
* `Papers.arxiv_2604_13779.IsMultilateralINMARandomField.bivariatePGF_multilateralInmaField`,
  `Papers.arxiv_2604_13779.IsMultilateralINMARandomField.covariance_multilateralInmaField`,
  `IsMultilateralINMARandomField.indepFun_multilateralInmaField_of_lt_natAbs`:
  multilateral generalization of Theorem 3.1(i)–(ii) using $\mathcal{S}^\ast_{kl}$ and
  finite-range spatial independence.
* `Papers.arxiv_2604_13779.multilateral_intendedDomain_witness`: non-degenerate order-$(1,1;1,1)$
  joint satisfiability witness.

## Source correspondence

* Section 2, Remark 2.2 (Eq. (2.2)) and Section 3, Remark 3.2: all multilateral Proposition 2.1
  and Theorem 3.1 extensions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory unitInterval

namespace Papers.arxiv_2604_13779

/-! ### Multilateral index sets, thinning weights, and measure specification -/

section MultilateralDefs

/-- Shifted multilateral index set
$\mathcal{S}^\ast_{kl} = \{(i + k, j + l) : -p_1 \le i \le q_1,\ -p_2 \le j \le q_2\}$. -/
@[nolint defsWithUnderscore]
def multilateralS (p₁ q₁ p₂ q₂ : ℕ) (k l : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (k - (p₁ : ℤ)) ((q₁ : ℤ) + k) ×ˢ Finset.Icc (l - (p₂ : ℤ)) ((q₂ : ℤ) + l)

/-- Unfolded definition of `multilateralS`. -/
theorem multilateralS_def (p₁ q₁ p₂ q₂ : ℕ) (k l : ℤ) :
    multilateralS p₁ q₁ p₂ q₂ k l =
      Finset.Icc (k - (p₁ : ℤ)) ((q₁ : ℤ) + k) ×ˢ Finset.Icc (l - (p₂ : ℤ)) ((q₂ : ℤ) + l) :=
  (rfl)

/-- Membership characterization of `multilateralS`. -/
@[simp]
theorem mem_multilateralS (p₁ q₁ p₂ q₂ : ℕ) (k l : ℤ) (ij : ℤ × ℤ) :
    ij ∈ multilateralS p₁ q₁ p₂ q₂ k l ↔
      k - (p₁ : ℤ) ≤ ij.1 ∧ ij.1 ≤ (q₁ : ℤ) + k ∧
        l - (p₂ : ℤ) ≤ ij.2 ∧ ij.2 ≤ (q₂ : ℤ) + l := by
  simp only [multilateralS_def, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- `multilateralS p₁ q₁ p₂ q₂ k l` is the `(k, l)`-translate of `[-p₁, q₁] × [-p₂, q₂]`. -/
theorem multilateralS_eq_image (p₁ q₁ p₂ q₂ : ℕ) (k l : ℤ) [DecidableEq (ℤ × ℤ)] :
    multilateralS p₁ q₁ p₂ q₂ k l =
      (Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ) ×ˢ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ)).image
        fun ij ↦ (ij.1 + k, ij.2 + l) := by
  ext ⟨a, b⟩
  simp only [mem_multilateralS, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨ha₁, ha₂, hb₁, hb₂⟩
    exact ⟨(a - k, b - l), ⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨i, j⟩, ⟨⟨hi₁, hi₂⟩, ⟨hj₁, hj₂⟩⟩, rfl, rfl⟩
    omega

/-- Total thinning weight $\beta_\bullet = \sum_{i=-p_1}^{q_1}\sum_{j=-p_2}^{q_2}\beta_{i,j}$
for a multilateral $\mathrm{INMA}$ random field. -/
@[nolint defsWithUnderscore]
def multilateralInmaBetaSum (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) : ℝ :=
  ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
    (β (i, j) : ℝ)

/-- Unfolded definition of `multilateralInmaBetaSum`. -/
theorem multilateralInmaBetaSum_def (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) :
    multilateralInmaBetaSum p₁ q₁ p₂ q₂ β =
      ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        (β (i, j) : ℝ) :=
  (rfl)

/-- `multilateralInmaBetaSum` is nonnegative. -/
theorem multilateralInmaBetaSum_nonneg (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) :
    0 ≤ multilateralInmaBetaSum p₁ q₁ p₂ q₂ β :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (β _).2.1

/-- Measure-theoretic specification of a stationary multilateral $\mathrm{INMA}$ random field over
the index window `[-p₁, q₁] × [-p₂, q₂]` with innovation law `ρ` and single-trial cross-thinning
law `ζ` having `Ber(β (i, j))` marginals on `[-p₁, q₁] × [-p₂, q₂]`. -/
structure IsMultilateralINMARandomField {Ω : Type*} [MeasurableSpace Ω] (p₁ q₁ p₂ q₂ : ℕ)
    (P : Measure Ω) (β : ℤ × ℤ → unitInterval) (ρ : Measure ℕ) (ζ : Measure (ℤ × ℤ → ℕ))
    (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) : Prop where
  /-- Mutual independence of the joint innovation-and-trials packages across lattice sites. -/
  indep_sites : iIndepFun (fun p : ℤ × ℤ ↦ fun ω ↦ (ε p ω, fun r : ℕ ↦ Z p (r + 1) ω)) P
  /-- Common marginal law `ρ` of the count innovation `ε p` at every site `p`. -/
  hasLaw_innov : ∀ p : ℤ × ℤ, HasLaw (ε p) ρ P
  /-- Mutual independence of the positive-index trial vectors `r ↦ Z p (r + 1)` at each site `p`. -/
  indep_trials : ∀ p : ℤ × ℤ, iIndepFun (fun r : ℕ ↦ Z p (r + 1)) P
  /-- Common joint law `ζ` of each positive-index trial vector `Z p r` (`1 ≤ r`). -/
  hasLaw_trials : ∀ (p : ℤ × ℤ) (r : ℕ), 1 ≤ r → HasLaw (Z p r) ζ P
  /-- Independence between the innovation `ε p` and its trial sequence at each site `p`. -/
  indep_innov_trials : ∀ p : ℤ × ℤ, IndepFun (ε p) (fun ω (r : ℕ) ↦ Z p (r + 1) ω) P
  /-- Each coordinate `(i, j)` in `[-p₁, q₁] × [-p₂, q₂]` has marginal `Ber(β (i, j))`. -/
  map_eval_trials :
    ∀ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∀ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
      ζ.map (fun z ↦ z (i, j)) = Ber((1 : ℕ), 0, β (i, j))

@[simp, grind =]
theorem isMultilateralINMARandomField_iff {Ω : Type*} [MeasurableSpace Ω] (p₁ q₁ p₂ q₂ : ℕ)
    (P : Measure Ω) (β : ℤ × ℤ → unitInterval) (ρ : Measure ℕ) (ζ : Measure (ℤ × ℤ → ℕ))
    (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) :
    IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z ↔
      iIndepFun (fun p : ℤ × ℤ ↦ fun ω ↦ (ε p ω, fun r : ℕ ↦ Z p (r + 1) ω)) P ∧
      (∀ p : ℤ × ℤ, HasLaw (ε p) ρ P) ∧
      (∀ p : ℤ × ℤ, iIndepFun (fun r : ℕ ↦ Z p (r + 1)) P) ∧
      (∀ (p : ℤ × ℤ) (r : ℕ), 1 ≤ r → HasLaw (Z p r) ζ P) ∧
      (∀ p : ℤ × ℤ, IndepFun (ε p) (fun ω (r : ℕ) ↦ Z p (r + 1) ω) P) ∧
      (∀ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∀ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        ζ.map (fun z ↦ z (i, j)) = Ber((1 : ℕ), 0, β (i, j))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Canonical infinite-product probability measure realizing a stationary multilateral
$\mathrm{INMA}$ random field with innovation law `ρ` and single-trial cross-thinning law `ζ`. -/
@[nolint defsWithUnderscore]
def multilateralInmaSampleMeasure (ρ : Measure ℕ) (ζ : Measure (ℤ × ℤ → ℕ)) :
    Measure ((ℤ × ℤ) → ℕ × (ℕ → ℤ × ℤ → ℕ)) :=
  Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ζ)

/-- Unfolded definition of `multilateralInmaSampleMeasure`. -/
theorem multilateralInmaSampleMeasure_def (ρ : Measure ℕ) (ζ : Measure (ℤ × ℤ → ℕ)) :
    multilateralInmaSampleMeasure ρ ζ =
      Measure.infinitePi fun _ : ℤ × ℤ ↦ ρ.prod (Measure.infinitePi fun _ : ℕ ↦ ζ) :=
  (rfl)

/-- For probability measures `ρ` and `ζ`, `multilateralInmaSampleMeasure ρ ζ` is a probability
measure. -/
instance instIsProbabilityMeasureMultilateralInmaSampleMeasure (ρ : Measure ℕ)
    [IsProbabilityMeasure ρ] (ζ : Measure (ℤ × ℤ → ℕ)) [IsProbabilityMeasure ζ] :
    IsProbabilityMeasure (multilateralInmaSampleMeasure ρ ζ) := by
  rw [multilateralInmaSampleMeasure_def]
  infer_instance

/-- Innovation coordinate extractor on the canonical multilateral sample space. -/
@[nolint defsWithUnderscore]
def multilateralInmaSampleInnov (p : ℤ × ℤ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → ℤ × ℤ → ℕ)) : ℕ :=
  (ω p).1

/-- 1-based trial vector extractor on the canonical multilateral sample space. -/
@[nolint defsWithUnderscore]
def multilateralInmaSampleTrials (p : ℤ × ℤ) (r : ℕ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → ℤ × ℤ → ℕ)) : ℤ × ℤ → ℕ :=
  (ω p).2 (r - 1)

@[simp, grind =]
theorem multilateralInmaSampleInnov_apply (p : ℤ × ℤ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → ℤ × ℤ → ℕ)) :
    multilateralInmaSampleInnov p ω = (ω p).1 :=
  (rfl)

@[simp, grind =]
theorem multilateralInmaSampleTrials_apply (p : ℤ × ℤ) (r : ℕ)
    (ω : (ℤ × ℤ) → ℕ × (ℕ → ℤ × ℤ → ℕ)) :
    multilateralInmaSampleTrials p r ω = (ω p).2 (r - 1) :=
  (rfl)

/-- Canonical realization theorem for `IsMultilateralINMARandomField`. -/
theorem isMultilateralINMARandomField_sampleMeasure (p₁ q₁ p₂ q₂ : ℕ)
    (β : ℤ × ℤ → unitInterval) (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (ζ : Measure (ℤ × ℤ → ℕ)) [IsProbabilityMeasure ζ]
    (hζ : ∀ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∀ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
      ζ.map (fun z ↦ z (i, j)) = Ber((1 : ℕ), 0, β (i, j))) :
    IsMultilateralINMARandomField p₁ q₁ p₂ q₂ (multilateralInmaSampleMeasure ρ ζ) β ρ ζ
      multilateralInmaSampleInnov multilateralInmaSampleTrials := by
  set π : Measure (ℕ → ℤ × ℤ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ζ
  set ν : Measure (ℕ × (ℕ → ℤ × ℤ → ℕ)) := ρ.prod π
  have hmp_site (p : ℤ × ℤ) :
      MeasurePreserving (Function.eval p) (multilateralInmaSampleMeasure ρ ζ) ν := by
    rw [multilateralInmaSampleMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ ↦ ν) p
  have hlaw_innov (p : ℤ × ℤ) :
      HasLaw (multilateralInmaSampleInnov p) ρ (multilateralInmaSampleMeasure ρ ζ) :=
    ((measurePreserving_fst (μ := ρ) (ν := π)).comp (hmp_site p)).hasLaw
  have hmp_snd (p : ℤ × ℤ) :
      MeasurePreserving (fun ω ↦ (ω p).2) (multilateralInmaSampleMeasure ρ ζ) π :=
    (measurePreserving_snd (μ := ρ) (ν := π)).comp (hmp_site p)
  have hlaw_trial (p : ℤ × ℤ) (r : ℕ) :
      HasLaw (multilateralInmaSampleTrials p r) ζ (multilateralInmaSampleMeasure ρ ζ) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ζ) (r - 1)).comp (hmp_snd p)).hasLaw
  refine ⟨?_, hlaw_innov, fun p ↦ ?_, fun p r _ ↦ hlaw_trial p r, fun p ↦ ?_, hζ⟩
  · rw [multilateralInmaSampleMeasure_def]
    simpa only [multilateralInmaSampleInnov_apply, multilateralInmaSampleTrials_apply,
      Nat.add_sub_cancel, Prod.mk.eta, id_eq] using
      iIndepFun_infinitePi (P := fun _ : ℤ × ℤ ↦ ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi (fun r ↦ hlaw_trial p (r + 1))
      (hmp_snd p).measurable.aemeasurable).mpr (hmp_snd p).hasLaw
  · exact (indepFun_iff_hasLaw_prodMk_prod (hlaw_innov p) (hmp_snd p).hasLaw).mpr
      (hmp_site p).hasLaw

/-- Unconditional product-Bernoulli realization of `IsMultilateralINMARandomField`. -/
theorem isMultilateralINMARandomField_sampleMeasure_pi (p₁ q₁ p₂ q₂ : ℕ)
    (β : ℤ × ℤ → unitInterval) (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    IsMultilateralINMARandomField p₁ q₁ p₂ q₂
      (multilateralInmaSampleMeasure ρ (Measure.infinitePi fun ij : ℤ × ℤ ↦ Ber((1 : ℕ), 0, β ij)))
      β ρ (Measure.infinitePi fun ij : ℤ × ℤ ↦ Ber((1 : ℕ), 0, β ij))
      multilateralInmaSampleInnov multilateralInmaSampleTrials :=
  isMultilateralINMARandomField_sampleMeasure p₁ q₁ p₂ q₂ β ρ _ fun i _ j _ ↦
    (measurePreserving_eval_infinitePi (fun ij : ℤ × ℤ ↦ Ber((1 : ℕ), 0, β ij)) (i, j)).map_eq

end MultilateralDefs

/-! ### Reduction to a shifted unilateral INMA$(p_1 + q_1, p_2 + q_2)$ random field -/

section UnilateralReduction

private def shiftBackIdx (p₁ q₁ p₂ q₂ : ℕ)
    (ij : Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1)) : ℤ × ℤ :=
  ((ij.1 : ℤ) - (p₁ : ℤ), (ij.2 : ℤ) - (p₂ : ℤ))

private def shiftBeta (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) :
    Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1) → unitInterval :=
  fun ij ↦ β (shiftBackIdx p₁ q₁ p₂ q₂ ij)

private def shiftZ {Ω : Type*} (p₁ q₁ p₂ q₂ : ℕ) (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) :
    ℤ × ℤ → ℕ → Ω → Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1) → ℕ :=
  fun p r ω ij ↦ Z p r ω (shiftBackIdx p₁ q₁ p₂ q₂ ij)

private def shiftZeta (p₁ q₁ p₂ q₂ : ℕ) (ζ : Measure (ℤ × ℤ → ℕ)) :
    Measure (Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1) → ℕ) :=
  ζ.map (fun z ij ↦ z (shiftBackIdx p₁ q₁ p₂ q₂ ij))

private lemma measurable_projShift (p₁ q₁ p₂ q₂ : ℕ) :
    Measurable fun (z : ℤ × ℤ → ℕ) (ij : Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1)) ↦
      z (shiftBackIdx p₁ q₁ p₂ q₂ ij) :=
  measurable_pi_iff.mpr fun ij ↦ measurable_pi_apply (shiftBackIdx p₁ q₁ p₂ q₂ ij)

private lemma toUnilateral {Ω : Type*} [MeasurableSpace Ω] {p₁ q₁ p₂ q₂ : ℕ}
    {P : Measure Ω} {β : ℤ × ℤ → unitInterval} {ρ : Measure ℕ} {ζ : Measure (ℤ × ℤ → ℕ)}
    {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ}
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) :
    IsINMARandomField P (shiftBeta p₁ q₁ p₂ q₂ β) ρ (shiftZeta p₁ q₁ p₂ q₂ ζ) ε
      (shiftZ p₁ q₁ p₂ q₂ Z) := by
  let proj : (ℤ × ℤ → ℕ) → (Fin (p₁ + q₁ + 1) × Fin (p₂ + q₂ + 1) → ℕ) :=
    fun z ij ↦ z (shiftBackIdx p₁ q₁ p₂ q₂ ij)
  have hm_proj : Measurable proj := measurable_projShift p₁ q₁ p₂ q₂
  have hm_seq : Measurable fun (f : ℕ → ℤ × ℤ → ℕ) (r : ℕ) ↦ proj (f r) :=
    measurable_pi_iff.mpr fun r ↦ hm_proj.comp (measurable_pi_apply r)
  refine ⟨?_, h.hasLaw_innov, ?_, ?_, ?_, ?_⟩
  · have hm_site : Measurable fun x : ℕ × (ℕ → ℤ × ℤ → ℕ) ↦ (x.1, fun r ↦ proj (x.2 r)) :=
      measurable_fst.prodMk (hm_seq.comp measurable_snd)
    have hind := h.indep_sites.comp (fun _ x ↦ (x.1, fun r ↦ proj (x.2 r))) fun _ ↦ hm_site
    exact hind
  · intro p
    exact (h.indep_trials p).comp (fun _ ↦ proj) fun _ ↦ hm_proj
  · intro p r hr
    exact HasLaw.comp ⟨hm_proj.aemeasurable, rfl⟩ (h.hasLaw_trials p r hr)
  · intro p
    exact (h.indep_innov_trials p).comp measurable_id hm_seq
  · intro ij
    rw [shiftZeta, Measure.map_map (measurable_pi_apply ij) hm_proj]
    have hi : (ij.1 : ℤ) - (p₁ : ℤ) ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hj : (ij.2 : ℤ) - (p₂ : ℤ) ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    exact h.map_eval_trials _ hi _ hj

private lemma sum_Icc_neg_eq_sum_fin {M : Type*} [AddCommMonoid M] (p q : ℕ) (f : ℤ → M) :
    ∑ i ∈ Finset.Icc (-(p : ℤ)) (q : ℤ), f i =
      ∑ i : Fin (p + q + 1), f ((i : ℤ) - (p : ℤ)) :=
  (Finset.sum_bij (fun (i : Fin (p + q + 1)) _ ↦ (i : ℤ) - (p : ℤ))
    (fun i _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ heq ↦ by ext; omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact ⟨⟨(i + (p : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩)
    fun _ _ ↦ rfl).symm

private lemma prod_Icc_neg_eq_prod_fin {M : Type*} [CommMonoid M] (p q : ℕ) (f : ℤ → M) :
    ∏ i ∈ Finset.Icc (-(p : ℤ)) (q : ℤ), f i =
      ∏ i : Fin (p + q + 1), f ((i : ℤ) - (p : ℤ)) :=
  (Finset.prod_bij (fun (i : Fin (p + q + 1)) _ ↦ (i : ℤ) - (p : ℤ))
    (fun i _ ↦ by simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ heq ↦ by ext; omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact ⟨⟨(i + (p : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩)
    fun _ _ ↦ rfl).symm

private lemma multilateralInmaField_eq_inmaField_shift {Ω : Type*} (p₁ q₁ p₂ q₂ : ℕ)
    (ε : ℤ × ℤ → Ω → ℕ) (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) (s t : ℤ) (ω : Ω) :
    multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω =
      inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ)) ω := by
  rw [multilateralInmaField_apply, inmaField_eq_sum_thinSum, sum_Icc_neg_eq_sum_fin p₁ q₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_Icc_neg_eq_sum_fin p₂ q₂]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (s - ((i : ℤ) - (p₁ : ℤ)), t - ((j : ℤ) - (p₂ : ℤ))) =
      (s + (p₁ : ℤ) - (i : ℤ), t + (p₂ : ℤ) - (j : ℤ)) := by
    ext <;> dsimp <;> omega
  simp only [shiftZ, shiftBackIdx, hp]

private lemma inmaBetaSum_shiftBeta (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) :
    inmaBetaSum (shiftBeta p₁ q₁ p₂ q₂ β) = multilateralInmaBetaSum p₁ q₁ p₂ q₂ β := by
  rw [inmaBetaSum_def, multilateralInmaBetaSum_def, sum_Icc_neg_eq_sum_fin p₁ q₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sum_Icc_neg_eq_sum_fin p₂ q₂ fun j ↦ (β ((i : ℤ) - (p₁ : ℤ), j) : ℝ)).symm

private lemma sum_sq_shiftBeta (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval) :
    (∑ i : Fin (p₁ + q₁ + 1), ∑ j : Fin (p₂ + q₂ + 1),
        (shiftBeta p₁ q₁ p₂ q₂ β (i, j) : ℝ) ^ 2) =
      ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        (β (i, j) : ℝ) ^ 2 := by
  rw [sum_Icc_neg_eq_sum_fin p₁ q₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (sum_Icc_neg_eq_sum_fin p₂ q₂ fun j ↦ (β ((i : ℤ) - (p₁ : ℤ), j) : ℝ) ^ 2).symm

private lemma inmaBetaAt_shiftBeta_eq (p₁ q₁ p₂ q₂ : ℕ) (β : ℤ × ℤ → unitInterval)
    {a b : ℤ} (ha : -(p₁ : ℤ) ≤ a ∧ a ≤ (q₁ : ℤ)) (hb : -(p₂ : ℤ) ≤ b ∧ b ≤ (q₂ : ℤ)) :
    inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) (a + (p₁ : ℤ)) (b + (p₂ : ℤ)) = β (a, b) := by
  have hc : 0 ≤ a + (p₁ : ℤ) ∧ a + (p₁ : ℤ) ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧
      0 ≤ b + (p₂ : ℤ) ∧ b + (p₂ : ℤ) ≤ ((p₂ + q₂ : ℕ) : ℤ) := by omega
  rw [inmaBetaAt_def, dite_eq_left_of_eq_true (eq_true hc)]
  simp only [shiftBeta, shiftBackIdx]
  exact congrArg β (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma inmaTrialAt_shiftZ_eq {Ω : Type*} (p₁ q₁ p₂ q₂ : ℕ)
    (Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ) (p : ℤ × ℤ) (r : ℕ) {a b : ℤ}
    (ha : -(p₁ : ℤ) ≤ a ∧ a ≤ (q₁ : ℤ)) (hb : -(p₂ : ℤ) ≤ b ∧ b ≤ (q₂ : ℤ)) (ω : Ω) :
    inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) p r (a + (p₁ : ℤ)) (b + (p₂ : ℤ)) ω =
      Z p r ω (a, b) := by
  have hc : 0 ≤ a + (p₁ : ℤ) ∧ a + (p₁ : ℤ) ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧
      0 ≤ b + (p₂ : ℤ) ∧ b + (p₂ : ℤ) ≤ ((p₂ + q₂ : ℕ) : ℤ) := by omega
  rw [inmaTrialAt_def, dite_eq_left_of_eq_true (eq_true hc)]
  simp only [shiftZ, shiftBackIdx]
  exact congrArg (Z p r ω) (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma measureReal_shiftZ_eq {Ω : Type*} [MeasurableSpace Ω] {p₁ q₁ p₂ q₂ : ℕ}
    {P : Measure Ω} {β : ℤ × ℤ → unitInterval} {ρ : Measure ℕ} {ζ : Measure (ℤ × ℤ → ℕ)}
    {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ}
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z)
    (p q : ℤ × ℤ) {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : -(p₁ : ℤ) ≤ a₁ ∧ a₁ ≤ (q₁ : ℤ) ∧ -(p₂ : ℤ) ≤ b₁ ∧ b₁ ≤ (q₂ : ℤ))
    (h₂ : -(p₁ : ℤ) ≤ a₂ ∧ a₂ ≤ (q₁ : ℤ) ∧ -(p₂ : ℤ) ≤ b₂ ∧ b₂ ≤ (q₂ : ℤ)) :
    P.real {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) p 1 (a₁ + (p₁ : ℤ)) (b₁ + (p₂ : ℤ)) ω = 1 ∧
        inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) p 1 (a₂ + (p₁ : ℤ)) (b₂ + (p₂ : ℤ)) ω = 1} =
      P.real {ω | Z q 1 ω (a₁, b₁) = 1 ∧ Z q 1 ω (a₂, b₂) = 1} := by
  have hset : {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) p 1 (a₁ + (p₁ : ℤ)) (b₁ + (p₂ : ℤ)) ω = 1 ∧
        inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) p 1 (a₂ + (p₁ : ℤ)) (b₂ + (p₂ : ℤ)) ω = 1} =
      {ω | Z p 1 ω (a₁, b₁) = 1 ∧ Z p 1 ω (a₂, b₂) = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [inmaTrialAt_shiftZ_eq p₁ q₁ p₂ q₂ Z p 1 ⟨h₁.1, h₁.2.1⟩ ⟨h₁.2.2.1, h₁.2.2.2⟩ ω,
      inmaTrialAt_shiftZ_eq p₁ q₁ p₂ q₂ Z p 1 ⟨h₂.1, h₂.2.1⟩ ⟨h₂.2.2.1, h₂.2.2.2⟩ ω]
  rw [hset]
  have hs : MeasurableSet {z : ℤ × ℤ → ℕ | z (a₁, b₁) = 1 ∧ z (a₂, b₂) = 1} :=
    (measurable_pi_apply (a₁, b₁) (measurableSet_singleton 1)).inter
      (measurable_pi_apply (a₂, b₂) (measurableSet_singleton 1))
  exact ((h.hasLaw_trials p 1 le_rfl).measureReal_eq hs).trans
    ((h.hasLaw_trials q 1 le_rfl).measureReal_eq hs).symm

end UnilateralReduction

/-! ### Multilateral generalizations of Proposition 2.1 and Theorem 3.1 (Remark 3.2) -/

section Remark32

variable {Ω : Type*} [MeasurableSpace Ω] {p₁ q₁ p₂ q₂ : ℕ}
  {P : Measure Ω} {β : ℤ × ℤ → unitInterval} {ρ : Measure ℕ} {ζ : Measure (ℤ × ℤ → ℕ)}
  {ε : ℤ × ℤ → Ω → ℕ} {Z : ℤ × ℤ → ℕ → Ω → ℤ × ℤ → ℕ}

/-- The underlying measure `P` of a multilateral INMA random field is a probability measure. -/
theorem IsMultilateralINMARandomField.isProbabilityMeasure
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) :
    IsProbabilityMeasure P :=
  h.indep_sites.isProbabilityMeasure

/-- At every site `p`, `multilateralInmaField p₁ q₁ p₂ q₂ ε Z p` is almost-everywhere measurable. -/
theorem IsMultilateralINMARandomField.aemeasurable_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ) :
    AEMeasurable (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p) P := by
  have hfun : multilateralInmaField p₁ q₁ p₂ q₂ ε Z p =
      inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) := by
    ext ω; exact multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω
  rw [hfun]
  exact (toUnilateral h).aemeasurable_inmaField _

/-- Full-field strict stationarity of a multilateral $\mathrm{INMA}$ random field. -/
theorem IsMultilateralINMARandomField.identDistrib_shift_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (d : ℤ × ℤ) :
    IdentDistrib (fun ω (p : ℤ × ℤ) ↦ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (p + d) ω)
      (fun ω (p : ℤ × ℤ) ↦ multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω) P P := by
  let tr : ((ℤ × ℤ) → ℕ) → ((ℤ × ℤ) → ℕ) :=
    fun f p ↦ f (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ))
  have hm : Measurable tr := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
  have hcomp := ((toUnilateral h).identDistrib_shift_inmaField d).comp hm
  have h1 : (tr ∘ fun ω (p : ℤ × ℤ) ↦
        inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (p + d) ω) =
      fun ω (p : ℤ × ℤ) ↦ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (p + d) ω := by
    ext ω p
    simp only [Function.comp_apply, tr]
    have hp : (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) + d =
        ((p + d).1 + (p₁ : ℤ), (p + d).2 + (p₂ : ℤ)) := by ext <;> dsimp <;> omega
    rw [hp, ← multilateralInmaField_eq_inmaField_shift]
  have h2 : (tr ∘ fun ω (p : ℤ × ℤ) ↦ inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) p ω) =
      fun ω (p : ℤ × ℤ) ↦ multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω := by
    ext ω p
    simp only [Function.comp_apply, tr]
    rw [← multilateralInmaField_eq_inmaField_shift]
  rwa [h1, h2] at hcomp

/-- Single-site strict stationarity of a multilateral $\mathrm{INMA}$ random field. -/
theorem IsMultilateralINMARandomField.identDistrib_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p q : ℤ × ℤ) :
    IdentDistrib (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p)
      (multilateralInmaField p₁ q₁ p₂ q₂ ε Z q) P P := by
  simpa only [Function.comp_def, add_sub_cancel] using
    (h.identDistrib_shift_multilateralInmaField (p - q)).comp (measurable_pi_apply q)

/-- Integrability of `multilateralInmaField` when the innovation law `ρ` has a finite first
moment. -/
theorem IsMultilateralINMARandomField.integrable_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) :
    Integrable (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) P := by
  have hfun : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
        (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) ω : ℝ) := by
    ext ω
    exact congrArg Nat.cast (multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω)
  rw [hfun]
  exact (toUnilateral h).integrable_inmaField _ hInt

/-- **Remark 3.2 (Proposition 2.1 mean)**:
$\mathbb{E}[X_{s,t}] = \mu_\varepsilon \sum_{i=-p_1}^{q_1} \sum_{j=-p_2}^{q_2} \beta_{i,j}$. -/
theorem IsMultilateralINMARandomField.integral_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    (hInt : Integrable (fun n : ℕ ↦ (n : ℝ)) ρ) :
    ∫ ω, (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ) ∂P =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * multilateralInmaBetaSum p₁ q₁ p₂ q₂ β := by
  have hfun : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
        (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) ω : ℝ) := by
    ext ω
    exact congrArg Nat.cast (multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω)
  rw [hfun, (toUnilateral h).integral_inmaField _ hInt, inmaBetaSum_shiftBeta]

/-- Square-integrability of `multilateralInmaField` when `ρ` has a finite second moment. -/
theorem IsMultilateralINMARandomField.memLp_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    MemLp (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) 2 P := by
  have hfun : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
        (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) ω : ℝ) := by
    ext ω
    exact congrArg Nat.cast (multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω)
  rw [hfun]
  exact (toUnilateral h).memLp_inmaField _ hMem

/-- **Remark 3.2 (Proposition 2.1 variance, innovation-moment form)**:
$\mathrm{Var}(X_{s,t}) = \mu_\varepsilon \beta_\bullet + (\sigma_\varepsilon^2 - \mu_\varepsilon)
\sum_{i=-p_1}^{q_1} \sum_{j=-p_2}^{q_2} \beta_{i,j}^2$. -/
theorem IsMultilateralINMARandomField.variance_multilateralInmaField_eq_mul_add
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    Var[fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ); P] =
      (∫ n : ℕ, (n : ℝ) ∂ρ) * multilateralInmaBetaSum p₁ q₁ p₂ q₂ β +
        (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
          ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
            (β (i, j) : ℝ) ^ 2 := by
  have hfun : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
        (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) ω : ℝ) := by
    ext ω
    exact congrArg Nat.cast (multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω)
  rw [hfun, (toUnilateral h).variance_inmaField_eq_mul_add _ hMem, inmaBetaSum_shiftBeta,
    sum_sq_shiftBeta]

/-- **Remark 3.2 (Proposition 2.1 variance, $\mu_X$-form)**:
$\mathrm{Var}(X_{s,t}) = \mathbb{E}[X_{s,t}] + (\sigma_\varepsilon^2 - \mu_\varepsilon)
\sum_{i=-p_1}^{q_1} \sum_{j=-p_2}^{q_2} \beta_{i,j}^2$. -/
theorem IsMultilateralINMARandomField.variance_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) :
    Var[fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ); P] =
      (∫ ω, (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω : ℝ) ∂P) +
        (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
          ∑ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∑ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
            (β (i, j) : ℝ) ^ 2 := by
  have := (toUnilateral h).isProbabilityMeasure_innov
  rw [h.variance_multilateralInmaField_eq_mul_add p hMem,
    h.integral_multilateralInmaField p (hMem.integrable one_le_two)]

/-- **Remark 3.2 (Proposition 2.1 marginal PGF)**:
$\mathrm{pgf}_X(u) = \prod_{i=-p_1}^{q_1} \prod_{j=-p_2}^{q_2}
\mathrm{pgf}_\varepsilon(1 + \beta_{i,j}(u - 1))$ on `[-1, 1]`. -/
theorem IsMultilateralINMARandomField.pgf_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ)
    {u : ℝ} (hu : |u| ≤ 1) :
    TauCeti.Probability.pgf (multilateralInmaField p₁ q₁ p₂ q₂ ε Z p) P u =
      ∏ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∏ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        TauCeti.Probability.pgf id ρ (1 + (β (i, j) : ℝ) * (u - 1)) := by
  have hfun : multilateralInmaField p₁ q₁ p₂ q₂ ε Z p =
      inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (p.1 + (p₁ : ℤ), p.2 + (p₂ : ℤ)) := by
    ext ω; exact multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z p.1 p.2 ω
  rw [hfun, (toUnilateral h).pgf_inmaField _ hu, prod_Icc_neg_eq_prod_fin p₁ q₁]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (prod_Icc_neg_eq_prod_fin p₂ q₂
    fun j ↦ TauCeti.Probability.pgf id ρ (1 + (β ((i : ℤ) - (p₁ : ℤ), j) : ℝ) * (u - 1))).symm

/-- Zero probability of a multilateral $\mathrm{INMA}$ random field:
$\mathbb{P}(X_{s,t} = 0) =
\prod_{i=-p_1}^{q_1} \prod_{j=-p_2}^{q_2} \mathrm{pgf}_\varepsilon(1 - \beta_{i,j})$. -/
theorem IsMultilateralINMARandomField.measureReal_multilateralInmaField_eq_zero
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (p : ℤ × ℤ) :
    P.real {ω | multilateralInmaField p₁ q₁ p₂ q₂ ε Z p ω = 0} =
      ∏ i ∈ Finset.Icc (-(p₁ : ℤ)) (q₁ : ℤ), ∏ j ∈ Finset.Icc (-(p₂ : ℤ)) (q₂ : ℤ),
        TauCeti.Probability.pgf id ρ (1 - (β (i, j) : ℝ)) := by
  have hm := h.aemeasurable_multilateralInmaField p
  let f := multilateralInmaField p₁ q₁ p₂ q₂ ε Z p
  let g := hm.mk f
  have hfg : f =ᵐ[P] g := hm.ae_eq_mk
  have hmeas_g : MeasurableSet (g ⁻¹' {0}) := hm.measurable_mk (measurableSet_singleton 0)
  have hpgf0 : TauCeti.Probability.pgf f P 0 = P.real (f ⁻¹' {0}) := by
    rw [TauCeti.Probability.pgf_def]
    have hcongr : (fun ω ↦ (0 : ℝ) ^ f ω) =ᵐ[P] (g ⁻¹' {0}).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hfg] with ω hω
      simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, ← hω]
      by_cases hw : f ω = 0 <;> simp [hw]
    rw [integral_congr_ae hcongr, integral_indicator hmeas_g, setIntegral_const, smul_eq_mul,
      mul_one]
    exact measureReal_congr (Filter.Eventually.mono hfg fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hω])
  have hpg : TauCeti.Probability.pgf f P 0 = _ :=
    h.pgf_multilateralInmaField p (by norm_num)
  change P.real (f ⁻¹' {0}) = _
  rw [← hpgf0, hpg]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1; ring

private lemma ite_five_mul_three_eq {G : Type*} [CommMonoid G]
    (P₁ P₂ P₃ P₄ P₅ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃] [Decidable P₄]
    [Decidable P₅] (x : G)
    (h : (P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ P₃ ∧ ¬ P₄ ∧ ¬ P₅) ∨ (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ P₄ ∧ ¬ P₅) ∨
         (¬ P₁ ∧ ¬ P₂ ∧ ¬ P₃ ∧ ¬ P₄ ∧ P₅)) :
    (if P₁ then x else 1) * (if P₂ then x else 1) * (if P₃ then x else 1) *
      (if P₄ then x else 1) * (if P₅ then x else 1) = x := by
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ |
    ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
    simp only [h₁, h₂, h₃, h₄, h₅, ↓reduceIte, one_mul, mul_one]

private lemma ite_three_mul_eq {G : Type*} [CommMonoid G] (P₁ P₂ P₃ : Prop)
    [Decidable P₁] [Decidable P₂] [Decidable P₃] (x : G)
    (h : (P₁ ∧ ¬ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ P₂ ∧ ¬ P₃) ∨ (¬ P₁ ∧ ¬ P₂ ∧ P₃)) :
    (if P₁ then x else 1) * (if P₂ then x else 1) * (if P₃ then x else 1) = x := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp only [h₁, h₂, h₃, ↓reduceIte, one_mul, mul_one]

private lemma five_prod_eq_three_prod_unilat
    {q₁' q₂' : ℕ} {P : Measure Ω} {β' : Fin (q₁' + 1) × Fin (q₂' + 1) → unitInterval}
    {ρ : Measure ℕ} {ζ' : Measure (Fin (q₁' + 1) × Fin (q₂' + 1) → ℕ)}
    {ε : ℤ × ℤ → Ω → ℕ} {Z' : ℤ × ℤ → ℕ → Ω → Fin (q₁' + 1) × Fin (q₂' + 1) → ℕ}
    (hU : IsINMARandomField P β' ρ ζ' ε Z') (s' t' k l : ℤ) (u₁ u₂ : ℝ) :
    (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂' : ℤ),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1))) *
    (∏ i ∈ Finset.Icc ((q₁' : ℤ) + 1) ((q₁' : ℤ) + k), ∏ j ∈ Finset.Icc l ((q₂' : ℤ) + l),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc ((q₂' : ℤ) + 1) ((q₂' : ℤ) + l),
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1))) *
    (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc l (q₂' : ℤ),
      TauCeti.Probability.pgf id ρ
        (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1) + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1) +
          P.real {ω | inmaTrialAt Z' (s', t') 1 i j ω = 1 ∧
            inmaTrialAt Z' (s', t') 1 (i - k) (j - l) ω = 1} * (u₁ - 1) * (u₂ - 1))) =
      (∏ ij ∈ (Finset.Icc (0 : ℤ) (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)) \
          ((Finset.Icc (0 : ℤ) (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)) ∩
           (Finset.Icc k ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l))),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' ij.1 ij.2 : ℝ) * (u₁ - 1))) *
      (∏ ij ∈ (Finset.Icc k ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l)) \
          ((Finset.Icc (0 : ℤ) (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)) ∩
           (Finset.Icc k ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l))),
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt β' (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1))) *
      (∏ ij ∈ (Finset.Icc (0 : ℤ) (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)) ∩
           (Finset.Icc k ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l)),
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt β' ij.1 ij.2 : ℝ) * (u₁ - 1) +
            (inmaBetaAt β' (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
            P.real {ω | inmaTrialAt Z' (s', t') 1 ij.1 ij.2 ω = 1 ∧
              inmaTrialAt Z' (s', t') 1 (ij.1 - k) (ij.2 - l) ω = 1} *
              (u₁ - 1) * (u₂ - 1))) := by
  have := hU.isProbabilityMeasure_innov
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (min 0 k) (max (q₁' : ℤ) ((q₁' : ℤ) + k)) ×ˢ
      Finset.Icc (min 0 l) (max (q₂' : ℤ) ((q₂' : ℤ) + l))
  let g : ℤ × ℤ → ℝ := fun ij ↦ TauCeti.Probability.pgf id ρ
    (1 + (inmaBetaAt β' ij.1 ij.2 : ℝ) * (u₁ - 1) +
      (inmaBetaAt β' (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
      P.real {ω | inmaTrialAt Z' (s', t') 1 ij.1 ij.2 ω = 1 ∧
        inmaTrialAt Z' (s', t') 1 (ij.1 - k) (ij.2 - l) ω = 1} * (u₁ - 1) * (u₂ - 1))
  have hg_not_R₂ (i j : ℤ)
      (hnot : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁' : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂' : ℤ))) :
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1)) = g (i, j) := by
    have he : {ω | inmaTrialAt Z' (s', t') 1 i j ω = 1 ∧
        inmaTrialAt Z' (s', t') 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z' (s', t') 1 hnot ω]
    simp only [g, inmaBetaAt_of_not_mem β' hnot, he, measureReal_empty, Set.Icc.coe_zero,
      zero_mul, add_zero]
  have hg_not_R₁ (i j : ℤ)
      (hnot : ¬ (0 ≤ i ∧ i ≤ (q₁' : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂' : ℤ))) :
      TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1)) =
        g (i, j) := by
    have he : {ω | inmaTrialAt Z' (s', t') 1 i j ω = 1 ∧
        inmaTrialAt Z' (s', t') 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z' (s', t') 1 hnot ω]
    simp only [g, inmaBetaAt_of_not_mem β' hnot, he, measureReal_empty, Set.Icc.coe_zero,
      zero_mul, add_zero]
  have hg_out (i j : ℤ) (h₁ : ¬ (0 ≤ i ∧ i ≤ (q₁' : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂' : ℤ)))
      (h₂ : ¬ (k ≤ i ∧ i ≤ (q₁' : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂' : ℤ) + l)) : g (i, j) = 1 := by
    have h₂' : ¬ (0 ≤ i - k ∧ i - k ≤ (q₁' : ℤ) ∧ 0 ≤ j - l ∧ j - l ≤ (q₂' : ℤ)) := by omega
    have he : {ω | inmaTrialAt Z' (s', t') 1 i j ω = 1 ∧
        inmaTrialAt Z' (s', t') 1 (i - k) (j - l) ω = 1} = ∅ := by
      ext ω; simp [inmaTrialAt_of_not_mem Z' (s', t') 1 h₁ ω]
    simp only [g, inmaBetaAt_of_not_mem β' h₁, inmaBetaAt_of_not_mem β' h₂', he,
      measureReal_empty, Set.Icc.coe_zero, zero_mul, add_zero, TauCeti.Probability.pgf_one,
      probReal_univ]
  let A₁ := Finset.Icc (0 : ℤ) (k - 1) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)
  let A₂ := Finset.Icc k (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (l - 1)
  let A₃ := Finset.Icc ((q₁' : ℤ) + 1) ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l)
  let A₄ := Finset.Icc k (q₁' : ℤ) ×ˢ Finset.Icc ((q₂' : ℤ) + 1) ((q₂' : ℤ) + l)
  let A₅ := Finset.Icc k (q₁' : ℤ) ×ˢ Finset.Icc l (q₂' : ℤ)
  let R₀₀ := Finset.Icc (0 : ℤ) (q₁' : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q₂' : ℤ)
  let Rkl := Finset.Icc k ((q₁' : ℤ) + k) ×ˢ Finset.Icc l ((q₂' : ℤ) + l)
  have hexpand {A : Finset (ℤ × ℤ)} (hAB : A ⊆ B) :
      ∏ ij ∈ A, g ij = ∏ ij ∈ B, if ij ∈ A then g ij else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hAB]
  have hL :
      (∏ i ∈ Finset.Icc (0 : ℤ) (k - 1), ∏ j ∈ Finset.Icc (0 : ℤ) (q₂' : ℤ),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc (0 : ℤ) (l - 1),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' i j : ℝ) * (u₁ - 1))) *
      (∏ i ∈ Finset.Icc ((q₁' : ℤ) + 1) ((q₁' : ℤ) + k), ∏ j ∈ Finset.Icc l ((q₂' : ℤ) + l),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc ((q₂' : ℤ) + 1) ((q₂' : ℤ) + l),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (i - k) (j - l) : ℝ) * (u₂ - 1))) *
      (∏ i ∈ Finset.Icc k (q₁' : ℤ), ∏ j ∈ Finset.Icc l (q₂' : ℤ), g (i, j)) =
        ∏ ij ∈ B, g ij := by
    have hp₁ := Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (k - 1)) rfl fun i hi ↦
      Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (q₂' : ℤ)) rfl fun j _ ↦
        hg_not_R₂ i j (by have := Finset.mem_Icc.mp hi; omega)
    have hp₂ := Finset.prod_congr (s₁ := Finset.Icc k (q₁' : ℤ)) rfl fun i _ ↦
      Finset.prod_congr (s₁ := Finset.Icc (0 : ℤ) (l - 1)) rfl fun j hj ↦
        hg_not_R₂ i j (by have := Finset.mem_Icc.mp hj; omega)
    have hp₃ := Finset.prod_congr (s₁ := Finset.Icc ((q₁' : ℤ) + 1) ((q₁' : ℤ) + k)) rfl
      fun i hi ↦ Finset.prod_congr (s₁ := Finset.Icc l ((q₂' : ℤ) + l)) rfl fun j _ ↦
        hg_not_R₁ i j (by have := Finset.mem_Icc.mp hi; omega)
    have hp₄ := Finset.prod_congr (s₁ := Finset.Icc k (q₁' : ℤ)) rfl fun i _ ↦
      Finset.prod_congr (s₁ := Finset.Icc ((q₂' : ℤ) + 1) ((q₂' : ℤ) + l)) rfl fun j hj ↦
        hg_not_R₁ i j (by have := Finset.mem_Icc.mp hj; omega)
    rw [hp₁, hp₂, hp₃, hp₄]
    simp_rw [← Finset.prod_product']
    change (∏ ij ∈ A₁, g ij) * (∏ ij ∈ A₂, g ij) * (∏ ij ∈ A₃, g ij) *
      (∏ ij ∈ A₄, g ij) * (∏ ij ∈ A₅, g ij) = ∏ ij ∈ B, g ij
    rw [hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [A₁, B, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [A₂, B, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [A₃, B, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [A₄, B, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [A₅, B, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega)]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    by_cases hR : (0 ≤ i ∧ i ≤ (q₁' : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂' : ℤ)) ∨
        (k ≤ i ∧ i ≤ (q₁' : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂' : ℤ) + l)
    · refine ite_five_mul_three_eq _ _ _ _ _ _ ?_
      simp only [A₁, A₂, A₃, A₄, A₅, Finset.mem_product, Finset.mem_Icc]; omega
    · rw [hg_out i j (fun h ↦ hR (Or.inl h)) (fun h ↦ hR (Or.inr h))]
      simp only [ite_self, mul_one]
  have hR :
      (∏ ij ∈ R₀₀ \ (R₀₀ ∩ Rkl),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' ij.1 ij.2 : ℝ) * (u₁ - 1))) *
      (∏ ij ∈ Rkl \ (R₀₀ ∩ Rkl),
        TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1))) *
      (∏ ij ∈ R₀₀ ∩ Rkl, g ij) =
        ∏ ij ∈ B, g ij := by
    have hq₁ : ∏ ij ∈ R₀₀ \ (R₀₀ ∩ Rkl),
          TauCeti.Probability.pgf id ρ (1 + (inmaBetaAt β' ij.1 ij.2 : ℝ) * (u₁ - 1)) =
        ∏ ij ∈ R₀₀ \ (R₀₀ ∩ Rkl), g ij := by
      refine Finset.prod_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      simp only [R₀₀, Rkl, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product,
        Finset.mem_Icc] at hij
      exact hg_not_R₂ i j (by omega)
    have hq₂ : ∏ ij ∈ Rkl \ (R₀₀ ∩ Rkl),
          TauCeti.Probability.pgf id ρ
            (1 + (inmaBetaAt β' (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1)) =
        ∏ ij ∈ Rkl \ (R₀₀ ∩ Rkl), g ij := by
      refine Finset.prod_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      simp only [R₀₀, Rkl, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product,
        Finset.mem_Icc] at hij
      exact hg_not_R₁ i j (by omega)
    rw [hq₁, hq₂]
    rw [hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [R₀₀, Rkl, B, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at h ⊢
          omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [R₀₀, Rkl, B, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc] at h ⊢
          omega),
        hexpand (fun ⟨i, j⟩ h ↦ by
          simp only [R₀₀, Rkl, B, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at h ⊢
          omega)]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    by_cases hR' : (0 ≤ i ∧ i ≤ (q₁' : ℤ) ∧ 0 ≤ j ∧ j ≤ (q₂' : ℤ)) ∨
        (k ≤ i ∧ i ≤ (q₁' : ℤ) + k ∧ l ≤ j ∧ j ≤ (q₂' : ℤ) + l)
    · refine ite_three_mul_eq _ _ _ _ ?_
      simp only [R₀₀, Rkl, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc]
      omega
    · rw [hg_out i j (fun h ↦ hR' (Or.inl h)) (fun h ↦ hR' (Or.inr h))]
      simp only [ite_self, mul_one]
  exact hL.trans hR.symm

/-- **Remark 3.2 (Theorem 3.1(i), multilateral bivariate PGF)**:
For arbitrary integer lag `(k, l) ∈ ℤ × ℤ` and `u₁, u₂ ∈ [-1, 1]`,
$\mathrm{pgf}(u_1, u_2; k, l)$ is given by the three-region product over $\mathcal{S}^\ast_{00}$
and $\mathcal{S}^\ast_{kl}$. -/
theorem IsMultilateralINMARandomField.bivariatePGF_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (s t k l : ℤ)
    {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    ∫ ω, u₁ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω *
          u₂ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω ∂P =
      (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 \
          (multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l),
        TauCeti.Probability.pgf id ρ (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1))) *
      (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ k l \
          (multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l),
        TauCeti.Probability.pgf id ρ (1 + (β (ij.1 - k, ij.2 - l) : ℝ) * (u₂ - 1))) *
      (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l,
        TauCeti.Probability.pgf id ρ
          (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1) + (β (ij.1 - k, ij.2 - l) : ℝ) * (u₂ - 1) +
            P.real {ω | Z (s, t) 1 ω (ij.1, ij.2) = 1 ∧
              Z (s, t) 1 ω (ij.1 - k, ij.2 - l) = 1} * (u₁ - 1) * (u₂ - 1))) := by
  let hU := toUnilateral h
  have hL :
      (∫ ω, u₁ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω *
          u₂ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω ∂P) =
        ∫ ω, u₁ ^ inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ)) ω *
            u₂ ^ inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
              ((s + (p₁ : ℤ)) - k, (t + (p₂ : ℤ)) - l) ω ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z s t ω
    have h2 := multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z (s - k) (t - l) ω
    have hp₁ : s - k + (p₁ : ℤ) = (s + (p₁ : ℤ)) - k := by omega
    have hp₂ : t - l + (p₂ : ℤ) = (t + (p₂ : ℤ)) - l := by omega
    rw [hp₁, hp₂] at h2
    dsimp only
    rw [h1, h2]
  rw [hL, hU.bivariatePGF_inmaField (s + (p₁ : ℤ)) (t + (p₂ : ℤ)) k l hu₁ hu₂,
    five_prod_eq_three_prod_unilat hU (s + (p₁ : ℤ)) (t + (p₂ : ℤ)) k l u₁ u₂]
  let R₀₀ := Finset.Icc (0 : ℤ) ((p₁ + q₁ : ℕ) : ℤ) ×ˢ Finset.Icc (0 : ℤ) ((p₂ + q₂ : ℕ) : ℤ)
  let Rkl := Finset.Icc k (((p₁ + q₁ : ℕ) : ℤ) + k) ×ˢ
    Finset.Icc l (((p₂ + q₂ : ℕ) : ℤ) + l)
  let S₀₀ := multilateralS p₁ q₁ p₂ q₂ 0 0
  let Skl := multilateralS p₁ q₁ p₂ q₂ k l
  have hp₁ : ∏ ij ∈ R₀₀ \ (R₀₀ ∩ Rkl),
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) ij.1 ij.2 : ℝ) * (u₁ - 1)) =
      ∏ ij ∈ S₀₀ \ (S₀₀ ∩ Skl),
        TauCeti.Probability.pgf id ρ (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1)) := by
    refine Finset.prod_bij (fun ij _ ↦ (ij.1 - (p₁ : ℤ), ij.2 - (p₂ : ℤ)))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_sdiff, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        omega)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_sdiff, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        exact ⟨(a + (p₁ : ℤ), b + (p₂ : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩,
          by ext <;> dsimp <;> omega⟩)
      fun ⟨a, b⟩ hab ↦ ?_
    simp only [R₀₀, Rkl, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product,
      Finset.mem_Icc] at hab
    have hba := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
      (a := a - (p₁ : ℤ)) (b := b - (p₂ : ℤ)) (by omega) (by omega)
    have ha' : a - (p₁ : ℤ) + (p₁ : ℤ) = a := by omega
    have hb' : b - (p₂ : ℤ) + (p₂ : ℤ) = b := by omega
    rw [ha', hb'] at hba
    rw [hba]
  have hp₂ : ∏ ij ∈ Rkl \ (R₀₀ ∩ Rkl),
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1)) =
      ∏ ij ∈ Skl \ (S₀₀ ∩ Skl),
        TauCeti.Probability.pgf id ρ (1 + (β (ij.1 - k, ij.2 - l) : ℝ) * (u₂ - 1)) := by
    refine Finset.prod_bij (fun ij _ ↦ (ij.1 - (p₁ : ℤ), ij.2 - (p₂ : ℤ)))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_sdiff, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        omega)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_sdiff, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        exact ⟨(a + (p₁ : ℤ), b + (p₂ : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩,
          by ext <;> dsimp <;> omega⟩)
      fun ⟨a, b⟩ hab ↦ ?_
    simp only [R₀₀, Rkl, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_product,
      Finset.mem_Icc] at hab
    have hba := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
      (a := a - (p₁ : ℤ) - k) (b := b - (p₂ : ℤ) - l) (by omega) (by omega)
    have ha' : a - (p₁ : ℤ) - k + (p₁ : ℤ) = a - k := by omega
    have hb' : b - (p₂ : ℤ) - l + (p₂ : ℤ) = b - l := by omega
    rw [ha', hb'] at hba
    rw [hba]
  have hp₃ : ∏ ij ∈ R₀₀ ∩ Rkl,
        TauCeti.Probability.pgf id ρ
          (1 + (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) ij.1 ij.2 : ℝ) * (u₁ - 1) +
            (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) (ij.1 - k) (ij.2 - l) : ℝ) * (u₂ - 1) +
            P.real {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ))
                1 ij.1 ij.2 ω = 1 ∧
              inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ))
                1 (ij.1 - k) (ij.2 - l) ω = 1} * (u₁ - 1) * (u₂ - 1)) =
      ∏ ij ∈ S₀₀ ∩ Skl,
        TauCeti.Probability.pgf id ρ
          (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1) + (β (ij.1 - k, ij.2 - l) : ℝ) * (u₂ - 1) +
            P.real {ω | Z (s, t) 1 ω (ij.1, ij.2) = 1 ∧
              Z (s, t) 1 ω (ij.1 - k, ij.2 - l) = 1} * (u₁ - 1) * (u₂ - 1)) := by
    refine Finset.prod_bij (fun ij _ ↦ (ij.1 - (p₁ : ℤ), ij.2 - (p₂ : ℤ)))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        omega)
      (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
      (fun ⟨a, b⟩ hab ↦ by
        simp only [R₀₀, Rkl, S₀₀, Skl, Finset.mem_inter, mem_multilateralS,
          Finset.mem_product, Finset.mem_Icc] at hab ⊢
        exact ⟨(a + (p₁ : ℤ), b + (p₂ : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩,
          by ext <;> dsimp <;> omega⟩)
      fun ⟨a, b⟩ hab ↦ ?_
    simp only [R₀₀, Rkl, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hab
    have hba₁ := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
      (a := a - (p₁ : ℤ)) (b := b - (p₂ : ℤ)) (by omega) (by omega)
    have hba₂ := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
      (a := a - (p₁ : ℤ) - k) (b := b - (p₂ : ℤ) - l) (by omega) (by omega)
    have htr := measureReal_shiftZ_eq h (s + (p₁ : ℤ), t + (p₂ : ℤ)) (s, t)
      (a₁ := a - (p₁ : ℤ)) (b₁ := b - (p₂ : ℤ))
      (a₂ := a - (p₁ : ℤ) - k) (b₂ := b - (p₂ : ℤ) - l)
      (by omega) (by omega)
    have ha₁ : a - (p₁ : ℤ) + (p₁ : ℤ) = a := by omega
    have hb₁ : b - (p₂ : ℤ) + (p₂ : ℤ) = b := by omega
    have ha₂ : a - (p₁ : ℤ) - k + (p₁ : ℤ) = a - k := by omega
    have hb₂ : b - (p₂ : ℤ) - l + (p₂ : ℤ) = b - l := by omega
    rw [ha₁, hb₁] at hba₁
    rw [ha₂, hb₂] at hba₂
    rw [ha₁, hb₁, ha₂, hb₂] at htr
    rw [hba₁, hba₂, htr]
  rw [hp₁, hp₂, hp₃]

/-- At zero lag `(k, l) = (0, 0)`, the multilateral three-region bivariate PGF formula reduces to
the marginal PGF evaluated at `u₁ * u₂`. -/
theorem IsMultilateralINMARandomField.bivariatePGF_multilateralInmaField_zero_zero
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (s t : ℤ)
    {u₁ u₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |u₂| ≤ 1) :
    (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 \
        (multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ 0 0),
      TauCeti.Probability.pgf id ρ (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1))) *
    (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 \
        (multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ 0 0),
      TauCeti.Probability.pgf id ρ (1 + (β (ij.1 - 0, ij.2 - 0) : ℝ) * (u₂ - 1))) *
    (∏ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ 0 0,
      TauCeti.Probability.pgf id ρ
        (1 + (β (ij.1, ij.2) : ℝ) * (u₁ - 1) + (β (ij.1 - 0, ij.2 - 0) : ℝ) * (u₂ - 1) +
          P.real {ω | Z (s, t) 1 ω (ij.1, ij.2) = 1 ∧
            Z (s, t) 1 ω (ij.1 - 0, ij.2 - 0) = 1} * (u₁ - 1) * (u₂ - 1))) =
      TauCeti.Probability.pgf (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t)) P (u₁ * u₂) := by
  rw [← h.bivariatePGF_multilateralInmaField s t 0 0 hu₁ hu₂, TauCeti.Probability.pgf_def]
  simp only [sub_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_pow u₁ u₂ _).symm)

/-- **Remark 3.2 (Theorem 3.1(ii), multilateral spatial autocovariance)**:
$\gamma(k, l) = (\sigma_\varepsilon^2 - \mu_\varepsilon)
\sum_{(i,j) \in \mathcal{S}^\ast_{00} \cap \mathcal{S}^\ast_{kl}} \beta_{i,j}\beta_{i-k,j-l} +
\mu_\varepsilon \sum_{(i,j) \in \mathcal{S}^\ast_{00} \cap \mathcal{S}^\ast_{kl}}
\mathbb{P}(Z_{s-i,t-j;1}^{(i,j)} = Z_{s-i,t-j;1}^{(i-k,j-l)} = 1)$. -/
theorem IsMultilateralINMARandomField.covariance_multilateralInmaField
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t k l : ℤ) :
    cov[fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω : ℝ),
        fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω : ℝ); P] =
      (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
        (∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l,
          (β (ij.1, ij.2) : ℝ) * (β (ij.1 - k, ij.2 - l) : ℝ)) +
      (∫ n : ℕ, (n : ℝ) ∂ρ) *
        (∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l,
          P.real {ω | Z (s - ij.1, t - ij.2) 1 ω (ij.1, ij.2) = 1 ∧
            Z (s - ij.1, t - ij.2) 1 ω (ij.1 - k, ij.2 - l) = 1}) := by
  let hU := toUnilateral h
  have hX₁ : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ)) ω : ℝ) := by
    ext ω; exact congrArg Nat.cast (multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z s t ω)
  have hX₂ : (fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω : ℝ)) =
      fun ω ↦ (inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z)
        ((s + (p₁ : ℤ)) - k, (t + (p₂ : ℤ)) - l) ω : ℝ) := by
    ext ω
    have hp₁ : s - k + (p₁ : ℤ) = (s + (p₁ : ℤ)) - k := by omega
    have hp₂ : t - l + (p₂ : ℤ) = (t + (p₂ : ℤ)) - l := by omega
    rw [multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z (s - k) (t - l) ω, hp₁, hp₂]
  rw [hX₁, hX₂, hU.covariance_inmaField hMem (s + (p₁ : ℤ)) (t + (p₂ : ℤ)) k l]
  let B₀ : Finset (ℤ × ℤ) :=
    Finset.Icc k ((p₁ + q₁ : ℕ) : ℤ) ×ˢ Finset.Icc l ((p₂ + q₂ : ℕ) : ℤ)
  let R₀ := Finset.Icc (0 : ℤ) ((p₁ + q₁ : ℕ) : ℤ) ×ˢ Finset.Icc (0 : ℤ) ((p₂ + q₂ : ℕ) : ℤ)
  let Rk := Finset.Icc k (((p₁ + q₁ : ℕ) : ℤ) + k) ×ˢ
    Finset.Icc l (((p₂ + q₂ : ℕ) : ℤ) + l)
  have hsub : R₀ ∩ Rk ⊆ B₀ := fun ⟨a, b⟩ hab ↦ by
    simp only [R₀, Rk, B₀, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hab ⊢
    omega
  have hs₁ : ∑ i ∈ Finset.Icc k ((p₁ + q₁ : ℕ) : ℤ), ∑ j ∈ Finset.Icc l ((p₂ + q₂ : ℕ) : ℤ),
        (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) i j : ℝ) *
          (inmaBetaAt (shiftBeta p₁ q₁ p₂ q₂ β) (i - k) (j - l) : ℝ) =
      ∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l,
        (β (ij.1, ij.2) : ℝ) * (β (ij.1 - k, ij.2 - l) : ℝ) := by
    rw [← Finset.sum_product', ← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun ij _ ↦ (ij.1 - (p₁ : ℤ), ij.2 - (p₂ : ℤ)))
        (fun ⟨a, b⟩ hab ↦ by
          simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc,
            mem_multilateralS] at hab ⊢
          omega)
        (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
        (fun ⟨a, b⟩ hab ↦ by
          simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc,
            mem_multilateralS] at hab ⊢
          exact ⟨(a + (p₁ : ℤ), b + (p₂ : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩,
            by ext <;> dsimp <;> omega⟩)
        fun ⟨a, b⟩ hab ↦ ?_
      simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hab
      have hba₁ := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
        (a := a - (p₁ : ℤ)) (b := b - (p₂ : ℤ)) (by omega) (by omega)
      have hba₂ := inmaBetaAt_shiftBeta_eq p₁ q₁ p₂ q₂ β
        (a := a - (p₁ : ℤ) - k) (b := b - (p₂ : ℤ) - l) (by omega) (by omega)
      have ha₁ : a - (p₁ : ℤ) + (p₁ : ℤ) = a := by omega
      have hb₁ : b - (p₂ : ℤ) + (p₂ : ℤ) = b := by omega
      have ha₂ : a - (p₁ : ℤ) - k + (p₁ : ℤ) = a - k := by omega
      have hb₂ : b - (p₂ : ℤ) - l + (p₂ : ℤ) = b - l := by omega
      rw [ha₁, hb₁] at hba₁
      rw [ha₂, hb₂] at hba₂
      rw [hba₁, hba₂]
    · intro ⟨a, b⟩ _ hnot
      simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hnot
      by_cases h₁ : 0 ≤ a ∧ a ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧ 0 ≤ b ∧ b ≤ ((p₂ + q₂ : ℕ) : ℤ)
      · have h₂ : ¬ (0 ≤ a - k ∧ a - k ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧
            0 ≤ b - l ∧ b - l ≤ ((p₂ + q₂ : ℕ) : ℤ)) := by omega
        simp [inmaBetaAt_of_not_mem (shiftBeta p₁ q₁ p₂ q₂ β) h₂]
      · simp [inmaBetaAt_of_not_mem (shiftBeta p₁ q₁ p₂ q₂ β) h₁]
  have hs₂ : ∑ i ∈ Finset.Icc k ((p₁ + q₁ : ℕ) : ℤ), ∑ j ∈ Finset.Icc l ((p₂ + q₂ : ℕ) : ℤ),
        P.real {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ) - i, t + (p₂ : ℤ) - j)
            1 i j ω = 1 ∧
          inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ) - i, t + (p₂ : ℤ) - j)
            1 (i - k) (j - l) ω = 1} =
      ∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ k l,
        P.real {ω | Z (s - ij.1, t - ij.2) 1 ω (ij.1, ij.2) = 1 ∧
          Z (s - ij.1, t - ij.2) 1 ω (ij.1 - k, ij.2 - l) = 1} := by
    rw [← Finset.sum_product', ← Finset.sum_subset hsub]
    · refine Finset.sum_bij (fun ij _ ↦ (ij.1 - (p₁ : ℤ), ij.2 - (p₂ : ℤ)))
        (fun ⟨a, b⟩ hab ↦ by
          simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc,
            mem_multilateralS] at hab ⊢
          omega)
        (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
        (fun ⟨a, b⟩ hab ↦ by
          simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc,
            mem_multilateralS] at hab ⊢
          exact ⟨(a + (p₁ : ℤ), b + (p₂ : ℤ)), ⟨⟨by omega, by omega⟩, by omega⟩,
            by ext <;> dsimp <;> omega⟩)
        fun ⟨a, b⟩ hab ↦ ?_
      simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hab
      have htr := measureReal_shiftZ_eq h (s + (p₁ : ℤ) - a, t + (p₂ : ℤ) - b)
        (s - (a - (p₁ : ℤ)), t - (b - (p₂ : ℤ)))
        (a₁ := a - (p₁ : ℤ)) (b₁ := b - (p₂ : ℤ))
        (a₂ := a - (p₁ : ℤ) - k) (b₂ := b - (p₂ : ℤ) - l)
        (by omega) (by omega)
      have ha₁ : a - (p₁ : ℤ) + (p₁ : ℤ) = a := by omega
      have hb₁ : b - (p₂ : ℤ) + (p₂ : ℤ) = b := by omega
      have ha₂ : a - (p₁ : ℤ) - k + (p₁ : ℤ) = a - k := by omega
      have hb₂ : b - (p₂ : ℤ) - l + (p₂ : ℤ) = b - l := by omega
      rw [ha₁, hb₁, ha₂, hb₂] at htr
      exact htr
    · intro ⟨a, b⟩ _ hnot
      simp only [R₀, Rk, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc] at hnot
      by_cases h₁ : 0 ≤ a ∧ a ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧ 0 ≤ b ∧ b ≤ ((p₂ + q₂ : ℕ) : ℤ)
      · have h₂ : ¬ (0 ≤ a - k ∧ a - k ≤ ((p₁ + q₁ : ℕ) : ℤ) ∧
            0 ≤ b - l ∧ b - l ≤ ((p₂ + q₂ : ℕ) : ℤ)) := by omega
        have he : {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z)
              (s + (p₁ : ℤ) - a, t + (p₂ : ℤ) - b) 1 a b ω = 1 ∧
            inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z)
              (s + (p₁ : ℤ) - a, t + (p₂ : ℤ) - b) 1 (a - k) (b - l) ω = 1} = ∅ := by
          ext ω; simp [inmaTrialAt_of_not_mem (shiftZ p₁ q₁ p₂ q₂ Z) _ 1 h₂ ω]
        simp [he]
      · have he : {ω | inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z)
              (s + (p₁ : ℤ) - a, t + (p₂ : ℤ) - b) 1 a b ω = 1 ∧
            inmaTrialAt (shiftZ p₁ q₁ p₂ q₂ Z)
              (s + (p₁ : ℤ) - a, t + (p₂ : ℤ) - b) 1 (a - k) (b - l) ω = 1} = ∅ := by
          ext ω; simp [inmaTrialAt_of_not_mem (shiftZ p₁ q₁ p₂ q₂ Z) _ 1 h₁ ω]
        simp [he]
  rw [hs₁, hs₂]

/-- At zero spatial lag `(k, l) = (0, 0)`, the multilateral autocovariance formula reduces to the
marginal variance. -/
theorem IsMultilateralINMARandomField.covariance_multilateralInmaField_zero_zero
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t : ℤ) :
    (Var[fun n : ℕ ↦ (n : ℝ); ρ] - ∫ n : ℕ, (n : ℝ) ∂ρ) *
      (∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ 0 0,
        (β (ij.1, ij.2) : ℝ) * (β (ij.1 - 0, ij.2 - 0) : ℝ)) +
    (∫ n : ℕ, (n : ℝ) ∂ρ) *
      (∑ ij ∈ multilateralS p₁ q₁ p₂ q₂ 0 0 ∩ multilateralS p₁ q₁ p₂ q₂ 0 0,
        P.real {ω | Z (s - ij.1, t - ij.2) 1 ω (ij.1, ij.2) = 1 ∧
          Z (s - ij.1, t - ij.2) 1 ω (ij.1 - 0, ij.2 - 0) = 1}) =
      Var[fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω : ℝ); P] := by
  rw [← h.covariance_multilateralInmaField hMem s t 0 0]
  simp only [sub_zero]
  exact covariance_self
    (Measurable.of_discrete.comp_aemeasurable (h.aemeasurable_multilateralInmaField (s, t)))

/-- Finite-range spatial independence of a multilateral $\mathrm{INMA}$ random field: if
`p₁ + q₁ < |k|` or `p₂ + q₂ < |l|`, then `X_{s, t}` and `X_{s - k, t - l}` are independent. -/
theorem IsMultilateralINMARandomField.indepFun_multilateralInmaField_of_lt_natAbs
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (s t k l : ℤ)
    (hLag : p₁ + q₁ < k.natAbs ∨ p₂ + q₂ < l.natAbs) :
    IndepFun (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t))
      (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l)) P := by
  have h1 : multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) =
      inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) (s + (p₁ : ℤ), t + (p₂ : ℤ)) := by
    ext ω; exact multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z s t ω
  have h2 : multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) =
      inmaField ε (shiftZ p₁ q₁ p₂ q₂ Z) ((s + (p₁ : ℤ)) - k, (t + (p₂ : ℤ)) - l) := by
    ext ω
    have hp₁ : s - k + (p₁ : ℤ) = (s + (p₁ : ℤ)) - k := by omega
    have hp₂ : t - l + (p₂ : ℤ) = (t + (p₂ : ℤ)) - l := by omega
    rw [multilateralInmaField_eq_inmaField_shift p₁ q₁ p₂ q₂ ε Z (s - k) (t - l) ω, hp₁, hp₂]
  rw [h1, h2]
  exact (toUnilateral h).indepFun_inmaField_of_lt_natAbs (s + (p₁ : ℤ)) (t + (p₂ : ℤ)) k l hLag

/-- Outside the multilateral moving-average window (`p₁ + q₁ < |k|` or `p₂ + q₂ < |l|`), the
bivariate PGF factors into the product of the marginal PGFs. -/
theorem IsMultilateralINMARandomField.bivariatePGF_multilateralInmaField_of_lt_natAbs
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z) (s t k l : ℤ)
    (hLag : p₁ + q₁ < k.natAbs ∨ p₂ + q₂ < l.natAbs) (u₁ u₂ : ℝ) :
    ∫ ω, u₁ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω *
          u₂ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω ∂P =
      TauCeti.Probability.pgf (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t)) P u₁ *
        TauCeti.Probability.pgf
          (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l)) P u₂ := by
  have hind := (h.indepFun_multilateralInmaField_of_lt_natAbs s t k l hLag).comp
    (Measurable.of_discrete (f := fun n : ℕ ↦ u₁ ^ n))
    (Measurable.of_discrete (f := fun n : ℕ ↦ u₂ ^ n))
  have hm₁ : AEStronglyMeasurable
      (fun ω ↦ u₁ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω) P :=
    (Measurable.of_discrete.comp_aemeasurable
      (h.aemeasurable_multilateralInmaField (s, t))).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable
      (fun ω ↦ u₂ ^ multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω) P :=
    (Measurable.of_discrete.comp_aemeasurable
      (h.aemeasurable_multilateralInmaField (s - k, t - l))).aestronglyMeasurable
  simpa only [Function.comp_def, Pi.mul_apply, TauCeti.Probability.pgf_def] using
    hind.integral_mul_eq_mul_integral hm₁ hm₂

/-- Outside the multilateral moving-average window (`p₁ + q₁ < |k|` or `p₂ + q₂ < |l|`), the
spatial autocovariance vanishes. -/
theorem IsMultilateralINMARandomField.covariance_multilateralInmaField_eq_zero_of_lt_natAbs
    (h : IsMultilateralINMARandomField p₁ q₁ p₂ q₂ P β ρ ζ ε Z)
    (hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 ρ) (s t k l : ℤ)
    (hLag : p₁ + q₁ < k.natAbs ∨ p₂ + q₂ < l.natAbs) :
    cov[fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s, t) ω : ℝ),
        fun ω ↦ (multilateralInmaField p₁ q₁ p₂ q₂ ε Z (s - k, t - l) ω : ℝ); P] = 0 := by
  have hind := (h.indepFun_multilateralInmaField_of_lt_natAbs s t k l hLag).comp
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
  exact hind.covariance_eq_zero (h.memLp_multilateralInmaField (s, t) hMem)
    (h.memLp_multilateralInmaField (s - k, t - l) hMem)

end Remark32

/-! ### Non-degenerate intended-domain joint satisfiability witness -/

section MultilateralWitness

/-- Non-degenerate order-`(1, 1; 1, 1)` multilateral Poisson INMA field witness with `Poi(1)`
innovations and constant parameter `β = 1 / 5` on `[-1, 1] × [-1, 1]`. -/
theorem multilateral_intendedDomain_witness :
    let β : ℤ × ℤ → unitInterval := fun _ ↦ ⟨1 / 5, by norm_num, by norm_num⟩
    let ζ := Measure.infinitePi fun ij : ℤ × ℤ ↦ Ber((1 : ℕ), 0, β ij)
    let P := multilateralInmaSampleMeasure (poissonMeasure 1) ζ
    IsMultilateralINMARandomField 1 1 1 1 P β (poissonMeasure 1) ζ
      multilateralInmaSampleInnov multilateralInmaSampleTrials ∧
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure 1) ∧
    multilateralInmaBetaSum 1 1 1 1 β = 9 / 5 ∧
    ∫ ω, (multilateralInmaField 1 1 1 1
        multilateralInmaSampleInnov multilateralInmaSampleTrials (0, 0) ω : ℝ) ∂P = 9 / 5 ∧
    Var[fun ω ↦ (multilateralInmaField 1 1 1 1
        multilateralInmaSampleInnov multilateralInmaSampleTrials (0, 0) ω : ℝ); P] = 9 / 5 := by
  intro β ζ P
  have hfield := isMultilateralINMARandomField_sampleMeasure_pi 1 1 1 1 β (poissonMeasure 1)
  have hMem : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure 1) :=
    (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, 1) (poissonMeasure 1)).memLp
      (TauCeti.Probability.memLp_id_map_cast_poissonMeasure 1 2)
  have hBeta : multilateralInmaBetaSum 1 1 1 1 β = 9 / 5 := by
    rw [multilateralInmaBetaSum_def]
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    simp only [Nat.cast_one]
    rw [hIcc]
    norm_num [β]
  refine ⟨hfield, hMem, hBeta, ?_, ?_⟩
  · rw [hfield.integral_multilateralInmaField (0, 0) (hMem.integrable one_le_two),
      TauCeti.Probability.integral_natCast_poissonMeasure, hBeta]
    norm_num
  · rw [hfield.variance_multilateralInmaField_eq_mul_add (0, 0) hMem,
      TauCeti.Probability.integral_natCast_poissonMeasure,
      TauCeti.Probability.variance_natCast_poissonMeasure, hBeta]
    norm_num

end MultilateralWitness

end Papers.arxiv_2604_13779
