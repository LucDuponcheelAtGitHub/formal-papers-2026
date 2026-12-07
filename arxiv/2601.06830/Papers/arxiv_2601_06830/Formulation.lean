module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Esteban G. Tabak, "Constrained
   Density Estimation via Optimal Transport", arXiv:2601.06830 (v2),
   https://arxiv.org/abs/2601.06830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Pratelli

/-!
# Constrained Optimal Transport Formulations, Monotonicity, and KL Comparison

This module formalizes the mathematical problem formulations from Section 2 and Section 3 of
*Constrained Density Estimation via Optimal Transport* (`arXiv:2601.06830v2`) on canonical
`Mathlib` and `TauCeti` optimal transport carriers, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_06830.ExpectationConstrained`: probability measures satisfying the
  expectation constraints `∫ y, f k y ∂μ = fBar k` (`eq:expectation_constraint`).
* `Papers.arxiv_2601_06830.IsConsistentConstraints`: consistency assumption that at least one
  feasible probability measure exists (`Assumption 1`).
* `Papers.arxiv_2601_06830.constrainedMongeCost`,
  `Papers.arxiv_2601_06830.IsConstrainedMongeMinimizer`: Monge's formulation of constrained
  optimal transport (`Definition 1`, `opt:constrained_ot_monge`), built on
  `TauCeti.transportMapCost`.
* `Papers.arxiv_2601_06830.constrainedKantorovichCost`,
  `Papers.arxiv_2601_06830.IsConstrainedKantorovichMinimizer`: Kantorovich's formulation
  (`Definitions 2 & 3`), built on `TauCeti.IsCoupling` and `TauCeti.transportCost`.
* `Papers.arxiv_2601_06830.constrainedKantorovichCost_le_constrainedMongeCost`: Monge-to-
  Kantorovich relaxation inequality for constrained optimal transport.
* `Papers.arxiv_2601_06830.IsConstrainedMongeMinimizer.isMongeMinimizer`,
  `Papers.arxiv_2601_06830.lemma_monotone_map`: reduction of a constrained Monge minimizer to
  classical OT and proof that for an atomless finite-cost prior on `ℝ` with quadratic cost, any
  constrained Monge minimizer is monotone nondecreasing almost everywhere (`lemma:monotone_map`).
* `Papers.arxiv_2601_06830.IsKlMinimizer`,
  `Papers.arxiv_2601_06830.isKlMinimizer_expTilt`: Kullback–Leibler constrained minimization
  (`opt:KL_multiple_constraint`) and Gibbs/Donsker–Varadhan optimality of exponential tilting.

## Source correspondence

* `Paper_Yinan.tex` (`arXiv:2601.06830v2`):
  * Section 2, `eq:expectation_constraint` (lines 151–157): `ExpectationConstrained`.
  * Section 2, Definition 1 (`opt:constrained_ot_monge`, lines 165–174): `constrainedMongeCost`,
    `IsConstrainedMongeMinimizer`.
  * Section 2, Definitions 2 & 3 (lines 176–197): `TauCeti.IsCoupling`, `TauCeti.transportCost`,
    `constrainedKantorovichCost`, `IsConstrainedKantorovichMinimizer`.
  * Section 3, Lemma 1 (`lemma:monotone_map`, lines 209–216): `lemma_monotone_map`.
  * Section 3, `opt:KL_multiple_constraint` (lines 218–226, 283–303, 374–393): `IsKlMinimizer`,
    `isKlMinimizer_expTilt`.
  * Section 3.3, Assumption 1 (lines 347–352): `IsConsistentConstraints`.

## Formalization Notes

* Definition 2 (line 183) writes `π_x = μ, π_y = ρ` for couplings in `Π(ρ, μ)`, whereas
  Definition 3 (line 194) and the rest of the paper treat `π_y` as the target marginal `μ`; the
  formalization uses the standard `TauCeti.IsCoupling π ρ μ` (`π.fst = ρ`, `π.snd = μ`).
* Lemma 1 (`lemma:monotone_map`, lines 209–216) requires the prior `ρ` to be atomless
  (`NullSingletonClass ρ`, stated explicitly in Proposition 2) and of finite quadratic cost, and
  yields `ρ`-a.e. monotonicity (counterexample when `ρ` has atoms in `Counterexamples.lean`).
* Eq. (6) (`opt:KL_multiple_constraint`, line 222) writes `KL(ρ ∥ μ)`, whereas the solutions
  derived in eqs. (7), (10)–(15) minimize `KL(μ ∥ ρ)` (`InformationTheory.klDiv μ ρ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_06830

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal BigOperators

universe u v

/-! ### 1. Expectation constraints and consistency -/

section Constraints

variable {X : Type u} [MeasurableSpace X] {ι : Type v}

/-- Expectation constraints: `μ` is a probability measure on `X` such that every `f k` is
`μ`-integrable with `∫ y, f k y ∂μ = fBar k`. -/
structure ExpectationConstrained (f : ι → X → ℝ) (fBar : ι → ℝ) (μ : Measure X) : Prop where
  /-- The target measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Each constraint observable is integrable against `μ`. -/
  integrable : ∀ k, Integrable (f k) μ
  /-- Each expected value equals the prescribed target `fBar k`. -/
  integral_eq : ∀ k, ∫ y, f k y ∂μ = fBar k

/-- Characterization of `ExpectationConstrained` by its defining conditions. -/
theorem expectationConstrained_iff {f : ι → X → ℝ} {fBar : ι → ℝ} {μ : Measure X} :
    ExpectationConstrained f fBar μ ↔
      IsProbabilityMeasure μ ∧ ∀ k, Integrable (f k) μ ∧ ∫ y, f k y ∂μ = fBar k :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, fun k ↦ ⟨h.integrable k, h.integral_eq k⟩⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

/-- Pushforward characterization of `ExpectationConstrained` along an `a.e.`-measurable map for
measurable constraint observables `f k`. -/
theorem expectationConstrained_map_iff {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    [IsProbabilityMeasure ρ] {T : Y → X} (hT : AEMeasurable T ρ)
    {f : ι → X → ℝ} (hf : ∀ k, Measurable (f k)) {fBar : ι → ℝ} :
    ExpectationConstrained f fBar (ρ.map T) ↔
      ∀ k, Integrable (fun x ↦ f k (T x)) ρ ∧ ∫ x, f k (T x) ∂ρ = fBar k := by
  have hprob : IsProbabilityMeasure (ρ.map T) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · intro h k
    have hfm : AEStronglyMeasurable (f k) (ρ.map T) := (hf k).aestronglyMeasurable
    have hi : Integrable (fun x ↦ f k (T x)) ρ :=
      (integrable_map_measure hfm hT).mp (h.integrable k)
    have heq : ∫ x, f k (T x) ∂ρ = fBar k := by
      rw [← integral_map hT hfm]
      exact h.integral_eq k
    exact ⟨hi, heq⟩
  · intro h
    refine ⟨hprob, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hfm : AEStronglyMeasurable (f k) (ρ.map T) := (hf k).aestronglyMeasurable
      exact (integrable_map_measure hfm hT).mpr (h k).1
    · rw [integral_map hT (hf k).aestronglyMeasurable]
      exact (h k).2

/-- Two `ρ`-almost everywhere equal maps induce the same constrained feasibility. -/
theorem expectationConstrained_map_congr {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {T S : Y → X} (hTS : T =ᵐ[ρ] S) (f : ι → X → ℝ) (fBar : ι → ℝ) :
    ExpectationConstrained f fBar (ρ.map T) ↔ ExpectationConstrained f fBar (ρ.map S) := by
  rw [Measure.map_congr hTS]

/-- Consistency of constraints: there exists at least one probability measure satisfying all
expectation constraints. -/
def IsConsistentConstraints (f : ι → X → ℝ) (fBar : ι → ℝ) : Prop :=
  ∃ μ : Measure X, ExpectationConstrained f fBar μ

/-- Equivalence unfolding `IsConsistentConstraints`. -/
theorem isConsistentConstraints_iff {f : ι → X → ℝ} {fBar : ι → ℝ} :
    IsConsistentConstraints f fBar ↔ ∃ μ : Measure X, ExpectationConstrained f fBar μ :=
  Iff.rfl

end Constraints

/-! ### 2. Constrained Monge and Kantorovich optimal transport -/

section Formulations

variable {X : Type u} [MeasurableSpace X] {ι : Type v}
  {c : X × X → ℝ≥0∞} {ρ μ : Measure X} {f : ι → X → ℝ} {fBar : ι → ℝ} {T S : X → X}

/-- Value of the constrained Monge optimal transport problem: the infimum of
`TauCeti.transportMapCost c ρ T` over all `ρ`-a.e. measurable maps `T : X → X` whose pushforward
`ρ.map T` satisfies `ExpectationConstrained f fBar`. -/
def constrainedMongeCost (c : X × X → ℝ≥0∞) (ρ : Measure X)
    (f : ι → X → ℝ) (fBar : ι → ℝ) : ℝ≥0∞ :=
  ⨅ (T : X → X) (_ : AEMeasurable T ρ) (_ : ExpectationConstrained f fBar (ρ.map T)),
    TauCeti.transportMapCost c ρ T

/-- Defining identity for `constrainedMongeCost`. -/
theorem constrainedMongeCost_def :
    constrainedMongeCost c ρ f fBar =
      ⨅ (T : X → X) (_ : AEMeasurable T ρ) (_ : ExpectationConstrained f fBar (ρ.map T)),
        TauCeti.transportMapCost c ρ T := by
  rfl

/-- Every feasible transport map bounds `constrainedMongeCost` from above. -/
theorem constrainedMongeCost_le_transportMapCost (hT : AEMeasurable T ρ)
    (hfeas : ExpectationConstrained f fBar (ρ.map T)) :
    constrainedMongeCost c ρ f fBar ≤ TauCeti.transportMapCost c ρ T := by
  rw [constrainedMongeCost_def]
  exact iInf₂_le_of_le T hT (iInf_le _ hfeas)

/-- `IsConstrainedMongeMinimizer c ρ f fBar T` asserts that `T` is `ρ`-a.e. measurable, its
pushforward satisfies the expectation constraints, and no feasible transport map has strictly lower
`TauCeti.transportMapCost`. -/
structure IsConstrainedMongeMinimizer (c : X × X → ℝ≥0∞) (ρ : Measure X)
    (f : ι → X → ℝ) (fBar : ι → ℝ) (T : X → X) : Prop where
  /-- The transport map is `ρ`-almost everywhere measurable. -/
  aemeasurable : AEMeasurable T ρ
  /-- The pushforward `ρ.map T` satisfies the expectation constraints. -/
  feasible : ExpectationConstrained f fBar (ρ.map T)
  /-- Optimality among all feasible transport maps. -/
  cost_le : ∀ S : X → X, AEMeasurable S ρ →
    ExpectationConstrained f fBar (ρ.map S) →
    TauCeti.transportMapCost c ρ T ≤ TauCeti.transportMapCost c ρ S

/-- Equivalence between `IsConstrainedMongeMinimizer` and attaining `constrainedMongeCost`. -/
theorem isConstrainedMongeMinimizer_iff :
    IsConstrainedMongeMinimizer c ρ f fBar T ↔
      AEMeasurable T ρ ∧ ExpectationConstrained f fBar (ρ.map T) ∧
        TauCeti.transportMapCost c ρ T = constrainedMongeCost c ρ f fBar := by
  constructor
  · intro h
    refine ⟨h.aemeasurable, h.feasible, le_antisymm ?_
      (constrainedMongeCost_le_transportMapCost h.aemeasurable h.feasible)⟩
    rw [constrainedMongeCost_def]
    exact le_iInf₂ fun S hS ↦ le_iInf fun hSf ↦ h.cost_le S hS hSf
  · rintro ⟨hT, hfeas, heq⟩
    exact ⟨hT, hfeas, fun S hS hSf ↦
      heq.le.trans (constrainedMongeCost_le_transportMapCost hS hSf)⟩

/-- Being a constrained Monge minimizer is invariant under `ρ`-a.e. equality. -/
theorem IsConstrainedMongeMinimizer.congr (h : IsConstrainedMongeMinimizer c ρ f fBar T)
    (hST : S =ᵐ[ρ] T) :
    IsConstrainedMongeMinimizer c ρ f fBar S where
  aemeasurable := h.aemeasurable.congr hST.symm
  feasible := (expectationConstrained_map_congr hST f fBar).mpr h.feasible
  cost_le S' hS' hS'f := by
    rw [TauCeti.transportMapCost_congr hST]
    exact h.cost_le S' hS' hS'f

/-- Positive finite scaling of the cost preserves constrained Monge minimizers. -/
theorem isConstrainedMongeMinimizer_const_mul_iff {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) :
    IsConstrainedMongeMinimizer (fun z ↦ a * c z) ρ f fBar T ↔
      IsConstrainedMongeMinimizer c ρ f fBar T := by
  have hmul : ∀ U : X → X,
      TauCeti.transportMapCost (fun z ↦ a * c z) ρ U =
        a * TauCeti.transportMapCost c ρ U := by
    intro U
    simp only [TauCeti.transportMapCost_def, lintegral_const_mul' _ _ ha]
  constructor <;> intro h <;> refine ⟨h.aemeasurable, h.feasible, fun S hS hSf ↦ ?_⟩
  · have hle := h.cost_le S hS hSf
    rw [hmul, hmul] at hle
    exact (ENNReal.mul_le_mul_iff_right ha0 ha).mp hle
  · rw [hmul, hmul]
    exact mul_le_mul_right (h.cost_le S hS hSf) a

/-- Value of the constrained Kantorovich optimal transport problem: the infimum of
`TauCeti.transportCost c ρ μ` over all feasible target measures `μ`. -/
def constrainedKantorovichCost (c : X × X → ℝ≥0∞) (ρ : Measure X)
    (f : ι → X → ℝ) (fBar : ι → ℝ) : ℝ≥0∞ :=
  ⨅ (μ : Measure X) (_ : ExpectationConstrained f fBar μ), TauCeti.transportCost c ρ μ

/-- Defining identity for `constrainedKantorovichCost`. -/
theorem constrainedKantorovichCost_def :
    constrainedKantorovichCost c ρ f fBar =
      ⨅ (μ : Measure X) (_ : ExpectationConstrained f fBar μ), TauCeti.transportCost c ρ μ := by
  rfl

/-- Every feasible target measure bounds `constrainedKantorovichCost` from above. -/
theorem constrainedKantorovichCost_le_transportCost
    (hfeas : ExpectationConstrained f fBar μ) :
    constrainedKantorovichCost c ρ f fBar ≤ TauCeti.transportCost c ρ μ := by
  rw [constrainedKantorovichCost_def]
  exact iInf₂_le μ hfeas

/-- `IsConstrainedKantorovichMinimizer c ρ f fBar μ` asserts that `μ` satisfies the expectation
constraints and minimizes `TauCeti.transportCost c ρ μ` among all feasible measures. -/
structure IsConstrainedKantorovichMinimizer (c : X × X → ℝ≥0∞) (ρ : Measure X)
    (f : ι → X → ℝ) (fBar : ι → ℝ) (μ : Measure X) : Prop where
  /-- The target measure satisfies the expectation constraints. -/
  feasible : ExpectationConstrained f fBar μ
  /-- Optimality among all feasible target measures. -/
  cost_le : ∀ ν : Measure X, ExpectationConstrained f fBar ν →
    TauCeti.transportCost c ρ μ ≤ TauCeti.transportCost c ρ ν

/-- Equivalence between `IsConstrainedKantorovichMinimizer` and attaining
`constrainedKantorovichCost`. -/
theorem isConstrainedKantorovichMinimizer_iff :
    IsConstrainedKantorovichMinimizer c ρ f fBar μ ↔
      ExpectationConstrained f fBar μ ∧
        TauCeti.transportCost c ρ μ = constrainedKantorovichCost c ρ f fBar := by
  constructor
  · intro h
    refine ⟨h.feasible, le_antisymm ?_ (constrainedKantorovichCost_le_transportCost h.feasible)⟩
    rw [constrainedKantorovichCost_def]
    exact le_iInf₂ fun ν hν ↦ h.cost_le ν hν
  · rintro ⟨hfeas, heq⟩
    exact ⟨hfeas, fun ν hν ↦ heq.le.trans (constrainedKantorovichCost_le_transportCost hν)⟩

/-- Positive finite scaling of the cost preserves constrained Kantorovich minimizers. -/
theorem isConstrainedKantorovichMinimizer_const_mul_iff {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) :
    IsConstrainedKantorovichMinimizer (fun z ↦ a * c z) ρ f fBar μ ↔
      IsConstrainedKantorovichMinimizer c ρ f fBar μ := by
  constructor <;> intro h <;> refine ⟨h.feasible, fun ν hν ↦ ?_⟩
  · have hle := h.cost_le ν hν
    rw [TauCeti.transportCost_const_mul ha0 ha, TauCeti.transportCost_const_mul ha0 ha] at hle
    exact (ENNReal.mul_le_mul_iff_right ha0 ha).mp hle
  · rw [TauCeti.transportCost_const_mul ha0 ha, TauCeti.transportCost_const_mul ha0 ha]
    exact mul_le_mul_right (h.cost_le ν hν) a

/-- Monge-to-Kantorovich relaxation for constrained optimal transport: the constrained Kantorovich
value never exceeds the constrained Monge value. -/
theorem constrainedKantorovichCost_le_constrainedMongeCost :
    constrainedKantorovichCost c ρ f fBar ≤ constrainedMongeCost c ρ f fBar := by
  rw [constrainedMongeCost_def]
  refine le_iInf₂ fun T hT ↦ le_iInf fun hfeas ↦ ?_
  have hlaw : HasLaw T (ρ.map T) ρ := ⟨hT, rfl⟩
  refine (constrainedKantorovichCost_le_transportCost hfeas).trans ?_
  rw [TauCeti.transportMapCost_def]
  exact TauCeti.transportCost_le_lintegral_of_hasLaw hlaw c

/-- Coupling lower-bound criterion: if `T` pushes `ρ` to a feasible target measure and attains the
Kantorovich-level lower bound across all couplings to feasible target measures, then `T` is a
constrained Monge minimizer and `ρ.map T` is a constrained Kantorovich minimizer. -/
theorem isConstrainedMinimizers_of_coupling_lower_bound
    (hT : AEMeasurable T ρ) (hfeas : ExpectationConstrained f fBar (ρ.map T))
    (hle : ∀ (ν : Measure X) (π : Measure (X × X)),
      ExpectationConstrained f fBar ν → TauCeti.IsCoupling π ρ ν →
      TauCeti.transportMapCost c ρ T ≤ ∫⁻ z, c z ∂π) :
    IsConstrainedMongeMinimizer c ρ f fBar T ∧
      IsConstrainedKantorovichMinimizer c ρ f fBar (ρ.map T) := by
  have hlaw : HasLaw T (ρ.map T) ρ := ⟨hT, rfl⟩
  have hK : TauCeti.transportMapCost c ρ T ≤ TauCeti.transportCost c ρ (ρ.map T) :=
    TauCeti.le_transportCost fun π hπ ↦ hle (ρ.map T) π hfeas hπ
  have hKeq : TauCeti.transportCost c ρ (ρ.map T) = TauCeti.transportMapCost c ρ T := by
    refine le_antisymm ?_ hK
    rw [TauCeti.transportMapCost_def]
    exact TauCeti.transportCost_le_lintegral_of_hasLaw hlaw c
  refine ⟨⟨hT, hfeas, fun S hS hSf ↦ ?_⟩, ⟨hfeas, fun ν hν ↦ ?_⟩⟩
  · have hSgp : TauCeti.IsCoupling (TauCeti.graphPlan S ρ) ρ (ρ.map S) :=
      TauCeti.isCoupling_graphPlan_map hS
    refine (hle (ρ.map S) (TauCeti.graphPlan S ρ) hSf hSgp).trans ?_
    rw [TauCeti.graphPlan_def, TauCeti.transportMapCost_def]
    exact lintegral_map_le c (TauCeti.aemeasurable_prodMk_self hS)
  · rw [hKeq]
    exact TauCeti.le_transportCost fun π hπ ↦ hle ν π hν hπ

end Formulations

/-! ### 3. Reduction to classical OT and Lemma 1 (monotonicity) -/

section Monotonicity

variable {X : Type*} [MeasurableSpace X] {ι : Type*}
  {c : X × X → ℝ≥0∞} {ρ : Measure X} {f : ι → X → ℝ} {fBar : ι → ℝ} {T : X → X}

/-- Any constrained Monge minimizer `T` solves the unconstrained Monge problem between `ρ` and
its own pushforward `μ = ρ.map T`, because every map `S` with `ρ.map S = ρ.map T` satisfies the
same expectation constraints. -/
theorem IsConstrainedMongeMinimizer.isMongeMinimizer
    (h : IsConstrainedMongeMinimizer c ρ f fBar T) :
    TauCeti.IsMongeMinimizer c ρ (ρ.map T) T := by
  refine (TauCeti.isMongeMinimizer_iff).2 ⟨⟨h.aemeasurable, rfl⟩, fun S hS ↦ ?_⟩
  have hSf : ExpectationConstrained f fBar (ρ.map S) := by
    rw [hS.map_eq]
    exact h.feasible
  exact h.cost_le S hS.aemeasurable hSf

/-- For an atomless finite source on a Polish-type space with continuous cost, a constrained Monge
minimizer is automatically a Kantorovich-optimal transport map
(`TauCeti.IsKantorovichOptimalTransportMap`) between `ρ` and `ρ.map T`. -/
theorem IsConstrainedMongeMinimizer.isKantorovichOptimalTransportMap
    [PseudoEMetricSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    (hc : Continuous c) (h : IsConstrainedMongeMinimizer c ρ f fBar T) :
    TauCeti.IsKantorovichOptimalTransportMap c ρ (ρ.map T) T := by
  refine (TauCeti.isKantorovichOptimalTransportMap_iff).2 ⟨h.isMongeMinimizer, ?_⟩
  exact TauCeti.mongeCost_eq_transportCost_of_continuous hc

/-- Let `ρ` be an atomless probability measure on `ℝ` and let `T` be a constrained Monge minimizer
for the squared-distance cost `|x - y|^2` with finite transport cost. Then `T` is monotone
nondecreasing `ρ`-almost everywhere: there exists a measurable set `S ⊆ ℝ` with `ρ Sᶜ = 0` such
that `MonotoneOn T S`. -/
theorem lemma_monotone_map {ι : Type*} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] {f : ι → ℝ → ℝ} {fBar : ι → ℝ} {T : ℝ → ℝ}
    (h : IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ f fBar T)
    (hfin : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ T ≠ ⊤) :
    ∃ S : Set ℝ, MeasurableSet S ∧ ρ Sᶜ = 0 ∧ MonotoneOn T S := by
  let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hc : Continuous c := ENNReal.continuous_rpow_const.comp continuous_edist
  have hK : TauCeti.IsKantorovichOptimalTransportMap c ρ (ρ.map T) T :=
    h.isKantorovichOptimalTransportMap hc
  have hgp : TauCeti.IsOptimalCoupling c (TauCeti.graphPlan T ρ) ρ (ρ.map T) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hK.toHasLaw
      hc.measurable.aemeasurable).1 hK
  have htc : TauCeti.transportCost c ρ (ρ.map T) ≠ ⊤ := by
    rw [← hK.transportMapCost_eq]
    exact hfin
  have hcyc : TauCeti.IsCyclicallyMonotone c (TauCeti.graphPlan T ρ).support :=
    hgp.isCyclicallyMonotone_support hc htc
  have hpair : ∀ x₁ x₂ y₁ y₂ : ℝ,
      (x₁, y₁) ∈ (TauCeti.graphPlan T ρ).support →
      (x₂, y₂) ∈ (TauCeti.graphPlan T ρ).support →
      x₁ < x₂ → y₁ ≤ y₂ := by
    intro x₁ x₂ y₁ y₂ h1 h2 hlt
    have hswap := hcyc.add_le_add_swap h1 h2
    have hreal : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 ≤ (x₁ - y₂) ^ 2 + (x₂ - y₁) ^ 2 := by
      have hed (a b : ℝ) : edist a b ^ (2 : ℝ) = ENNReal.ofReal ((a - b) ^ 2) := by
        rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
          sq_abs]
      simp only [c, hed] at hswap
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hswap
      exact hswap
    have hmul : 0 ≤ (x₂ - x₁) * (y₂ - y₁) := by nlinarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt))
  have hae : ∀ᵐ x ∂ρ, (x, T x) ∈ (TauCeti.graphPlan T ρ).support := by
    refine (TauCeti.ae_graphPlan_iff (P := fun z ↦ z ∈ (TauCeti.graphPlan T ρ).support)
      h.aemeasurable (Measure.isClosed_support.measurableSet)).1 ?_
    exact Measure.support_mem_ae
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Nᶜ, hNmeas.compl, by simpa using hNzero, fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 : (x₁, T x₁) ∈ (TauCeti.graphPlan T ρ).support :=
      by_contra fun hc1 ↦ hx₁ (hNsub hc1)
    have h2 : (x₂, T x₂) ∈ (TauCeti.graphPlan T ρ).support :=
      by_contra fun hc2 ↦ hx₂ (hNsub hc2)
    exact hpair x₁ x₂ (T x₁) (T x₂) h1 h2 hlt

/-- Half-squared-cost version of `lemma_monotone_map` for `c(x, y) = (x - y)^2 / 2`: any
constrained Monge minimizer for an atomless probability measure with finite cost is monotone
nondecreasing `ρ`-almost everywhere. -/
theorem lemma_monotone_map_half_sq {ι : Type*} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] {f : ι → ℝ → ℝ} {fBar : ι → ℝ} {T : ℝ → ℝ}
    (h : IsConstrainedMongeMinimizer
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)) ρ f fBar T)
    (hfin : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)) ρ T ≠ ⊤) :
    ∃ S : Set ℝ, MeasurableSet S ∧ ρ Sᶜ = 0 ∧ MonotoneOn T S := by
  have heq : (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2 / 2)) =
      fun z : ℝ × ℝ ↦ ((2 : ℝ≥0∞)⁻¹) * (edist z.1 z.2 ^ (2 : ℝ)) := by
    ext z
    rw [edist_dist, Real.dist_eq, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos two_pos]
    simp
  rw [heq] at h hfin
  have h2 : IsConstrainedMongeMinimizer (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ f fBar T :=
    (isConstrainedMongeMinimizer_const_mul_iff (a := (2 : ℝ≥0∞)⁻¹)
      (ENNReal.inv_ne_zero.mpr (by simp)) (by simp)).mp h
  have hfin2 : TauCeti.transportMapCost
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) ρ T ≠ ⊤ := by
    intro htop
    apply hfin
    simp only [TauCeti.transportMapCost_def] at htop ⊢
    rw [lintegral_const_mul' _ _ (by simp), htop, ENNReal.mul_top]
    exact ENNReal.inv_ne_zero.mpr (by simp)
  exact lemma_monotone_map h2 hfin2

end Monotonicity

/-! ### 4. Constrained Kullback–Leibler minimization (`opt:KL_multiple_constraint`) -/

section KLComparison

variable {X : Type u} [MeasurableSpace X] {ι : Type v}

private lemma integrable_finset_sum_aux {μ : Measure X} {g : ι → X → ℝ}
    (hg : ∀ k, Integrable (g k) μ) (s : Finset ι) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a).add ih

private lemma integrable_sum_of_integrable [Fintype ι] {μ : Measure X}
    {g : ι → X → ℝ} (hg : ∀ k, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k, g k x) μ :=
  integrable_finset_sum_aux hg Finset.univ

private lemma integral_sum_of_integrable [Fintype ι] {μ : Measure X}
    {g : ι → X → ℝ} (hg : ∀ k, Integrable (g k) μ) :
    ∫ x, ∑ k, g k x ∂μ = ∑ k, ∫ x, g k x ∂μ := by
  classical
  have hstep : ∀ s : Finset ι, ∫ x, ∑ k ∈ s, g k x ∂μ = ∑ k ∈ s, ∫ x, g k x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hg a) (integrable_finset_sum_aux hg s'), ih]
  exact hstep Finset.univ

/-- Minimality in the Kullback–Leibler constrained density estimation problem: `μ` satisfies the
expectation constraints and minimizes `InformationTheory.klDiv μ ρ` among all feasible
probability measures. -/
structure IsKlMinimizer (ρ : Measure X) (f : ι → X → ℝ) (fBar : ι → ℝ)
    (μ : Measure X) : Prop where
  /-- The measure satisfies the expectation constraints. -/
  feasible : ExpectationConstrained f fBar μ
  /-- Minimal relative entropy with respect to the prior `ρ`. -/
  kl_le : ∀ ν : Measure X, ExpectationConstrained f fBar ν → klDiv μ ρ ≤ klDiv ν ρ

/-- Gibbs / Donsker–Varadhan optimality of exponential tilting: if
`μ = ρ.tilted (fun x ↦ ∑ k, lam k * f k x)` (where `Measure.tilted` normalizes
`exp (∑ k, lam k * f k x)` by `Z = ∫ z, exp (∑ k, lam k * f k z) ∂ρ`) and satisfies
`ExpectationConstrained f fBar μ`, then `μ` minimizes `InformationTheory.klDiv · ρ` among all
probability measures satisfying the same expectation constraints. -/
theorem isKlMinimizer_expTilt [Fintype ι] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {f : ι → X → ℝ} (hf : ∀ k, Measurable (f k)) {fBar : ι → ℝ} {lam : ι → ℝ}
    (hexp : Integrable (fun x ↦ Real.exp (∑ k, lam k * f k x)) ρ)
    (hfeas : ExpectationConstrained f fBar (ρ.tilted (fun x ↦ ∑ k, lam k * f k x))) :
    IsKlMinimizer ρ f fBar (ρ.tilted (fun x ↦ ∑ k, lam k * f k x)) := by
  let g : X → ℝ := fun x ↦ ∑ k, lam k * f k x
  let μ := ρ.tilted g
  have hg_meas : Measurable g :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hf k)
  have hμ_prob : IsProbabilityMeasure μ := hfeas.isProbabilityMeasure
  have hg_int_μ : Integrable g μ :=
    integrable_sum_of_integrable fun k ↦ (hfeas.integrable k).const_mul (lam k)
  have hg_eq_μ : ∫ x, g x ∂μ = ∑ k, lam k * fBar k := by
    dsimp only [g]
    rw [integral_sum_of_integrable fun k ↦ (hfeas.integrable k).const_mul (lam k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hfeas.integral_eq k]
  have hμ_ac : μ ≪ ρ := withDensity_absolutelyContinuous _ _
  have hllr_μ : llr μ ρ =ᵐ[ρ] fun x ↦ g x - Real.log (∫ z, Real.exp (g z) ∂ρ) := by
    filter_upwards [llr_tilted_left Measure.AbsolutelyContinuous.rfl hexp hg_meas.aemeasurable,
      llr_self ρ] with x hx h0
    rw [hx, h0, Pi.zero_apply, add_zero]
  have hllr_μ_ae : llr μ ρ =ᵐ[μ] fun x ↦ g x - Real.log (∫ z, Real.exp (g z) ∂ρ) :=
    hμ_ac.ae_eq hllr_μ
  have hμ_int : Integrable (llr μ ρ) μ := by
    rw [integrable_congr hllr_μ_ae]
    exact hg_int_μ.sub (integrable_const _)
  have hμ_kl : klDiv μ ρ = ENNReal.ofReal
      ((∑ k, lam k * fBar k) - Real.log (∫ z, Real.exp (g z) ∂ρ)) := by
    rw [klDiv_of_ac_of_integrable hμ_ac hμ_int, integral_congr_ae hllr_μ_ae,
      integral_sub hg_int_μ (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hg_eq_μ, probReal_univ, add_sub_cancel_right]
  refine ⟨hfeas, fun ν hν ↦ ?_⟩
  by_cases hν_fin : klDiv ν ρ = ⊤
  · rw [hν_fin]; exact le_top
  have hν_ac : ν ≪ ρ := (klDiv_ne_top_iff.mp hν_fin).1
  have hν_int : Integrable (llr ν ρ) ν := (klDiv_ne_top_iff.mp hν_fin).2
  have hν_prob : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hg_int_ν : Integrable g ν :=
    integrable_sum_of_integrable fun k ↦ (hν.integrable k).const_mul (lam k)
  have hg_eq_ν : ∫ x, g x ∂ν = ∑ k, lam k * fBar k := by
    dsimp only [g]
    rw [integral_sum_of_integrable fun k ↦ (hν.integrable k).const_mul (lam k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hν.integral_eq k]
  have hν_ac_μ : ν ≪ μ := by
    refine hν_ac.trans ?_
    refine withDensity_absolutelyContinuous' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((Real.measurable_exp.comp hg_meas).div_const _).ennreal_ofReal.aemeasurable
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos (Real.exp_pos _) (integral_exp_pos hexp)
  have hν_int_μ : Integrable (llr ν μ) ν := integrable_llr_tilted_right hν_ac hg_int_ν hν_int hexp
  have hnonneg : 0 ≤ ∫ x, llr ν μ x ∂ν := by
    have h0 := integral_llr_add_sub_measure_univ_nonneg hν_ac_μ hν_int_μ
    simpa [probReal_univ] using h0
  have hdiff : ∫ x, llr ν μ x ∂ν =
      ∫ x, llr ν ρ x ∂ν - ((∑ k, lam k * fBar k) - Real.log (∫ z, Real.exp (g z) ∂ρ)) := by
    rw [integral_llr_tilted_right hν_ac hg_int_ν hexp hν_int, hg_eq_ν]
    ring
  rw [hμ_kl, klDiv_of_ac_of_integrable hν_ac hν_int, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end KLComparison

end Papers.arxiv_2601_06830
