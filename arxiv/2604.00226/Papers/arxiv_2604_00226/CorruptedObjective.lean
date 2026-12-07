module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Harbir Antil, Alonso J. Bustos, Sean P. Carney,
Benjamín Venegas, "Risk-averse optimization under distributional
uncertainty with Rockafellian relaxation", arXiv:2604.00226 (v2),
https://arxiv.org/abs/2604.00226. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.UncorruptedCoercivity
import Papers.arxiv_2604_00226.UncorruptedExistence
import TauCeti.Analysis.Normed.Module.DoubleDual

/-!
# Existence of Minimizers for the Smoothed-Corrupted Objective

This module establishes existence of minimizers for the `δ`-smoothed corrupted risk-averse
objective functional `φ_ε^δ` (`smoothedCorruptedObj`) from Section 4.1 of Antil, Bustos, Carney,
and Venegas (`arXiv:2604.00226v2`).

We identify `φ_ε^δ` with the `δ`-smoothed objective `smoothedObj` under the corrupted probability
measure `dℙ_ε = ρ_ε d(μ|_{S_set})` (`corruptedProbMeasure`), yielding Bochner integral
representations, weak sequential lower semicontinuity, norm coercivity, and existence of minimizers
on `Z_ad × ℝ`.

## Main declarations

* `Papers.«arxiv-2604.00226».corruptedProbMeasure`,
  `Papers.«arxiv-2604.00226».corruptedProbMeasure_def`,
  `Papers.«arxiv-2604.00226».isProbabilityMeasure_corruptedProbMeasure`,
  `Papers.«arxiv-2604.00226».measureChangeAssump_corruptedProbMeasure`,
  `Papers.«arxiv-2604.00226».weakSolutionMapAssump_comp_corruption`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedObj_eq_smoothedObj`.
* `Papers.«arxiv-2604.00226».smoothedCorruptedObj_eq_bochner`,
  `Papers.«arxiv-2604.00226».isWeakSeqLowerSemicontinuous_smoothedCorruptedObj`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedCorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».isNormCoerciveOn_smoothedCorruptedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».witness_exists_minimizer_smoothedCorruptedObj`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.6), eq. (4.7), and Proposition 4.1:
  `Papers.«arxiv-2604.00226».smoothedCorruptedObj_eq_bochner`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_coercive`,
  `Papers.«arxiv-2604.00226».witness_exists_minimizer_smoothedCorruptedObj`.

## Source notes

* In `arXiv:2604.00226v2`, Proposition 4.1 states that `φ_ε^δ`
  admits a minimizer on `Z_ad × ℝ` whenever `Z_ad` is bounded or `f₀` is coercive. When `Z_ad`
  is bounded, no lower bound on `g` is needed for `φ_ε^δ`
  (`Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_isBounded`); however, when
  `f₀` is coercive with unbounded `Z_ad`, the source omits a lower bound on `g`, which is supplied
  explicitly in `Papers.«arxiv-2604.00226».exists_minimizer_smoothedCorruptedObj_of_coercive`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Smoothed-corrupted objective functional and Proposition 4.1 -/

section SmoothedCorruptedObjective

/-- The corrupted probability measure `ℙ_ε = ρ_ε d(μ|_{S_set})` supported on `S_set`. -/
noncomputable def corruptedProbMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {q : ℝ≥0∞} (S_set : Set Ξ) (ρ_ε : Lp ℝ q μ) : Measure Ξ :=
  (μ.restrict S_set).withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ε ξ))

/-- Definitional formula for `corruptedProbMeasure`. -/
theorem corruptedProbMeasure_def {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) {q : ℝ≥0∞} (S_set : Set Ξ) (ρ_ε : Lp ℝ q μ) :
    corruptedProbMeasure μ S_set ρ_ε =
      (μ.restrict S_set).withDensity (fun ξ ↦ ENNReal.ofReal (ρ_ε ξ)) := by
  rfl

/-- Under `μ S_set < ⊤` and `ρ_ε ∈ probDensityLpSubSet μ q S_set`, `corruptedProbMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_corruptedProbMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) :
    IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  obtain ⟨hρ_nn, -, hρ_int⟩ := mem_probDensityLpSubSet_iff.mp hρ
  have hint : IntegrableOn ρ_ε S_set μ :=
    ((Lp.memLp ρ_ε).restrict S_set).integrable (Fact.out : 1 ≤ q)
  refine ⟨?_⟩
  rw [corruptedProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_ae hρ_nn), hρ_int,
    ENNReal.ofReal_one]

/-- When `μ S_set < ⊤`, `corruptedProbMeasure μ S_set ρ_ε` satisfies `MeasureChangeAssump` with
respect to `μ.restrict S_set`. -/
theorem measureChangeAssump_corruptedProbMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q : ℝ≥0∞} {S_set : Set Ξ} (hSfin : μ S_set < ⊤) (ρ_ε : Lp ℝ q μ) :
    MeasureChangeAssump (corruptedProbMeasure μ S_set ρ_ε) (μ.restrict S_set) where
  sigmaFinite := by
    have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
    infer_instance
  ac := withDensity_absolutelyContinuous (μ.restrict S_set) _

/-- Composing a solution map `s` satisfying `SolutionMapAssump` with a fixed measurable corruption
map `η_ε : Lp Ξ q' μ` yields `WeakSolutionMapAssump` under any measure `ℙ_ε`. -/
theorem weakSolutionMapAssump_comp_corruption {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    (ℙ_ε : Measure Ξ) {μ : Measure Ξ} {q' : ℝ≥0∞} {s : Ξ → Z → U} (hs : SolutionMapAssump s)
    (η_ε : Lp Ξ q' μ) :
    WeakSolutionMapAssump ℙ_ε (fun ξ z ↦ s (η_ε ξ) z) where
  measurable_fst z := (hs.measurable_fst z).comp (Lp.stronglyMeasurable η_ε).measurable
  ae_weak_tendsto hz := Eventually.of_forall fun _ ↦ hs.weak_tendsto tendsto_const_nhds hz

/-- Identification of `smoothedCorruptedObj` with `smoothedObj` under `corruptedProbMeasure` and
the composed solution map `(ξ, z) ↦ s (η_ε ξ) z`. -/
theorem smoothedCorruptedObj_eq_smoothedObj {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (q' : ℝ≥0∞)
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε =
      smoothedObj (corruptedProbMeasure μ S_set ρ_ε) (μ.restrict S_set) ζ δ κ f₀ g
        (fun ξ z ↦ s (η_ε ξ) z) := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  have hμ_ε := measureChangeAssump_corruptedProbMeasure hSfin ρ_ε
  obtain ⟨hρ_nn, -, -⟩ := mem_probDensityLpSubSet_iff.mp hρ
  ext p
  rw [smoothedCorruptedObj_def, smoothedObj_eq_probIntegral hμ_ε, controlObj_def]
  congr 3
  have hmeas_ρ : Measurable (fun ξ ↦ ENNReal.ofReal (ρ_ε ξ)) :=
    ENNReal.measurable_ofReal.comp (Lp.stronglyMeasurable ρ_ε).measurable
  have hwd := lintegral_withDensity_eq_lintegral_mul_non_measurable (μ.restrict S_set) hmeas_ρ
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (fun ξ ↦ ENNReal.ofReal (smoothPosPart ζ δ (reducedObj g (fun ξ z ↦ s (η_ε ξ) z) p.1 p.2 ξ)))
  refine (lintegral_congr_ae ?_).trans hwd.symm
  filter_upwards [ae_restrict_of_ae hρ_nn] with ξ hξ
  simp only [Pi.mul_apply, reducedObj_apply]
  rw [mul_comm, ENNReal.ofReal_mul hξ]

private lemma measurable_of_weakLsc_ereal {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {g : U → ℝ} (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal))) :
    Measurable g := by
  have hlsc : LowerSemicontinuous g := fun u y hy ↦ by
    filter_upwards [hg.lowerSemicontinuous u (y : EReal) (EReal.coe_lt_coe_iff.mpr hy)] with v hv
    exact EReal.coe_lt_coe_iff.mp hv
  exact hlsc.measurable

/-- Under `GrowthAssump g s` and Hölder-conjugate exponents `q, q'`, `smoothedCorruptedObj` agrees
with the Bochner integral over `S_set`. -/
theorem smoothedCorruptedObj_eq_bochner {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ] [NormedAddCommGroup Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ) (κ : ℝ)
    (f₀ : Z → EReal) {g : U → ℝ} {s : Ξ → Z → U}
    (hgrowth : GrowthAssump g s) (hs_meas : ∀ z : Z, Measurable (fun ξ ↦ s ξ z))
    (hg_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ] ρ_ε) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) :
    smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε p =
      f₀ p.1 + (p.2 : EReal) +
        (κ : EReal) *
          ((∫ ξ in S_set,
            smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ_ε ξ ∂μ : ℝ) : EReal) := by
  rw [smoothedCorruptedObj_def]
  have hmeas : Measurable (fun ξ ↦ g (s ξ p.1)) :=
    (measurable_of_weakLsc_ereal hg_lsc).comp (hs_meas p.1)
  have hInt := integrableOn_smoothPosPart_mul_density hSfin hζ hδ hgrowth p.1 p.2 hmeas η_ε ρ_ε
  have hae_nn : 0 ≤ᵐ[μ.restrict S_set]
      fun ξ ↦ smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ_ε ξ := by
    filter_upwards [ae_restrict_of_ae hρ_nn] with ξ hξ
    exact mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hae_nn, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hae_nn)]

/-- Norm coercivity of `smoothedCorruptedObj` on `Z_ad ×ˢ univ` when `f₀` is norm-coercive on
`Z_ad`, `g` is bounded below, `δ > 0`, and `1 < κ`. -/
theorem isNormCoerciveOn_smoothedCorruptedObj_of_coercive {Ξ Z U : Type*}
    [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} (s : Ξ → Z → U)
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    TauCeti.IsNormCoerciveOn
      (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε) (Z_ad ×ˢ univ) := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  rw [smoothedCorruptedObj_eq_smoothedObj q' hSfin ζ δ κ f₀ g s hρ η_ε]
  exact isNormCoerciveOn_smoothedObj_of_coercive
    (measureChangeAssump_corruptedProbMeasure hSfin ρ_ε) hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
    hf₀_proper hf₀_lsc hf₀_coerc hg_bdd

section WithBorel

variable {Ξ Z U : Type*} [NormedAddCommGroup Ξ] [MeasurableSpace Ξ] [BorelSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]

/-- Sequential weak lower semicontinuity of `smoothedCorruptedObj` on `Z × ℝ` for `δ > 0` and
`κ ≥ 0`. -/
theorem isWeakSeqLowerSemicontinuous_smoothedCorruptedObj
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε) := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  rw [smoothedCorruptedObj_eq_smoothedObj q' hSfin ζ δ κ f₀ g s hρ η_ε]
  exact isWeakSeqLowerSemicontinuous_smoothedObj
    (measureChangeAssump_corruptedProbMeasure hSfin ρ_ε) hζ hδ hκ
    (weakSolutionMapAssump_comp_corruption _ hs η_ε) hfg

/-- Norm coercivity of `smoothedCorruptedObj` on `Z_ad ×ˢ univ` when `Z_ad` is bounded, `δ > 0`,
and `1 < κ`, requiring no lower bound on `g`. -/
theorem isNormCoerciveOn_smoothedCorruptedObj_of_isBounded
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    TauCeti.IsNormCoerciveOn
      (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε) (Z_ad ×ˢ univ) := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  rw [smoothedCorruptedObj_eq_smoothedObj q' hSfin ζ δ κ f₀ g s hρ η_ε]
  exact isNormCoerciveOn_smoothedObj_of_isBounded
    (measureChangeAssump_corruptedProbMeasure hSfin ρ_ε) hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
    hZad_bdd (weakSolutionMapAssump_comp_corruption _ hs η_ε) hfg

/-- Existence of a minimizer for `smoothedCorruptedObj` on `Z_ad ×ˢ univ` when `Z_ad` is a
nonempty, closed, convex, bounded subset of a reflexive Banach space `Z`, `δ > 0`, and `1 < κ`. -/
theorem exists_minimizer_smoothedCorruptedObj_of_isBounded
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    ∃ pStar ∈ Z_ad ×ˢ univ,
      IsMinOn (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε) (Z_ad ×ˢ univ) pStar := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  rw [smoothedCorruptedObj_eq_smoothedObj q' hSfin ζ δ κ f₀ g s hρ η_ε]
  exact exists_minimizer_smoothedObj_of_isBounded
    (measureChangeAssump_corruptedProbMeasure hSfin ρ_ε) hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
    hZad_bdd (weakSolutionMapAssump_comp_corruption _ hs η_ε) hfg

/-- Existence of a minimizer for `smoothedCorruptedObj` on `Z_ad ×ˢ univ` when `f₀` is
norm-coercive on `Z_ad`, `g` is bounded below, `δ > 0`, and `1 < κ`. -/
theorem exists_minimizer_smoothedCorruptedObj_of_coercive
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 1 < κ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set) (η_ε : Lp Ξ q' μ) :
    ∃ pStar ∈ Z_ad ×ˢ univ,
      IsMinOn (smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ_ε η_ε) (Z_ad ×ˢ univ) pStar := by
  have : IsProbabilityMeasure (corruptedProbMeasure μ S_set ρ_ε) :=
    isProbabilityMeasure_corruptedProbMeasure hSfin hρ
  rw [smoothedCorruptedObj_eq_smoothedObj q' hSfin ζ δ κ f₀ g s hρ η_ε]
  exact exists_minimizer_smoothedObj_of_coercive
    (measureChangeAssump_corruptedProbMeasure hSfin ρ_ε) hζ hδ hκ hZ hZad_ne hZad_closed hZad_conv
    (weakSolutionMapAssump_comp_corruption _ hs η_ε) hfg hf₀_coerc hg_bdd

end WithBorel

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Proposition 4.1
(`exists_minimizer_smoothedCorruptedObj_of_isBounded` and
`exists_minimizer_smoothedCorruptedObj_of_coercive`) on the continuous probability space
`(ℝ, volume.restrict (Icc 0 1))` with `q = q' = 2`, `S_set = Icc 0 (1 / 2)`,
`Z_ad = Icc (-1) 1`, `f₀ z = z ^ 2`, `g u = u ^ 2`, `s ξ z = ξ + z`, `ρ_ε = 2 • 1_{[0, 1/2]}`,
`η_ε = id`, `ζ = chenMangasarianKernel`, `δ = 1`, and `κ = 2`, verifying
`ApproxSubspacesAssump`, `SolutionMapAssump`, `ObjectiveAssump`, `SmoothingKernelAssump`,
`ρ_ε ∈ probDensityLpSubSet μ 2 S_set`, and existence of a minimizer simultaneously. -/
theorem witness_exists_minimizer_smoothedCorruptedObj : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let S_set : Set ℝ := Icc (0 : ℝ) (1 / 2)
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    ∃ (ρ_ε : Lp ℝ 2 μ) (η_ε : Lp ℝ 2 μ),
      ApproxSubspacesAssump μ (fun _ ↦ univ) ∧
      SolutionMapAssump s ∧
      ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) ∧
      SmoothingKernelAssump chenMangasarianKernel ∧
      ρ_ε ∈ probDensityLpSubSet μ 2 S_set ∧
      (∃ pStar ∈ Z_ad ×ˢ univ,
        IsMinOn (smoothedCorruptedObj μ 2 2 S_set chenMangasarianKernel 1 2 f₀ g s ρ_ε η_ε)
          (Z_ad ×ˢ univ) pStar) ∧
      (∃ pStar ∈ (univ : Set ℝ) ×ˢ univ,
        IsMinOn (smoothedCorruptedObj μ 2 2 S_set chenMangasarianKernel 1 2 f₀ g s ρ_ε η_ε)
          ((univ : Set ℝ) ×ˢ univ) pStar)) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let S_set : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let f₀ : ℝ → EReal := fun z ↦ ((z ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  have hSfin : μ S_set < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_apply_le _ _)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hρ_mem : MemLp (S_set.indicator (fun _ : ℝ ↦ (2 : ℝ))) 2 μ :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 2 (Or.inr hSfin.ne)
  have hη_mem : MemLp (id : ℝ → ℝ) 2 μ := by
    have hbdd : ∀ᵐ ξ ∂μ, ‖(id : ℝ → ℝ) ξ‖ ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hξ.1]
      exact hξ.2
    exact MemLp.of_bound aestronglyMeasurable_id 1 hbdd
  let ρ_ε : Lp ℝ 2 μ := hρ_mem.toLp (S_set.indicator (fun _ : ℝ ↦ (2 : ℝ)))
  let η_ε : Lp ℝ 2 μ := hη_mem.toLp id
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] S_set.indicator (fun _ : ℝ ↦ (2 : ℝ)) :=
    MemLp.coeFn_toLp hρ_mem
  have hρ_nn : 0 ≤ᵐ[μ] ρ_ε := by
    filter_upwards [hρ_ae] with ξ hξ
    rw [hξ]
    exact indicator_nonneg (fun _ _ ↦ by norm_num) ξ
  have hρ_compl : (ρ_ε : ℝ → ℝ) =ᵐ[μ.restrict S_setᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae hρ_ae, ae_restrict_mem measurableSet_Icc.compl] with ξ hξ hnc
    rw [hξ, indicator_of_notMem hnc, Pi.zero_apply]
  have hρ_int : ∫ ξ in S_set, ρ_ε ξ ∂μ = 1 := by
    have hsub : S_set ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by norm_num)
    calc ∫ ξ in S_set, ρ_ε ξ ∂μ
        = ∫ ξ in S_set, S_set.indicator (fun _ : ℝ ↦ (2 : ℝ)) ξ ∂μ :=
          integral_congr_ae (ae_restrict_of_ae hρ_ae)
      _ = ∫ ξ in S_set, (2 : ℝ) ∂μ :=
          setIntegral_congr_fun measurableSet_Icc fun _ hξ ↦ indicator_of_mem hξ _
      _ = (μ S_set).toReal * 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = 1 := by
          rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
  have hρ_sub : ρ_ε ∈ probDensityLpSubSet μ 2 S_set :=
    mem_probDensityLpSubSet_iff.mpr ⟨hρ_nn, hρ_compl, hρ_int⟩
  have hApprox : ApproxSubspacesAssump μ (fun _ ↦ univ) :=
    { measurableSet := fun _ ↦ MeasurableSet.univ
      ae_tendsto_indicator := Eventually.of_forall fun _ ↦ by
        simp only [indicator_univ]
        exact tendsto_const_nhds }
  have hs : SolutionMapAssump s :=
    { measurable_fst := fun _ ↦ measurable_id.add measurable_const
      weak_tendsto := fun hξ hz ↦
        tendsto_toWeakSpace_real_iff.mpr (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hsq_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) := by
    refine TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦ ?_
    have hu_lim : Tendsto u atTop (𝓝 z) := tendsto_toWeakSpace_real_iff.mp hu
    have hcont : Continuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp (continuous_id.pow 2)
    exact ((hcont.tendsto z).comp hu_lim).liminf_eq.ge
  have hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)) :=
    { proper_f₀ := TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      weakLsc_f₀ := hsq_wlsc
      weakLsc_g := hsq_wlsc }
  have hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ univ := by
    rw [TauCeti.isNormCoerciveOn_iff]
    intro t
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Real.sqrt (max t 0))).subset
      fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hle : z ^ 2 ≤ max t 0 := (EReal.coe_le_coe_iff.mp hz.2).trans (le_max_left t 0)
    have habs_sq : |z| ^ 2 ≤ Real.sqrt (max t 0) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (le_max_right t 0)]
      exact hle
    nlinarith [abs_nonneg z, Real.sqrt_nonneg (max t 0)]
  have hg_bdd : ∃ c : ℝ, ∀ u : ℝ, c ≤ g u := ⟨0, fun u ↦ sq_nonneg u⟩
  have hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hZb_ne : Z_ad.Nonempty := ⟨0, by norm_num [Z_ad]⟩
  have hκ : (1 : ℝ) < 2 := by norm_num
  exact ⟨ρ_ε, η_ε, hApprox, hs, hfg, smoothingKernelAssump_chenMangasarian, hρ_sub,
    exists_minimizer_smoothedCorruptedObj_of_isBounded hSfin smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ hZb_ne isClosed_Icc (convex_Icc (-1) 1) (Metric.isBounded_Icc (-1) 1)
      hs hfg hρ_sub η_ε,
    exists_minimizer_smoothedCorruptedObj_of_coercive hSfin smoothingKernelAssump_chenMangasarian
      zero_lt_one hκ hZ univ_nonempty isClosed_univ convex_univ hs hfg hf₀_coerc hg_bdd hρ_sub
      η_ε⟩

end SmoothedCorruptedObjective

end Papers.arxiv_2604_00226
