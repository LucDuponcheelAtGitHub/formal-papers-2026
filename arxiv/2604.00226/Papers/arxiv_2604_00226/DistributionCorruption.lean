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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.UncorruptedObjectives
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.CorruptedOptimality
import Papers.arxiv_2604_00226.CorruptedPullback

/-!
# Section 5.2: Corruption to Continuous Probability Distribution

This module formalizes the formulation, existence theorem (Theorem 5.1), and first-order
optimality conditions (Assumption 5.2 and Theorem 5.2) for distribution-only corruptions in
Section 5.2 of Antil, Bustos, Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`).
Weak-strong `Γ`-convergence (Theorem 5.3) is formalized in `DistributionCorruptionGamma`, and
the bounded-`Z_ad` unbounded-`g` counterexample for Theorem 5.1 is in
`DistributionCorruptionCounterexample`.

## Main declarations

* `Papers.«arxiv-2604.00226».smoothedDistCorruptedObj`,
  `Papers.«arxiv-2604.00226».smoothedDistCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».smoothedDistCorruptedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedDistRockafellian`,
  `Papers.«arxiv-2604.00226».smoothedDistRockafellianOn`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedDistCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».integrableOn_smoothPosPart_mul_dist`.
* `Papers.«arxiv-2604.00226».distIntegralPullback`,
  `Papers.«arxiv-2604.00226».distRockafellianPullback`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedDistCorruptedRockafellian_of_reflexive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedDistCorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedDistCorruptedRockafellian_of_coercive`.
* `Papers.«arxiv-2604.00226».DistDiffAssump`,
  `Papers.«arxiv-2604.00226».fderivDistStateZ`,
  `Papers.«arxiv-2604.00226».optimality_dist_z`,
  `Papers.«arxiv-2604.00226».optimality_dist_gamma`,
  `Papers.«arxiv-2604.00226».optimality_dist_t`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedDistCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedDistCorruptedRockafellian_paperDomains`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedDistCorruptedRockafellian_paperP`,
  `Papers.«arxiv-2604.00226».distDiffAssump_of_clm`,
  `Papers.«arxiv-2604.00226».witness_distributionCorruption`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.2: eq. (5.3), Assumption 5.1 (matching `WeakSolutionMapAssump`),
  Theorem 5.1, Assumption 5.2, and Theorem 5.2.

## Source notes

* In `arXiv:2604.00226v2`, Section 5.2 Theorem 5.1 (`Preprint.tex`, lines 1766, 1783–1788) inherits
  three omissions from Section 4: (i) `P` (`probDensitySet`) is neither norm-closed in `L^q` nor
  supported on `S_set`, so existence uses `probDensityLpSubSet`; (ii) weak lsc and norm coercivity
  of `H_T` are required on the pulled-back direct-sum space rather than only in `L^q`; and
  (iii) when `g ∘ s` is unbounded below, even with bounded `Z_ad = {0}`, `id ∈ L²(μ)`,
  `GrowthAssump g s`, compact `ιW`, and a coercive direct-sum penalty `H_T` satisfying
  `PenaltyAssump`, `smoothedDistCorruptedRockafellian` can fail to admit a minimizer
  (`DistributionCorruptionCounterexample.not_exists_minimizer_dist_bounded_Z_unbounded_g`), so
  Theorem 5.1 requires a uniform lower bound `∃ c, ∀ ξ ∈ S_set, ∀ z ∈ Z_ad, c ≤ g (s ξ z)`.
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Smoothed distribution-corrupted objective and Rockafellian functionals -/

section DistributionCorruptedDefs

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]

/-- The smoothed distribution-corrupted objective functional `φ_ε^δ(z, γ)` (Section 5.2):
`f₀(z) + γ + κ ∫_{S_set} (g(s(ξ, z)) - γ)_{+, δ} ρ_ε(ξ) dμ(ξ)`. -/
noncomputable def smoothedDistCorruptedObj (μ : Measure Ξ) (q : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (p : Z × ℝ) : EReal :=
  controlObj f₀ p +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1) - p.2) * ρ_ε ξ) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional formula for `smoothedDistCorruptedObj`. -/
theorem smoothedDistCorruptedObj_def (μ : Measure Ξ) (q : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (p : Z × ℝ) :
    smoothedDistCorruptedObj μ q S_set ζ δ κ f₀ g s ρ_ε p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1) - p.2) * ρ_ε ξ) ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- The smoothed distribution-corrupted Rockafellian `Φ_ε^δ : (Z × ℝ) × L^q(Ξ) → EReal`
(eq. (5.3)). -/
noncomputable def smoothedDistCorruptedRockafellian (μ : Measure Ξ) (q : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (D_t : Set (Lp ℝ q μ))
    (p : (Z × ℝ) × Lp ℝ q μ) : EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + p.2) ξ)) ∂μ :
        ℝ≥0∞) : EReal) +
    ((θ * H_T p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_t p.2

/-- Definitional formula for `smoothedDistCorruptedRockafellian`. -/
theorem smoothedDistCorruptedRockafellian_def (μ : Measure Ξ) (q : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (D_t : Set (Lp ℝ q μ))
    (p : (Z × ℝ) × Lp ℝ q μ) :
    smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + p.2) ξ)) ∂μ :
            ℝ≥0∞) : EReal) +
        ((θ * H_T p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_t p.2 := by
  rfl

/-- When `0 ∈ D_t` and `H_T 0 = 0`, `smoothedDistCorruptedRockafellian` is a Rockafellian for
`smoothedDistCorruptedObj` anchored at `0`. -/
theorem isRockafellian_smoothedDistCorruptedRockafellian {μ : Measure Ξ} {q : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ_ε : Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} {D_t : Set (Lp ℝ q μ)}
    (h0t : (0 : Lp ℝ q μ) ∈ D_t) (hH0 : H_T 0 = 0) :
    IsRockafellian (smoothedDistCorruptedObj μ q S_set ζ δ κ f₀ g s ρ_ε)
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t) 0 := by
  rw [isRockafellian_iff]
  intro p
  rw [smoothedDistCorruptedRockafellian_def, smoothedDistCorruptedObj_def, controlObj_def,
    add_zero, hH0, mul_zero, EReal.coe_zero, add_zero, TauCeti.erealIndicator_of_mem h0t, add_zero]

/-- If `t ∉ D_t`, `f₀` is proper, and `0 ≤ κ`, then `smoothedDistCorruptedRockafellian` evaluates
to `⊤`. -/
theorem smoothedDistCorruptedRockafellian_eq_top_of_notMem {μ : Measure Ξ} {q : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (D_t : Set (Lp ℝ q μ))
    (p : (Z × ℝ) × Lp ℝ q μ) (hp : p.2 ∉ D_t) :
    smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p = ⊤ := by
  rw [smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_notMem hp]
  have h1 : f₀ p.1.1 + (p.1.2 : EReal) +
      (κ : EReal) *
        ((∫⁻ ξ in S_set,
          ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + p.2) ξ)) ∂μ :
          ℝ≥0∞) : EReal) +
      ((θ * H_T p.2 : ℝ) : EReal) ≠ ⊥ :=
    ereal_add_ne_bot_gamma
      (ereal_ne_bot_add_nonneg
        (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hf₀).1 p.1.1) (EReal.coe_ne_bot p.1.2))
        (mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _)))
      (EReal.coe_ne_bot _)
  exact EReal.add_top_of_ne_bot h1

/-- Admissible-domain variant `Φ_ε^δ` restricted to `Z_ad` for weak-strong `Γ`-convergence in the
distribution-only corruption setting. -/
noncomputable def smoothedDistCorruptedRockafellianOn (Z_ad : Set Z) (μ : Measure Ξ) (q : ℝ≥0∞)
    (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (D_t : Set (Lp ℝ q μ))
    (p : (Z × ℝ) × Lp ℝ q μ) : EReal := by
  classical
  exact if p.1.1 ∈ Z_ad then
    smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p
  else ⊤

/-- Evaluation of `smoothedDistCorruptedRockafellianOn` inside `Z_ad`. -/
theorem smoothedDistCorruptedRockafellianOn_of_mem {Z_ad : Set Z} {μ : Measure Ξ} {q : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ_ε : Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} {D_t : Set (Lp ℝ q μ)}
    {p : (Z × ℝ) × Lp ℝ q μ} (hp : p.1.1 ∈ Z_ad) :
    smoothedDistCorruptedRockafellianOn Z_ad μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p =
      smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p := by
  classical simp [smoothedDistCorruptedRockafellianOn, hp]

/-- Evaluation of `smoothedDistCorruptedRockafellianOn` outside `Z_ad`. -/
theorem smoothedDistCorruptedRockafellianOn_of_notMem {Z_ad : Set Z} {μ : Measure Ξ} {q : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ_ε : Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} {D_t : Set (Lp ℝ q μ)}
    {p : (Z × ℝ) × Lp ℝ q μ} (hp : p.1.1 ∉ Z_ad) :
    smoothedDistCorruptedRockafellianOn Z_ad μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T D_t p = ⊤ := by
  classical simp [smoothedDistCorruptedRockafellianOn, hp]

/-- The uncorrupted smoothed Rockafellian `Φ^δ` on `(Z × ℝ) × Lp ℝ q μ` for Section 5.2, agreeing
with `smoothedObj ℙ μ ζ δ κ f₀ g s p.1` when `p.2 = 0` and taking `⊤` otherwise. -/
noncomputable def smoothedDistRockafellian (ℙ μ : Measure Ξ) (q : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : (Z × ℝ) × Lp ℝ q μ) : EReal := by
  classical
  exact if p.2 = 0 then smoothedObj ℙ μ ζ δ κ f₀ g s p.1 else ⊤

/-- Evaluation of `smoothedDistRockafellian` at `0`. -/
@[simp, grind =]
theorem smoothedDistRockafellian_zero (ℙ μ : Measure Ξ) (q : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    smoothedDistRockafellian ℙ μ q ζ δ κ f₀ g s (p, 0) = smoothedObj ℙ μ ζ δ κ f₀ g s p := by
  classical simp [smoothedDistRockafellian]

/-- Evaluation of `smoothedDistRockafellian` away from `0`. -/
@[simp, grind =]
theorem smoothedDistRockafellian_of_ne (ℙ μ : Measure Ξ) (q : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) {t : Lp ℝ q μ} (ht : t ≠ 0) :
    smoothedDistRockafellian ℙ μ q ζ δ κ f₀ g s (p, t) = ⊤ := by
  classical simp [smoothedDistRockafellian, ht]

/-- Admissible-domain variant `Φ^δ` restricted to `Z_ad` on `(Z × ℝ) × Lp ℝ q μ`. -/
noncomputable def smoothedDistRockafellianOn (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q : ℝ≥0∞)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × Lp ℝ q μ) : EReal := by
  classical
  exact if p.1.1 ∈ Z_ad then smoothedDistRockafellian ℙ μ q ζ δ κ f₀ g s p else ⊤

/-- Evaluation of `smoothedDistRockafellianOn` inside `Z_ad`. -/
theorem smoothedDistRockafellianOn_of_mem {Z_ad : Set Z} {ℙ μ : Measure Ξ} {q : ℝ≥0∞}
    {ζ : ℝ → ℝ} {δ κ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {p : (Z × ℝ) × Lp ℝ q μ} (hp : p.1.1 ∈ Z_ad) :
    smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s p =
      smoothedDistRockafellian ℙ μ q ζ δ κ f₀ g s p := by
  classical simp [smoothedDistRockafellianOn, hp]

/-- Evaluation of `smoothedDistRockafellianOn` outside `Z_ad`. -/
theorem smoothedDistRockafellianOn_of_notMem {Z_ad : Set Z} {ℙ μ : Measure Ξ} {q : ℝ≥0∞}
    {ζ : ℝ → ℝ} {δ κ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {p : (Z × ℝ) × Lp ℝ q μ} (hp : p.1.1 ∉ Z_ad) :
    smoothedDistRockafellianOn Z_ad ℙ μ q ζ δ κ f₀ g s p = ⊤ := by
  classical simp [smoothedDistRockafellianOn, hp]

/-- Under `GrowthAssump g s` and `SmoothingKernelAssump ζ`, on a finite-measure set `S_set` with
`id ∈ L^{q'}(μ.restrict S_set)`, the distribution-only smoothed integrand is integrable on `S_set`
when `ρt ∈ L^q(μ)`. -/
theorem integrableOn_smoothPosPart_mul_dist [NormedAddCommGroup Ξ]
    [BorelSpace Ξ] [NormedAddCommGroup Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} {s : Ξ → Z → U} (hgrowth : GrowthAssump g s)
    (z : Z) (γ : ℝ) (hmeas : Measurable (fun ξ ↦ g (s ξ z)))
    (idT : Lp Ξ q' μ) (hidT : (idT : Ξ → Ξ) =ᵐ[μ.restrict S_set] id) (ρt : Lp ℝ q μ) :
    IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s ξ z) - γ) * ρt ξ) S_set μ := by
  have hint := integrableOn_smoothPosPart_mul_density hSfin hζ hδ hgrowth z γ hmeas idT ρt
  refine hint.congr_fun_ae ?_
  filter_upwards [hidT] with ξ hξ
  rw [hξ, id_eq]

end DistributionCorruptedDefs

/-! ### Theorem 5.1: Existence of minimizers under `WeakSolutionMapAssump` -/

section DistributionExistence

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]

/-- Pullback of the Lebesgue integral term in `smoothedDistCorruptedRockafellian` along a
continuous linear embedding `emb₁ : P₁ →L[ℝ] Lp ℝ q μ`. -/
noncomputable def distIntegralPullback {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U) (ρ_ε : Lp ℝ q μ)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (p : (Z × ℝ) × P₁) : EReal :=
  ((∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + emb₁ p.2) ξ)) ∂μ : ℝ≥0∞) : EReal)

/-- Pullback of `smoothedDistCorruptedRockafellian` along `emb₁ : P₁ →L[ℝ] Lp ℝ q μ`, excluding
indicator terms. -/
noncomputable def distRockafellianPullback {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) (p : (Z × ℝ) × P₁) :
    EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) * distIntegralPullback S_set ζ δ g s ρ_ε emb₁ p +
    ((θ * H_T (emb₁ p.2) : ℝ) : EReal)

/-- Sequential weak lower semicontinuity of `distIntegralPullback` on the admissible domain using
only `WeakSolutionMapAssump μ s` (Assumption 5.1) and a.e. subsequence extraction `hsub₁` on
`S_set`. -/
theorem isWeakSeqLowerSemicontinuousOn_distIntegralPullback
    {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (S_set : Set Ξ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    (Z_ad : Set Z) {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s)
    (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    (ρ_ε : Lp ℝ q μ) (emb₁ : P₁ →L[ℝ] Lp ℝ q μ)
    (hsub₁ : ∀ {v : ℕ → P₁} {x : P₁},
      Tendsto (fun n ↦ toWeakSpace ℝ P₁ (v n)) atTop (𝓝 (toWeakSpace ℝ P₁ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (ρ_ε + emb₁ (v (φ k))) ξ) atTop (𝓝 ((ρ_ε + emb₁ x) ξ))) :
    TauCeti.IsWeakSeqLowerSemicontinuousOn
      (distIntegralPullback S_set ζ δ g s ρ_ε emb₁)
      ((Z_ad ×ˢ univ) ×ˢ {w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set}) := by
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hg
  have hsm_meas : Measurable (smoothPosPart ζ δ) :=
    (lipschitzWith_one_smoothPosPart hζ hδ).continuous.measurable
  rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
  intro p hp u hu hlim
  set F := distIntegralPullback S_set ζ δ g s ρ_ε emb₁
  set L : EReal := liminf (fun n ↦ F (u n)) atTop
  by_cases hL_top : L = ⊤
  · rw [hL_top]; exact le_top
  have hL_nn : 0 ≤ L :=
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ EReal.coe_ennreal_nonneg _)
  lift L to ℝ using ⟨hL_top, ne_of_gt ((EReal.bot_lt_coe 0).trans_le hL_nn)⟩ with r hr
  have hfreq : ∀ m : ℕ, ∃ᶠ n in atTop, F (u n) < ((r + 1 / ((m : ℝ) + 1) : ℝ) : EReal) :=
    fun m ↦ frequently_lt_of_liminf_lt (by isBoundedDefault)
      (hr.symm.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r (by positivity))))
  obtain ⟨σ, hσ, hσ_lt⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨hzγ_lim, hw_lim⟩ := tendsto_toWeakSpace_prod_iff.mp hlim
  obtain ⟨hz_lim, hγ_weak⟩ := tendsto_toWeakSpace_prod_iff.mp hzγ_lim
  have hγ_lim : Tendsto (fun n ↦ (u n).1.2) atTop (𝓝 p.1.2) :=
    tendsto_toWeakSpace_real_iff.mp hγ_weak
  obtain ⟨φ, hφ, hae_ρ⟩ := hsub₁ (hw_lim.comp hσ.tendsto_atTop)
  let τ : ℕ → ℕ := fun k ↦ σ (φ k)
  have hτ : StrictMono τ := hσ.comp hφ
  have hae_s : ∀ᵐ ξ ∂(μ.restrict S_set),
      Tendsto (fun k ↦ toWeakSpace ℝ U (s ξ (u (τ k)).1.1)) atTop
        (𝓝 (toWeakSpace ℝ U (s ξ p.1.1))) :=
    ae_restrict_of_ae (hs.ae_weak_tendsto (hz_lim.comp hτ.tendsto_atTop))
  have hae_nn_seq : ∀ᵐ ξ ∂(μ.restrict S_set), ∀ k : ℕ, 0 ≤ (ρ_ε + emb₁ (u (τ k)).2) ξ :=
    ae_all_iff.mpr fun k ↦ ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp (hu (τ k)).2).1
  have hae_pointwise : ∀ᵐ ξ ∂(μ.restrict S_set),
      ENNReal.ofReal (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + emb₁ p.2) ξ)) ≤
      liminf (fun k ↦ ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ξ (u (τ k)).1.1) - (u (τ k)).1.2) *
          ((ρ_ε + emb₁ (u (τ k)).2) ξ))) atTop := by
    filter_upwards [hae_ρ, hae_s, hae_nn_seq,
      ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp hp.2).1] with ξ hρ_ξ hs_ξ hnn_k hnn_0
    have hg_lim := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hg hs_ξ
    have hneg_γ : liminf (fun k ↦ (-(u (τ k)).1.2 : EReal)) atTop = (-p.1.2 : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-p.1.2)).comp
        (hγ_lim.comp hτ.tendsto_atTop).neg).liminf_eq
    have hsub_lim : ((g (s ξ p.1.1) - p.1.2 : ℝ) : EReal) ≤
        liminf (fun k ↦ ((g (s ξ (u (τ k)).1.1) - (u (τ k)).1.2 : ℝ) : EReal)) atTop := by
      have hadd : (g (s ξ p.1.1) : EReal) + (-p.1.2 : EReal) ≤
          liminf (fun k ↦ (g (s ξ (u (τ k)).1.1) : EReal) + (-(u (τ k)).1.2 : EReal)) atTop :=
        (add_le_add hg_lim hneg_γ.ge).trans EReal.le_liminf_add
      simpa only [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hadd
    exact ofReal_mul_le_liminf_ofReal (smoothPosPart_nonneg hζ hδ _)
      (fun _ ↦ smoothPosPart_nonneg hζ hδ _) hnn_0 hnn_k
      (smoothPosPart_le_liminf_of_le_liminf hζ hδ hsub_lim) hρ_ξ
  have hmeas_k : ∀ k : ℕ, Measurable (fun ξ ↦ ENNReal.ofReal
      (smoothPosPart ζ δ (g (s ξ (u (τ k)).1.1) - (u (τ k)).1.2) *
        ((ρ_ε + emb₁ (u (τ k)).2) ξ))) := fun k ↦ ENNReal.measurable_ofReal.comp
    ((hsm_meas.comp ((hg_meas.comp (hs.measurable_fst _)).sub measurable_const)).mul
      (Lp.stronglyMeasurable _).measurable)
  have hfatou : F p ≤ liminf (fun k ↦ F (u (τ k))) atTop := by
    dsimp only [F, distIntegralPullback]
    rw [← coe_ennreal_liminf_eq_gamma]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      ((lintegral_mono_ae hae_pointwise).trans (lintegral_liminf_le hmeas_k))
  have hupper_tendsto :
      Tendsto (fun k ↦ ((r + 1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
    (continuous_coe_real_ereal.tendsto r).comp (by
      have h := (tendsto_const_nhds (x := r)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rwa [add_zero] at h)
  exact hfatou.trans ((liminf_le_liminf
    (Eventually.of_forall fun k ↦ (hσ_lt (φ k)).le)).trans_eq hupper_tendsto.liminf_eq)

/-- Norm coercivity of `distRockafellianPullback` on the admissible domain when `Z_ad` is bounded
or `f₀` is norm-coercive on `Z_ad`, `g (s ξ z)` is uniformly bounded below on `S_set × Z_ad`,
`δ > 0`, `1 < κ`, `0 < θ`, and `H_T ∘ emb₁` is nonnegative and norm-coercive on `P₁`. -/
theorem isNormCoerciveOn_distRockafellianPullback
    {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} (s : Ξ → Z → U)
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ ξ ∈ S_set, ∀ z ∈ Z_ad, c ≤ g (s ξ z))
    (ρ_ε : Lp ℝ q μ) (emb₁ : P₁ →L[ℝ] Lp ℝ q μ) {H_T : Lp ℝ q μ → ℝ}
    (hH_nn : ∀ w : P₁, 0 ≤ H_T (emb₁ w))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₁ ↦ (H_T (emb₁ w) : EReal))) :
    TauCeti.IsNormCoerciveOn
      (distRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε H_T emb₁)
      ((Z_ad ×ˢ univ) ×ˢ {w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set}) := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  obtain ⟨c, hc⟩ := hg_bdd
  set C_δ : ℝ := δ * smoothingLowerConst ζ
  have hsm_lb : ∀ x : ℝ, x - C_δ ≤ smoothPosPart ζ δ x := fun x ↦ by
    have hlo := (smoothPosPart_sub_posPart_bounds hζ hδ x).1
    linarith [le_max_right (0 : ℝ) x]
  have hf₀_ne_bot := TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hZad_ne
    (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
    (hf₀_lsc.isWeakSeqLowerSemicontinuousOn Z_ad) hZ_coerc
    fun z _ ↦ (TauCeti.isProper_iff.mp hf₀_proper).1 z
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot hf₀_ne_bot
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  set r₀ : ℝ := min 0 (κ * (c - C_δ))
  have hZ_sub_bdd : IsBounded {z ∈ Z_ad | f₀ z ≤ ((t - r₀ : ℝ) : EReal)} := by
    rcases hZ_coerc with hB | hC
    · exact hB.subset fun _ hz ↦ hz.1
    · exact TauCeti.isNormCoerciveOn_iff.mp hC (t - r₀)
  set M_γ : ℝ := max (|t - m₀|) (|(t - m₀ - κ * (c - C_δ)) / (κ - 1)|)
  have hW_bdd := TauCeti.isNormCoercive_iff.mp hH_coerc ((t - m₀ - r₀) / θ)
  refine ((hZ_sub_bdd.prod (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M_γ))).prod
    hW_bdd).subset fun p ⟨hpC, hp_le⟩ ↦ ?_
  set I : ℝ≥0∞ := ∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ξ p.1.1) - p.1.2) * ((ρ_ε + emb₁ p.2) ξ)) ∂μ
  set Hval : ℝ := H_T (emb₁ p.2)
  have hHval_nn : 0 ≤ Hval := hH_nn p.2
  have hbound : f₀ p.1.1 + (p.1.2 : EReal) + (κ : EReal) * (I : EReal) +
      ((θ * Hval : ℝ) : EReal) ≤ (t : EReal) := hp_le
  have hf_ne_bot : f₀ p.1.1 ≠ ⊥ := (TauCeti.isProper_iff.mp hf₀_proper).1 p.1.1
  have hI_ne_top : I ≠ ⊤ := fun hItop ↦ by
    rw [hItop, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hκ_pos,
      EReal.add_top_of_ne_bot (ereal_add_ne_bot_gamma hf_ne_bot (EReal.coe_ne_bot p.1.2)),
      EReal.top_add_coe] at hbound
    exact not_le_of_gt (EReal.coe_lt_top t) hbound
  have hI_coe : (I : EReal) = (I.toReal : EReal) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hI_ne_top, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg]
  have hf_ne_top : f₀ p.1.1 ≠ ⊤ := fun hftop ↦ by
    rw [hftop, hI_coe, ← EReal.coe_mul,
      EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe] at hbound
    exact not_le_of_gt (EReal.coe_lt_top t) hbound
  lift f₀ p.1.1 to ℝ using ⟨hf_ne_top, hf_ne_bot⟩ with fz hfz
  rw [hI_coe, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
  have hm₀_fz : m₀ ≤ fz := EReal.coe_le_coe_iff.mp (hfz ▸ hm₀ p.1.1 hpC.1.1)
  obtain ⟨hρt_nn, -, hρt_int1⟩ := mem_probDensityLpSubSet_iff.mp hpC.2
  have hρt_lintegral : ∫⁻ ξ in S_set, ENNReal.ofReal ((ρ_ε + emb₁ p.2) ξ) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp _).restrict S_set).integrable (Fact.out : 1 ≤ q)) (ae_restrict_of_ae hρt_nn),
      hρt_int1, ENNReal.ofReal_one]
  have hI_ge_ofReal : ENNReal.ofReal (c - C_δ - p.1.2) ≤ I := by
    rcases le_or_gt (c - C_δ - p.1.2) 0 with hnp | hpos
    · rw [ENNReal.ofReal_of_nonpos hnp]; exact bot_le
    · rw [← mul_one (ENNReal.ofReal (c - C_δ - p.1.2)), ← hρt_lintegral,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hρt_nn] with ξ hξS hξ_nn
      rw [← ENNReal.ofReal_mul hpos.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hξ_nn)
      linarith [hsm_lb (g (s ξ p.1.1) - p.1.2), hc ξ hξS p.1.1 hpC.1.1]
  have hI_toReal_ge : c - C_δ - p.1.2 ≤ I.toReal := by
    have h1 := ENNReal.toReal_mono hI_ne_top hI_ge_ofReal
    rcases le_or_gt 0 (c - C_δ - p.1.2) with hnn | hneg
    · rwa [ENNReal.toReal_ofReal hnn] at h1
    · exact hneg.le.trans ENNReal.toReal_nonneg
  have hI_toReal_nn : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hr₀_le : r₀ ≤ p.1.2 + κ * I.toReal := by
    rcases le_or_gt 0 p.1.2 with hnn | hneg
    · exact (min_le_left 0 _).trans (by nlinarith)
    · exact (min_le_right 0 _).trans (by nlinarith)
  have hγ_hi : p.1.2 ≤ t - m₀ := by nlinarith
  have hγ_lo : -((t - m₀ - κ * (c - C_δ)) / (κ - 1)) ≤ p.1.2 := by
    have hdiv : -p.1.2 ≤ (t - m₀ - κ * (c - C_δ)) / (κ - 1) :=
      (le_div_iff₀ (sub_pos.mpr hκ)).mpr (by nlinarith)
    linarith
  refine ⟨⟨⟨hpC.1.1, ?_⟩, ?_⟩, ?_⟩
  · rw [← hfz]; exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hγ_hi.trans (le_abs_self _)).trans (le_max_left _ _)⟩
    linarith [neg_le_neg (le_abs_self ((t - m₀ - κ * (c - C_δ)) / (κ - 1))),
      le_max_right (|t - m₀|) (|(t - m₀ - κ * (c - C_δ)) / (κ - 1)|)]
  · exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hθ).mpr (by nlinarith))

/-- Existence of a minimizer for `distRockafellianPullback` on the admissible domain in reflexive
spaces `Z` and `P₁` under `WeakSolutionMapAssump μ s` and `hsub₁`. -/
theorem exists_minimizer_distRockafellianPullback
    {P₁ : Type*} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] {S_set : Set Ξ}
    (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hP₁ : Surjective (NormedSpace.inclusionInDoubleDual ℝ P₁))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ ξ ∈ S_set, ∀ z ∈ Z_ad, c ≤ g (s ξ z))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set)
    (emb₁ : P₁ →L[ℝ] Lp ℝ q μ)
    (hsub₁ : ∀ {v : ℕ → P₁} {x : P₁},
      Tendsto (fun n ↦ toWeakSpace ℝ P₁ (v n)) atTop (𝓝 (toWeakSpace ℝ P₁ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (ρ_ε + emb₁ (v (φ k))) ξ) atTop (𝓝 ((ρ_ε + emb₁ x) ξ)))
    {H_T : Lp ℝ q μ → ℝ} (hH_nn : ∀ w : P₁, 0 ≤ H_T (emb₁ w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w : P₁ ↦ (H_T (emb₁ w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₁ ↦ (H_T (emb₁ w) : EReal))) :
    ∃ qStar ∈ (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ {w : P₁ | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set},
      IsMinOn (distRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε H_T emb₁)
        ((Z_ad ×ˢ (univ : Set ℝ)) ×ˢ {w : P₁ | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set})
        qStar := by
  have hTotal := surjective_inclusionInDoubleDual_prod
    (surjective_inclusionInDoubleDual_prod hZ
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ)))
    hP₁
  set D_W : Set P₁ := {w | ρ_ε + emb₁ w ∈ probDensityLpSubSet μ q S_set}
  set C := (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ D_W
  have h0_DW : (0 : P₁) ∈ D_W := by
    change ρ_ε + emb₁ 0 ∈ probDensityLpSubSet μ q S_set
    simpa only [map_zero, add_zero] using hρ
  have hC_ne : C.Nonempty := (hZad_ne.prod univ_nonempty).prod ⟨(0 : P₁), h0_DW⟩
  have hC_closed : TauCeti.IsWeakSeqClosed C := isWeakSeqClosed_prod
    (isWeakSeqClosed_prod (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      TauCeti.isWeakSeqClosed_univ)
    (isWeakSeqClosed_preimage_clm emb₁
      (isWeakSeqClosed_preimage_add_left_probDensityLpSubSet hSfin ρ_ε))
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ.le
  have hΨ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn
      (distRockafellianPullback S_set ζ δ κ θ f₀ g s ρ_ε H_T emb₁) C := by
    have hf₀_p : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : (Z × ℝ) × P₁ ↦ f₀ p.1.1) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_f₀
          (tendsto_toWeakSpace_prod_iff.mp (tendsto_toWeakSpace_prod_iff.mp hl).1).1
    have hγ_p : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : (Z × ℝ) × P₁ ↦ (p.1.2 : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun q _ hl ↦ (((continuous_coe_real_ereal.tendsto
        q.1.2).comp (tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp
          (tendsto_toWeakSpace_prod_iff.mp hl).1).2)).liminf_eq).ge
    have hH_p : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun p : (Z × ℝ) × P₁ ↦ ((θ * H_T (emb₁ p.2) : ℝ) : EReal)) := by
      have hsub : TauCeti.IsWeakSeqLowerSemicontinuous
          (fun p : (Z × ℝ) × P₁ ↦ (H_T (emb₁ p.2) : EReal)) :=
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
          TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_lsc (tendsto_toWeakSpace_prod_iff.mp hl).2
      simpa only [EReal.coe_mul] using hsub.const_mul hθ.le
    have hI_on := isWeakSeqLowerSemicontinuousOn_distIntegralPullback S_set hζ hδ Z_ad hs
      hfg.weakLsc_g ρ_ε emb₁ hsub₁
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
    intro q hqC u huC hl
    have hI_mul : (κ : EReal) * distIntegralPullback S_set ζ δ g s ρ_ε emb₁ q ≤
        liminf (fun n ↦ (κ : EReal) *
          distIntegralPullback S_set ζ δ g s ρ_ε emb₁ (u n)) atTop := by
      rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hκ_nn)
        (EReal.coe_ne_top κ)]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp hI_on hqC huC hl)
        (EReal.coe_nonneg.mpr hκ_nn)
    have h123 : f₀ q.1.1 + (q.1.2 : EReal) +
          (κ : EReal) * distIntegralPullback S_set ζ δ g s ρ_ε emb₁ q ≤
        liminf (fun n ↦ f₀ (u n).1.1 + ((u n).1.2 : EReal) +
          (κ : EReal) * distIntegralPullback S_set ζ δ g s ρ_ε emb₁ (u n)) atTop := by
      have h := (add_le_add (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (hf₀_p.add hγ_p) hl)
        hI_mul).trans EReal.le_liminf_add
      rwa [Pi.add_def] at h
    have hfull := (add_le_add h123 (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_p hl)).trans
      EReal.le_liminf_add
    rw [Pi.add_def] at hfull
    simpa only [distRockafellianPullback] using hfull
  obtain ⟨qStar, hqStarC, hmin_Ψ, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hTotal hC_ne hC_closed hΨ_lsc
      (Or.inr (isNormCoerciveOn_distRockafellianPullback hS hSfin hζ hδ hκ hθ hZ hZad_ne
        hZad_closed hZad_conv s hfg.proper_f₀ hfg.weakLsc_f₀ hZ_coerc hg_bdd ρ_ε emb₁
        hH_nn hH_coerc))
  exact ⟨qStar, hqStarC, hmin_Ψ⟩

/-- Theorem 5.1 (reflexive `Lp` complement): existence of a minimizer for
`smoothedDistCorruptedRockafellian` over `Z_ad × ℝ × (T_ε ∩ (P_{ε, q} - ρ_ε))` under
`WeakSolutionMapAssump μ s` (Assumption 5.1). -/
theorem exists_minimizer_smoothedDistCorruptedRockafellian_of_reflexive
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ ξ ∈ S_set, ∀ z ∈ Z_ad, c ≤ g (s ξ z))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {H_T : Lp ℝ q μ → ℝ}
    (hH_nn : ∀ w : W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ),
      0 ≤ H_T (enrichedEmbedCLM hS ιW S_ρ w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ),
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((zStar, γStar), tStar) ≤
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((z, γ), t) := by
  obtain ⟨qStar, hqStarC, hmin_Ψ⟩ := exists_minimizer_distRockafellianPullback hS hSfin hζ hδ hκ
    hθ hZ hZad_ne hZad_closed hZad_conv (enrichedSpace_reflexive_of_uniformConvex hq hq_top hW S_ρ)
    hs hfg hZ_coerc hg_bdd hρ (enrichedEmbedCLM hS ιW S_ρ)
    (fun hlim ↦ exists_subseq_ae_tendsto_add_enrichedEmbedCLM hS hιW S_ρ ρ_ε hlim)
    hH_nn hH_lsc hH_coerc
  let tStar : Lp ℝ q μ := enrichedEmbedCLM hS ιW S_ρ qStar.2
  set D_t := (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
    {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}
  have htStar : tStar ∈ D_t := ⟨mem_enrichedRange_iff.mpr ⟨qStar.2, rfl⟩, hqStarC.2⟩
  refine ⟨qStar.1.1, hqStarC.1.1, qStar.1.2, tStar, htStar, fun z hz γ t ↦ ?_⟩
  by_cases hmem : t ∈ D_t
  · obtain ⟨w, rfl⟩ := mem_enrichedRange_iff.mp hmem.1
    have hle := isMinOn_iff.mp hmin_Ψ ((z, γ), w) ⟨⟨hz, mem_univ γ⟩, hmem.2⟩
    simp only [distRockafellianPullback, distIntegralPullback] at hle
    rw [smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htStar, add_zero,
      smoothedDistCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem hmem, add_zero]
    exact hle
  · rw [smoothedDistCorruptedRockafellian_eq_top_of_notMem (zero_le_one.trans hκ.le) hfg.proper_f₀
      g s ρ_ε H_T D_t ((z, γ), t) hmem]
    exact le_top

/-- Theorem 5.1 (bounded `Z_ad` case): existence of a minimizer for
`smoothedDistCorruptedRockafellian` when `1 < q < ⊤`, `Z_ad` is bounded, and `g (s ξ z)` is
uniformly bounded below on `S_set × Z_ad`. -/
theorem exists_minimizer_smoothedDistCorruptedRockafellian_of_isBounded
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hg_bdd : ∃ c : ℝ, ∀ ξ ∈ S_set, ∀ z ∈ Z_ad, c ≤ g (s ξ z))
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {H_T : Lp ℝ q μ → ℝ}
    (hH_nn : ∀ w : W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ),
      0 ≤ H_T (enrichedEmbedCLM hS ιW S_ρ w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ),
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((zStar, γStar), tStar) ≤
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((z, γ), t) :=
  exists_minimizer_smoothedDistCorruptedRockafellian_of_reflexive hq hq_top hS hSfin hζ hδ hκ hθ
    hZ hZad_ne hZad_closed hZad_conv hW hs hfg (Or.inl hZad_bdd) hg_bdd
    hρ hιW S_ρ hH_nn hH_lsc hH_coerc

/-- Theorem 5.1 (coercive `f₀` case): existence of a minimizer for
`smoothedDistCorruptedRockafellian` when `1 < q < ⊤`, `f₀` is norm-coercive on `Z_ad`, and `g` is
bounded below. -/
theorem exists_minimizer_smoothedDistCorruptedRockafellian_of_coercive
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set) (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hW : Surjective (NormedSpace.inclusionInDoubleDual ℝ W))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : WeakSolutionMapAssump μ s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ_ε : Lp ℝ q μ} (hρ : ρ_ε ∈ probDensityLpSubSet μ q S_set)
    {ιW : W →L[ℝ] Lp ℝ q (μ.restrict S_set)} (hιW : IsCompactOperator ιW)
    (S_ρ : Submodule ℝ (Lp ℝ q (μ.restrict S_set))) [FiniteDimensional ℝ S_ρ]
    {H_T : Lp ℝ q μ → ℝ}
    (hH_nn : ∀ w : W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ),
      0 ≤ H_T (enrichedEmbedCLM hS ιW S_ρ w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        W × S_ρ × Lp ℝ q (μ.restrict S_setᶜ) ↦
      (H_T (enrichedEmbedCLM hS ιW S_ρ w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tStar ∈ (enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
        {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set},
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ q μ),
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((zStar, γStar), tStar) ≤
          smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T
            ((enrichedRange hS ιW S_ρ : Set (Lp ℝ q μ)) ∩
              {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}) ((z, γ), t) :=
  let ⟨c, hc⟩ := hg_bdd
  exists_minimizer_smoothedDistCorruptedRockafellian_of_reflexive hq hq_top hS hSfin hζ hδ hκ hθ
    hZ hZad_ne hZad_closed hZad_conv hW hs hfg (Or.inr hf₀_coerc) ⟨c, fun _ _ _ _ ↦ hc _⟩
    hρ hιW S_ρ hH_nn hH_lsc hH_coerc

end DistributionExistence

/-! ### Assumption 5.2 and Theorem 5.2: First-order optimality conditions -/

section DistributionOptimality

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Fréchet derivative of `z' ↦ stateLp μ p (fun ξ ↦ s ξ z')` at `z` (Section 5.2). -/
noncomputable def fderivDistStateZ (μ : Measure Ξ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Ξ → Z → U) (z : Z) : Z →L[ℝ] Lp U p μ :=
  fderiv ℝ (fun z' ↦ stateLp μ p (fun ξ ↦ s ξ z')) z

/-- Assumption 5.2 (Section 5.2): Fréchet
differentiability assumptions on `H_T`, `f₀`, `z ↦ s(·, z)`, and `g` in the distribution-only
corruption setting. -/
structure DistDiffAssump (μ : Measure Ξ) (q q' p : ℝ≥0∞)
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    (H_T : Lp ℝ q μ → ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (Z_ad V : Set Z) : Prop where
  /-- `H_T` is Fréchet differentiable on `Lp ℝ q μ`. -/
  diff_H : Differentiable ℝ H_T
  /-- For every `z ∈ V`, `ξ ↦ s ξ z` lies in `L^p(Ξ, μ; U)`. -/
  memLp_s : ∀ {z : Z}, z ∈ V → MemLp (fun ξ ↦ s ξ z) p μ
  /-- `V` is an open neighborhood in `Z`. -/
  open_V : IsOpen V
  /-- The admissible control set `Z_ad` is contained in `V`. -/
  subset_V : Z_ad ⊆ V
  /-- `f₀` is Fréchet differentiable on `V`. -/
  diffOn_f₀ : DifferentiableOn ℝ f₀ V
  /-- `z' ↦ stateLp μ p (fun ξ ↦ s ξ z')` is Fréchet differentiable on `V`. -/
  diff_s_z : ∀ {z : Z}, z ∈ V → DifferentiableAt ℝ (fun z' ↦ stateLp μ p (fun ξ ↦ s ξ z')) z
  /-- For every `u : Lp U p μ`, `ξ ↦ g (u ξ)` lies in `L^{q'}(Ξ, μ)`. -/
  memLp_g : ∀ u : Lp U p μ, MemLp (fun ξ ↦ g (u ξ)) q' μ
  /-- The Nemytskii operator `qoiLp μ q' g : Lp U p μ → Lp ℝ q' μ` is Fréchet differentiable. -/
  diff_g : Differentiable ℝ (qoiLp μ (p := p) q' g)

namespace DistDiffAssump

variable {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U} {Z_ad V : Set Z}

/-- Fréchet derivative of `f₀` at any `z ∈ V`. -/
theorem hasFDerivAt_f₀ (h : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {z : Z} (hz : z ∈ V) : HasFDerivAt f₀ (fderiv ℝ f₀ z) z :=
  (h.diffOn_f₀.differentiableAt (h.open_V.mem_nhds hz)).hasFDerivAt

/-- Fréchet derivative of `z' ↦ stateLp μ p (fun ξ ↦ s ξ z')` at any `z ∈ V`. -/
theorem hasFDerivAt_s_z (h : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {z : Z} (hz : z ∈ V) :
    HasFDerivAt (fun z' ↦ stateLp μ p (fun ξ ↦ s ξ z')) (fderivDistStateZ μ p s z) z :=
  (h.diff_s_z hz).hasFDerivAt

/-- Under `DistDiffAssump`, for `z ∈ V`, `ξ ↦ g (s ξ z)` agrees `μ`-a.e. with `qoiLp` applied to
`stateLp`. -/
theorem qoiLp_comp_stateLp_ae_eq (h : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {z : Z} (hz : z ∈ V) :
    (qoiLp μ q' g (stateLp μ p (fun ξ ↦ s ξ z)) : Ξ → ℝ) =ᵐ[μ] fun ξ ↦ g (s ξ z) :=
  qoiLp_stateLp_ae_eq (h.memLp_s hz) (h.memLp_g _)

/-- Under `DistDiffAssump`, for `z ∈ V`, `ξ ↦ g (s ξ z)` lies in `L^{q'}(Ξ, μ)`. -/
theorem memLp_qoi_comp_s (h : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {z : Z} (hz : z ∈ V) : MemLp (fun ξ ↦ g (s ξ z)) q' μ :=
  (Lp.memLp _).ae_eq (h.qoiLp_comp_stateLp_ae_eq hz)

end DistDiffAssump

/-- Real-valued auxiliary objective corresponding to `smoothedDistCorruptedRockafellian` inside
its effective domain. -/
noncomputable def smoothedDistCorruptedAuxObj (μ : Measure Ξ) (q : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (H_T : Lp ℝ q μ → ℝ) (z : Z) (γ : ℝ) (t : Lp ℝ q μ) : ℝ :=
  f₀ z + γ + κ * ∫ ξ in S_set, smoothPosPart ζ δ (g (s ξ z) - γ) * ((ρ_ε + t) ξ) ∂μ +
    θ * H_T t

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U] in
private lemma auxObj_dist_eq {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {μ : Measure Ξ} {q : ℝ≥0∞} {S_set : Set Ξ} {f₀_ereal : Z → EReal} {f₀ : Z → ℝ}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {H_T : Lp ℝ q μ → ℝ} {D_t : Set (Lp ℝ q μ)}
    {z : Z} {γ : ℝ} {t : Lp ℝ q μ}
    (hf₀ : f₀_ereal z = (f₀ z : EReal))
    (hnn : 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hint : IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s ξ z) - γ) * ((ρ_ε + t) ξ)) S_set μ)
    (ht : t ∈ D_t) :
    smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t ((z, γ), t) =
      (smoothedDistCorruptedAuxObj μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T z γ t : EReal) := by
  have hprod_nn : ∀ᵐ ξ ∂(μ.restrict S_set),
      0 ≤ smoothPosPart ζ δ (g (s ξ z) - γ) * ((ρ_ε + t) ξ) :=
    hnn.mono fun _ hξ ↦ mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ
  have hint_nn : 0 ≤ ∫ ξ in S_set, smoothPosPart ζ δ (g (s ξ z) - γ) * ((ρ_ε + t) ξ) ∂μ :=
    integral_nonneg_of_ae hprod_nn
  rw [smoothedDistCorruptedRockafellian_def]
  dsimp only
  rw [smoothedDistCorruptedAuxObj, hf₀, TauCeti.erealIndicator_of_mem ht, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal hint hprod_nn,
    EReal.coe_ennreal_ofReal, max_eq_left hint_nn]
  simp only [EReal.coe_add, EReal.coe_mul]

private lemma dist_auxObj_le_of_isMinOn
    {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {H_T : Lp ℝ q μ → ℝ} {f₀_ereal : Z → EReal} {f₀ : Z → ℝ}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {Z_ad V : Set Z} {D_t : Set (Lp ℝ q μ)}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {zStar z : Z} {γStar γ : ℝ} {tStar t : Lp ℝ q μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t) (hz : z ∈ Z_ad) (ht : t ∈ D_t)
    (hf₀ : ∀ z' ∈ Z_ad, f₀_ereal z' = (f₀ z' : EReal))
    (hnn : ∀ t' ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t'))
    (hmin : IsMinOn
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar)) :
    smoothedDistCorruptedAuxObj μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T zStar γStar tStar ≤
      smoothedDistCorruptedAuxObj μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T z γ t := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hint : ∀ z' ∈ Z_ad, ∀ (γ' : ℝ) (t' : Lp ℝ q μ),
      IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s ξ z') - γ') * ((ρ_ε + t') ξ))
        S_set μ := fun z' hz' γ' t' ↦
    integrableOn_smoothPosPart_mul_dist_aux hζ hδ
      ((hdiff.memLp_qoi_comp_s (hdiff.subset_V hz')).restrict S_set)
      (((Lp.memLp (ρ_ε + t')).restrict S_set).integrable (Fact.out : 1 ≤ q)) γ'
  have hineq := isMinOn_iff.mp hmin ((z, γ), t) ⟨⟨hz, mem_univ γ⟩, mem_univ t⟩
  rwa [auxObj_dist_eq hζ hδ (hf₀ zStar hzStar) (hnn tStar htStar) (hint zStar hzStar γStar tStar)
      htStar,
    auxObj_dist_eq hζ hδ (hf₀ z hz) (hnn t ht) (hint z hz γ t) ht, EReal.coe_le_coe_iff] at hineq
where
  integrableOn_smoothPosPart_mul_dist_aux {X : Ξ → ℝ} (hζ : SmoothingKernelAssump ζ)
      {δ : ℝ} (hδ : 0 < δ) (hX : MemLp X q' (μ.restrict S_set))
      {ρt : Lp ℝ q μ} (hρt : IntegrableOn ρt S_set μ) (γ' : ℝ) :
      IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ') * ρt ξ) S_set μ :=
    integrableOn_smoothPosPart_sub_mul hζ hδ hX hρt γ'

variable {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  [ENNReal.HolderTriple q' q 1]

/-- First-order variational inequality with respect to `z ∈ Z_ad` (Theorem 5.2, item 1). -/
theorem optimality_dist_z (hq : q ≠ ⊤) {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {D_t : Set (Lp ℝ q μ)}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar)) :
    ∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) *
            ((clmAdjoint (fderivDistStateZ μ p s zStar)
              (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ := by
  have hslice : IsMinOn (fun z ↦ smoothedDistCorruptedAuxObj
      μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T z γStar tStar) Z_ad zStar :=
    isMinOn_iff.mpr fun z hz ↦
      dist_auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar hz htStar hf₀ hnn hmin
  have hint_z := hasFDerivAt_integral_comp_stateLp hq hSfin hζ hδ hdiff.memLp_g hdiff.diff_g
    (hdiff.hasFDerivAt_s_z (hdiff.subset_V hzStar))
    (Filter.mem_of_superset (hdiff.open_V.mem_nhds (hdiff.subset_V hzStar))
      fun _ hz' ↦ hdiff.memLp_s hz') (ρ_ε + tStar) γStar
  have hdf := ((((hdiff.hasFDerivAt_f₀ (hdiff.subset_V hzStar)).add_const γStar).add
    (hint_z.const_mul κ)).add_const (θ * H_T tStar)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hZ_conv hzStar hslice.isLocalMinOn hdf
  have hW_mem := memLp_mul_smoothingDeriv (S_set := S_set) hζ hδ
    (((hdiff.memLp_qoi_comp_s (hdiff.subset_V hzStar)).restrict
      S_set).aestronglyMeasurable.aemeasurable)
    (ρ_ε + tStar) γStar
  intro z hz
  simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, weightedSetIntegralCLM_apply hW_mem] using hvi z hz

/-- First-order stationarity condition with respect to `γ ∈ ℝ` (Theorem 5.2, item 2). -/
theorem optimality_dist_gamma {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {Z_ad V : Set Z} {D_t : Set (Lp ℝ q μ)}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar)) :
    (∫ ξ in S_set, ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) ∂μ) =
      1 / κ := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hslice : IsMinOn (fun γ ↦ smoothedDistCorruptedAuxObj
      μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T zStar γ tStar) univ γStar :=
    isMinOn_iff.mpr fun γ _ ↦
      dist_auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar hzStar htStar hf₀ hnn hmin
  have hd_int := hasDerivAt_integral_smoothPosPart_sub_scalar hζ hδ
    ((hdiff.memLp_qoi_comp_s (hdiff.subset_V hzStar)).restrict S_set)
    (((Lp.memLp (ρ_ε + tStar)).restrict S_set).integrable (Fact.out : 1 ≤ q)) γStar
  have hd : HasDerivAt
      (fun γ' ↦ smoothedDistCorruptedAuxObj μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T zStar γ' tStar)
      (1 - κ * ∫ ξ in S_set,
        ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) ∂μ) γStar := by
    convert (((hasDerivAt_id γStar).const_add (f₀ zStar)).add (hd_int.const_mul κ)).add_const
      (θ * H_T tStar) using 1
    · ext γ'; simp [smoothedDistCorruptedAuxObj]
    · ring
  have hzero := (hslice.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  exact (eq_div_iff hκ).mpr (by linarith)

/-- First-order variational inequality with respect to `t ∈ D_t` (Theorem 5.2, item 3). -/
theorem optimality_dist_t {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ} {Z_ad V : Set Z} {D_t : Set (Lp ℝ q μ)}
    (hDt_conv : Convex ℝ D_t) (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar)) :
    ∀ t ∈ D_t,
      0 ≤ θ * fderiv ℝ H_T tStar (t - tStar) +
        κ * ∫ ξ in S_set, smoothPosPart ζ δ (g (s ξ zStar) - γStar) * (t - tStar) ξ ∂μ := by
  have hslice : IsMinOn (fun t ↦ smoothedDistCorruptedAuxObj
      μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T zStar γStar t) D_t tStar :=
    isMinOn_iff.mpr fun t ht ↦
      dist_auxObj_le_of_isMinOn hSfin hζ hδ hdiff hzStar htStar hzStar ht hf₀ hnn hmin
  let Ψ : Ξ → ℝ := fun ξ ↦ smoothPosPart ζ δ (g (s ξ zStar) - γStar)
  have hΨ : MemLp Ψ q' (μ.restrict S_set) := memLp_smoothPosPart_sub_of_finite hSfin hζ hδ
    ((hdiff.memLp_qoi_comp_s (hdiff.subset_V hzStar)).restrict S_set) γStar
  let L := weightedSetIntegralCLM μ q' q S_set Ψ
  have hlin : HasFDerivAt (fun t' : Lp ℝ q μ ↦ ∫ ξ in S_set, Ψ ξ * ((ρ_ε + t') ξ) ∂μ) L tStar := by
    have heq : (fun t' : Lp ℝ q μ ↦ ∫ ξ in S_set, Ψ ξ * ((ρ_ε + t') ξ) ∂μ) =
        fun t' ↦ L ρ_ε + L t' := funext fun t' ↦ by
      rw [← map_add, weightedSetIntegralCLM_apply hΨ (ρ_ε + t')]
    rw [heq]; exact L.hasFDerivAt.const_add (L ρ_ε)
  have hdf : HasFDerivAt
      (fun t' ↦ smoothedDistCorruptedAuxObj μ q S_set ζ δ κ θ f₀ g s ρ_ε H_T zStar γStar t')
      (θ • fderiv ℝ H_T tStar + κ • L) tStar := by
    convert (((hlin.const_mul κ).const_add (f₀ zStar + γStar)).add
      ((hdiff.diff_H tStar).hasFDerivAt.const_mul θ)) using 1
    · ext t'; simp [smoothedDistCorruptedAuxObj, Ψ]
    · ext dt; simp only [add_apply, smul_apply, smul_eq_mul]
      ring
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hDt_conv htStar hslice.isLocalMinOn hdf
  intro t ht
  have hvi' := hvi t ht
  dsimp only [L] at hvi'
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    weightedSetIntegralCLM_apply hΨ] at hvi'
  exact hvi'

/-- Theorem 5.2: bundled first-order necessary optimality conditions for
`smoothedDistCorruptedRockafellian` over convex sets `Z_ad` and `D_t`. -/
theorem optimality_conditions_smoothedDistCorruptedRockafellian
    (hq : q ≠ ⊤) {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad) {D_t : Set (Lp ℝ q μ)} (hDt_conv : Convex ℝ D_t)
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V)
    {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ}
    (hzStar : zStar ∈ Z_ad) (htStar : tStar ∈ D_t)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hnn : ∀ t ∈ D_t, 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hmin : IsMinOn
      (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar)) :
    (∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) *
            ((clmAdjoint (fderivDistStateZ μ p s zStar)
              (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ) ∧
    ((∫ ξ in S_set, ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) ∂μ) =
      1 / κ) ∧
    (∀ t ∈ D_t,
      0 ≤ θ * fderiv ℝ H_T tStar (t - tStar) +
        κ * ∫ ξ in S_set, smoothPosPart ζ δ (g (s ξ zStar) - γStar) * (t - tStar) ξ ∂μ) :=
  ⟨optimality_dist_z hq hSfin hζ hδ hZ_conv hdiff hzStar htStar hf₀ hnn hmin,
   optimality_dist_gamma hSfin hζ hδ hκ hdiff hzStar htStar hf₀ hnn hmin,
   optimality_dist_t hSfin hζ hδ hDt_conv hdiff hzStar htStar hf₀ hnn hmin⟩

end DistributionOptimality

section DistributionInstantiation

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Operator-model instantiation of `DistDiffAssump` (Assumption 5.2): on any finite measure space
`(Ξ, μ)` and any Banach spaces `Z, U`, an affine solution map `s ξ z = a ξ + B z` (`a ∈ L^{q'}`),
continuous linear quantity of interest `L`, differentiable penalty `H_T`, and control cost `f₀`
differentiable on an open set `V ⊇ Z_ad` satisfy `DistDiffAssump`. -/
theorem distDiffAssump_of_clm (μ : Measure Ξ) [IsFiniteMeasure μ]
    (q q' : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    {H_T : Lp ℝ q μ → ℝ} (hH : Differentiable ℝ H_T)
    {f₀ : Z → ℝ} {Z_ad V : Set Z} (hV : IsOpen V) (hsub : Z_ad ⊆ V)
    (hf₀ : DifferentiableOn ℝ f₀ V)
    (a : Lp U q' μ) (B : Z →L[ℝ] U) (L : U →L[ℝ] ℝ) :
    DistDiffAssump μ q q' q' H_T f₀ L (fun ξ z ↦ a ξ + B z) Z_ad V := by
  have hmem_s : ∀ z : Z, MemLp (fun ξ ↦ a ξ + B z) q' μ :=
    fun z ↦ (Lp.memLp a).add (memLp_const (B z))
  have hstate_eq : ∀ z : Z, stateLp μ q' (fun ξ ↦ a ξ + B z) =
      a + ((Lp.constL q' μ ℝ).comp B) z := fun z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s z),
      Lp.coeFn_add a (((Lp.constL q' μ ℝ).comp B) z),
      Lp.coeFn_const q' μ (B z)] with ξ e1 e2 e3
    rw [e1, e2, Pi.add_apply]
    exact congrArg (a ξ + ·) e3.symm
  have hmem_g : ∀ u : Lp U q' μ, MemLp (fun ξ ↦ L (u ξ)) q' μ :=
    fun u ↦ (Lp.memLp (L.compLp u)).ae_eq (L.coeFn_compLp' u)
  have hqoi_eq : qoiLp μ (p := q') q' L = L.compLpL q' μ := by
    ext1 u
    exact Lp.ext ((qoiLp_ae_eq (hmem_g u)).trans (L.coeFn_compLpL (p := q') (μ := μ) u).symm)
  refine
    { diff_H := hH
      memLp_s := fun {z} _ ↦ hmem_s z
      open_V := hV
      subset_V := hsub
      diffOn_f₀ := hf₀
      diff_s_z := fun {z} _ ↦ by
        rw [funext hstate_eq]
        exact ((Lp.constL q' μ ℝ).comp B).differentiableAt.const_add a
      memLp_g := hmem_g
      diff_g := by rw [hqoi_eq]; exact (L.compLpL q' μ).differentiable }

end DistributionInstantiation

/-! ### Paper-domain Theorem 5.2 specializations and Section 5.2 non-vacuity witness -/

section DistributionPaperSpecializations

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Paper-domain specialization of Theorem 5.2 (`Preprint.tex`, lines 1811–1827): first-order
necessary optimality conditions for `smoothedDistCorruptedRockafellian` over
`D_t = (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}`. -/
theorem optimality_conditions_smoothedDistCorruptedRockafellian_paperDomains
    {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤)
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad) (T_ε : Submodule ℝ (Lp ℝ q μ))
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V) : (
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ q S_set}
    ∀ {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ},
      zStar ∈ Z_ad → tStar ∈ D_t →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) *
              ((clmAdjoint (fderivDistStateZ μ p s zStar)
                (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in S_set, ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ t ∈ D_t,
        0 ≤ θ * fderiv ℝ H_T tStar (t - tStar) +
          κ * ∫ ξ in S_set,
            smoothPosPart ζ δ (g (s ξ zStar) - γStar) * (t - tStar) ξ ∂μ)) := by
  intro D_t zStar γStar tStar hzStar htStar hf₀ hmin
  exact optimality_conditions_smoothedDistCorruptedRockafellian hq hSfin hζ hδ hκ hZ_conv
    (convex_inter_preimage_add_left T_ε (convex_probDensityLpSubSet hSfin) ρ_ε)
    hdiff hzStar htStar hf₀ (fun _ ht ↦ ae_restrict_of_ae (mem_probDensityLpSubSet_iff.mp ht.2).1)
    hmin

/-- Paper-domain specialization of Theorem 5.2 over the unrelaxed probability density space `P`:
first-order necessary optimality conditions for `smoothedDistCorruptedRockafellian` over
`D_t = (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ q}`. -/
theorem optimality_conditions_smoothedDistCorruptedRockafellian_paperP
    {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤)
    {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad) (T_ε : Submodule ℝ (Lp ℝ q μ))
    {H_T : Lp ℝ q μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ_ε : Lp ℝ q μ}
    (hdiff : DistDiffAssump μ q q' p H_T f₀ g s Z_ad V) : (
    let D_t := (T_ε : Set (Lp ℝ q μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ q}
    ∀ {zStar : Z} {γStar : ℝ} {tStar : Lp ℝ q μ},
      zStar ∈ Z_ad → tStar ∈ D_t →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedDistCorruptedRockafellian μ q S_set ζ δ κ θ f₀_ereal g s ρ_ε H_T D_t)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in S_set,
            ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) *
              ((clmAdjoint (fderivDistStateZ μ p s zStar)
                (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in S_set, ((ρ_ε + tStar) ξ) * smoothingDeriv ζ δ (g (s ξ zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ t ∈ D_t,
        0 ≤ θ * fderiv ℝ H_T tStar (t - tStar) +
          κ * ∫ ξ in S_set,
            smoothPosPart ζ δ (g (s ξ zStar) - γStar) * (t - tStar) ξ ∂μ)) := by
  intro D_t zStar γStar tStar hzStar htStar hf₀ hmin
  exact optimality_conditions_smoothedDistCorruptedRockafellian hq hSfin hζ hδ hκ hZ_conv
    (convex_inter_preimage_add_left T_ε convex_probDensitySet ρ_ε)
    hdiff hzStar htStar hf₀ (fun _ ht ↦ ae_restrict_of_ae (mem_probDensitySet_iff.mp ht.2).1) hmin

end DistributionPaperSpecializations

/-! ### Non-degenerate joint-hypothesis non-vacuity witness for Section 5.2 -/

section DistributionWitness

local instance instFactOneLeFour_dist : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma disjoint_rankOne_half_span_const {μ : Measure ℝ}
    (hμ_Icc : μ = volume.restrict (Icc (0 : ℝ) 1))
    {e₁ : Lp ℝ 2 (μ.restrict (univ : Set ℝ))} (he₁ : (e₁ : ℝ → ℝ) =ᵐ[μ.restrict (univ : Set ℝ)]
      (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) -
        (Ioc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1))
    {ρ_ε : Lp ℝ 2 μ} (hρ : (ρ_ε : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1) :
    Disjoint (LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ e₁).toLinearMap)
      (densitySpanSubmodule μ 2 univ ρ_ε) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro y ⟨⟨c, rfl⟩, hyS⟩
  rw [densitySpanSubmodule_def] at hyS
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hyS
  have ha_lp : c • e₁ = a • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 univ ρ_ε := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using ha.symm
  rw [Submodule.mem_bot]
  let A₁ : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let A₂ : Set ℝ := Ioc (1 / 2 : ℝ) 1
  have hdisjA : Disjoint A₁ A₂ := Set.disjoint_iff.mpr fun _ h ↦ by linarith [h.1.2, h.2.1]
  have hμ₁ : μ.restrict (univ : Set ℝ) = μ := Measure.restrict_univ
  have hA₁ : (μ.restrict (univ : Set ℝ)) A₁ = 1 / 2 := by
    rw [hμ₁, hμ_Icc, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc, sub_zero,
      ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hA₂ : (μ.restrict (univ : Set ℝ)) A₂ = 1 / 2 := by
    rw [hμ₁, hμ_Icc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))),
      Real.volume_Ioc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hae : (fun ξ ↦ c * (A₁.indicator (fun _ ↦ (1 : ℝ)) ξ - A₂.indicator (fun _ ↦ 1) ξ)) =ᵐ[
      μ.restrict (univ : Set ℝ)] fun _ ↦ a := by
    filter_upwards [Lp.coeFn_smul c e₁, he₁,
      Lp.coeFn_smul a (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 univ ρ_ε),
      LpToLpRestrictCLM_coeFn ℝ (univ : Set ℝ) ρ_ε,
      ae_mono Measure.restrict_le_self hρ] with ξ e2 e3 e4 e5 e6
    have hL : (c • e₁ : Lp ℝ 2 (μ.restrict (univ : Set ℝ))) ξ =
        c * (A₁.indicator (fun _ ↦ (1 : ℝ)) ξ - A₂.indicator (fun _ ↦ 1) ξ) := by
      rw [e2, Pi.smul_apply, smul_eq_mul, e3]; rfl
    have hR : (a • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 univ ρ_ε : Lp ℝ 2 (μ.restrict univ)) ξ = a := by
      rw [e4, Pi.smul_apply, smul_eq_mul, e5, e6, mul_one]
    exact hL.symm.trans ((congrArg (fun f : Lp ℝ 2 (μ.restrict univ) ↦ f ξ) ha_lp).trans hR)
  have hzero_set : ∀ {A : Set ℝ} {s : ℝ}, (μ.restrict (univ : Set ℝ)) A = 1 / 2 →
      (∀ᵐ ξ ∂((μ.restrict (univ : Set ℝ)).restrict A), s = a) → s = a := by
    intro A s hA habs; by_contra hne
    have h0 : (μ.restrict (univ : Set ℝ)) A = 0 := by simpa [hne] using ae_iff.mp habs
    rw [hA] at h0; norm_num at h0
  have hca : c = a := hzero_set hA₁ <| by
    filter_upwards [ae_mono Measure.restrict_le_self hae,
      ae_restrict_mem measurableSet_Icc] with ξ hξ hξA₁
    simpa [indicator_of_mem hξA₁, indicator_of_notMem (Set.disjoint_left.mp hdisjA hξA₁)]
      using hξ
  have hnca : -c = a := hzero_set hA₂ <| by
    filter_upwards [ae_mono Measure.restrict_le_self hae,
      ae_restrict_mem measurableSet_Ioc] with ξ hξ hξA₂
    simpa [indicator_of_notMem (Set.disjoint_right.mp hdisjA hξA₂), indicator_of_mem hξA₂]
      using hξ
  rw [← ha, show a = 0 by linarith, zero_smul]

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Section 5.2 combining
Theorem 5.1 (`exists_minimizer_smoothedDistCorruptedRockafellian_of_isBounded`) and Theorem 5.2
(`optimality_conditions_smoothedDistCorruptedRockafellian_paperDomains` and
`optimality_conditions_smoothedDistCorruptedRockafellian_paperP`) on
`μ = volume.restrict (Icc (0 : ℝ) 1)` with nonzero compact injective rank-one embedding
`ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict univ)` orthogonal to `S_ρ`
(`e₁ = 1_{[0, 1/2]} - 1_{[1/2, 1]}`), `Z_ad = Icc (-1 : ℝ) 1`, `V = Ioo (-2 : ℝ) 2`,
`f₀ z = z ^ 2`, `g u = u ^ 2`, `s ξ z = ξ + z`, `H_T t = ‖t‖ ^ 2`, `q = q' = 2`, and `p = 4`. -/
theorem witness_distributionCorruption : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    ∃ (ρ_ε : Lp ℝ 2 μ) (ιW : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ))),
      let S_ρ : Submodule ℝ (Lp ℝ 2 (μ.restrict (univ : Set ℝ))) :=
        densitySpanSubmodule μ 2 univ ρ_ε
      let T_ε := enrichedRange MeasurableSet.univ ιW S_ρ
      let D_t := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensityLpSubSet μ 2 univ}
      let D_t_P := (T_ε : Set (Lp ℝ 2 μ)) ∩ {t | ρ_ε + t ∈ probDensitySet μ 2}
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let V : Set ℝ := Ioo (-2 : ℝ) 2
      let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
      let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      let H_T : Lp ℝ 2 μ → ℝ := fun t ↦ ‖t‖ ^ 2
      ρ_ε ∈ probDensityLpSubSet μ 2 univ ∧
      IsCompactOperator ιW ∧ Injective ιW ∧
      Disjoint (LinearMap.range ιW.toLinearMap) S_ρ ∧
      DistDiffAssump μ 2 2 4 H_T f₀_real g s Z_ad V ∧
      (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tStar ∈ D_t,
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (t : Lp ℝ 2 μ),
          smoothedDistCorruptedRockafellian μ 2 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ_ε H_T D_t ((zStar, γStar), tStar) ≤
          smoothedDistCorruptedRockafellian μ 2 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ_ε H_T D_t ((z, γ), t)) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tStar : Lp ℝ 2 μ},
        zStar ∈ Z_ad → tStar ∈ D_t →
        IsMinOn (smoothedDistCorruptedRockafellian μ 2 univ chenMangasarianKernel 1 2 1 f₀ g s
            ρ_ε H_T D_t) ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ((ρ_ε + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ξ zStar) - γStar) *
                ((clmAdjoint (fderivDistStateZ μ 4 s zStar)
                  (fderivQoi μ 4 2 g (stateLp μ 4 (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ in (univ : Set ℝ), ((ρ_ε + tStar) ξ) *
            smoothingDeriv chenMangasarianKernel 1 (g (s ξ zStar) - γStar) ∂μ) = 1 / 2) ∧
        (∀ t ∈ D_t,
          0 ≤ 1 * fderiv ℝ H_T tStar (t - tStar) + 2 * ∫ ξ in (univ : Set ℝ),
            smoothPosPart chenMangasarianKernel 1 (g (s ξ zStar) - γStar) * (t - tStar) ξ ∂μ)) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tStar : Lp ℝ 2 μ},
        zStar ∈ Z_ad → tStar ∈ D_t_P →
        IsMinOn (smoothedDistCorruptedRockafellian μ 2 univ chenMangasarianKernel 1 2 1 f₀ g s
            ρ_ε H_T D_t_P) ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tStar) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ((ρ_ε + tStar) ξ) *
                smoothingDeriv chenMangasarianKernel 1 (g (s ξ zStar) - γStar) *
                ((clmAdjoint (fderivDistStateZ μ 4 s zStar)
                  (fderivQoi μ 4 2 g (stateLp μ 4 (fun ξ ↦ s ξ zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ in (univ : Set ℝ), ((ρ_ε + tStar) ξ) *
            smoothingDeriv chenMangasarianKernel 1 (g (s ξ zStar) - γStar) ∂μ) = 1 / 2) ∧
        (∀ t ∈ D_t_P,
          0 ≤ 1 * fderiv ℝ H_T tStar (t - tStar) + 2 * ∫ ξ in (univ : Set ℝ),
            smoothPosPart chenMangasarianKernel 1 (g (s ξ zStar) - γStar) *
              (t - tStar) ξ ∂μ))) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  let ρ_ε : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hρ_ae : (ρ_ε : ℝ → ℝ) =ᵐ[μ] fun _ ↦ 1 := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hρ_mem : ρ_ε ∈ probDensityLpSubSet μ 2 univ := by
    rw [mem_probDensityLpSubSet_iff]
    refine ⟨hρ_ae.mono fun _ h ↦ h ▸ zero_le_one, ae_iff.mpr (by simp), ?_⟩
    rw [Measure.restrict_univ, integral_congr_ae hρ_ae, integral_const, Measure.real, hμ_univ]
    norm_num
  let μ₁ : Measure ℝ := μ.restrict (univ : Set ℝ)
  have hμ₁_eq : μ₁ = μ := Measure.restrict_univ
  have : IsFiniteMeasure μ₁ := by rw [hμ₁_eq]; infer_instance
  let A₁ : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let A₂ : Set ℝ := Ioc (1 / 2 : ℝ) 1
  let f_e₁ : ℝ → ℝ := A₁.indicator (fun _ ↦ 1) - A₂.indicator (fun _ ↦ 1)
  have hf_e₁_mem : MemLp f_e₁ 2 μ₁ := MemLp.of_bound
    ((measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      dsimp only [f_e₁, Pi.sub_apply, Real.norm_eq_abs, indicator]; split_ifs <;> norm_num)
  let e₁ : Lp ℝ 2 μ₁ := hf_e₁_mem.toLp f_e₁
  have he₁_ae : (e₁ : ℝ → ℝ) =ᵐ[μ₁] f_e₁ := MemLp.coeFn_toLp hf_e₁_mem
  have hA₁_meas : μ₁ A₁ = 1 / 2 := by
    rw [hμ₁_eq, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right (by norm_num)), Real.volume_Icc, sub_zero,
      ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hdisjA : Disjoint A₁ A₂ := Set.disjoint_iff.mpr fun _ h ↦ by linarith [h.1.2, h.2.1]
    have habs : ∀ᵐ ξ ∂(μ₁.restrict A₁), False := by
      filter_upwards [ae_mono Measure.restrict_le_self (he₁_ae.symm.trans (h0 ▸
        Lp.coeFn_zero ℝ 2 μ₁)), ae_restrict_mem measurableSet_Icc] with ξ hξ0 hξA₁
      simp [f_e₁, indicator_of_mem hξA₁,
        indicator_of_notMem (Set.disjoint_left.mp hdisjA hξA₁)] at hξ0
    have hμA0 : μ₁ A₁ = 0 := by simpa using ae_iff.mp habs
    rw [hA₁_meas] at hμA0; norm_num at hμA0
  let ιW : ℝ →L[ℝ] Lp ℝ 2 μ₁ := ContinuousLinearMap.toSpanSingleton ℝ e₁
  have hιW_comp : IsCompactOperator ιW :=
    (isCompactOperator_iff_image_closedBall_subset_compact ιW.toLinearMap zero_lt_one).mpr
      ⟨ιW '' Metric.closedBall (0 : ℝ) 1,
        (isCompact_closedBall (0 : ℝ) 1).image ιW.continuous, subset_rfl⟩
  have hιW_inj : Injective ιW := fun c₁ c₂ h ↦ sub_eq_zero.mp ((smul_eq_zero.mp (by
    simpa [ιW, ContinuousLinearMap.toSpanSingleton_apply, sub_smul] using
      sub_eq_zero.mpr h)).resolve_right he₁_ne)
  let S_ρ := densitySpanSubmodule μ 2 univ ρ_ε
  have hdisj : Disjoint (LinearMap.range ιW.toLinearMap) S_ρ :=
    disjoint_rankOne_half_span_const rfl he₁_ae hρ_ae
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1; let V : Set ℝ := Ioo (-2 : ℝ) 2
  let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2; let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
  let g : ℝ → ℝ := fun u ↦ u ^ 2; let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  let H_T : Lp ℝ 2 μ → ℝ := fun t ↦ ‖t‖ ^ 2
  have hs : WeakSolutionMapAssump μ s :=
    { measurable_fst := fun _ ↦ measurable_id.add measurable_const
      ae_weak_tendsto := fun hz ↦ Eventually.of_forall fun _ ↦
        tendsto_toWeakSpace_real_iff.mpr
          (tendsto_const_nhds.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hfg : ObjectiveAssump f₀ (fun u : ℝ ↦ (g u : EReal)) :=
    have hsq : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ h ↦
        ((EReal.tendsto_coe.mpr ((continuous_pow 2).continuousAt.tendsto.comp
          (tendsto_toWeakSpace_real_iff.mp h))).liminf_eq).ge
    { proper_f₀ := TauCeti.isProper_iff.mpr
        ⟨fun z ↦ EReal.coe_ne_bot (f₀_real z), 0, EReal.coe_ne_top (f₀_real 0)⟩
      weakLsc_f₀ := hsq, weakLsc_g := hsq }
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hid_mem : MemLp (id : ℝ → ℝ) 4 μ := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    simpa [Real.norm_eq_abs, abs_of_nonneg hξ.1] using hξ.2)
  let a : Lp ℝ 4 μ := hid_mem.toLp id
  have hmem_s : ∀ z : ℝ, MemLp (fun ξ ↦ s ξ z) 4 μ := fun z ↦ hid_mem.add (memLp_const z)
  have hstate_eq : ∀ z : ℝ, stateLp μ 4 (fun ξ ↦ s ξ z) = a + Lp.constL 4 μ ℝ z := fun z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s z), Lp.coeFn_add a (Lp.constL 4 μ ℝ z),
      MemLp.coeFn_toLp hid_mem, Lp.coeFn_const 4 μ z] with ξ e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3, id_eq, show (Lp.constL 4 μ ℝ z : Lp ℝ 4 μ) = Lp.const 4 μ z
      from rfl, e4]; rfl
  have hmul_mem : ∀ u v : Lp ℝ 4 μ, MemLp (fun ξ ↦ u ξ * v ξ) 2 μ := fun u v ↦
    (Lp.memLp u).fun_mul (Lp.memLp v)
  have hmul_norm : ∀ u v : Lp ℝ 4 μ, ‖(hmul_mem u v).toLp (fun ξ ↦ u ξ * v ξ)‖ ≤ ‖u‖ * ‖v‖ :=
    fun u v ↦ by
      rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (Lp.memLp u).eLpNorm_ne_top (Lp.memLp v).eLpNorm_ne_top)
        (eLpNorm_smul_le_mul_eLpNorm (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v))
  let mulL (u : Lp ℝ 4 μ) : Lp ℝ 4 μ →L[ℝ] Lp ℝ 2 μ := LinearMap.mkContinuous
    { toFun := fun h ↦ (hmul_mem u h).toLp (fun ξ ↦ u ξ * h ξ)
      map_add' := fun h₁ h₂ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hmul_mem u (h₁ + h₂)),
          Lp.coeFn_add ((hmul_mem u h₁).toLp _) ((hmul_mem u h₂).toLp _),
          MemLp.coeFn_toLp (hmul_mem u h₁), MemLp.coeFn_toLp (hmul_mem u h₂),
          Lp.coeFn_add h₁ h₂] with ξ e1 e2 e3 e4 e5
        simp only [Pi.add_apply] at e2 e5 ⊢; rw [e1, e2, e3, e4, e5]; ring
      map_smul' := fun c h ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (hmul_mem u (c • h)),
          Lp.coeFn_smul c ((hmul_mem u h).toLp _), MemLp.coeFn_toLp (hmul_mem u h),
          Lp.coeFn_smul c h] with ξ e1 e2 e3 e4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at e2 e4 ⊢
        rw [e1, e2, e3, e4]; ring } ‖u‖ (hmul_norm u)
  have hmem_g : ∀ u : Lp ℝ 4 μ, MemLp (fun ξ ↦ g (u ξ)) 2 μ := fun u ↦ by
    simpa only [g, sq] using hmul_mem u u
  have hdiff : DistDiffAssump μ 2 2 4 H_T f₀_real g s Z_ad V :=
    { diff_H := differentiable_id.norm_sq ℝ
      memLp_s := fun {z} _ ↦ hmem_s z
      open_V := isOpen_Ioo
      subset_V := Icc_subset_Ioo (by norm_num) (by norm_num)
      diffOn_f₀ := (differentiable_pow 2).differentiableOn
      diff_s_z := fun {z} _ ↦ by
        rw [funext hstate_eq]; exact (Lp.constL 4 μ ℝ).differentiableAt.const_add a
      memLp_g := hmem_g
      diff_g := fun u ↦ HasFDerivAt.differentiableAt (f' := (2 : ℝ) • mulL u) <| by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 4 μ) hε] with h hh
        have hh_le : ‖h‖ ≤ ε := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hh).le
        have hrem : qoiLp μ (p := 4) 2 g (u + h) - qoiLp μ (p := 4) 2 g u - ((2 : ℝ) • mulL u) h =
            (hmul_mem h h).toLp (fun ξ ↦ h ξ * h ξ) := Lp.ext <| by
          filter_upwards [Lp.coeFn_sub (qoiLp μ (p := 4) 2 g (u + h) - qoiLp μ (p := 4) 2 g u)
              (((2 : ℝ) • mulL u) h),
            Lp.coeFn_sub (qoiLp μ (p := 4) 2 g (u + h)) (qoiLp μ (p := 4) 2 g u),
            qoiLp_ae_eq (hmem_g (u + h)), qoiLp_ae_eq (hmem_g u),
            Lp.coeFn_smul (2 : ℝ) ((hmul_mem u h).toLp (fun ξ ↦ u ξ * h ξ)),
            MemLp.coeFn_toLp (hmul_mem u h), Lp.coeFn_add u h,
            MemLp.coeFn_toLp (hmul_mem h h)] with ξ e1 e2 e3 e4 e5 e6 e7 e8
          have he5 : (((2 : ℝ) • mulL u) h : Lp ℝ 2 μ) ξ = 2 * (u ξ * h ξ) := by
            change ((2 : ℝ) • (hmul_mem u h).toLp (fun ξ ↦ u ξ * h ξ)) ξ = _
            rw [e5, Pi.smul_apply, smul_eq_mul, e6]
          simp only [g, Pi.sub_apply, Pi.add_apply] at e1 e2 e7 ⊢
          rw [e1, e2, e3, e4, e7, he5, e8]; ring
        rw [hrem]
        exact (hmul_norm h h).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg h)) }
  have hH_pen : PenaltyAssump H_T := penaltyAssump_norm_sq
  let L := enrichedEmbedCLM MeasurableSet.univ ιW S_ρ
  have hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
      ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ) ↦ (H_T (L w) : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hu ↦
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_pen.weakLsc
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
          simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (φ.comp L))
  have hemb_inj := injective_enrichedEmbedCLM MeasurableSet.univ hιW_inj hdisj
  have hH_coerc : TauCeti.IsNormCoercive (fun w :
      ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ) ↦ (H_T (L w) : EReal)) := by
    have h0c : ∀ f : Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ), f = 0 := fun f ↦ Lp.ext <|
      ae_iff.mpr <| measure_mono_null (subset_univ _) (by simp)
    have : FiniteDimensional ℝ (Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) :=
      Module.Finite.of_surjective (0 : ℝ →ₗ[ℝ] Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ))
        fun x ↦ ⟨0, (h0c x).symm⟩
    have : FiniteDimensional ℝ S_ρ :=
      Module.Finite.of_surjective
        ({ toFun := fun c : ℝ ↦ ⟨c • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 univ ρ_ε, by
             dsimp only [S_ρ]; rw [densitySpanSubmodule_def]
             exact Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
           map_add' := fun a b ↦ Subtype.ext (add_smul a b _)
           map_smul' := fun a b ↦ Subtype.ext (by
             change (a * b) • _ = a • b • _; rw [mul_smul]) } : ℝ →ₗ[ℝ] S_ρ)
        fun ⟨_, hy⟩ ↦ by
          dsimp only [S_ρ] at hy; rw [densitySpanSubmodule_def] at hy
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
          exact ⟨c, Subtype.ext hc⟩
    let e : (ℝ × S_ρ × Lp ℝ 2 (μ.restrict (univ : Set ℝ)ᶜ)) ≃L[ℝ]
        LinearMap.range L.toLinearMap :=
      (LinearEquiv.ofInjective L.toLinearMap hemb_inj).toContinuousLinearEquiv
    obtain ⟨C, hC_pos, hC⟩ := e.symm.toContinuousLinearMap.bound
    refine TauCeti.isNormCoercive_of_rpow_norm_le (inv_pos.mpr (sq_pos_of_pos hC_pos))
      (p := 2) (by norm_num) (β := 0) fun w ↦ ?_
    have hw : ‖w‖ ≤ C * ‖L w‖ := by
      have h1 : ‖e.symm (e w)‖ ≤ C * ‖L w‖ := hC (e w)
      rwa [e.symm_apply_apply w] at h1
    rw [sub_zero, Real.rpow_two, EReal.coe_le_coe_iff, ← inv_pow]
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity)
      ((inv_mul_le_iff₀ hC_pos).mpr hw) 2
  refine ⟨ρ_ε, ιW, hρ_mem, hιW_comp, hιW_inj, hdisj, hdiff, ?_,
    fun {zStar γStar tStar} hzStar htStar hmin ↦
      optimality_conditions_smoothedDistCorruptedRockafellian_paperDomains (by norm_num)
        (measure_lt_top μ univ) smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num)
        (convex_Icc (-1 : ℝ) 1) (enrichedRange MeasurableSet.univ ιW S_ρ) hdiff hzStar htStar
        (fun _ _ ↦ rfl) hmin,
    fun {zStar γStar tStar} hzStar htStar hmin ↦
      optimality_conditions_smoothedDistCorruptedRockafellian_paperP (by norm_num)
        (measure_lt_top μ univ) smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num)
        (convex_Icc (-1 : ℝ) 1) (enrichedRange MeasurableSet.univ ιW S_ρ) hdiff hzStar htStar
        (fun _ _ ↦ rfl) hmin⟩
  exact exists_minimizer_smoothedDistCorruptedRockafellian_of_isBounded
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) MeasurableSet.univ (measure_lt_top μ univ)
    smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (1 : ℝ) < 2) zero_lt_one
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
    (nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc (-1 : ℝ) 1)
    (Metric.isBounded_Icc (-1) 1)
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
    hs hfg ⟨0, fun ξ _ z _ ↦ sq_nonneg (s ξ z)⟩ hρ_mem hιW_comp S_ρ
    (fun w ↦ hH_pen.nonneg _) hH_lsc hH_coerc

end DistributionWitness

end Papers.arxiv_2604_00226
