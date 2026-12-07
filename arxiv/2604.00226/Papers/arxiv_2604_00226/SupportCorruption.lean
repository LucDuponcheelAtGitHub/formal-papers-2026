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
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.UncorruptedObjectives
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.CorruptedPullback
import Papers.arxiv_2604_00226.SmoothingStability
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Section 5.3: Corruption to the Support of the Probability Distribution

This module formalizes the formulation, global `L¹`-finiteness and monotonicity bounds, and
existence of minimizers (Theorem 5.4) for support-only corruptions in Section 5.3 of Antil, Bustos,
Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`, Section 5.3).
First-order necessary optimality conditions (Theorem 5.5) are formalized in
`SupportCorruptionOptimality`, the `κ * ∫_{S_set} ρ dμ ≤ 1` sharpness counterexample is in
`SupportCorruptionCounterexample`, and weak-strong `Γ`-convergence (Theorem 5.6) is in
`SupportCorruptionGamma`.

## Main declarations

* `Papers.«arxiv-2604.00226».smoothedSupportCorruptedObj`,
  `Papers.«arxiv-2604.00226».smoothedSupportCorruptedRockafellian`,
  `Papers.«arxiv-2604.00226».smoothedSupportCorruptedRockafellianOn`,
  `Papers.«arxiv-2604.00226».smoothedSupportRockafellian`,
  `Papers.«arxiv-2604.00226».smoothedSupportRockafellianOn`,
  `Papers.«arxiv-2604.00226».isRockafellian_smoothedSupportCorruptedRockafellian`.
* `Papers.«arxiv-2604.00226».lintegral_support_set_le_lintegral`,
  `Papers.«arxiv-2604.00226».memLp_of_memLp_top_of_integrable`,
  `Papers.«arxiv-2604.00226».integrable_smoothPosPart_mul_of_mem_probDensitySet`: global
  monotonicity `I_ε ≤ I` and `μ`-integrability on all of `Ξ` without `[IsFiniteMeasure μ]`.
* `Papers.«arxiv-2604.00226».supportIntegralPullback`,
  `Papers.«arxiv-2604.00226».supportRockafellianPullback`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedSupportCorruptedRockafellian_of_reflexive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedSupportCorruptedRockafellian_of_isBounded`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedSupportCorruptedRockafellian_of_coercive`,
  `Papers.«arxiv-2604.00226».exists_minimizer_smoothedSupportCorruptedRockafellian_univ`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.3: eq. (5.4), the integral monotonicity/finiteness
  remark (`Preprint.tex`, lines 1856–1860), and Theorem 5.4 (existence, lines 1864–1873, including
  `S_set = univ` with `ρ ∈ probDensitySet μ q` without `[IsFiniteMeasure μ]`).

## Source notes

* In `arXiv:2604.00226v2`, Section 5.3 Theorem 5.4 (`Preprint.tex`, lines 1864–1873) inherits the
  omission of a uniform lower bound on `g` even when `Z_ad` is bounded (`hg_bdd : ∃ c, ∀ u, c ≤ g u`
  is required in all Theorem 5.4 existence variants below).
* In `arXiv:2604.00226v2`, Section 5.3 Theorem 5.4 (`Preprint.tex`, lines 1844, 1864–1873) only
  assumes `ρ ∈ P` (`∫_Ξ ρ dμ = 1`) and `1 < κ`, which allows `κ * ∫_{S_set} ρ dμ ≤ 1` when `ρ`
  carries mass outside `S_set` (witnessed by `not_exists_minimizer_support_missing_kappa_integral`
  in `SupportCorruptionCounterexample`); existence on general `S_set` requires
  `hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ` (which holds automatically from `1 < κ` when `S_set = univ`).
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Smoothed support-corrupted objective, Rockafellian, and global integrability -/

section SupportCorruptedDefs

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- The smoothed support-corrupted objective functional `φ_ε^δ(z, γ)` (Section 5.3):
`f₀(z) + γ + κ ∫_{S_set} (g(s(η_ε(ξ), z)) - γ)_{+, δ} ρ(ξ) dμ(ξ)`. -/
noncomputable def smoothedSupportCorruptedObj (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) : EReal :=
  controlObj f₀ p +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal (smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ ξ) ∂μ : ℝ≥0∞) :
        EReal)

/-- Definitional formula for `smoothedSupportCorruptedObj`. -/
theorem smoothedSupportCorruptedObj_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) :
    smoothedSupportCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ η_ε p =
      controlObj f₀ p +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal (smoothPosPart ζ δ (g (s (η_ε ξ) p.1) - p.2) * ρ ξ) ∂μ : ℝ≥0∞) :
            EReal) := by rfl

/-- Identification of `smoothedSupportCorruptedObj` with `smoothedCorruptedObj` at fixed `ρ`. -/
theorem smoothedSupportCorruptedObj_eq_smoothedCorruptedObj (μ : Measure Ξ) (q q' : ℝ≥0∞)
    (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (p : Z × ℝ) :
    smoothedSupportCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ η_ε p =
      smoothedCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ η_ε p := by
  rw [smoothedSupportCorruptedObj_def, controlObj_def, smoothedCorruptedObj_def]

/-- The smoothed support-corrupted Rockafellian `Φ_ε^δ : (Z × ℝ) × L^{q'}(Ξ; Ξ) → EReal`
(eq. (5.4)). -/
noncomputable def smoothedSupportCorruptedRockafellian (μ : Measure Ξ) (q q' : ℝ≥0∞)
    (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × Lp Ξ q' μ) : EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) *
      ((∫⁻ ξ in S_set,
        ENNReal.ofReal
          (smoothPosPart ζ δ (g (s ((η_ε + p.2) ξ) p.1.1) - p.1.2) * ρ ξ) ∂μ : ℝ≥0∞) :
        EReal) +
    ((θ * H_bT p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_tb p.2

/-- Definitional formula for `smoothedSupportCorruptedRockafellian`. -/
theorem smoothedSupportCorruptedRockafellian_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × Lp Ξ q' μ) :
    smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p =
      f₀ p.1.1 + (p.1.2 : EReal) +
        (κ : EReal) *
          ((∫⁻ ξ in S_set,
            ENNReal.ofReal
              (smoothPosPart ζ δ (g (s ((η_ε + p.2) ξ) p.1.1) - p.1.2) * ρ ξ) ∂μ : ℝ≥0∞) :
            EReal) +
        ((θ * H_bT p.2 : ℝ) : EReal) + TauCeti.erealIndicator D_tb p.2 := by rfl

/-- When `0 ∈ D_tb` and `H_bT 0 = 0`, `smoothedSupportCorruptedRockafellian` is a Rockafellian for
`smoothedSupportCorruptedObj` anchored at `0`. -/
theorem isRockafellian_smoothedSupportCorruptedRockafellian {μ : Measure Ξ} {q q' : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ} {D_tb : Set (Lp Ξ q' μ)}
    (h0tb : (0 : Lp Ξ q' μ) ∈ D_tb) (hH0 : H_bT 0 = 0) :
    IsRockafellian (smoothedSupportCorruptedObj μ q q' S_set ζ δ κ f₀ g s ρ η_ε)
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb) 0 := by
  rw [isRockafellian_iff]; intro p
  rw [smoothedSupportCorruptedRockafellian_def, smoothedSupportCorruptedObj_def, controlObj_def,
    add_zero, hH0, mul_zero, EReal.coe_zero, add_zero, TauCeti.erealIndicator_of_mem h0tb, add_zero]

/-- If `tb ∉ D_tb`, `f₀` is proper, and `0 ≤ κ`, then `smoothedSupportCorruptedRockafellian`
evaluates to `⊤`. -/
theorem smoothedSupportCorruptedRockafellian_eq_top_of_notMem {μ : Measure Ξ} {q q' : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} (hκ : 0 ≤ κ)
    {f₀ : Z → EReal} (hf₀ : TauCeti.IsProper f₀) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ) (D_tb : Set (Lp Ξ q' μ))
    (p : (Z × ℝ) × Lp Ξ q' μ) (hp : p.2 ∉ D_tb) :
    smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p = ⊤ := by
  rw [smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_notMem hp]
  exact EReal.add_top_of_ne_bot (ereal_add_ne_bot_gamma (ereal_ne_bot_add_nonneg
    (ereal_add_ne_bot_gamma ((TauCeti.isProper_iff.mp hf₀).1 p.1.1) (EReal.coe_ne_bot p.1.2))
    (mul_nonneg (EReal.coe_nonneg.mpr hκ) (EReal.coe_ennreal_nonneg _))) (EReal.coe_ne_bot _))

/-- Admissible-domain variant `Φ_ε^δ` restricted to `Z_ad` for weak-strong `Γ`-convergence in the
support-only corruption setting. -/
noncomputable def smoothedSupportCorruptedRockafellianOn (Z_ad : Set Z) (μ : Measure Ξ)
    (q q' : ℝ≥0∞) (S_set : Set Ξ) (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ)
    (s : Ξ → Z → U) (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ)
    (D_tb : Set (Lp Ξ q' μ)) (p : (Z × ℝ) × Lp Ξ q' μ) : EReal := by
  classical
  exact if p.1.1 ∈ Z_ad then
    smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p
  else ⊤

/-- Evaluation of `smoothedSupportCorruptedRockafellianOn` inside `Z_ad`. -/
theorem smoothedSupportCorruptedRockafellianOn_of_mem {Z_ad : Set Z} {μ : Measure Ξ}
    {q q' : ℝ≥0∞} {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ}
    {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ}
    {D_tb : Set (Lp Ξ q' μ)} {p : (Z × ℝ) × Lp Ξ q' μ} (hp : p.1.1 ∈ Z_ad) :
    smoothedSupportCorruptedRockafellianOn Z_ad μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p =
      smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p := by
  classical simp [smoothedSupportCorruptedRockafellianOn, hp]

/-- Evaluation of `smoothedSupportCorruptedRockafellianOn` outside `Z_ad`. -/
theorem smoothedSupportCorruptedRockafellianOn_of_notMem {Z_ad : Set Z} {μ : Measure Ξ}
    {q q' : ℝ≥0∞} {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ} {f₀ : Z → EReal} {g : U → ℝ}
    {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H_bT : Lp Ξ q' μ → ℝ}
    {D_tb : Set (Lp Ξ q' μ)} {p : (Z × ℝ) × Lp Ξ q' μ} (hp : p.1.1 ∉ Z_ad) :
    smoothedSupportCorruptedRockafellianOn Z_ad μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT D_tb p =
      ⊤ := by
  classical simp [smoothedSupportCorruptedRockafellianOn, hp]

/-- The uncorrupted smoothed Rockafellian `Φ^δ` on `(Z × ℝ) × Lp Ξ q' μ` for Section 5.3,
agreeing with `smoothedObj ℙ μ ζ δ κ f₀ g s p.1` when `p.2 = 0` and taking `⊤` otherwise. -/
noncomputable def smoothedSupportRockafellian (ℙ μ : Measure Ξ) (q' : ℝ≥0∞) (ζ : ℝ → ℝ)
    (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × Lp Ξ q' μ) : EReal := by
  classical
  exact if p.2 = 0 then smoothedObj ℙ μ ζ δ κ f₀ g s p.1 else ⊤

/-- Evaluation of `smoothedSupportRockafellian` at `0`. -/
@[simp, grind =]
theorem smoothedSupportRockafellian_zero (ℙ μ : Measure Ξ) (q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) :
    smoothedSupportRockafellian ℙ μ q' ζ δ κ f₀ g s (p, 0) = smoothedObj ℙ μ ζ δ κ f₀ g s p := by
  classical simp [smoothedSupportRockafellian]

/-- Evaluation of `smoothedSupportRockafellian` away from `0`. -/
@[simp, grind =]
theorem smoothedSupportRockafellian_of_ne (ℙ μ : Measure Ξ) (q' : ℝ≥0∞) (ζ : ℝ → ℝ) (δ κ : ℝ)
    (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U) (p : Z × ℝ) {tb : Lp Ξ q' μ}
    (htb : tb ≠ 0) :
    smoothedSupportRockafellian ℙ μ q' ζ δ κ f₀ g s (p, tb) = ⊤ := by
  classical simp [smoothedSupportRockafellian, htb]

/-- Admissible-domain variant `Φ^δ` restricted to `Z_ad` on `(Z × ℝ) × Lp Ξ q' μ`. -/
noncomputable def smoothedSupportRockafellianOn (Z_ad : Set Z) (ℙ μ : Measure Ξ) (q' : ℝ≥0∞)
    (ζ : ℝ → ℝ) (δ κ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (p : (Z × ℝ) × Lp Ξ q' μ) : EReal := by
  classical
  exact if p.1.1 ∈ Z_ad then smoothedSupportRockafellian ℙ μ q' ζ δ κ f₀ g s p else ⊤

/-- Evaluation of `smoothedSupportRockafellianOn` inside `Z_ad`. -/
theorem smoothedSupportRockafellianOn_of_mem {Z_ad : Set Z} {ℙ μ : Measure Ξ} {q' : ℝ≥0∞}
    {ζ : ℝ → ℝ} {δ κ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {p : (Z × ℝ) × Lp Ξ q' μ} (hp : p.1.1 ∈ Z_ad) :
    smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s p =
      smoothedSupportRockafellian ℙ μ q' ζ δ κ f₀ g s p := by
  classical simp [smoothedSupportRockafellianOn, hp]

/-- Evaluation of `smoothedSupportRockafellianOn` outside `Z_ad`. -/
theorem smoothedSupportRockafellianOn_of_notMem {Z_ad : Set Z} {ℙ μ : Measure Ξ} {q' : ℝ≥0∞}
    {ζ : ℝ → ℝ} {δ κ : ℝ} {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    {p : (Z × ℝ) × Lp Ξ q' μ} (hp : p.1.1 ∉ Z_ad) :
    smoothedSupportRockafellianOn Z_ad ℙ μ q' ζ δ κ f₀ g s p = ⊤ := by
  classical simp [smoothedSupportRockafellianOn, hp]

/-- Monotonicity bound `I_ε[J_{+, δ}(z, γ; ω_ε(tb)) ρ] ≤ I[J_{+, δ}(z, γ; ω_ε(tb)) ρ]`
(`Preprint.tex`, display after eq. (5.4)). -/
theorem lintegral_support_set_le_lintegral (μ : Measure Ξ) {q q' : ℝ≥0∞} (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U) (ρ : Lp ℝ q μ) (η_ε tb : Lp Ξ q' μ)
    (z : Z) (γ : ℝ) :
    ∫⁻ ξ in S_set,
        ENNReal.ofReal (smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ) ∂μ ≤
      ∫⁻ ξ, ENNReal.ofReal (smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ) ∂μ :=
  setLIntegral_le_lintegral S_set _

omit [NormedAddCommGroup Ξ] in
/-- Interpolation from `L^∞ ∩ L¹` to `L^r` for every `1 ≤ r ≤ ⊤`, without assuming finite
measure. -/
theorem memLp_of_memLp_top_of_integrable {μ : Measure Ξ} {f : Ξ → ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    (htop : MemLp f ⊤ μ) (hint : Integrable f μ) : MemLp f r μ := by
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact htop
  have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr).ne'
  have hr1 : 1 ≤ r.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hr_top hr
  have hsub_nn : 0 ≤ r.toReal - 1 := sub_nonneg.mpr hr1
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 hr_top htop.aestronglyMeasurable]
  set M : ℝ≥0∞ := eLpNorm f ⊤ μ
  have hM : M < ⊤ := htop.eLpNorm_lt_top
  have hae : ∀ᵐ ξ ∂μ, ‖f ξ‖ₑ ≤ M := by
    simpa only [M, eLpNorm_exponent_top htop.aestronglyMeasurable] using
      eNorm_ae_le_eLpNormEssSup f μ
  have hle : (∫⁻ ξ, ‖f ξ‖ₑ ^ r.toReal ∂μ) ≤ M ^ (r.toReal - 1) * ∫⁻ ξ, ‖f ξ‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hsub_nn hM.ne).ne]
    refine lintegral_mono_ae (hae.mono fun ξ hξ ↦ ?_)
    calc ‖f ξ‖ₑ ^ r.toReal = ‖f ξ‖ₑ ^ ((r.toReal - 1) + 1) := by ring_nf
      _ = ‖f ξ‖ₑ ^ (r.toReal - 1) * ‖f ξ‖ₑ := by
          rw [ENNReal.rpow_add_of_nonneg (r.toReal - 1) 1 hsub_nn zero_le_one, ENNReal.rpow_one]
      _ ≤ M ^ (r.toReal - 1) * ‖f ξ‖ₑ :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hξ hsub_nn) zero_le
  exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hsub_nn hM.ne)
    hint.hasFiniteIntegral)

/-- Under `GrowthAssump g s` and `SmoothingKernelAssump ζ`, when `ρ ∈ probDensitySet μ q` and
`ω : Lp Ξ q' μ` with `1 ≤ q' ≤ ⊤`, the global support-corrupted smoothed integrand is `μ`-integrable
on all of `Ξ` (hence also on every subset `S_set`), without assuming `[IsFiniteMeasure μ]`. -/
theorem integrable_smoothPosPart_mul_of_mem_probDensitySet [BorelSpace Ξ] [NormedAddCommGroup Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} {s : Ξ → Z → U} (hgrowth : GrowthAssump g s)
    {ρ : Lp ℝ q μ} (hρ : ρ ∈ probDensitySet μ q)
    (z : Z) (γ : ℝ) (hmeas : Measurable (fun ξ ↦ g (s ξ z))) (ω : Lp Ξ q' μ) :
    Integrable (fun ξ ↦ smoothPosPart ζ δ (g (s (ω ξ) z) - γ) * ρ ξ) μ := by
  obtain ⟨ϱ, _, hϱ_bound⟩ := hgrowth.exists_bound
  obtain ⟨hρ_nn, hρ_top, hρ_int, -⟩ := mem_probDensitySet_iff.mp hρ
  have hq'_inv_le : q'⁻¹ ≤ 1 := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr (Fact.out : 1 ≤ q')
  have hp'_ge1 : 1 ≤ (1 - q'⁻¹)⁻¹ := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr (tsub_le_self : 1 - q'⁻¹ ≤ 1)
  have hholder : ENNReal.HolderTriple q' (1 - q'⁻¹)⁻¹ 1 :=
    ⟨by rw [inv_inv, add_tsub_cancel_of_le hq'_inv_le, inv_one]⟩
  have hmul_int : Integrable (fun ξ ↦ ‖ω ξ‖ * ρ ξ) μ := memLp_one_iff_integrable.mp
    (((Lp.memLp ω).norm).fun_mul (memLp_of_memLp_top_of_integrable hp'_ge1 hρ_top hρ_int))
  have hdom : Integrable (fun ξ ↦ (ϱ ‖z‖ * ‖ω ξ‖ + (|γ| + smoothPosPart ζ δ 0)) * ρ ξ) μ := by
    have h1 := (hmul_int.const_mul (ϱ ‖z‖)).add (hρ_int.const_mul (|γ| + smoothPosPart ζ δ 0))
    exact h1.congr (Eventually.of_forall fun ξ ↦ by dsimp [Pi.add_apply]; ring)
  have hcont_sm : Continuous (smoothPosPart ζ δ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothPosPart hζ hδ t).continuousAt
  refine hdom.mono' (((hcont_sm.measurable.comp_aemeasurable
    ((hmeas.comp_aemeasurable (Lp.aestronglyMeasurable ω).aemeasurable).sub
      aemeasurable_const)).aestronglyMeasurable).mul (Lp.aestronglyMeasurable ρ))
    (hρ_nn.mono fun ξ hξ_nn ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ_nn)]
  refine mul_le_mul_of_nonneg_right ?_ hξ_nn
  linarith [smoothPosPart_le_abs_add_zero hζ hδ (g (s (ω ξ) z) - γ),
    abs_sub (g (s (ω ξ) z)) γ, hϱ_bound (ω ξ) z]

end SupportCorruptedDefs

/-! ### Theorem 5.4: Existence of minimizers under support-only corruption -/

section SupportExistence

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]

/-- Pullback of the Lebesgue integral term in `smoothedSupportCorruptedRockafellian` along a
continuous linear embedding `emb₂ : P₂ →L[ℝ] Lp Ξ q' μ`. -/
noncomputable def supportIntegralPullback {P₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ : ℝ) (g : U → ℝ) (s : Ξ → Z → U) (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ)
    (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) (p : (Z × ℝ) × P₂) : EReal :=
  ((∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2) ξ) p.1.1) - p.1.2) * ρ ξ) ∂μ : ℝ≥0∞) : EReal)

/-- Pullback of `smoothedSupportCorruptedRockafellian` along `emb₂ : P₂ →L[ℝ] Lp Ξ q' μ`, excluding
indicator terms. -/
noncomputable def supportRockafellianPullback {P₂ : Type*} [NormedAddCommGroup P₂]
    [NormedSpace ℝ P₂] {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → EReal) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ)
    (p : (Z × ℝ) × P₂) : EReal :=
  f₀ p.1.1 + (p.1.2 : EReal) +
    (κ : EReal) * supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂ p +
    ((θ * H_bT (emb₂ p.2) : ℝ) : EReal)

/-- Sequential weak lower semicontinuity of `supportIntegralPullback` on `Z_ad × ℝ × P₂` using
`SolutionMapAssump s` and a.e. subsequence extraction `hsub₂` on `S_set`. -/
theorem isWeakSeqLowerSemicontinuousOn_supportIntegralPullback [BorelSpace Ξ]
    {P₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] (S_set : Set Ξ)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    (Z_ad : Set Z) {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s)
    (hg : TauCeti.IsWeakSeqLowerSemicontinuous (fun u ↦ (g u : EReal)))
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ)
    (η_ε : Lp Ξ q' μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ)
    (hsub₂ : ∀ {v : ℕ → P₂} {x : P₂},
      Tendsto (fun n ↦ toWeakSpace ℝ P₂ (v n)) atTop (𝓝 (toWeakSpace ℝ P₂ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (η_ε + emb₂ (v (φ k))) ξ) atTop (𝓝 ((η_ε + emb₂ x) ξ))) :
    TauCeti.IsWeakSeqLowerSemicontinuousOn
      (supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂)
      ((Z_ad ×ˢ univ) ×ˢ (univ : Set P₂)) := by
  have hg_meas : Measurable g := measurable_of_isWeakSeqLowerSemicontinuous hg
  rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
  intro p _ u _ hlim
  set F := supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂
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
  obtain ⟨φ, hφ, hae_η⟩ := hsub₂ (hw_lim.comp hσ.tendsto_atTop)
  let τ : ℕ → ℕ := fun k ↦ σ (φ k)
  have hτ : StrictMono τ := hσ.comp hφ
  have hae_pointwise : ∀ᵐ ξ ∂(μ.restrict S_set),
      ENNReal.ofReal (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2) ξ) p.1.1) - p.1.2) * ρ ξ) ≤
      liminf (fun k ↦ ENNReal.ofReal
        (smoothPosPart ζ δ (g (s ((η_ε + emb₂ (u (τ k)).2) ξ) (u (τ k)).1.1) - (u (τ k)).1.2) *
          ρ ξ)) atTop := by
    filter_upwards [hae_η, hρ_nn] with ξ hη_ξ hξ_nn
    have hg_lim := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hg
      (hs.weak_tendsto hη_ξ (hz_lim.comp hτ.tendsto_atTop))
    have hneg_γ : liminf (fun k ↦ (-(u (τ k)).1.2 : EReal)) atTop = (-p.1.2 : EReal) :=
      ((continuous_coe_real_ereal.tendsto (-p.1.2)).comp
        (hγ_lim.comp hτ.tendsto_atTop).neg).liminf_eq
    have hsub_lim : ((g (s ((η_ε + emb₂ p.2) ξ) p.1.1) - p.1.2 : ℝ) : EReal) ≤
        liminf (fun k ↦ ((g (s ((η_ε + emb₂ (u (τ k)).2) ξ) (u (τ k)).1.1) -
          (u (τ k)).1.2 : ℝ) : EReal)) atTop := by
      simpa only [Pi.add_def, sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using
        (add_le_add hg_lim hneg_γ.ge).trans EReal.le_liminf_add
    exact ofReal_mul_le_liminf_ofReal (smoothPosPart_nonneg hζ hδ _)
      (fun _ ↦ smoothPosPart_nonneg hζ hδ _) hξ_nn (fun _ ↦ hξ_nn)
      (smoothPosPart_le_liminf_of_le_liminf hζ hδ hsub_lim) tendsto_const_nhds
  have hmeas_k : ∀ k : ℕ, AEMeasurable (fun ξ ↦ ENNReal.ofReal
      (smoothPosPart ζ δ (g (s ((η_ε + emb₂ (u (τ k)).2) ξ) (u (τ k)).1.1) - (u (τ k)).1.2) *
        ρ ξ)) (μ.restrict S_set) := fun k ↦
    (aemeasurable_smoothPosPart_mul_Lp hζ hδ hg_meas hs.measurable_fst
      (u (τ k)).1.1 (u (τ k)).1.2 (η_ε + emb₂ (u (τ k)).2) ρ).restrict
  have hfatou : F p ≤ liminf (fun k ↦ F (u (τ k))) atTop := by
    dsimp only [F, supportIntegralPullback]
    rw [← coe_ennreal_liminf_eq_gamma]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      ((lintegral_mono_ae hae_pointwise).trans (lintegral_liminf_le' hmeas_k))
  have hupper_tendsto :
      Tendsto (fun k ↦ ((r + 1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
    (continuous_coe_real_ereal.tendsto r).comp (by
      have h := (tendsto_const_nhds (x := r)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rwa [add_zero] at h)
  exact hfatou.trans ((liminf_le_liminf
    (Eventually.of_forall fun k ↦ (hσ_lt (φ k)).le)).trans_eq hupper_tendsto.liminf_eq)

/-- Norm coercivity of `supportRockafellianPullback` on `(Z_ad ×ˢ univ) ×ˢ univ` when `Z_ad` is
bounded or `f₀` is norm-coercive on `Z_ad`, `g` is bounded below, `0 < δ`, `0 < θ`, `ρ` is
nonnegative and integrable on `S_set` with `1 < κ * ∫ ξ in S_set, ρ ξ ∂μ`, and `H_bT ∘ emb₂` is
nonnegative and norm-coercive on `P₂`. -/
theorem isNormCoerciveOn_supportRockafellianPullback
    {P₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ_pos : 0 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    {f₀ : Z → EReal} {g : U → ℝ} (s : Ξ → Z → U)
    (hf₀_proper : TauCeti.IsProper f₀) (hf₀_lsc : TauCeti.IsWeakSeqLowerSemicontinuous f₀)
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ)
    (η_ε : Lp Ξ q' μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ) {H_bT : Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : P₂, 0 ≤ H_bT (emb₂ w))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₂ ↦ (H_bT (emb₂ w) : EReal))) :
    TauCeti.IsNormCoerciveOn
      (supportRockafellianPullback S_set ζ δ κ θ f₀ g s ρ η_ε H_bT emb₂)
      ((Z_ad ×ˢ univ) ×ˢ (univ : Set P₂)) := by
  obtain ⟨c, hc⟩ := hg_bdd
  set m : ℝ := ∫ ξ in S_set, ρ ξ ∂μ
  set C_δ : ℝ := δ * smoothingLowerConst ζ
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae hρ_nn
  have hsm_lb : ∀ x : ℝ, x - C_δ ≤ smoothPosPart ζ δ x := fun x ↦ by
    linarith [(smoothPosPart_sub_posPart_bounds hζ hδ x).1, le_max_right (0 : ℝ) x]
  obtain ⟨m₀, hm₀⟩ := exists_lower_bound_on_of_iInf_ne_bot
    (TauCeti.iInf_ne_bot_of_isWeakSeqLowerSemicontinuousOn hZ hZad_ne
      (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      (hf₀_lsc.isWeakSeqLowerSemicontinuousOn Z_ad) hZ_coerc
      fun z _ ↦ (TauCeti.isProper_iff.mp hf₀_proper).1 z)
  rw [TauCeti.isNormCoerciveOn_iff]
  intro t
  set r₀ : ℝ := min 0 (min (c - C_δ) (κ * m * (c - C_δ)))
  have hZ_sub_bdd : IsBounded {z ∈ Z_ad | f₀ z ≤ ((t - r₀ : ℝ) : EReal)} := by
    rcases hZ_coerc with hB | hC
    · exact hB.subset fun _ hz ↦ hz.1
    · exact TauCeti.isNormCoerciveOn_iff.mp hC (t - r₀)
  set M_γ : ℝ :=
    max (|t - m₀|) (max (|c - C_δ|) (|(t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1)|))
  refine ((hZ_sub_bdd.prod (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M_γ))).prod
    (TauCeti.isNormCoercive_iff.mp hH_coerc ((t - m₀ - r₀) / θ))).subset
    fun p ⟨hpC, hp_le⟩ ↦ ?_
  set I : ℝ≥0∞ := ∫⁻ ξ in S_set, ENNReal.ofReal
    (smoothPosPart ζ δ (g (s ((η_ε + emb₂ p.2) ξ) p.1.1) - p.1.2) * ρ ξ) ∂μ
  set Hval : ℝ := H_bT (emb₂ p.2)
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
    conv_lhs => rw [← ENNReal.ofReal_toReal hI_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg]
  have hf_ne_top : f₀ p.1.1 ≠ ⊤ := fun hftop ↦ by
    rw [hftop, hI_coe, ← EReal.coe_mul,
      EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe] at hbound
    exact not_le_of_gt (EReal.coe_lt_top t) hbound
  lift f₀ p.1.1 to ℝ using ⟨hf_ne_top, hf_ne_bot⟩ with fz hfz
  rw [hI_coe, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hbound
  have hm₀_fz : m₀ ≤ fz := EReal.coe_le_coe_iff.mp (hfz ▸ hm₀ p.1.1 hpC.1.1)
  have hρ_lintegral : ∫⁻ ξ in S_set, ENNReal.ofReal (ρ ξ) ∂μ = ENNReal.ofReal m :=
    (ofReal_integral_eq_lintegral_ofReal hρ_int hρ_nn).symm
  have hI_ge_ofReal : ENNReal.ofReal ((c - C_δ - p.1.2) * m) ≤ I := by
    rcases le_or_gt (c - C_δ - p.1.2) 0 with hnp | hpos
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnp hm_nn)]; exact bot_le
    · rw [ENNReal.ofReal_mul hpos.le, ← hρ_lintegral,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS, hρ_nn] with ξ _ hξ_nn
      rw [← ENNReal.ofReal_mul hpos.le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hξ_nn)
      linarith [hsm_lb (g (s ((η_ε + emb₂ p.2) ξ) p.1.1) - p.1.2),
        hc (s ((η_ε + emb₂ p.2) ξ) p.1.1)]
  have hI_toReal_ge : (c - C_δ - p.1.2) * m ≤ I.toReal := by
    have h1 := ENNReal.toReal_mono hI_ne_top hI_ge_ofReal
    rcases le_or_gt 0 (c - C_δ - p.1.2) with hnn | hneg
    · rwa [ENNReal.toReal_ofReal (mul_nonneg hnn hm_nn)] at h1
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hm_nn).trans ENNReal.toReal_nonneg
  have hI_toReal_nn : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hr₀_le : r₀ ≤ p.1.2 + κ * I.toReal := by
    rcases le_or_gt 0 p.1.2 with hnn | hneg
    · exact (min_le_left 0 _).trans (by nlinarith)
    · rcases le_or_gt (c - C_δ) p.1.2 with hle | hlt
      · exact ((min_le_right 0 _).trans (min_le_left _ _)).trans (by nlinarith)
      · exact ((min_le_right 0 _).trans (min_le_right _ _)).trans (by nlinarith)
  have hγ_hi : p.1.2 ≤ t - m₀ := by nlinarith
  have hγ_lo : -M_γ ≤ p.1.2 := by
    rcases le_or_gt (c - C_δ) p.1.2 with hle | hlt
    · linarith [neg_le_abs (c - C_δ),
        le_max_right (|t - m₀|) (max (|c - C_δ|)
          (|(t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1)|)),
        le_max_left (|c - C_δ|) (|(t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1)|)]
    · have hdiv : -p.1.2 ≤ (t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1) :=
        (le_div_iff₀ (sub_pos.mpr hκm)).mpr (by nlinarith)
      linarith [hdiv.trans (le_abs_self _),
        le_max_right (|t - m₀|) (max (|c - C_δ|)
          (|(t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1)|)),
        le_max_right (|c - C_δ|) (|(t - m₀ - κ * m * (c - C_δ)) / (κ * m - 1)|)]
  refine ⟨⟨⟨hpC.1.1, ?_⟩, ?_⟩, ?_⟩
  · rw [← hfz]; exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨hγ_lo, (hγ_hi.trans (le_abs_self _)).trans (le_max_left _ _)⟩
  · exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hθ).mpr (by nlinarith))

/-- Existence of a minimizer for `supportRockafellianPullback` on `(Z_ad ×ˢ univ) ×ˢ univ` in
reflexive spaces `Z` and `P₂`. -/
theorem exists_minimizer_supportRockafellianPullback [BorelSpace Ξ]
    {P₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ_pos : 0 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hP₂ : Surjective (NormedSpace.inclusionInDoubleDual ℝ P₂))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ)
    (η_ε : Lp Ξ q' μ) (emb₂ : P₂ →L[ℝ] Lp Ξ q' μ)
    (hsub₂ : ∀ {v : ℕ → P₂} {x : P₂},
      Tendsto (fun n ↦ toWeakSpace ℝ P₂ (v n)) atTop (𝓝 (toWeakSpace ℝ P₂ x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict S_set),
        Tendsto (fun k ↦ (η_ε + emb₂ (v (φ k))) ξ) atTop (𝓝 ((η_ε + emb₂ x) ξ)))
    {H_bT : Lp Ξ q' μ → ℝ} (hH_nn : ∀ w : P₂, 0 ≤ H_bT (emb₂ w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w : P₂ ↦ (H_bT (emb₂ w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w : P₂ ↦ (H_bT (emb₂ w) : EReal))) :
    ∃ qStar ∈ (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set P₂),
      IsMinOn (supportRockafellianPullback S_set ζ δ κ θ f₀ g s ρ η_ε H_bT emb₂)
        ((Z_ad ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set P₂)) qStar := by
  have hTotal := surjective_inclusionInDoubleDual_prod (surjective_inclusionInDoubleDual_prod hZ
    (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))) hP₂
  set C : Set ((Z × ℝ) × P₂) := (Z_ad ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set P₂)
  have hΨ_lsc : TauCeti.IsWeakSeqLowerSemicontinuousOn
      (supportRockafellianPullback S_set ζ δ κ θ f₀ g s ρ η_ε H_bT emb₂) C := by
    have hf₀_p : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : (Z × ℝ) × P₂ ↦ f₀ p.1.1) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hfg.weakLsc_f₀
          (tendsto_toWeakSpace_prod_iff.mp (tendsto_toWeakSpace_prod_iff.mp hl).1).1
    have hγ_p : TauCeti.IsWeakSeqLowerSemicontinuous (fun p : (Z × ℝ) × P₂ ↦ (p.1.2 : EReal)) :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun q _ hl ↦ (((continuous_coe_real_ereal.tendsto
        q.1.2).comp (tendsto_toWeakSpace_real_iff.mp (tendsto_toWeakSpace_prod_iff.mp
          (tendsto_toWeakSpace_prod_iff.mp hl).1).2)).liminf_eq).ge
    have hH_p : TauCeti.IsWeakSeqLowerSemicontinuous
        (fun p : (Z × ℝ) × P₂ ↦ ((θ * H_bT (emb₂ p.2) : ℝ) : EReal)) := by
      have hsub : TauCeti.IsWeakSeqLowerSemicontinuous
          (fun p : (Z × ℝ) × P₂ ↦ (H_bT (emb₂ p.2) : EReal)) :=
        TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hl ↦
          TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_lsc (tendsto_toWeakSpace_prod_iff.mp hl).2
      simpa only [EReal.coe_mul] using hsub.const_mul hθ.le
    have hI_on := isWeakSeqLowerSemicontinuousOn_supportIntegralPullback S_set hζ hδ Z_ad hs
      hfg.weakLsc_g hρ_nn η_ε emb₂ hsub₂
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
    intro q hqC u huC hl
    have hI_mul : (κ : EReal) * supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂ q ≤
        liminf (fun n ↦ (κ : EReal) *
          supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂ (u n)) atTop := by
      rw [EReal.liminf_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hκ_pos.le)
        (EReal.coe_ne_top κ)]
      exact mul_le_mul_of_nonneg_left
        (TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp hI_on hqC huC hl)
        (EReal.coe_nonneg.mpr hκ_pos.le)
    have h123 : f₀ q.1.1 + (q.1.2 : EReal) +
          (κ : EReal) * supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂ q ≤
        liminf (fun n ↦ f₀ (u n).1.1 + ((u n).1.2 : EReal) +
          (κ : EReal) * supportIntegralPullback S_set ζ δ g s ρ η_ε emb₂ (u n)) atTop := by
      have h := (add_le_add (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (hf₀_p.add hγ_p) hl)
        hI_mul).trans EReal.le_liminf_add
      rwa [Pi.add_def] at h
    have hfull := (add_le_add h123 (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_p hl)).trans
      EReal.le_liminf_add
    rw [Pi.add_def] at hfull
    simpa only [supportRockafellianPullback] using hfull
  obtain ⟨qStar, hqStarC, hmin_Ψ, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    hTotal ((hZad_ne.prod univ_nonempty).prod univ_nonempty)
    (isWeakSeqClosed_prod (isWeakSeqClosed_prod (hZad_closed.isWeakSeqClosed_of_convex hZad_conv)
      TauCeti.isWeakSeqClosed_univ) TauCeti.isWeakSeqClosed_univ)
    hΨ_lsc (Or.inr (isNormCoerciveOn_supportRockafellianPullback hS hζ hδ hκ_pos hθ hZ hZad_ne
      hZad_closed hZad_conv s hfg.proper_f₀ hfg.weakLsc_f₀ hZ_coerc hg_bdd hρ_nn hρ_int hκm
      η_ε emb₂ hH_nn hH_coerc))
  exact ⟨qStar, hqStarC, hmin_Ψ⟩

/-- Theorem 5.4 (reflexive `Lp` complement, general `S_set`): existence of a minimizer for
`smoothedSupportCorruptedRockafellian` over `Z_ad × ℝ × 𝐓_ε`. -/
theorem exists_minimizer_smoothedSupportCorruptedRockafellian_of_reflexive [BorelSpace Ξ]
    {Wb : Type*} [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ_pos : 0 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    (hLp_q' : Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp Ξ q' (μ.restrict S_setᶜ))))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ) (η_ε : Lp Ξ q' μ)
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H_bT : Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ),
      0 ≤ H_bT (enrichedEmbedCLM hS ιWb S_η w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp Ξ q' μ),
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), tbStar) ≤
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), tb) := by
  obtain ⟨qStar, hqStarC, hmin_Ψ⟩ := exists_minimizer_supportRockafellianPullback hS hζ hδ hκ_pos
    hθ hZ hZad_ne hZad_closed hZad_conv (enrichedSpace_reflexive hWb S_η hLp_q') hs hfg hZ_coerc
    hg_bdd hρ_nn hρ_int hκm η_ε (enrichedEmbedCLM hS ιWb S_η)
    (fun hlim ↦ exists_subseq_ae_tendsto_add_enrichedEmbedCLM hS hιWb S_η η_ε hlim)
    hH_nn hH_lsc hH_coerc
  set D_tb := (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ))
  have htbStar : enrichedEmbedCLM hS ιWb S_η qStar.2 ∈ D_tb :=
    mem_enrichedRange_iff.mpr ⟨qStar.2, rfl⟩
  refine ⟨qStar.1.1, hqStarC.1.1, qStar.1.2, enrichedEmbedCLM hS ιWb S_η qStar.2, htbStar,
    fun z hz γ tb ↦ ?_⟩
  by_cases hmem : tb ∈ D_tb
  · obtain ⟨w, rfl⟩ := mem_enrichedRange_iff.mp hmem
    have hle := isMinOn_iff.mp hmin_Ψ ((z, γ), w) ⟨⟨hz, mem_univ γ⟩, mem_univ w⟩
    simp only [supportRockafellianPullback, supportIntegralPullback] at hle
    rw [smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htbStar, add_zero,
      smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem hmem, add_zero]
    exact hle
  · rw [smoothedSupportCorruptedRockafellian_eq_top_of_notMem hκ_pos.le hfg.proper_f₀
      g s ρ η_ε H_bT D_tb ((z, γ), tb) hmem]
    exact le_top

section UniformConvexXi

variable [CompleteSpace Ξ] [UniformConvexSpace Ξ]

/-- Theorem 5.4 (bounded `Z_ad` case, uniformly convex `Ξ`, `1 < q' < ⊤`). -/
theorem exists_minimizer_smoothedSupportCorruptedRockafellian_of_isBounded [BorelSpace Ξ]
    {Wb : Type*} [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] (hq' : 1 < q') (hq'_top : q' ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ_pos : 0 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hZad_bdd : IsBounded Z_ad)
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ) (η_ε : Lp Ξ q' μ)
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H_bT : Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ),
      0 ≤ H_bT (enrichedEmbedCLM hS ιWb S_η w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp Ξ q' μ),
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), tbStar) ≤
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), tb) :=
  exists_minimizer_smoothedSupportCorruptedRockafellian_of_reflexive hS hζ hδ hκ_pos hθ hZ
    hZad_ne hZad_closed hZad_conv hWb
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq' hq'_top)
    hs hfg (Or.inl hZad_bdd) hg_bdd hρ_nn hρ_int hκm η_ε hιWb S_η hH_nn hH_lsc hH_coerc

/-- Theorem 5.4 (coercive `f₀` case, uniformly convex `Ξ`, `1 < q' < ⊤`). -/
theorem exists_minimizer_smoothedSupportCorruptedRockafellian_of_coercive [BorelSpace Ξ]
    {Wb : Type*} [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')] (hq' : 1 < q') (hq'_top : q' ≠ ⊤)
    {S_set : Set Ξ} (hS : MeasurableSet S_set)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ_pos : 0 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hf₀_coerc : TauCeti.IsNormCoerciveOn f₀ Z_ad) (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hκm : 1 < κ * ∫ ξ in S_set, ρ ξ ∂μ) (η_ε : Lp Ξ q' μ)
    {ιWb : Wb →L[ℝ] Lp Ξ q' (μ.restrict S_set)} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' (μ.restrict S_set))) [FiniteDimensional ℝ S_η]
    {H_bT : Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ w : Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ),
      0 ≤ H_bT (enrichedEmbedCLM hS ιWb S_η w))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive (fun w :
        Wb × S_η × Lp Ξ q' (μ.restrict S_setᶜ) ↦
      (H_bT (enrichedEmbedCLM hS ιWb S_η w) : EReal))) :
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ,
      ∃ tbStar ∈ (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp Ξ q' μ),
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((zStar, γStar), tbStar) ≤
          smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
            (enrichedRange hS ιWb S_η : Set (Lp Ξ q' μ)) ((z, γ), tb) :=
  exists_minimizer_smoothedSupportCorruptedRockafellian_of_reflexive hS hζ hδ hκ_pos hθ hZ
    hZad_ne hZad_closed hZad_conv hWb
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq' hq'_top)
    hs hfg (Or.inr hf₀_coerc) hg_bdd hρ_nn hρ_int hκm η_ε hιWb S_η hH_nn hH_lsc hH_coerc

end UniformConvexXi

/-- Theorem 5.4 (`S_set = univ` specialization, `Preprint.tex`, lines 1856–1860): when `Wb`
embeds compactly into `Lp Ξ q' μ` on all of `Ξ` and `ρ ∈ probDensitySet μ q`, existence of a
minimizer holds directly on `Z_ad × ℝ × (range ιWb ⊔ S_η)` without `ApproxSubspacesAssump`,
without `[IsFiniteMeasure μ]`, and using `1 < κ` directly. -/
theorem exists_minimizer_smoothedSupportCorruptedRockafellian_univ [BorelSpace Ξ]
    {Wb : Type*} [NormedAddCommGroup Wb] [NormedSpace ℝ Wb]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [OpensMeasurableSpace U]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q')]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : 1 < κ) (hθ : 0 < θ)
    {Z_ad : Set Z} (hZ : Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    (hZad_ne : Z_ad.Nonempty) (hZad_closed : IsClosed Z_ad) (hZad_conv : Convex ℝ Z_ad)
    (hWb : Surjective (NormedSpace.inclusionInDoubleDual ℝ Wb))
    {f₀ : Z → EReal} {g : U → ℝ} {s : Ξ → Z → U}
    (hs : SolutionMapAssump s) (hfg : ObjectiveAssump f₀ (fun u ↦ (g u : EReal)))
    (hZ_coerc : IsBounded Z_ad ∨ TauCeti.IsNormCoerciveOn f₀ Z_ad)
    (hg_bdd : ∃ c : ℝ, ∀ u : U, c ≤ g u)
    {ρ : Lp ℝ q μ} (hρ : ρ ∈ probDensitySet μ q) (η_ε : Lp Ξ q' μ)
    {ιWb : Wb →L[ℝ] Lp Ξ q' μ} (hιWb : IsCompactOperator ιWb)
    (S_η : Submodule ℝ (Lp Ξ q' μ)) [FiniteDimensional ℝ S_η]
    {H_bT : Lp Ξ q' μ → ℝ}
    (hH_nn : ∀ p : Wb × S_η, 0 ≤ H_bT (ιWb p.1 + (p.2 : Lp Ξ q' μ)))
    (hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : Wb × S_η ↦ (H_bT (ιWb p.1 + (p.2 : Lp Ξ q' μ)) : EReal)))
    (hH_coerc : TauCeti.IsNormCoercive
      (fun p : Wb × S_η ↦ (H_bT (ιWb p.1 + (p.2 : Lp Ξ q' μ)) : EReal))) :
    let Tb_ε := LinearMap.range ιWb.toLinearMap ⊔ S_η
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε : Set (Lp Ξ q' μ)),
      ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp Ξ q' μ),
        smoothedSupportCorruptedRockafellian μ q q' univ ζ δ κ θ f₀ g s ρ η_ε H_bT
          (Tb_ε : Set (Lp Ξ q' μ)) ((zStar, γStar), tbStar) ≤
        smoothedSupportCorruptedRockafellian μ q q' univ ζ δ κ θ f₀ g s ρ η_ε H_bT
          (Tb_ε : Set (Lp Ξ q' μ)) ((z, γ), tb) := by
  let emb : (Wb × S_η) →L[ℝ] Lp Ξ q' μ :=
    ιWb.comp (ContinuousLinearMap.fst ℝ Wb S_η) +
      S_η.subtypeL.comp (ContinuousLinearMap.snd ℝ Wb S_η)
  have hemb_comp : IsCompactOperator emb :=
    (hιWb.comp_clm (ContinuousLinearMap.fst ℝ Wb S_η)).add
      ((isCompactOperator_subtypeL_of_finiteDimensional S_η).comp_clm
        (ContinuousLinearMap.snd ℝ Wb S_η))
  have hsub₂ : ∀ {v : ℕ → Wb × S_η} {x : Wb × S_η},
      Tendsto (fun n ↦ toWeakSpace ℝ (Wb × S_η) (v n)) atTop (𝓝 (toWeakSpace ℝ (Wb × S_η) x)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ξ ∂(μ.restrict (univ : Set Ξ)),
        Tendsto (fun k ↦ (η_ε + emb (v (φ k))) ξ) atTop (𝓝 ((η_ε + emb x) ξ)) := by
    intro v x hlim
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
      (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hemb_comp hlim)).exists_seq_tendsto_ae
    refine ⟨φ, hφ_mono, ?_⟩
    rw [Measure.restrict_univ]
    filter_upwards [hφ_ae, ae_all_iff.mpr fun k ↦ Lp.coeFn_add η_ε (emb (v (φ k))),
      Lp.coeFn_add η_ε (emb x)] with ξ hξ hk hx
    rw [hx, Pi.add_apply]
    exact (tendsto_const_nhds.add hξ).congr fun k ↦ (by rw [hk k, Pi.add_apply])
  obtain ⟨hρ_nn, -, hρ_int, hρ_int1⟩ := mem_probDensitySet_iff.mp hρ
  obtain ⟨qStar, hqStarC, hmin_Ψ⟩ := exists_minimizer_supportRockafellianPullback MeasurableSet.univ
    hζ hδ (zero_lt_one.trans hκ) hθ hZ hZad_ne hZad_closed hZad_conv
    (surjective_inclusionInDoubleDual_prod hWb
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional)
    hs hfg hZ_coerc hg_bdd (by rwa [Measure.restrict_univ]) (by rwa [integrableOn_univ])
    (by rwa [setIntegral_univ, hρ_int1, mul_one]) η_ε emb hsub₂ hH_nn hH_lsc hH_coerc
  intro Tb_ε
  have hrange : (LinearMap.range emb.toLinearMap : Set (Lp Ξ q' μ)) = (Tb_ε : Set (Lp Ξ q' μ)) := by
    ext f
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Submodule.mem_sup, Prod.exists, emb, Tb_ε]
    exact ⟨fun ⟨w, v, h⟩ ↦ ⟨ιWb w, ⟨w, rfl⟩, v.1, v.2, h⟩,
      fun ⟨_, ⟨w, rfl⟩, v, hv, h⟩ ↦ ⟨w, ⟨v, hv⟩, h⟩⟩
  have htbStar : emb qStar.2 ∈ (Tb_ε : Set (Lp Ξ q' μ)) := by rw [← hrange]; exact ⟨qStar.2, rfl⟩
  refine ⟨qStar.1.1, hqStarC.1.1, qStar.1.2, emb qStar.2, htbStar, fun z hz γ tb ↦ ?_⟩
  by_cases hmem : tb ∈ (Tb_ε : Set (Lp Ξ q' μ))
  · obtain ⟨w, rfl⟩ := (by rwa [← SetLike.mem_coe, hrange] : tb ∈ LinearMap.range emb.toLinearMap)
    have hle := isMinOn_iff.mp hmin_Ψ ((z, γ), w) ⟨⟨hz, mem_univ γ⟩, mem_univ w⟩
    simp only [supportRockafellianPullback, supportIntegralPullback] at hle
    rw [smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem htbStar, add_zero,
      smoothedSupportCorruptedRockafellian_def, TauCeti.erealIndicator_of_mem hmem, add_zero]
    exact hle
  · rw [smoothedSupportCorruptedRockafellian_eq_top_of_notMem (zero_le_one.trans hκ.le)
      hfg.proper_f₀ g s ρ η_ε H_bT (Tb_ε : Set (Lp Ξ q' μ)) ((z, γ), tb) hmem]
    exact le_top

end SupportExistence

end Papers.arxiv_2604_00226
