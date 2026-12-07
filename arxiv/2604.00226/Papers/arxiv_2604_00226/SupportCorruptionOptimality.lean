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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2604_00226.CorruptedCalculus
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.PerturbationSpaces
public import Papers.arxiv_2604_00226.Preliminaries
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability
public import Papers.arxiv_2604_00226.SupportCorruption
public import Papers.arxiv_2604_00226.UncorruptedObjectives

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.MoscoConvergence
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2604_00226.ConstrainedRockafellians
import Papers.arxiv_2604_00226.SupportCorruptionGamma
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5.3 (Theorem 5.5): First-Order Optimality Conditions for Support Corruption

This module formalizes the Fréchet differentiability assumptions and first-order necessary
optimality conditions (Theorem 5.5) for support-only corruptions in Section 5.3 of Antil, Bustos,
Carney, and Venegas (`arXiv:2604.00226v2`, `Preprint.tex`, lines 1878–1900), together with an
unconditional non-degenerate joint-hypothesis non-vacuity witness covering existence, optimality,
and weak-strong `Γ`-convergence on both `S_set` and `Set.univ`.

## Main declarations

* `Papers.«arxiv-2604.00226».SupportDiffAssump`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.hasFDerivAt_f₀`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.hasFDerivAt_s_tb`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.hasFDerivAt_s_z`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.qoiLp_comp_stateLp_ae_eq`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.memLp_qoi_comp_s`,
  `Papers.«arxiv-2604.00226».SupportDiffAssump.toDifferentiabilityAssump`.
* `Papers.«arxiv-2604.00226».smoothedSupportCorruptedAuxObj`,
  `Papers.«arxiv-2604.00226».smoothedSupportCorruptedAuxObj_def`.
* `Papers.«arxiv-2604.00226».optimality_support_z`,
  `Papers.«arxiv-2604.00226».optimality_support_gamma`,
  `Papers.«arxiv-2604.00226».optimality_support_tb`,
  `Papers.«arxiv-2604.00226».optimality_conditions_smoothedSupportCorruptedRockafellian`
  and its `_paperDomains`, `_univ`, and `_univ_paperDomains` specializations.
* `Papers.«arxiv-2604.00226».supportDiffAssump_of_clm`,
  `Papers.«arxiv-2604.00226».witness_supportCorruption`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 5.3 (lines 1878–1900): Theorem 5.5 and its specialization to
  `S_set = univ` without `[IsFiniteMeasure μ]` (`Preprint.tex`, lines 1856–1860).
-/

public section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Differentiability assumptions for support-only corruption -/

section SupportDifferentiability

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Fréchet differentiability assumptions on `H_bT`, `f₀`, `s`, and `g` in the support-only
corruption setting (`Preprint.tex`, lines 1878–1879). -/
structure SupportDiffAssump (μ : Measure Ξ) (q' p : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    (H_bT : Lp Ξ q' μ → ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (η_ε : Lp Ξ q' μ) (Z_ad V : Set Z) : Prop where
  /-- `H_bT` is Fréchet differentiable on `Lp Ξ q' μ`. -/
  diff_H : Differentiable ℝ H_bT
  /-- For every perturbation `tb` and `z ∈ V`, `ξ ↦ s ((η_ε + tb) ξ) z` lies in `L^p(Ξ, μ; U)`. -/
  memLp_s : ∀ (tb : Lp Ξ q' μ) {z : Z}, z ∈ V → MemLp (fun ξ ↦ s ((η_ε + tb) ξ) z) p μ
  /-- `V` is an open neighborhood in `Z`. -/
  open_V : IsOpen V
  /-- The admissible control set `Z_ad` is contained in `V`. -/
  subset_V : Z_ad ⊆ V
  /-- `f₀` is Fréchet differentiable on `V`. -/
  diffOn_f₀ : DifferentiableOn ℝ f₀ V
  /-- For each `z ∈ Z_ad`, `tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z)` is differentiable. -/
  diff_s_tb : ∀ (tb : Lp Ξ q' μ) {z : Z}, z ∈ Z_ad →
    DifferentiableAt ℝ (fun tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z)) tb
  /-- For each `tb`, `z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z')` is differentiable on `V`. -/
  diff_s_z : ∀ (tb : Lp Ξ q' μ) {z : Z}, z ∈ V →
    DifferentiableAt ℝ (fun z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z')) z
  /-- For every `u : Lp U p μ`, `ξ ↦ g (u ξ)` lies in `L^{q'}(Ξ, μ)`. -/
  memLp_g : ∀ u : Lp U p μ, MemLp (fun ξ ↦ g (u ξ)) q' μ
  /-- The Nemytskii operator `qoiLp μ q' g : Lp U p μ → Lp ℝ q' μ` is Fréchet differentiable. -/
  diff_g : Differentiable ℝ (qoiLp μ (p := p) q' g)

namespace SupportDiffAssump

variable {μ : Measure Ξ} {q' p : ℝ≥0∞} [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
  {η_ε : Lp Ξ q' μ} {Z_ad V : Set Z}

/-- Fréchet derivative of `f₀` at any `z ∈ V`. -/
theorem hasFDerivAt_f₀ (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) : HasFDerivAt f₀ (fderiv ℝ f₀ z) z :=
  (h.diffOn_f₀.differentiableAt (h.open_V.mem_nhds hz)).hasFDerivAt

/-- Partial Fréchet derivative of `s` with respect to `tb` at any `z ∈ Z_ad`. -/
theorem hasFDerivAt_s_tb (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ Z_ad) :
    HasFDerivAt (fun tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z))
      (fderivStateTb μ p s η_ε tb z) tb := by
  rw [fderivStateTb_def]
  exact (h.diff_s_tb tb hz).hasFDerivAt

/-- Partial Fréchet derivative of `s` with respect to `z` at any `z ∈ V`. -/
theorem hasFDerivAt_s_z (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) :
    HasFDerivAt (fun z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z'))
      (fderivStateZ μ p s η_ε tb z) z := by
  rw [fderivStateZ_def]
  exact (h.diff_s_z tb hz).hasFDerivAt

/-- Under `SupportDiffAssump`, for `z ∈ V`, `ξ ↦ g (s ((η_ε + tb) ξ) z)` agrees `μ`-a.e. with
`qoiLp` applied to `stateLp`. -/
theorem qoiLp_comp_stateLp_ae_eq (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) :
    (qoiLp μ q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z)) : Ξ → ℝ) =ᵐ[μ]
      fun ξ ↦ g (s ((η_ε + tb) ξ) z) := qoiLp_stateLp_ae_eq (h.memLp_s tb hz) (h.memLp_g _)

/-- Under `SupportDiffAssump`, for `z ∈ V`, `ξ ↦ g (s ((η_ε + tb) ξ) z)` lies in
`L^{q'}(Ξ, μ)`. -/
theorem memLp_qoi_comp_s (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) : MemLp (fun ξ ↦ g (s ((η_ε + tb) ξ) z)) q' μ :=
  (Lp.memLp _).ae_eq (h.qoiLp_comp_stateLp_ae_eq tb hz)

/-- Embedding `SupportDiffAssump` into `DifferentiabilityAssump` with product penalty
`(t, tb) ↦ H_bT tb`. -/
theorem toDifferentiabilityAssump (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (h : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V) :
    DifferentiabilityAssump μ q q' p (fun p' ↦ H_bT p'.2) f₀ g s η_ε Z_ad V :=
  { diff_H := h.diff_H.comp differentiable_snd
    memLp_s := h.memLp_s
    open_V := h.open_V
    subset_V := h.subset_V
    diffOn_f₀ := h.diffOn_f₀
    diff_s_tb := h.diff_s_tb
    diff_s_z := h.diff_s_z
    memLp_g := h.memLp_g
    diff_g := h.diff_g }

end SupportDiffAssump

end SupportDifferentiability

/-! ### Auxiliary functional and Theorem 5.5 optimality conditions -/

section SupportOptimality

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- Real-valued auxiliary objective corresponding to `smoothedSupportCorruptedRockafellian`
inside its effective domain. -/
noncomputable def smoothedSupportCorruptedAuxObj (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ)
    (z : Z) (γ : ℝ) (tb : Lp Ξ q' μ) : ℝ :=
  f₀ z + γ +
    κ * ∫ ξ in S_set, smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ ∂μ +
    θ * H_bT tb

/-- Definitional formula for `smoothedSupportCorruptedAuxObj`. -/
theorem smoothedSupportCorruptedAuxObj_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H_bT : Lp Ξ q' μ → ℝ)
    (z : Z) (γ : ℝ) (tb : Lp Ξ q' μ) :
    smoothedSupportCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT z γ tb =
      f₀ z + γ +
        κ * ∫ ξ in S_set, smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ ∂μ +
        θ * H_bT tb := by
  rfl

private lemma fderiv_nonneg_of_isLocalMinOn_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S)
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} (hmin : IsLocalMinOn f S x) (hf : HasFDerivAt f f' x) :
    ∀ y ∈ S, 0 ≤ f' (y - x) := by
  have hnc := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hx hmin hf
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hS hx] at hnc
  intro y hy
  have hle := hnc y hy
  rwa [neg_apply, Left.neg_nonpos_iff] at hle

private lemma auxObj_support_eq {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {μ : Measure Ξ} {q q' : ℝ≥0∞} {S_set : Set Ξ} {f₀_ereal : Z → EReal} {f₀ : Z → ℝ}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    {H_bT : Lp Ξ q' μ → ℝ} {D_tb : Set (Lp Ξ q' μ)} {z : Z} {γ : ℝ} {tb : Lp Ξ q' μ}
    (hf₀ : f₀_ereal z = (f₀ z : EReal)) (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ)
    (hint : IntegrableOn
      (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ) S_set μ)
    (htb : tb ∈ D_tb) :
    smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb
      ((z, γ), tb) =
      (smoothedSupportCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT z γ tb : EReal) := by
  have hprod_nn : 0 ≤ᵐ[μ.restrict S_set]
      fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ρ ξ :=
    hρ_nn.mono fun _ hξ ↦ mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ
  rw [smoothedSupportCorruptedRockafellian_def, smoothedSupportCorruptedAuxObj_def, hf₀,
    TauCeti.erealIndicator_of_mem htb, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal hint hprod_nn,
    EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hprod_nn)]
  simp only [EReal.coe_add, EReal.coe_mul]

variable [NormedSpace ℝ Ξ] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  [ENNReal.HolderTriple q' q 1]

omit [Fact (1 ≤ q)] in
private lemma support_auxObj_le_of_isMinOn {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀_ereal : Z → EReal} {f₀ : Z → ℝ}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    {Z_ad V : Set Z} {D_tb : Set (Lp Ξ q' μ)}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar z : Z} {γStar γ : ℝ} {tbStar tb : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb) (hz : z ∈ Z_ad) (htb : tb ∈ D_tb)
    (hf₀ : ∀ z' ∈ Z_ad, f₀_ereal z' = (f₀ z' : EReal))
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    smoothedSupportCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT zStar γStar tbStar ≤
      smoothedSupportCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT z γ tb := by
  have hint : ∀ z' ∈ Z_ad, ∀ (γ' : ℝ) (tb' : Lp Ξ q' μ),
      IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb') ξ) z') - γ') * ρ ξ)
        S_set μ := fun z' hz' γ' tb' ↦
    integrableOn_smoothPosPart_sub_mul hζ hδ
      ((hdiff.memLp_qoi_comp_s tb' (hdiff.subset_V hz')).restrict S_set) hρ_int γ'
  have hineq := isMinOn_iff.mp hmin ((z, γ), tb) ⟨⟨hz, mem_univ γ⟩, mem_univ tb⟩
  rwa [auxObj_support_eq hζ hδ (hf₀ zStar hzStar) hρ_nn (hint zStar hzStar γStar tbStar) htbStar,
    auxObj_support_eq hζ hδ (hf₀ z hz) hρ_nn (hint z hz γ tb) htb, EReal.coe_le_coe_iff] at hineq

/-- First-order variational inequality with respect to `z ∈ Z_ad` at an optimal solution
`(zStar, γStar, tbStar)` of `smoothedSupportCorruptedRockafellian` (Theorem 5.5, item 1). -/
theorem optimality_support_z (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {D_tb : Set (Lp Ξ q' μ)}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    ∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ := by
  have hslice : IsMinOn (fun z ↦ smoothedSupportCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT z γStar tbStar) Z_ad zStar :=
    isMinOn_iff.mpr fun z hz ↦
      support_auxObj_le_of_isMinOn hζ hδ hdiff hzStar htbStar hz htbStar hf₀ hρ_nn hρ_int hmin
  have hint_z := hasFDerivAt_integral_comp_stateLp_of_integrableOn hq hζ hδ hdiff.memLp_g
    hdiff.diff_g (hdiff.hasFDerivAt_s_z tbStar (hdiff.subset_V hzStar))
    (Filter.mem_of_superset (hdiff.open_V.mem_nhds (hdiff.subset_V hzStar))
      fun _ hz' ↦ hdiff.memLp_s tbStar hz') hρ_int γStar
  have hdf := ((((hdiff.hasFDerivAt_f₀ (hdiff.subset_V hzStar)).add_const γStar).add
    (hint_z.const_mul κ)).add_const (θ * H_bT tbStar)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hZ_conv hzStar hslice.isLocalMinOn hdf
  have hW_mem := memLp_mul_smoothingDeriv (S_set := S_set) hζ hδ
    (((hdiff.memLp_qoi_comp_s tbStar (hdiff.subset_V hzStar)).restrict
      S_set).aestronglyMeasurable.aemeasurable) ρ γStar
  intro z hz
  have hvi' := hvi z hz
  rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    weightedSetIntegralCLM_apply hW_mem] at hvi'
  exact hvi'

omit [Fact (1 ≤ q)] in
/-- First-order stationarity condition with respect to `γ ∈ ℝ` at an optimal solution
`(zStar, γStar, tbStar)` of `smoothedSupportCorruptedRockafellian` (Theorem 5.5, item 2). -/
theorem optimality_support_gamma {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    {Z_ad V : Set Z} {D_tb : Set (Lp Ξ q' μ)}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    (∫ ξ in S_set, ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
      1 / κ := by
  have hslice : IsMinOn (fun γ ↦ smoothedSupportCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT zStar γ tbStar) univ γStar :=
    isMinOn_iff.mpr fun γ _ ↦
      support_auxObj_le_of_isMinOn hζ hδ hdiff hzStar htbStar hzStar htbStar hf₀ hρ_nn hρ_int hmin
  have hd_int := hasDerivAt_integral_smoothPosPart_sub_scalar hζ hδ
    ((hdiff.memLp_qoi_comp_s tbStar (hdiff.subset_V hzStar)).restrict S_set) hρ_int γStar
  have hd : HasDerivAt
      (fun γ' ↦ smoothedSupportCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT
        zStar γ' tbStar)
      (1 - κ * ∫ ξ in S_set,
        ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) γStar := by
    convert (((hasDerivAt_id γStar).const_add (f₀ zStar)).add (hd_int.const_mul κ)).add_const
      (θ * H_bT tbStar) using 1
    · ext γ'; simp [smoothedSupportCorruptedAuxObj]
    · ring
  have hzero := (hslice.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  exact (eq_div_iff hκ).mpr (by linarith)

/-- First-order variational inequality with respect to `tb ∈ D_tb` on a convex admissible set
`D_tb` at an optimal solution `(zStar, γStar, tbStar)` of `smoothedSupportCorruptedRockafellian`
(Theorem 5.5, item 3). -/
theorem optimality_support_tb (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ)
    {Z_ad V : Set Z} {D_tb : Set (Lp Ξ q' μ)} (hDtb_conv : Convex ℝ D_tb)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    ∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H_bT tbStar (tb - tbStar) +
        κ * ∫ ξ in S_set,
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ := by
  have hslice : IsMinOn (fun tb ↦ smoothedSupportCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT zStar γStar tb) D_tb tbStar :=
    isMinOn_iff.mpr fun tb htb ↦
      support_auxObj_le_of_isMinOn hζ hδ hdiff hzStar htbStar hzStar htb hf₀ hρ_nn hρ_int hmin
  have hint_tb := hasFDerivAt_integral_comp_stateLp_of_integrableOn hq hζ hδ hdiff.memLp_g
    hdiff.diff_g (hdiff.hasFDerivAt_s_tb tbStar hzStar)
    (Eventually.of_forall fun tb' ↦ hdiff.memLp_s tb' (hdiff.subset_V hzStar)) hρ_int γStar
  have hdf : HasFDerivAt (fun tb' ↦ smoothedSupportCorruptedAuxObj
      μ q q' S_set ζ δ κ θ f₀ g s ρ η_ε H_bT zStar γStar tb')
      (κ • ((weightedSetIntegralCLM μ q q' S_set
        (fun ξ ↦ ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar))).comp
          (clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
            (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar))))) +
        θ • fderiv ℝ H_bT tbStar) tbStar :=
    (((hint_tb.const_mul κ).const_add (f₀ zStar + γStar)).add
      ((hdiff.diff_H tbStar).hasFDerivAt.const_mul θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hvi := fderiv_nonneg_of_isLocalMinOn_convex hDtb_conv htbStar hslice.isLocalMinOn hdf
  have hW_mem := memLp_mul_smoothingDeriv (S_set := S_set) hζ hδ
    (((hdiff.memLp_qoi_comp_s tbStar (hdiff.subset_V hzStar)).restrict
      S_set).aestronglyMeasurable.aemeasurable) ρ γStar
  intro tb htb
  have hvi' := hvi tb htb
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, smul_eq_mul,
    weightedSetIntegralCLM_apply hW_mem] at hvi'
  linarith

/-- **Theorem 5.5 (First-order optimality conditions for support-only corruption)**
(`Preprint.tex`, lines 1881–1900) over convex constraint sets `Z_ad` and `D_tb`. -/
theorem optimality_conditions_smoothedSupportCorruptedRockafellian
    (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    {D_tb : Set (Lp Ξ q' μ)} (hDtb_conv : Convex ℝ D_tb)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ)
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    (∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in S_set,
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
    ((∫ ξ in S_set, ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
      1 / κ) ∧
    (∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H_bT tbStar (tb - tbStar) +
        κ * ∫ ξ in S_set,
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ) :=
  ⟨optimality_support_z hq hζ hδ hZ_conv hdiff hzStar htbStar hf₀ hρ_nn hρ_int hmin,
   optimality_support_gamma hζ hδ hκ hdiff hzStar htbStar hf₀ hρ_nn hρ_int hmin,
   optimality_support_tb hq hζ hδ hDtb_conv hdiff hzStar htbStar hf₀ hρ_nn hρ_int hmin⟩

/-- Paper-domain specialization of Theorem 5.5 on `D_tb = (Tb_ε : Set (Lp Ξ q' μ))`. -/
theorem optimality_conditions_smoothedSupportCorruptedRockafellian_paperDomains
    (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad) (Tb_ε : Submodule ℝ (Lp Ξ q' μ))
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} {η_ε : Lp Ξ q' μ}
    (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    (hρ_nn : 0 ≤ᵐ[μ.restrict S_set] ρ) (hρ_int : IntegrableOn ρ S_set μ) : (
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∀ {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ},
      zStar ∈ Z_ad → tbStar ∈ D_tb →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedSupportCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in S_set,
            ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in S_set, ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) =
        1 / κ) ∧
      (∀ tb ∈ D_tb,
        0 ≤ θ * fderiv ℝ H_bT tbStar (tb - tbStar) +
          κ * ∫ ξ in S_set,
            ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ)) :=
  by
  intro D_tb zStar γStar tbStar hzStar htbStar hf₀ hmin
  exact optimality_conditions_smoothedSupportCorruptedRockafellian hq hζ hδ hκ hZ_conv
    Tb_ε.convex hdiff hzStar htbStar hf₀ hρ_nn hρ_int hmin

/-- Specialization of Theorem 5.5 to `S_set = univ` with `ρ ∈ probDensitySet μ q` without
assuming `[IsFiniteMeasure μ]`. -/
theorem optimality_conditions_smoothedSupportCorruptedRockafellian_univ
    (hq : q ≠ ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad)
    {D_tb : Set (Lp Ξ q' μ)} (hDtb_conv : Convex ℝ D_tb)
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} (hρ : ρ ∈ probDensitySet μ q)
    (η_ε : Lp Ξ q' μ) (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V)
    {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ}
    (hzStar : zStar ∈ Z_ad) (htbStar : tbStar ∈ D_tb)
    (hf₀ : ∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal))
    (hmin : IsMinOn
      (smoothedSupportCorruptedRockafellian μ q q' univ ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
      ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar)) :
    (∀ z ∈ Z_ad,
      0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
        κ * ∫ ξ in (univ : Set Ξ),
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
    ((∫ ξ in (univ : Set Ξ),
        ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) = 1 / κ) ∧
    (∀ tb ∈ D_tb,
      0 ≤ θ * fderiv ℝ H_bT tbStar (tb - tbStar) +
        κ * ∫ ξ in (univ : Set Ξ),
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
            ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
              (fderivQoi μ p q' g
                (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ) := by
  obtain ⟨hρ_nn, -, hρ_int, -⟩ := mem_probDensitySet_iff.mp hρ
  exact optimality_conditions_smoothedSupportCorruptedRockafellian hq hζ hδ hκ hZ_conv hDtb_conv
    hdiff hzStar htbStar hf₀ (by rwa [Measure.restrict_univ]) (by rwa [integrableOn_univ]) hmin

/-- Paper-domain specialization of Theorem 5.5 to `S_set = univ` and `D_tb = (Tb_ε : Set _)`,
without `[IsFiniteMeasure μ]`. -/
theorem optimality_conditions_smoothedSupportCorruptedRockafellian_univ_paperDomains
    (hq : q ≠ ⊤) {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ κ θ : ℝ}
    (hδ : 0 < δ) (hκ : κ ≠ 0)
    {Z_ad V : Set Z} (hZ_conv : Convex ℝ Z_ad) (Tb_ε : Submodule ℝ (Lp Ξ q' μ))
    {H_bT : Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {f₀_ereal : Z → EReal}
    {g : U → ℝ} {s : Ξ → Z → U} {ρ : Lp ℝ q μ} (hρ : ρ ∈ probDensitySet μ q)
    (η_ε : Lp Ξ q' μ) (hdiff : SupportDiffAssump μ q' p H_bT f₀ g s η_ε Z_ad V) : (
    let D_tb := (Tb_ε : Set (Lp Ξ q' μ))
    ∀ {zStar : Z} {γStar : ℝ} {tbStar : Lp Ξ q' μ},
      zStar ∈ Z_ad → tbStar ∈ D_tb →
      (∀ z ∈ Z_ad, f₀_ereal z = (f₀ z : EReal)) →
      IsMinOn
        (smoothedSupportCorruptedRockafellian μ q q' univ ζ δ κ θ f₀_ereal g s ρ η_ε H_bT D_tb)
        ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar) →
      (∀ z ∈ Z_ad,
        0 ≤ fderiv ℝ f₀ zStar (z - zStar) +
          κ * ∫ ξ in (univ : Set Ξ),
            ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateZ μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
      ((∫ ξ in (univ : Set Ξ),
          ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) ∂μ) = 1 / κ) ∧
      (∀ tb ∈ D_tb,
        0 ≤ θ * fderiv ℝ H_bT tbStar (tb - tbStar) +
          κ * ∫ ξ in (univ : Set Ξ),
            ρ ξ * smoothingDeriv ζ δ (g (s ((η_ε + tbStar) ξ) zStar) - γStar) *
              ((clmAdjoint (fderivStateTb μ p s η_ε tbStar zStar)
                (fderivQoi μ p q' g
                  (stateLp μ p (fun ξ ↦ s ((η_ε + tbStar) ξ) zStar)))) (tb - tbStar)) ξ ∂μ)) :=
  by
  intro D_tb zStar γStar tbStar hzStar htbStar hf₀ hmin
  exact optimality_conditions_smoothedSupportCorruptedRockafellian_univ hq hζ hδ hκ hZ_conv
    Tb_ε.convex hρ η_ε hdiff hzStar htbStar hf₀ hmin

end SupportOptimality

/-! ### Operator-model instantiation and Section 5.3 non-vacuity witness -/

section SupportNonVacuity

/-- Operator-model instantiation of `SupportDiffAssump`: on any finite measure space `(Ξ, μ)` and
Banach spaces `Ξ, Z, U`, a continuous linear solution map `s ξ z = A ξ + B z`, continuous linear
quantity of interest `L`, differentiable penalty `H_bT`, and control cost `f₀` differentiable on
an open set `V ⊇ Z_ad` satisfy `SupportDiffAssump`. -/
theorem supportDiffAssump_of_clm {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (q' : ℝ≥0∞) [Fact (1 ≤ q')]
    {H_bT : Lp Ξ q' μ → ℝ} (hH : Differentiable ℝ H_bT)
    {f₀ : Z → ℝ} {Z_ad V : Set Z} (hV : IsOpen V) (hsub : Z_ad ⊆ V)
    (hf₀ : DifferentiableOn ℝ f₀ V)
    (A : Ξ →L[ℝ] U) (B : Z →L[ℝ] U) (L : U →L[ℝ] ℝ) (η_ε : Lp Ξ q' μ) :
    SupportDiffAssump μ q' q' H_bT f₀ L (fun ξ z ↦ A ξ + B z) η_ε Z_ad V := by
  have hmem_s : ∀ (ω : Lp Ξ q' μ) (z : Z), MemLp (fun ξ ↦ A (ω ξ) + B z) q' μ := fun ω z ↦
    ((Lp.memLp (A.compLp ω)).ae_eq (A.coeFn_compLp' ω)).add (memLp_const (B z))
  have hstate_eq : ∀ (ω : Lp Ξ q' μ) (z : Z), stateLp μ q' (fun ξ ↦ A (ω ξ) + B z) =
      A.compLpL q' μ ω + ((Lp.constL q' μ ℝ).comp B) z := fun ω z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s ω z),
      Lp.coeFn_add (A.compLpL q' μ ω) (((Lp.constL q' μ ℝ).comp B) z),
      A.coeFn_compLpL (p := q') (μ := μ) ω, Lp.coeFn_const q' μ (B z)] with ξ e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3]
    exact congrArg (A (ω ξ) + ·) e4.symm
  have hmem_g : ∀ u : Lp U q' μ, MemLp (fun ξ ↦ L (u ξ)) q' μ := fun u ↦
    (Lp.memLp (L.compLp u)).ae_eq (L.coeFn_compLp' u)
  have hqoi_eq : qoiLp μ (p := q') q' L = L.compLpL q' μ := by
    ext1 u
    exact Lp.ext ((qoiLp_ae_eq (hmem_g u)).trans (L.coeFn_compLpL (p := q') (μ := μ) u).symm)
  exact
    { diff_H := hH
      memLp_s := fun tb {z} _ ↦ hmem_s (η_ε + tb) z
      open_V := hV
      subset_V := hsub
      diffOn_f₀ := hf₀
      diff_s_tb := fun tb {z} _ ↦ by
        have hfun : (fun tb' ↦ stateLp μ q' (fun ξ ↦ A ((η_ε + tb') ξ) + B z)) =
            fun tb' ↦ (A.compLpL q' μ η_ε + ((Lp.constL q' μ ℝ).comp B) z) +
              A.compLpL q' μ tb' :=
          funext fun tb' ↦ by rw [hstate_eq (η_ε + tb') z, map_add]; abel
        rw [hfun]; exact (A.compLpL q' μ).differentiableAt.const_add _
      diff_s_z := fun tb {z} _ ↦ by
        have hfun : (fun z' ↦ stateLp μ q' (fun ξ ↦ A ((η_ε + tb) ξ) + B z')) =
            fun z' ↦ A.compLpL q' μ (η_ε + tb) + ((Lp.constL q' μ ℝ).comp B) z' :=
          funext (hstate_eq (η_ε + tb))
        rw [hfun]; exact ((Lp.constL q' μ ℝ).comp B).differentiableAt.const_add _
      memLp_g := hmem_g
      diff_g := by rw [hqoi_eq]; exact (L.compLpL q' μ).differentiable }

private lemma fourPoints_ae_iff {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    (P : ℝ → Prop) :
    (∀ᵐ ξ ∂μ, P ξ) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  subst hμ
  simp only [ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure, and_assoc]

private lemma fourPoints_measure_univ {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :
    μ univ = 4 := by
  subst hμ
  simp only [add_apply, Measure.dirac_apply_of_mem (mem_univ _)]
  norm_num

private lemma fourPoints_restrict_S_eq {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :
    μ.restrict (Icc (0 : ℝ) 2) = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 := by
  subst hμ
  rw [Measure.restrict_add, Measure.restrict_add, Measure.restrict_add,
    restrict_dirac, restrict_dirac, restrict_dirac, restrict_dirac]
  simp [show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num, show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num,
    show (2 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num, show (3 : ℝ) ∉ Icc (0 : ℝ) 2 by norm_num]

private lemma threePoints_ae_iff {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    (P : ℝ → Prop) :
    (∀ᵐ ξ ∂(μ.restrict (Icc (0 : ℝ) 2)), P ξ) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [fourPoints_restrict_S_eq hμ]
  simp only [ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure, and_assoc]

private lemma fourPoints_integral {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    (f : ℝ → ℝ) :
    ∫ ξ, f ξ ∂μ = f 0 + f 1 + f 2 + f 3 := by
  have hdir : ∀ a : ℝ, Integrable f (Measure.dirac a) :=
    fun a ↦ (integrable_const (f a)).congr (ae_eq_dirac f).symm
  subst hμ
  rw [integral_add_measure (((hdir 0).add_measure (hdir 1)).add_measure (hdir 2)) (hdir 3),
    integral_add_measure ((hdir 0).add_measure (hdir 1)) (hdir 2),
    integral_add_measure (hdir 0) (hdir 1),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

private lemma fourPoints_setIntegral_S {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    (f : ℝ → ℝ) :
    ∫ ξ in Icc (0 : ℝ) 2, f ξ ∂μ = f 0 + f 1 + f 2 := by
  have hdir : ∀ a : ℝ, Integrable f (Measure.dirac a) :=
    fun a ↦ (integrable_const (f a)).congr (ae_eq_dirac f).symm
  rw [fourPoints_restrict_S_eq hμ,
    integral_add_measure ((hdir 0).add_measure (hdir 1)) (hdir 2),
    integral_add_measure (hdir 0) (hdir 1),
    integral_dirac, integral_dirac, integral_dirac]

private lemma fourPoints_lp_pointwise_le {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    (f : Lp ℝ 2 μ) :
    ∀ᵐ ξ ∂μ, |f ξ| ≤ ‖f‖ := by
  have hsq : ‖f‖ ^ 2 = ∫ ξ, (f ξ) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, ← sq]
  rw [fourPoints_integral hμ] at hsq
  rw [fourPoints_ae_iff hμ]
  have hle : ∀ x : ℝ, x ^ 2 ≤ ‖f‖ ^ 2 → |x| ≤ ‖f‖ := fun x hx ↦
    abs_le.mpr (abs_le_of_sq_le_sq' hx (norm_nonneg f))
  refine ⟨hle _ ?_, hle _ ?_, hle _ ?_, hle _ ?_⟩ <;>
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1), sq_nonneg (f 2), sq_nonneg (f 3)]

private lemma witness_support_diffAssump {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :
    SupportDiffAssump μ 2 2 (fun tb ↦ ‖tb‖ ^ 2) (fun z ↦ z ^ 2) (fun u ↦ u ^ 2)
      (fun ξ z ↦ ξ + z) 0 (Icc (-1 : ℝ) 1) (Ioo (-2 : ℝ) 2) := by
  have hμ_univ : μ univ = 4 := fourPoints_measure_univ hμ
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  let g : ℝ → ℝ := fun u ↦ u ^ 2
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  have hmem_s : ∀ (ω : Lp ℝ 2 μ) (z : ℝ), MemLp (fun ξ ↦ ω ξ + z) 2 μ := fun ω z ↦
    (Lp.memLp ω).add (memLp_const z)
  have hstate_eq : ∀ (ω : Lp ℝ 2 μ) (z : ℝ),
      stateLp μ 2 (fun ξ ↦ ω ξ + z) = ω + Lp.constL 2 μ ℝ z := fun ω z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s ω z), Lp.coeFn_add ω (Lp.constL 2 μ ℝ z),
      Lp.coeFn_const 2 μ z] with ξ e1 e2 e3
    rw [e1, e2, Pi.add_apply]
    change ω ξ + z = ω ξ + (Lp.const 2 μ z : ℝ → ℝ) ξ
    rw [e3]; rfl
  have hmul_mem : ∀ u v : Lp ℝ 2 μ, MemLp (fun ξ ↦ u ξ * v ξ) 2 μ := fun u v ↦
    ((Lp.memLp v).norm.const_mul ‖u‖).mono'
      ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))
      ((fourPoints_lp_pointwise_le hμ u).mono fun ξ hξ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hξ (abs_nonneg _))
  have hmul_norm : ∀ u v : Lp ℝ 2 μ,
      ‖(hmul_mem u v).toLp (fun ξ ↦ u ξ * v ξ)‖ ≤ ‖u‖ * ‖v‖ := fun u v ↦
    Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [MemLp.coeFn_toLp (hmul_mem u v), fourPoints_lp_pointwise_le hμ u]
        with ξ h1 h2
      rw [h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  let mulL (u : Lp ℝ 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    LinearMap.mkContinuous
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
          rw [e1, e2, e3, e4]; ring }
      ‖u‖ (hmul_norm u)
  have hmem_g : ∀ u : Lp ℝ 2 μ, MemLp (fun ξ ↦ g (u ξ)) 2 μ := fun u ↦ by
    simpa only [g, sq] using hmul_mem u u
  exact
    { diff_H := differentiable_id.norm_sq ℝ
      memLp_s := fun tb {z} _ ↦ by simpa only [s, zero_add] using hmem_s tb z
      open_V := isOpen_Ioo
      subset_V := Icc_subset_Ioo (by norm_num) (by norm_num)
      diffOn_f₀ := (differentiable_pow 2).differentiableOn
      diff_s_tb := fun tb {z} _ ↦ by
        have hfun : (fun tb' ↦ stateLp μ 2 (fun ξ ↦ s ((0 + tb') ξ) z)) =
            fun tb' ↦ tb' + Lp.constL 2 μ ℝ z := funext fun tb' ↦ by
          simpa only [zero_add] using hstate_eq tb' z
        rw [hfun]; exact differentiableAt_id.add_const _
      diff_s_z := fun tb {z} _ ↦ by
        have hfun : (fun z' ↦ stateLp μ 2 (fun ξ ↦ s ((0 + tb) ξ) z')) =
            fun z' ↦ tb + Lp.constL 2 μ ℝ z' := funext fun z' ↦ by
          simpa only [zero_add] using hstate_eq tb z'
        rw [hfun]; exact (Lp.constL 2 μ ℝ).differentiableAt.const_add tb
      memLp_g := hmem_g
      diff_g := fun u ↦ HasFDerivAt.differentiableAt (f' := (2 : ℝ) • mulL u) <| by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 μ) hε] with h hh
        have hh_le : ‖h‖ ≤ ε := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hh).le
        have hrem : qoiLp μ (p := 2) 2 g (u + h) - qoiLp μ (p := 2) 2 g u -
            ((2 : ℝ) • mulL u) h = (hmul_mem h h).toLp (fun ξ ↦ h ξ * h ξ) := Lp.ext <| by
          filter_upwards [Lp.coeFn_sub (qoiLp μ (p := 2) 2 g (u + h) - qoiLp μ (p := 2) 2 g u)
              (((2 : ℝ) • mulL u) h),
            Lp.coeFn_sub (qoiLp μ (p := 2) 2 g (u + h)) (qoiLp μ (p := 2) 2 g u),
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

private lemma disjoint_thirdOsc_span_id_witness {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    {e₂ : Lp ℝ 2 (μ.restrict (Icc (0 : ℝ) 2))}
    (he₂ : (e₂ : ℝ → ℝ) =ᵐ[μ.restrict (Icc (0 : ℝ) 2)]
      fun ξ ↦ if ξ = 1 then (-2 : ℝ) else 1)
    {idT : Lp ℝ 2 μ} (hidT : (idT : ℝ → ℝ) =ᵐ[μ] id) :
    Disjoint (LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ e₂).toLinearMap)
      (supportSpanSubmodule μ 2 (Icc (0 : ℝ) 2) idT 0) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro y ⟨⟨c, hc_eq⟩, hyS⟩
  rw [supportSpanSubmodule_def] at hyS
  obtain ⟨u, v, -, rfl⟩ := Submodule.mem_span_pair.mp hyS
  rw [map_zero, smul_zero, add_zero] at hc_eq ⊢
  let S := Icc (0 : ℝ) 2
  have hc_y : c • e₂ = u • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hc_eq
  have hae : (fun ξ ↦ c * (if ξ = 1 then (-2 : ℝ) else 1)) =ᵐ[μ.restrict S]
      fun ξ ↦ u * ξ := by
    filter_upwards [Lp.coeFn_smul c e₂, he₂,
      Lp.coeFn_smul u (LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT),
      LpToLpRestrictCLM_coeFn ℝ S idT, ae_mono Measure.restrict_le_self hidT]
      with ξ e1 e2 e3 e4 e5
    have hL : (c • e₂ : Lp ℝ 2 (μ.restrict S)) ξ = c * (if ξ = 1 then (-2 : ℝ) else 1) := by
      rw [e1, Pi.smul_apply, smul_eq_mul, e2]
    have hR : (u • LpToLpRestrictCLM ℝ ℝ ℝ μ 2 S idT : Lp ℝ 2 (μ.restrict S)) ξ = u * ξ := by
      rw [e3, Pi.smul_apply, smul_eq_mul, e4, e5, id_eq]
    have hLR := congrArg (fun f : Lp ℝ 2 (μ.restrict S) ↦ f ξ) hc_y.symm
    exact hL.symm.trans (hLR.symm.trans hR)
  have hc0 : c = 0 := by
    have h0 := ((threePoints_ae_iff hμ _).mp hae).1
    norm_num at h0
    exact h0
  rw [Submodule.mem_bot, ← hc_y, hc0, zero_smul]

private lemma witness_support_rho_mem {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    {ρ : Lp ℝ 2 μ} (hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] (Icc (0 : ℝ) 2).indicator (fun _ ↦ 1 / 3)) :
    ρ ∈ probDensitySet μ 2 ∧ ∫ ξ in Icc (0 : ℝ) 2, ρ ξ ∂μ = 1 := by
  have hμ_univ : μ univ = 4 := fourPoints_measure_univ hμ
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  let S_set : Set ℝ := Icc (0 : ℝ) 2
  have hS : MeasurableSet S_set := measurableSet_Icc
  have hρ_nn : 0 ≤ᵐ[μ] ρ :=
    hρ_ae.mono fun ξ h ↦ h ▸ indicator_nonneg (fun _ _ ↦ by norm_num) ξ
  have hρ_int : Integrable ρ μ := (Lp.memLp ρ).integrable (by norm_num)
  have hρ_P : ρ ∈ probDensitySet μ 2 := by
    refine mem_probDensitySet_iff.mpr ⟨hρ_nn,
      ((memLp_top_of_bound aestronglyMeasurable_const (1 / 3 : ℝ)
        (Eventually.of_forall fun _ ↦ by norm_num)).indicator hS.nullMeasurableSet).ae_eq
        hρ_ae.symm, hρ_int, ?_⟩
    rw [integral_congr_ae hρ_ae, fourPoints_integral hμ]
    simp only [indicator_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num),
      indicator_of_mem (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num),
      indicator_of_mem (show (2 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num),
      indicator_of_notMem (show (3 : ℝ) ∉ Icc (0 : ℝ) 2 by norm_num)]
    norm_num
  have hρ_S_int : ∫ ξ in S_set, ρ ξ ∂μ = 1 := by
    rw [setIntegral_congr_ae hS (hρ_ae.mono fun _ h _ ↦ h), fourPoints_setIntegral_S hμ]
    simp only [indicator_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num),
      indicator_of_mem (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num),
      indicator_of_mem (show (2 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num)]
    norm_num
  exact ⟨hρ_P, hρ_S_int⟩

private lemma witness_disjoint_span_univ {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    {ρ idT : Lp ℝ 2 μ}
    (hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] (Icc (0 : ℝ) 2).indicator (fun _ ↦ 1 / 3))
    (hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id) :
    Disjoint (LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ ρ).toLinearMap)
      (Submodule.span ℝ {idT, (0 : Lp ℝ 2 μ)}) := by
  let S_set : Set ℝ := Icc (0 : ℝ) 2
  rw [disjoint_iff, eq_bot_iff]
  rintro y ⟨⟨c, hc_eq⟩, hyS⟩
  obtain ⟨u, v, -, rfl⟩ := Submodule.mem_span_pair.mp hyS
  rw [smul_zero, add_zero] at hc_eq ⊢
  have hc_y : c • ρ = u • idT := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using hc_eq
  have hae : (fun ξ ↦ c * S_set.indicator (fun _ ↦ (1 / 3 : ℝ)) ξ) =ᵐ[μ] fun ξ ↦ u * ξ := by
    filter_upwards [Lp.coeFn_smul c ρ, hρ_ae, Lp.coeFn_smul u idT, hid_ae] with ξ e1 e2 e3 e4
    have hL : (c • ρ : Lp ℝ 2 μ) ξ = c * S_set.indicator (fun _ ↦ (1 / 3 : ℝ)) ξ := by
      rw [e1, Pi.smul_apply, smul_eq_mul, e2]
    have hR : (u • idT : Lp ℝ 2 μ) ξ = u * ξ := by
      rw [e3, Pi.smul_apply, smul_eq_mul, e4, id_eq]
    have hLR := congrArg (fun f : Lp ℝ 2 μ ↦ f ξ) hc_y.symm
    exact hL.symm.trans (hLR.symm.trans hR)
  have hc0 : c = 0 := by
    have h0 := ((fourPoints_ae_iff hμ _).mp hae).1
    simp only [S_set, show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num, indicator_of_mem] at h0
    linarith
  rw [Submodule.mem_bot, ← hc_y, hc0, zero_smul]

private lemma witness_approx_subspaces_fourPoints {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :
    ApproxSubspacesAssump μ (fun n ↦ Icc (0 : ℝ) (4 - ((n : ℝ) + 2)⁻¹)) :=
  { measurableSet := fun _ ↦ measurableSet_Icc
    ae_tendsto_indicator := by
      rw [fourPoints_ae_iff hμ]
      have hmem : ∀ (k : ℝ) (hk0 : 0 ≤ k) (hk3 : k ≤ 3) (n : ℕ),
          k ∈ Icc (0 : ℝ) (4 - ((n : ℝ) + 2)⁻¹) := fun k hk0 hk3 n ↦ by
        have hn : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        exact ⟨hk0, by linarith⟩
      refine ⟨tendsto_const_nhds.congr (fun n ↦ (indicator_of_mem (hmem 0 le_rfl (by norm_num) n)
          _).symm),
        tendsto_const_nhds.congr (fun n ↦ (indicator_of_mem (hmem 1 (by norm_num) (by norm_num) n)
          _).symm),
        tendsto_const_nhds.congr (fun n ↦ (indicator_of_mem (hmem 2 (by norm_num) (by norm_num) n)
          _).symm),
        tendsto_const_nhds.congr (fun n ↦ (indicator_of_mem (hmem 3 (by norm_num) le_rfl n)
          _).symm)⟩ }

private lemma isNormCoercive_norm_sq_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Injective L) :
    TauCeti.IsNormCoercive (fun w : E ↦ ((‖L w‖ ^ 2 : ℝ) : EReal)) := by
  let e : E ≃L[ℝ] LinearMap.range L.toLinearMap :=
    (LinearEquiv.ofInjective L.toLinearMap hL).toContinuousLinearEquiv
  obtain ⟨C, hC_pos, hC⟩ := e.symm.toContinuousLinearMap.bound
  refine TauCeti.isNormCoercive_of_rpow_norm_le (inv_pos.mpr (sq_pos_of_pos hC_pos))
    (p := 2) (by norm_num) (β := 0) fun w ↦ ?_
  have hw : ‖w‖ ≤ C * ‖L w‖ := by
    have h1 := hC (e w)
    have hsym : e.symm (e w) = w := e.symm_apply_apply w
    change ‖e.symm (e w)‖ ≤ C * ‖L w‖ at h1
    rwa [hsym] at h1
  have hlin : C⁻¹ * ‖w‖ ≤ ‖L w‖ := by
    rw [inv_mul_le_iff₀ hC_pos]
    exact hw
  rw [sub_zero, Real.rpow_two, EReal.coe_le_coe_iff, ← inv_pow]
  have hsq : (C⁻¹ * ‖w‖) ^ 2 ≤ ‖L w‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hC_pos.le) (norm_nonneg w)) hlin 2
  simpa only [mul_pow] using hsq

private lemma norm_lpToLpRestrictCLM_le {Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] (μ : Measure Ξ) (S_set : Set Ξ)
    (f : Lp Ξ 2 μ) :
    ‖LpToLpRestrictCLM Ξ Ξ ℝ μ 2 S_set f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    ((eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ S_set f)).le.trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self))

private lemma isNormCoercive_norm_sq_enriched {Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {μ : Measure Ξ} {S_set : Set Ξ}
    (hS : MeasurableSet S_set) {ιWb : ℝ →L[ℝ] Lp Ξ 2 (μ.restrict S_set)}
    (hιWb : Injective ιWb) (S_η : Submodule ℝ (Lp Ξ 2 (μ.restrict S_set)))
    [FiniteDimensional ℝ S_η] (hdisj : Disjoint (LinearMap.range ιWb.toLinearMap) S_η) :
    TauCeti.IsNormCoercive (fun w : ℝ × S_η × Lp Ξ 2 (μ.restrict S_setᶜ) ↦
      ((‖enrichedEmbedCLM hS ιWb S_η w‖ ^ 2 : ℝ) : EReal)) := by
  let p₁ : (ℝ × S_η) →L[ℝ] Lp Ξ 2 (μ.restrict S_set) :=
    ιWb.comp (ContinuousLinearMap.fst ℝ ℝ S_η) +
      S_η.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ S_η)
  have hp₁ : Injective p₁ := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨c, ⟨v, hv⟩⟩ hzero ↦ ?_
    have hsum : ιWb c + v = 0 := hzero
    have hc0 : ιWb c = 0 :=
      (Submodule.disjoint_def.mp hdisj) (ιWb c) ⟨c, rfl⟩
        ((eq_neg_of_add_eq_zero_left hsum) ▸ S_η.neg_mem hv)
    have hc : c = 0 := hιWb (by rw [hc0, map_zero])
    exact Prod.ext hc (Subtype.ext (by rw [hc0, zero_add] at hsum; exact hsum))
  let e₁ : (ℝ × S_η) ≃L[ℝ] LinearMap.range p₁.toLinearMap :=
    (LinearEquiv.ofInjective p₁.toLinearMap hp₁).toContinuousLinearEquiv
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := e₁.symm.toContinuousLinearMap.bound
  set c : ℝ := min C₁⁻¹ 1 / 2
  have hc_pos : 0 < c := by positivity
  refine TauCeti.isNormCoercive_of_rpow_norm_le (sq_pos_of_pos hc_pos) (p := 2) (by norm_num)
    (β := 0) fun ⟨r, v, g⟩ ↦ ?_
  have hS_norm : ‖p₁ (r, v)‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
    have hres := LpToLpRestrictCLM_coeFn ℝ S_set (enrichedEmbedCLM hS ιWb S_η (r, v, g))
    have heq : LpToLpRestrictCLM Ξ Ξ ℝ μ 2 S_set (enrichedEmbedCLM hS ιWb S_η (r, v, g)) =
        p₁ (r, v) :=
      Lp.ext (hres.trans (enrichedEmbedCLM_restrict_ae hS ιWb S_η r v g))
    have hle := norm_lpToLpRestrictCLM_le μ S_set (enrichedEmbedCLM hS ιWb S_η (r, v, g))
    rwa [heq] at hle
  have hSc_norm : ‖g‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
    have hres := LpToLpRestrictCLM_coeFn ℝ S_setᶜ (enrichedEmbedCLM hS ιWb S_η (r, v, g))
    have heq : LpToLpRestrictCLM Ξ Ξ ℝ μ 2 S_setᶜ (enrichedEmbedCLM hS ιWb S_η (r, v, g)) = g :=
      Lp.ext (hres.trans (enrichedEmbedCLM_restrict_compl_ae hS ιWb S_η r v g))
    have hle := norm_lpToLpRestrictCLM_le μ S_setᶜ (enrichedEmbedCLM hS ιWb S_η (r, v, g))
    rwa [heq] at hle
  have hlin : c * ‖(r, v, g)‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    have hrv_le : max ‖r‖ ‖v‖ ≤ C₁ * ‖p₁ (r, v)‖ := by
      have h1 := hC₁ (e₁ (r, v))
      have hsym : e₁.symm (e₁ (r, v)) = (r, v) := e₁.symm_apply_apply (r, v)
      change ‖e₁.symm (e₁ (r, v))‖ ≤ C₁ * ‖p₁ (r, v)‖ at h1
      rw [hsym, Prod.norm_def] at h1
      exact h1
    have hrv : C₁⁻¹ * max ‖r‖ ‖v‖ ≤ ‖p₁ (r, v)‖ := (inv_mul_le_iff₀ hC₁_pos).mpr hrv_le
    have h1 : c * ‖r‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
      have : c ≤ C₁⁻¹ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      nlinarith [le_max_left ‖r‖ ‖v‖, norm_nonneg r, norm_nonneg v]
    have h2 : c * ‖v‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
      have : c ≤ C₁⁻¹ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      nlinarith [le_max_right ‖r‖ ‖v‖, norm_nonneg r, norm_nonneg v]
    have h3 : c * ‖g‖ ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ := by
      have : c ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      nlinarith [norm_nonneg g]
    rcases le_total ‖r‖ (max ‖v‖ ‖g‖) with hA | hA
    · rw [max_eq_right hA]
      rcases le_total ‖v‖ ‖g‖ with hB | hB
      · rw [max_eq_right hB]; exact h3
      · rw [max_eq_left hB]; exact h2
    · rw [max_eq_left hA]; exact h1
  rw [sub_zero, Real.rpow_two, EReal.coe_le_coe_iff]
  have hsq : (c * ‖(r, v, g)‖) ^ 2 ≤ ‖enrichedEmbedCLM hS ιWb S_η (r, v, g)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg _)) hlin 2
  simpa only [mul_pow] using hsq

private lemma witness_support_e2_exists {μ : Measure ℝ}
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :
    ∃ e₂ : Lp ℝ 2 (μ.restrict (Icc (0 : ℝ) 2)),
      (e₂ : ℝ → ℝ) =ᵐ[μ.restrict (Icc (0 : ℝ) 2)]
        (fun ξ ↦ if ξ = 1 then (-2 : ℝ) else 1) ∧
      e₂ ≠ 0 := by
  let S_set : Set ℝ := Icc (0 : ℝ) 2
  have hμ_univ : μ univ = 4 := fourPoints_measure_univ hμ
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  have : IsFiniteMeasure (μ.restrict S_set) := inferInstance
  let f_e₂ : ℝ → ℝ := fun ξ ↦ if ξ = 1 then -2 else 1
  have hmeas : AEStronglyMeasurable f_e₂ (μ.restrict S_set) :=
    (Measurable.ite (measurableSet_singleton 1)
      measurable_const measurable_const).aestronglyMeasurable
  have hf_e₂_mem : MemLp f_e₂ 2 (μ.restrict S_set) := by
    refine MemLp.of_bound hmeas 2 (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f_e₂, Real.norm_eq_abs]
    split_ifs <;> norm_num
  let e₂ : Lp ℝ 2 (μ.restrict S_set) := hf_e₂_mem.toLp f_e₂
  have he₂_ae : (e₂ : ℝ → ℝ) =ᵐ[μ.restrict S_set] f_e₂ := MemLp.coeFn_toLp hf_e₂_mem
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have hzero : f_e₂ =ᵐ[μ.restrict S_set] 0 := he₂_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 _)
    have h0' := ((threePoints_ae_iff hμ _).mp hzero).1
    dsimp only [f_e₂, Pi.zero_apply] at h0'
    norm_num at h0'
  exact ⟨e₂, he₂_ae, he₂_ne⟩

private lemma witness_support_compact_inj_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E} (he : e ≠ 0) :
    IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℝ e) ∧
      Injective (ContinuousLinearMap.toSpanSingleton ℝ e) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ e
  refine ⟨(isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap zero_lt_one).mpr
    ⟨L '' Metric.closedBall (0 : ℝ) 1,
      (isCompact_closedBall (0 : ℝ) 1).image L.continuous, subset_rfl⟩, ?_⟩
  intro c₁ c₂ h
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by
    simpa [L, ContinuousLinearMap.toSpanSingleton_apply, sub_smul] using
      sub_eq_zero.mpr h)).resolve_right he)

private lemma witness_support_solutionMap_and_obj :
    SolutionMapAssump (fun (ξ : ℝ) (z : ℝ) ↦ ξ + z) ∧
      ObjectiveAssump (fun z : ℝ ↦ (z ^ 2 : EReal)) (fun u : ℝ ↦ (u ^ 2 : EReal)) := by
  have hs : SolutionMapAssump (fun (ξ : ℝ) (z : ℝ) ↦ ξ + z) :=
    { measurable_fst := fun z ↦ measurable_id.add_const z
      weak_tendsto := fun hξ hz ↦
        tendsto_toWeakSpace_real_iff.mpr (hξ.add (tendsto_toWeakSpace_real_iff.mp hz)) }
  have hsq : TauCeti.IsWeakSeqLowerSemicontinuous (fun z : ℝ ↦ (z ^ 2 : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun z u hu ↦
      ((EReal.tendsto_coe.mpr ((continuous_pow 2).continuousAt.tendsto.comp
        (tendsto_toWeakSpace_real_iff.mp hu))).liminf_eq).ge
  have hprop : TauCeti.IsProper (fun z : ℝ ↦ (z ^ 2 : EReal)) :=
    TauCeti.isProper_iff.mpr ⟨fun z ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  exact ⟨hs, ⟨hprop, hsq, hsq⟩⟩

private lemma witness_support_existence_S {μ : Measure ℝ}
    {S_set : Set ℝ} (hS : MeasurableSet S_set)
    {ρ : Lp ℝ 2 μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hρ_int : Integrable ρ μ)
    (hκm : 1 < 2 * ∫ ξ in S_set, ρ ξ ∂μ)
    {ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set)} (hcomp : IsCompactOperator ιWb)
    (hinj : Injective ιWb) (S_η : Submodule ℝ (Lp ℝ 2 (μ.restrict S_set)))
    [FiniteDimensional ℝ S_η] (hdisj : Disjoint (LinearMap.range ιWb.toLinearMap) S_η) :
    let Tb_ε := enrichedRange hS ιWb S_η
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let f₀ : ℝ → EReal := fun z ↦ (z ^ 2 : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖ ^ 2
    ∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
      ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp ℝ 2 μ),
        smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
          f₀ g s ρ 0 H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((zStar, γStar), tbStar) ≤
        smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
          f₀ g s ρ 0 H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((z, γ), tb) := by
  obtain ⟨hs, hfg⟩ := witness_support_solutionMap_and_obj
  have hH_pen : PenaltyAssump (fun tb : Lp ℝ 2 μ ↦ ‖tb‖ ^ 2) := penaltyAssump_norm_sq
  have hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun w :
      ℝ × S_η × Lp ℝ 2 (μ.restrict S_setᶜ) ↦
      ((‖enrichedEmbedCLM hS ιWb S_η w‖ ^ 2 : ℝ) : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun w u hu ↦
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_pen.weakLsc
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
          simpa using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
            (φ.comp (enrichedEmbedCLM hS ιWb S_η)))
  exact exists_minimizer_smoothedSupportCorruptedRockafellian_of_isBounded (μ := μ)
    (q := 2) (q' := 2) (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    hS smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (Z_ad := Icc (-1 : ℝ) 1) ⟨(0 : ℝ), by norm_num⟩ isClosed_Icc (convex_Icc (-1 : ℝ) 1)
    (Metric.isBounded_Icc (-1 : ℝ) 1)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hs hfg ⟨0, fun u ↦ sq_nonneg u⟩ (ae_restrict_of_ae hρ_nn) hρ_int.integrableOn hκm
    (0 : Lp ℝ 2 μ) hcomp S_η (fun w ↦ hH_pen.nonneg _) hH_lsc
    (isNormCoercive_norm_sq_enriched hS hinj S_η hdisj)

private lemma witness_support_univ_part {μ : Measure ℝ}
    {ρ idT : Lp ℝ 2 μ} (hρ_P : ρ ∈ probDensitySet μ 2)
    (hcomp_univ : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℝ ρ))
    (hinj_univ : Injective (ContinuousLinearMap.toSpanSingleton ℝ ρ))
    (hdisj_univ : Disjoint (LinearMap.range (ContinuousLinearMap.toSpanSingleton ℝ ρ).toLinearMap)
      (Submodule.span ℝ {idT, 0}))
    (hdiff : SupportDiffAssump μ 2 2 (fun tb ↦ ‖tb‖ ^ 2) (fun z ↦ z ^ 2) (fun u ↦ u ^ 2)
      (fun ξ z ↦ ξ + z) 0 (Icc (-1 : ℝ) 1) (Ioo (-2 : ℝ) 2)) :
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
    let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖ ^ 2
    let S_η_univ : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ {idT, 0}
    ∃ ιWb_univ : ℝ →L[ℝ] Lp ℝ 2 μ,
      IsCompactOperator ιWb_univ ∧ Injective ιWb_univ ∧
      Disjoint (LinearMap.range ιWb_univ.toLinearMap) S_η_univ ∧
      let Tb_ε_univ := LinearMap.range ιWb_univ.toLinearMap ⊔ S_η_univ
      (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp ℝ 2 μ),
          smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)) ((zStar, γStar), tbStar) ≤
          smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)) ((z, γ), tb)) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tbStar : Lp ℝ 2 μ},
        zStar ∈ Z_ad → tbStar ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)) →
        IsMinOn
          (smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)))
          ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ρ ξ * smoothingDeriv chenMangasarianKernel 1
                (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateZ μ 2 s 0 tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ in (univ : Set ℝ),
            ρ ξ * smoothingDeriv chenMangasarianKernel 1
              (g (s ((0 + tbStar) ξ) zStar) - γStar) ∂μ) = 1 / 2) ∧
        (∀ tb ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)),
          0 ≤ 1 * fderiv ℝ H_bT tbStar (tb - tbStar) +
            2 * ∫ ξ in (univ : Set ℝ),
              ρ ξ * smoothingDeriv chenMangasarianKernel 1
                (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateTb μ 2 s 0 tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar))))
                  (tb - tbStar)) ξ ∂μ)) := by
  let S_η_univ : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ {idT, 0}
  have : FiniteDimensional ℝ S_η_univ :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton _).insert _)
  let ιWb_univ := ContinuousLinearMap.toSpanSingleton ℝ ρ
  let emb_univ : (ℝ × S_η_univ) →L[ℝ] Lp ℝ 2 μ :=
    ιWb_univ.comp (ContinuousLinearMap.fst ℝ ℝ S_η_univ) +
      S_η_univ.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ S_η_univ)
  have hemb_inj : Injective emb_univ := by
    refine (injective_iff_map_eq_zero _).mpr fun ⟨c, ⟨v, hv⟩⟩ hzero ↦ ?_
    have hsum : ιWb_univ c + v = 0 := hzero
    have hc0 : ιWb_univ c = 0 :=
      (Submodule.disjoint_def.mp hdisj_univ) (ιWb_univ c) ⟨c, rfl⟩
        ((eq_neg_of_add_eq_zero_left hsum) ▸ S_η_univ.neg_mem hv)
    have hc : c = 0 := hinj_univ (by rw [hc0, map_zero])
    exact Prod.ext hc (Subtype.ext (by rw [hc0, zero_add] at hsum; exact hsum))
  obtain ⟨hs, hfg⟩ := witness_support_solutionMap_and_obj
  let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖ ^ 2
  have hH_pen : PenaltyAssump H_bT := penaltyAssump_norm_sq
  have hH_lsc : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun p : ℝ × S_η_univ ↦ (H_bT (ιWb_univ p.1 + (p.2 : Lp ℝ 2 μ)) : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun w u hu ↦
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_pen.weakLsc
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦ by
          simpa [emb_univ] using
            TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (φ.comp emb_univ))
  have hH_coerc : TauCeti.IsNormCoercive
      (fun p : ℝ × S_η_univ ↦ (H_bT (ιWb_univ p.1 + (p.2 : Lp ℝ 2 μ)) : EReal)) :=
    isNormCoercive_norm_sq_comp_clm emb_univ hemb_inj
  have hexist_univ := exists_minimizer_smoothedSupportCorruptedRockafellian_univ (μ := μ)
    (Z := ℝ) (U := ℝ) (Wb := ℝ) (q := 2) (q' := 2) smoothingKernelAssump_chenMangasarian
    zero_lt_one (by norm_num : (1 : ℝ) < 2) zero_lt_one
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    (Z_ad := Icc (-1 : ℝ) 1) ⟨(0 : ℝ), by norm_num⟩ isClosed_Icc (convex_Icc (-1 : ℝ) 1)
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    hs hfg (Or.inl (Metric.isBounded_Icc (-1 : ℝ) 1)) ⟨0, fun u ↦ sq_nonneg u⟩
    hρ_P (0 : Lp ℝ 2 μ) (ιWb := ιWb_univ) hcomp_univ S_η_univ
    (H_bT := H_bT) (fun p ↦ hH_pen.nonneg _) hH_lsc hH_coerc
  refine ⟨ιWb_univ, hcomp_univ, hinj_univ, hdisj_univ, hexist_univ,
    fun {zStar γStar tbStar} hzStar htbStar hmin ↦
      optimality_conditions_smoothedSupportCorruptedRockafellian_univ_paperDomains
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) smoothingKernelAssump_chenMangasarian zero_lt_one
        (by norm_num : (2 : ℝ) ≠ 0) (convex_Icc (-1 : ℝ) 1)
        (LinearMap.range ιWb_univ.toLinearMap ⊔ S_η_univ) hρ_P 0 hdiff hzStar htbStar
        (fun _ _ ↦ rfl) hmin⟩

private lemma witness_support_gamma_both {μ : Measure ℝ} [SigmaFinite μ]
    (hμ : μ = Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
    {ρ idT : Lp ℝ 2 μ} (hρ_nn : 0 ≤ᵐ[μ] ρ) (hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id) :
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let f₀ : ℝ → EReal := fun z ↦ (z ^ 2 : EReal)
    let g : ℝ → ℝ := fun u ↦ u ^ 2
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖ ^ 2
    let ℙ : Measure ℝ := μ.withDensity (fun ξ ↦ ENNReal.ofReal (ρ ξ))
    let Ξtilde : ℕ → Set ℝ := fun n ↦ Icc (0 : ℝ) (4 - ((n : ℝ) + 2)⁻¹)
    let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • ρ
    let Tb_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {idT, ρ}
    MeasureChangeAssump ℙ μ ∧ ApproxSubspacesAssump μ Ξtilde ∧
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ 2 2
        (finiteMeasureApprox μ Ξtilde n) chenMangasarianKernel 1 2 (θ n) f₀ g s
        ρ (η_n n) H_bT (Tb_n n : Set (Lp ℝ 2 μ)))
      (smoothedSupportRockafellianOn Z_ad ℙ μ 2 chenMangasarianKernel 1 2 f₀ g s) ∧
    TendstoWeakStrongGamma
      (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ 2 2
        univ chenMangasarianKernel 1 2 (θ n) f₀ g s
        ρ (η_n n) H_bT (Tb_n n : Set (Lp ℝ 2 μ)))
      (smoothedSupportRockafellianOn Z_ad ℙ μ 2 chenMangasarianKernel 1 2 f₀ g s) := by
  have hμ_univ : μ univ = 4 := fourPoints_measure_univ hμ
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  let ℙ : Measure ℝ := μ.withDensity (fun ξ ↦ ENNReal.ofReal (ρ ξ))
  have hμ_change : MeasureChangeAssump ℙ μ :=
    { sigmaFinite := inferInstance
      ac := withDensity_absolutelyContinuous μ _ }
  have hρ_rn : (ρ : ℝ → ℝ) =ᵐ[μ] rnDensity ℙ μ := by
    have hmeas_ofReal : Measurable (fun ξ ↦ ENNReal.ofReal (ρ ξ)) :=
      ENNReal.measurable_ofReal.comp (Lp.stronglyMeasurable ρ).measurable
    filter_upwards [hρ_nn, Measure.rnDeriv_withDensity μ hmeas_ofReal] with ξ hnn hrn
    rw [rnDensity_def, hrn, ENNReal.toReal_ofReal hnn]
  let Ξtilde : ℕ → Set ℝ := fun n ↦ Icc (0 : ℝ) (4 - ((n : ℝ) + 2)⁻¹)
  have hΞ : ApproxSubspacesAssump μ Ξtilde := witness_approx_subspaces_fourPoints hμ
  let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • ρ
  let Tb_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {idT, ρ}
  have hθ : Tendsto θ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpen : Tendsto (fun n ↦ θ n * ‖idT - η_n n‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ θ n * ‖idT - η_n n‖ ^ 2) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ‖ρ‖ ^ 2 := by
      ext n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [θ, η_n, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow]
      field_simp [hpos.ne']
    rw [heq]
    simpa only [one_div, zero_mul] using
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖ρ‖ ^ 2)
  have hid_Tb : ∀ n, idT ∈ Tb_n n := fun _ ↦ Submodule.subset_span (Set.mem_insert _ _)
  have hηn_Tb : ∀ n, η_n n ∈ Tb_n n := fun n ↦
    (Tb_n n).add_mem (hid_Tb n)
      ((Tb_n n).smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨hs, hfg⟩ := witness_support_solutionMap_and_obj
  have hH_pen : PenaltyAssump (fun tb : Lp ℝ 2 μ ↦ ‖tb‖ ^ 2) := penaltyAssump_norm_sq
  exact ⟨hμ_change, hΞ,
    weakStrongGamma_smoothedSupportCorruptedRockafellian_paperDomains hμ_change hΞ
      smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg hθ hρ_nn hρ_rn hid_ae
      hid_Tb hηn_Tb hH_pen hpen,
    weakStrongGamma_smoothedSupportCorruptedRockafellian_univ ℙ
      smoothingKernelAssump_chenMangasarian zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := ℝ))
      isClosed_Icc (convex_Icc (-1 : ℝ) 1) hs hfg hθ hρ_nn hρ_rn hid_ae hH_pen hpen
      fun n ↦ (Tb_n n).sub_mem (hid_Tb n) (hηn_Tb n)⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Section 5.3 combining
Theorem 5.4 (`exists_minimizer_smoothedSupportCorruptedRockafellian_of_isBounded` and `_univ`),
Theorem 5.5 (`optimality_conditions_smoothedSupportCorruptedRockafellian_paperDomains` and
`_univ_paperDomains`), and Theorem 5.6
(`weakStrongGamma_smoothedSupportCorruptedRockafellian_paperDomains` and `_univ`) on
`μ = δ₀ + δ₁ + δ₂ + δ₃`, `S_set = Icc (0 : ℝ) 2`, `ρ = (1 / 3) • 1_{[0, 2]}`, and unified
`g u = u ^ 2`. -/
theorem witness_supportCorruption : (
    let μ : Measure ℝ :=
      Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3
    let S_set : Set ℝ := Icc (0 : ℝ) 2
    let hS : MeasurableSet S_set := measurableSet_Icc
    ∃ (ρ idT : Lp ℝ 2 μ) (ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set)),
      let S_η := supportSpanSubmodule μ 2 S_set idT 0
      let Tb_ε := enrichedRange hS ιWb S_η
      let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
      let V : Set ℝ := Ioo (-2 : ℝ) 2
      let f₀_real : ℝ → ℝ := fun z ↦ z ^ 2
      let f₀ : ℝ → EReal := fun z ↦ (f₀_real z : EReal)
      let g : ℝ → ℝ := fun u ↦ u ^ 2
      let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
      let H_bT : Lp ℝ 2 μ → ℝ := fun tb ↦ ‖tb‖ ^ 2
      ρ ∈ probDensitySet μ 2 ∧
      1 < 2 * ∫ ξ in S_set, ρ ξ ∂μ ∧
      IsCompactOperator ιWb ∧ Injective ιWb ∧
      Disjoint (LinearMap.range ιWb.toLinearMap) S_η ∧
      SupportDiffAssump μ 2 2 H_bT f₀_real g s 0 Z_ad V ∧
      (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
        ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp ℝ 2 μ),
          smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((zStar, γStar), tbStar) ≤
          smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε : Set (Lp ℝ 2 μ)) ((z, γ), tb)) ∧
      (let S_η_univ : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ {idT, 0}
       ∃ ιWb_univ : ℝ →L[ℝ] Lp ℝ 2 μ,
         IsCompactOperator ιWb_univ ∧ Injective ιWb_univ ∧
         Disjoint (LinearMap.range ιWb_univ.toLinearMap) S_η_univ ∧
         let Tb_ε_univ := LinearMap.range ιWb_univ.toLinearMap ⊔ S_η_univ
         (∃ zStar ∈ Z_ad, ∃ γStar : ℝ, ∃ tbStar ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)),
           ∀ z ∈ Z_ad, ∀ (γ : ℝ) (tb : Lp ℝ 2 μ),
             smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
               f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)) ((zStar, γStar), tbStar) ≤
             smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
               f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)) ((z, γ), tb)) ∧
         (∀ {zStar : ℝ} {γStar : ℝ} {tbStar : Lp ℝ 2 μ},
           zStar ∈ Z_ad → tbStar ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)) →
           IsMinOn
             (smoothedSupportCorruptedRockafellian μ 2 2 univ chenMangasarianKernel 1 2 1
               f₀ g s ρ 0 H_bT (Tb_ε_univ : Set (Lp ℝ 2 μ)))
             ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar) →
           (∀ z ∈ Z_ad,
             0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
               2 * ∫ ξ in (univ : Set ℝ),
                 ρ ξ * smoothingDeriv chenMangasarianKernel 1
                   (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                   ((clmAdjoint (fderivStateZ μ 2 s 0 tbStar zStar)
                     (fderivQoi μ 2 2 g
                       (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
           ((∫ ξ in (univ : Set ℝ),
               ρ ξ * smoothingDeriv chenMangasarianKernel 1
                 (g (s ((0 + tbStar) ξ) zStar) - γStar) ∂μ) = 1 / 2) ∧
           (∀ tb ∈ (Tb_ε_univ : Set (Lp ℝ 2 μ)),
             0 ≤ 1 * fderiv ℝ H_bT tbStar (tb - tbStar) +
               2 * ∫ ξ in (univ : Set ℝ),
                 ρ ξ * smoothingDeriv chenMangasarianKernel 1
                   (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                   ((clmAdjoint (fderivStateTb μ 2 s 0 tbStar zStar)
                     (fderivQoi μ 2 2 g
                       (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar))))
                     (tb - tbStar)) ξ ∂μ))) ∧
      (∀ {zStar : ℝ} {γStar : ℝ} {tbStar : Lp ℝ 2 μ},
        zStar ∈ Z_ad → tbStar ∈ (Tb_ε : Set (Lp ℝ 2 μ)) →
        IsMinOn
          (smoothedSupportCorruptedRockafellian μ 2 2 S_set chenMangasarianKernel 1 2 1
            f₀ g s ρ 0 H_bT (Tb_ε : Set (Lp ℝ 2 μ)))
          ((Z_ad ×ˢ univ) ×ˢ univ) ((zStar, γStar), tbStar) →
        (∀ z ∈ Z_ad,
          0 ≤ fderiv ℝ f₀_real zStar (z - zStar) +
            2 * ∫ ξ in S_set,
              ρ ξ * smoothingDeriv chenMangasarianKernel 1 (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateZ μ 2 s 0 tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar)))) (z - zStar)) ξ ∂μ) ∧
        ((∫ ξ in S_set,
            ρ ξ * smoothingDeriv chenMangasarianKernel 1 (g (s ((0 + tbStar) ξ) zStar) - γStar)
            ∂μ) = 1 / 2) ∧
        (∀ tb ∈ (Tb_ε : Set (Lp ℝ 2 μ)),
          0 ≤ 1 * fderiv ℝ H_bT tbStar (tb - tbStar) +
            2 * ∫ ξ in S_set,
              ρ ξ * smoothingDeriv chenMangasarianKernel 1 (g (s ((0 + tbStar) ξ) zStar) - γStar) *
                ((clmAdjoint (fderivStateTb μ 2 s 0 tbStar zStar)
                  (fderivQoi μ 2 2 g
                    (stateLp μ 2 (fun ξ ↦ s ((0 + tbStar) ξ) zStar))))
                  (tb - tbStar)) ξ ∂μ)) ∧
      (let ℙ : Measure ℝ := μ.withDensity (fun ξ ↦ ENNReal.ofReal (ρ ξ))
       let Ξtilde : ℕ → Set ℝ := fun n ↦ Icc (0 : ℝ) (4 - ((n : ℝ) + 2)⁻¹)
       let θ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
       let η_n : ℕ → Lp ℝ 2 μ := fun n ↦ idT + ((n : ℝ) + 1)⁻¹ • ρ
       let Tb_n : ℕ → Submodule ℝ (Lp ℝ 2 μ) := fun _ ↦ Submodule.span ℝ {idT, ρ}
       MeasureChangeAssump ℙ μ ∧ ApproxSubspacesAssump μ Ξtilde ∧
       TendstoWeakStrongGamma
         (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ 2 2
           (finiteMeasureApprox μ Ξtilde n) chenMangasarianKernel 1 2 (θ n) f₀ g s
           ρ (η_n n) H_bT (Tb_n n : Set (Lp ℝ 2 μ)))
         (smoothedSupportRockafellianOn Z_ad ℙ μ 2 chenMangasarianKernel 1 2 f₀ g s) ∧
       TendstoWeakStrongGamma
         (fun n ↦ smoothedSupportCorruptedRockafellianOn Z_ad μ 2 2
           univ chenMangasarianKernel 1 2 (θ n) f₀ g s
           ρ (η_n n) H_bT (Tb_n n : Set (Lp ℝ 2 μ)))
         (smoothedSupportRockafellianOn Z_ad ℙ μ 2 chenMangasarianKernel 1 2 f₀ g s))) := by
  dsimp only
  let μ : Measure ℝ :=
    Measure.dirac (0 : ℝ) + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3
  let S_set : Set ℝ := Icc (0 : ℝ) 2
  have hS : MeasurableSet S_set := measurableSet_Icc
  have hμ_univ : μ univ = 4 := fourPoints_measure_univ rfl
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ by norm_num⟩
  have hid_mem : MemLp (id : ℝ → ℝ) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_id 3 <|
      (fourPoints_ae_iff rfl _).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  let idT : Lp ℝ 2 μ := hid_mem.toLp id
  have hid_ae : (idT : ℝ → ℝ) =ᵐ[μ] id := MemLp.coeFn_toLp hid_mem
  have hρ_mem : MemLp (S_set.indicator (fun _ ↦ (1 / 3 : ℝ))) 2 μ :=
    (memLp_const (1 / 3 : ℝ)).indicator hS.nullMeasurableSet
  let ρ : Lp ℝ 2 μ := hρ_mem.toLp (S_set.indicator (fun _ ↦ 1 / 3))
  have hρ_ae : (ρ : ℝ → ℝ) =ᵐ[μ] S_set.indicator (fun _ ↦ 1 / 3) := MemLp.coeFn_toLp hρ_mem
  have hρ_nn : 0 ≤ᵐ[μ] ρ :=
    hρ_ae.mono fun ξ h ↦ h ▸ indicator_nonneg (fun _ _ ↦ by norm_num) ξ
  have hρ_int : Integrable ρ μ := (Lp.memLp ρ).integrable (by norm_num)
  obtain ⟨hρ_P, hρ_S_int⟩ := witness_support_rho_mem rfl hρ_ae
  have hκm : (1 : ℝ) < 2 * ∫ ξ in S_set, ρ ξ ∂μ := by rw [hρ_S_int]; norm_num
  obtain ⟨e₂, he₂_ae, he₂_ne⟩ := witness_support_e2_exists rfl
  let ιWb : ℝ →L[ℝ] Lp ℝ 2 (μ.restrict S_set) := ContinuousLinearMap.toSpanSingleton ℝ e₂
  obtain ⟨hcomp, hinj⟩ := witness_support_compact_inj_span he₂_ne
  let S_η := supportSpanSubmodule μ 2 S_set idT 0
  have hdisj : Disjoint (LinearMap.range ιWb.toLinearMap) S_η :=
    disjoint_thirdOsc_span_id_witness rfl he₂_ae hid_ae
  have hdiff : SupportDiffAssump μ 2 2 (fun tb ↦ ‖tb‖ ^ 2) (fun z ↦ z ^ 2) (fun u ↦ u ^ 2)
      (fun ξ z ↦ ξ + z) 0 (Icc (-1 : ℝ) 1) (Ioo (-2 : ℝ) 2) :=
    witness_support_diffAssump rfl
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by
    have h1 := hρ_S_int
    rw [setIntegral_congr_ae hS ((h0 ▸ Lp.coeFn_zero ℝ 2 μ).mono fun _ (h : ρ _ = (0 : ℝ)) _ ↦ h),
      integral_zero] at h1
    norm_num at h1
  obtain ⟨hcomp_univ, hinj_univ⟩ := witness_support_compact_inj_span hρ_ne
  refine ⟨ρ, idT, ιWb, hρ_P, hκm, hcomp, hinj, hdisj, hdiff,
    witness_support_existence_S hS hρ_nn hρ_int hκm hcomp hinj S_η hdisj,
    witness_support_univ_part hρ_P hcomp_univ hinj_univ
      (witness_disjoint_span_univ rfl hρ_ae hid_ae) hdiff,
    fun {zStar γStar tbStar} hzStar htbStar hmin ↦
      optimality_conditions_smoothedSupportCorruptedRockafellian_paperDomains
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) smoothingKernelAssump_chenMangasarian zero_lt_one
        (by norm_num : (2 : ℝ) ≠ 0) (convex_Icc (-1 : ℝ) 1)
        (enrichedRange hS ιWb S_η) hdiff (ae_restrict_of_ae hρ_nn) hρ_int.integrableOn
        hzStar htbStar (fun _ _ ↦ rfl) hmin,
    witness_support_gamma_both rfl hρ_nn hid_ae⟩

end SupportNonVacuity

end Papers.arxiv_2604_00226
