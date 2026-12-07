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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2604_00226.CorruptedFormulation
public import Papers.arxiv_2604_00226.Smoothing
public import Papers.arxiv_2604_00226.SmoothingStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Fréchet Calculus for Smoothed-Corrupted Rockafellian Functionals

This module formalizes the differentiability framework and partial Fréchet/scalar derivative
calculus for the auxiliary smoothed-corrupted Rockafellian functional in risk-averse
PDE-constrained optimization under distributional uncertainty (`arXiv:2604.00226v2`, Section 4.3),
together with a joint-differentiability non-vacuity witness for Lemma 4.1.

## Main declarations

* `Papers.«arxiv-2604.00226».clmAdjoint`, `Papers.«arxiv-2604.00226».clmAdjoint_apply`.
* `Papers.«arxiv-2604.00226».smoothedCorruptedAuxObj`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian_eq_coe_aux`.
* `Papers.«arxiv-2604.00226».stateLp`, `Papers.«arxiv-2604.00226».qoiLp`,
  `Papers.«arxiv-2604.00226».weightedSetIntegralCLM`,
  `Papers.«arxiv-2604.00226».DifferentiabilityAssump`,
  `Papers.«arxiv-2604.00226».fderivStateTb`, `Papers.«arxiv-2604.00226».fderivStateZ`,
  `Papers.«arxiv-2604.00226».fderivQoi`.
* `Papers.«arxiv-2604.00226».integrableOn_smoothPosPart_sub_mul`,
  `Papers.«arxiv-2604.00226».memLp_smoothPosPart_sub_of_finite`,
  `Papers.«arxiv-2604.00226».memLp_mul_smoothingDeriv`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_smoothPosPart_of_integrableOn`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_smoothPosPart`,
  `Papers.«arxiv-2604.00226».hasDerivAt_integral_smoothPosPart_sub_scalar`.
* `Papers.«arxiv-2604.00226».hasFDerivAt_integral_comp_stateLp_of_integrableOn`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_comp_stateLp`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_z`,
  `Papers.«arxiv-2604.00226».hasDerivAt_auxObj_gamma`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_gamma`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_t`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_tb`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_smoothedCorruptedAuxObj`,
  `Papers.«arxiv-2604.00226».witness_hasFDerivAt_smoothedCorruptedAuxObj`.

## Source correspondence

* `Preprint.tex` (`arXiv:2604.00226v2`),
  Section 4.3 (adjoint notation):
  `Papers.«arxiv-2604.00226».clmAdjoint`, `Papers.«arxiv-2604.00226».clmAdjoint_apply`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  eq. (4.14) and eq. (4.15):
  `Papers.«arxiv-2604.00226».smoothedCorruptedAuxObj`,
  `Papers.«arxiv-2604.00226».smoothedCorruptedRockafellian_eq_coe_aux`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Assumption 4.4: `Papers.«arxiv-2604.00226».stateLp`,
  `Papers.«arxiv-2604.00226».qoiLp`, `Papers.«arxiv-2604.00226».DifferentiabilityAssump`.
* `Preprint.tex` (`arXiv:2604.00226v2`),
  Lemma 4.1:
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_smoothPosPart`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_comp_stateLp_of_integrableOn`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_integral_comp_stateLp`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_z`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_gamma`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_t`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_auxObj_tb`,
  `Papers.«arxiv-2604.00226».hasFDerivAt_smoothedCorruptedAuxObj`,
  `Papers.«arxiv-2604.00226».witness_hasFDerivAt_smoothedCorruptedAuxObj`.

## Source notes

* In `arXiv:2604.00226v2`, Lemma 4.1 writes `I : \mathbf{T} \to
  \mathbf{T}` in the partial derivative with respect to `t \in \mathrm{T}`, where pairing on
  `\mathrm{T} = L^q(\Xi)` (`h \mapsto \int_{\Xi_\varepsilon}
  \mathcal{J}_{+,\delta}(z,\gamma;\omega_\varepsilon(\psi))\, h\, d\mu`) is intended, matching
  item (3) of Theorem 4.2.
* In `arXiv:2604.00226v2`, Assumption 4.4 item (2) states
  `s(\omega_\varepsilon(\psi), z) \in L^p(\Xi; U)` for `z \in Z_{\mathrm{ad}}` while item (5)
  differentiates `V \ni z \mapsto s(\psi, z) \in L^p(\Xi; U)` on `V \supset Z_{\mathrm{ad}}`, and
  items (4)–(5) omit `\omega_\varepsilon` around `\psi` and assume separate partial Fréchet
  differentiability of `s`. Separate partial differentiability establishes all four partial Fréchet
  derivatives (`hasFDerivAt_auxObj_*`) under the paper's standing `q ∈ (1, ∞)` (`q ≠ ⊤`), whereas
  joint Fréchet differentiability of `\widehat{\Phi}_\varepsilon^\delta` on the product space fails
  under separate partial differentiability alone (`CorruptedCalculusCounterexample`) and is
  recovered under joint Fréchet differentiability of `(tb', z') ↦ stateLp μ p (s (η_ε + tb', z'))`
  (`hasFDerivAt_smoothedCorruptedAuxObj`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2604_00226

/-! ### Generalized adjoint composition operator -/

section Adjoint

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Generalized adjoint pullback `G^* : (Y →L[ℝ] Z) →L[ℝ] (X →L[ℝ] Z)` sending `F` to `F.comp G`.
-/
noncomputable def clmAdjoint (G : X →L[ℝ] Y) : (Y →L[ℝ] Z) →L[ℝ] (X →L[ℝ] Z) :=
  (ContinuousLinearMap.compL ℝ X Y Z).flip G

/-- Definitional formula for `clmAdjoint`. -/
theorem clmAdjoint_def (G : X →L[ℝ] Y) :
    clmAdjoint (Z := Z) G = (ContinuousLinearMap.compL ℝ X Y Z).flip G := by rfl

@[simp, grind =]
theorem clmAdjoint_apply (G : X →L[ℝ] Y) (F : Y →L[ℝ] Z) : clmAdjoint G F = F.comp G := by rfl

/-- Pointwise evaluation formula for `clmAdjoint G F`. -/
theorem clmAdjoint_apply_apply (G : X →L[ℝ] Y) (F : Y →L[ℝ] Z) (x : X) :
    clmAdjoint G F x = F (G x) := by rfl

end Adjoint

/-! ### Auxiliary real-valued Rockafellian functional -/

section AuxFunctional

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]

/-- Real-valued auxiliary functional `Φ̂_ε^δ(z, γ; t, tb)` obtained from the smoothed-corrupted
Rockafellian by replacing the extended-real Lebesgue integral with the Bochner integral over
`S_set` and omitting the constraint set indicators. -/
noncomputable def smoothedCorruptedAuxObj (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (z : Z) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) : ℝ :=
  f₀ z + γ +
    κ * (∫ ξ in S_set, smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ((ρ_ε + t) ξ) ∂μ) +
    θ * H (t, tb)

/-- Definitional formula for `smoothedCorruptedAuxObj`. -/
theorem smoothedCorruptedAuxObj_def (μ : Measure Ξ) (q q' : ℝ≥0∞) (S_set : Set Ξ)
    (ζ : ℝ → ℝ) (δ κ θ : ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (ρ_ε : Lp ℝ q μ) (η_ε : Lp Ξ q' μ) (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ)
    (z : Z) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t tb =
      f₀ z + γ +
        κ * (∫ ξ in S_set, smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ((ρ_ε + t) ξ) ∂μ) +
        θ * H (t, tb) := by rfl

/-- When `f₀_ereal z = f₀ z`, `0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t)`, the smoothed integrand is Bochner
integrable on `S_set`, and `(t, tb) ∈ D_t ×ˢ D_tb`, `smoothedCorruptedRockafellian` coincides with
the coercion of `smoothedCorruptedAuxObj`. -/
theorem smoothedCorruptedRockafellian_eq_coe_aux {μ : Measure Ξ} {q q' : ℝ≥0∞}
    {S_set : Set Ξ} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {κ θ : ℝ} {f₀_ereal : Z → EReal} {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
    {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ}
    {D_t : Set (Lp ℝ q μ)} {D_tb : Set (Lp Ξ q' μ)}
    {z : Z} {γ : ℝ} {t : Lp ℝ q μ} {tb : Lp Ξ q' μ}
    (hf₀ : f₀_ereal z = (f₀ z : EReal)) (hnn : 0 ≤ᵐ[μ.restrict S_set] (ρ_ε + t))
    (hint : IntegrableOn
      (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ((ρ_ε + t) ξ)) S_set μ)
    (ht : t ∈ D_t) (htb : tb ∈ D_tb) :
    smoothedCorruptedRockafellian μ q q' S_set ζ δ κ θ f₀_ereal g s ρ_ε η_ε H D_t D_tb
      ((z, γ), (t, tb)) =
      (smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t tb : EReal) := by
  have hprod_nn : 0 ≤ᵐ[μ.restrict S_set]
      fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ) * ((ρ_ε + t) ξ) :=
    hnn.mono fun _ hξ ↦ mul_nonneg (smoothPosPart_nonneg hζ hδ _) hξ
  rw [smoothedCorruptedRockafellian_def, smoothedCorruptedAuxObj_def, hf₀,
    (ofReal_integral_eq_lintegral_ofReal hint hprod_nn).symm, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hprod_nn), TauCeti.erealIndicator_of_mem ht, add_zero,
    TauCeti.erealIndicator_of_mem htb, add_zero]
  simp only [EReal.coe_add, EReal.coe_mul]

end AuxFunctional

/-! ### `L^p` superposition liftings, weighted integral pairing, and differentiability assumption -/

section DifferentiabilityFramework

section LiftingsAndPairing

variable {Ξ U : Type*} [MeasurableSpace Ξ]

/-- Totalized `L^p(Ξ, μ; U)` lifting of `f : Ξ → U`, equal to `h.toLp f` when `MemLp f p μ` and `0`
otherwise. -/
noncomputable def stateLp [NormedAddCommGroup U] (μ : Measure Ξ) (p : ℝ≥0∞) (f : Ξ → U) :
    Lp U p μ := by classical exact if h : MemLp f p μ then h.toLp f else 0

/-- Definitional formula for `stateLp`. -/
theorem stateLp_def [NormedAddCommGroup U] (μ : Measure Ξ) (p : ℝ≥0∞) (f : Ξ → U) :
    stateLp μ p f = by classical exact if h : MemLp f p μ then h.toLp f else 0 := by rfl

@[simp]
theorem stateLp_of_memLp [NormedAddCommGroup U] {μ : Measure Ξ} {p : ℝ≥0∞} {f : Ξ → U}
    (h : MemLp f p μ) : stateLp μ p f = h.toLp f := by classical simp [stateLp, h]

/-- Whenever `MemLp f p μ`, `stateLp μ p f` agrees `μ`-almost everywhere with `f`. -/
theorem stateLp_ae_eq [NormedAddCommGroup U] {μ : Measure Ξ} {p : ℝ≥0∞} {f : Ξ → U}
    (h : MemLp f p μ) : (stateLp μ p f : Ξ → U) =ᵐ[μ] f := by
  rw [stateLp_of_memLp h]; exact MemLp.coeFn_toLp h

/-- Totalized `L^{q'}(Ξ, μ)` Nemytskii operator mapping `u : Lp U p μ` to `h.toLp (g ∘ u)` when
`MemLp (fun ξ ↦ g (u ξ)) q' μ` and `0` otherwise. -/
noncomputable def qoiLp [NormedAddCommGroup U] (μ : Measure Ξ) {p : ℝ≥0∞} (q' : ℝ≥0∞)
    (g : U → ℝ) (u : Lp U p μ) : Lp ℝ q' μ := by
  classical exact if h : MemLp (fun ξ ↦ g (u ξ)) q' μ then h.toLp (fun ξ ↦ g (u ξ)) else 0

/-- Definitional formula for `qoiLp`. -/
theorem qoiLp_def [NormedAddCommGroup U] (μ : Measure Ξ) {p : ℝ≥0∞} (q' : ℝ≥0∞)
    (g : U → ℝ) (u : Lp U p μ) : qoiLp μ q' g u =
      by classical exact if h : MemLp (fun ξ ↦ g (u ξ)) q' μ then h.toLp _ else 0 := by rfl

@[simp]
theorem qoiLp_of_memLp [NormedAddCommGroup U] {μ : Measure Ξ} {p q' : ℝ≥0∞}
    {g : U → ℝ} {u : Lp U p μ} (h : MemLp (fun ξ ↦ g (u ξ)) q' μ) :
    qoiLp μ q' g u = h.toLp (fun ξ ↦ g (u ξ)) := by classical simp [qoiLp, h]

/-- Whenever `MemLp (fun ξ ↦ g (u ξ)) q' μ`, `qoiLp μ q' g u` agrees `μ`-a.e. with `g ∘ u`. -/
theorem qoiLp_ae_eq [NormedAddCommGroup U] {μ : Measure Ξ} {p q' : ℝ≥0∞}
    {g : U → ℝ} {u : Lp U p μ} (h : MemLp (fun ξ ↦ g (u ξ)) q' μ) :
    (qoiLp μ q' g u : Ξ → ℝ) =ᵐ[μ] fun ξ ↦ g (u ξ) := by
  rw [qoiLp_of_memLp h]; exact MemLp.coeFn_toLp h

/-- Composing `qoiLp` with `stateLp` recovers `ξ ↦ g (f ξ)` `μ`-almost everywhere. -/
theorem qoiLp_stateLp_ae_eq [NormedAddCommGroup U] {μ : Measure Ξ} {p q' : ℝ≥0∞}
    {g : U → ℝ} {f : Ξ → U} (hf : MemLp f p μ)
    (hg : MemLp (fun ξ ↦ g ((stateLp μ p f : Ξ → U) ξ)) q' μ) :
    (qoiLp μ q' g (stateLp μ p f) : Ξ → ℝ) =ᵐ[μ] fun ξ ↦ g (f ξ) :=
  (qoiLp_ae_eq hg).trans ((stateLp_ae_eq hf).fun_comp g)

private lemma setIntegral_norm_mul_le_eLpNorm_mul_norm {μ : Measure Ξ} {s r : ℝ≥0∞}
    [ENNReal.HolderTriple s r 1] {S_set : Set Ξ} {weight : Ξ → ℝ}
    (hw : MemLp weight s (μ.restrict S_set)) (h : Lp ℝ r μ) :
    (∫ ξ in S_set, ‖weight ξ * h ξ‖ ∂μ) ≤
      (eLpNorm weight s (μ.restrict S_set)).toReal * ‖h‖ := by
  set ν := μ.restrict S_set
  have hh_mem : MemLp (fun ξ ↦ h ξ) r ν := (Lp.memLp h).restrict S_set
  have hint : Integrable (weight • ⇑h) ν := hw.integrable_mul hh_mem
  have h2 : ∫ ξ, ‖weight ξ * h ξ‖ ∂ν = (eLpNorm (weight • ⇑h) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    exact integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
  have h4 : (eLpNorm (weight • ⇑h) 1 ν).toReal ≤
      (eLpNorm weight s ν).toReal * (eLpNorm ⇑h r ν).toReal := by
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top hh_mem.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hw.aestronglyMeasurable hh_mem.aestronglyMeasurable)
  have h5 : (eLpNorm ⇑h r ν).toReal ≤ ‖h‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp h).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  exact h2.trans_le (h4.trans (mul_le_mul_of_nonneg_left h5 ENNReal.toReal_nonneg))

private noncomputable def weightedSetIntegralCLMAux {μ : Measure Ξ} {s r : ℝ≥0∞}
    [Fact (1 ≤ r)] [ENNReal.HolderTriple s r 1] {S_set : Set Ξ} {weight : Ξ → ℝ}
    (hw : MemLp weight s (μ.restrict S_set)) : Lp ℝ r μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ ξ in S_set, weight ξ * h ξ ∂μ
      map_add' := fun h₁ h₂ ↦ by
        have hi₁ : IntegrableOn (fun ξ ↦ weight ξ * h₁ ξ) S_set μ :=
          hw.integrable_mul ((Lp.memLp h₁).restrict S_set)
        have hi₂ : IntegrableOn (fun ξ ↦ weight ξ * h₂ ξ) S_set μ :=
          hw.integrable_mul ((Lp.memLp h₂).restrict S_set)
        have hae : (fun ξ ↦ weight ξ * (h₁ + h₂ : Lp ℝ r μ) ξ) =ᵐ[μ.restrict S_set]
            fun ξ ↦ weight ξ * h₁ ξ + weight ξ * h₂ ξ :=
          (ae_restrict_of_ae (Lp.coeFn_add h₁ h₂)).mono fun _ hξ ↦ by
            dsimp only; rw [hξ, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add hi₁ hi₂]
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        have hae : (fun ξ ↦ weight ξ * (c • h : Lp ℝ r μ) ξ) =ᵐ[μ.restrict S_set]
            fun ξ ↦ c * (weight ξ * h ξ) :=
          (ae_restrict_of_ae (Lp.coeFn_smul c h)).mono fun _ hξ ↦ by
            dsimp only; rw [hξ, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    (eLpNorm weight s (μ.restrict S_set)).toReal
    fun h ↦ (norm_integral_le_integral_norm _).trans
      (setIntegral_norm_mul_le_eLpNorm_mul_norm hw h)

/-- Continuous linear functional `h ↦ ∫ ξ in S_set, weight ξ * h ξ ∂μ` on `Lp ℝ r μ` induced via
Hölder's inequality by a weight in `L^s(μ.restrict S_set)` (and `0` outside `L^s`). -/
noncomputable def weightedSetIntegralCLM (μ : Measure Ξ) (s r : ℝ≥0∞) [Fact (1 ≤ r)]
    [ENNReal.HolderTriple s r 1] (S_set : Set Ξ) (weight : Ξ → ℝ) : Lp ℝ r μ →L[ℝ] ℝ := by
  classical exact if hw : MemLp weight s (μ.restrict S_set) then weightedSetIntegralCLMAux hw else 0

@[simp, grind =]
theorem weightedSetIntegralCLM_apply {μ : Measure Ξ} {s r : ℝ≥0∞} [Fact (1 ≤ r)]
    [ENNReal.HolderTriple s r 1] {S_set : Set Ξ} {weight : Ξ → ℝ}
    (hw : MemLp weight s (μ.restrict S_set)) (h : Lp ℝ r μ) :
    weightedSetIntegralCLM μ s r S_set weight h = ∫ ξ in S_set, weight ξ * h ξ ∂μ := by
  classical simp [weightedSetIntegralCLM, weightedSetIntegralCLMAux, hw]

/-- Almost-everywhere equal weights on `S_set` define identical continuous linear functionals via
`weightedSetIntegralCLM`. -/
theorem weightedSetIntegralCLM_congr_ae {μ : Measure Ξ} {s r : ℝ≥0∞} [Fact (1 ≤ r)]
    [ENNReal.HolderTriple s r 1] {S_set : Set Ξ} {w₁ w₂ : Ξ → ℝ}
    (hae : w₁ =ᵐ[μ.restrict S_set] w₂) :
    weightedSetIntegralCLM μ s r S_set w₁ = weightedSetIntegralCLM μ s r S_set w₂ := by
  by_cases hw₁ : MemLp w₁ s (μ.restrict S_set)
  · have hw₂ : MemLp w₂ s (μ.restrict S_set) := hw₁.ae_eq hae
    ext h
    rw [weightedSetIntegralCLM_apply hw₁, weightedSetIntegralCLM_apply hw₂]
    exact integral_congr_ae (hae.mono fun _ hξ ↦ by dsimp only; rw [hξ])
  · have hw₂ : ¬ MemLp w₂ s (μ.restrict S_set) := fun h ↦ hw₁ (h.ae_eq hae.symm)
    classical simp [weightedSetIntegralCLM, hw₁, hw₂]

end LiftingsAndPairing

section DerivativeDefs

/-- Partial Fréchet derivative of `tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z)` at `tb`. -/
noncomputable def fderivStateTb {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) {q' : ℝ≥0∞} (p : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    (s : Ξ → Z → U) (η_ε tb : Lp Ξ q' μ) (z : Z) : Lp Ξ q' μ →L[ℝ] Lp U p μ :=
  fderiv ℝ (fun tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z)) tb

/-- Definitional formula for `fderivStateTb`. -/
theorem fderivStateTb_def {Ξ Z U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) {q' : ℝ≥0∞} (p : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    (s : Ξ → Z → U) (η_ε tb : Lp Ξ q' μ) (z : Z) :
    fderivStateTb μ p s η_ε tb z =
      fderiv ℝ (fun tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z)) tb := by rfl

/-- Partial Fréchet derivative of `z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z')` at `z`. -/
noncomputable def fderivStateZ {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) {q' : ℝ≥0∞} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Ξ → Z → U) (η_ε tb : Lp Ξ q' μ) (z : Z) : Z →L[ℝ] Lp U p μ :=
  fderiv ℝ (fun z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z')) z

/-- Definitional formula for `fderivStateZ`. -/
theorem fderivStateZ_def {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Measure Ξ) {q' : ℝ≥0∞} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Ξ → Z → U) (η_ε tb : Lp Ξ q' μ) (z : Z) :
    fderivStateZ μ p s η_ε tb z =
      fderiv ℝ (fun z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z')) z := by rfl

/-- Fréchet derivative of the quantity-of-interest Nemytskii operator `qoiLp μ q' g` at `u`. -/
noncomputable def fderivQoi {Ξ U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (μ : Measure Ξ) (p q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q')] (g : U → ℝ) (u : Lp U p μ) : Lp U p μ →L[ℝ] Lp ℝ q' μ :=
  fderiv ℝ (qoiLp μ (p := p) q' g) u

/-- Definitional formula for `fderivQoi`. -/
theorem fderivQoi_def {Ξ U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (μ : Measure Ξ) (p q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q')] (g : U → ℝ) (u : Lp U p μ) :
    fderivQoi μ p q' g u = fderiv ℝ (qoiLp μ (p := p) q' g) u := by rfl

end DerivativeDefs

section DiffAssump

variable {Ξ Z U : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Fréchet differentiability assumptions on `H`, `f₀`, `s`, and `g` for deriving first-order
optimality conditions of the smoothed-corrupted Rockafellian. -/
structure DifferentiabilityAssump (μ : Measure Ξ) (q q' p : ℝ≥0∞)
    [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    (H : Lp ℝ q μ × Lp Ξ q' μ → ℝ) (f₀ : Z → ℝ) (g : U → ℝ) (s : Ξ → Z → U)
    (η_ε : Lp Ξ q' μ) (Z_ad V : Set Z) : Prop where
  /-- `H` is Fréchet differentiable on `Lp ℝ q μ × Lp Ξ q' μ`. -/
  diff_H : Differentiable ℝ H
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

namespace DifferentiabilityAssump

variable {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
  {η_ε : Lp Ξ q' μ} {Z_ad V : Set Z}

/-- Fréchet derivative of `f₀` at any `z ∈ V`. -/
theorem hasFDerivAt_f₀ (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) : HasFDerivAt f₀ (fderiv ℝ f₀ z) z :=
  (h.diffOn_f₀.differentiableAt (h.open_V.mem_nhds hz)).hasFDerivAt

/-- Partial Fréchet derivative of `s` with respect to `tb` at any `z ∈ Z_ad`. -/
theorem hasFDerivAt_s_tb (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ Z_ad) :
    HasFDerivAt (fun tb' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z))
      (fderivStateTb μ p s η_ε tb z) tb := (h.diff_s_tb tb hz).hasFDerivAt

/-- Partial Fréchet derivative of `s` with respect to `z` at any `z ∈ V`. -/
theorem hasFDerivAt_s_z (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) :
    HasFDerivAt (fun z' ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z'))
      (fderivStateZ μ p s η_ε tb z) z := (h.diff_s_z tb hz).hasFDerivAt

/-- Fréchet derivative of `qoiLp μ q' g` at any `u : Lp U p μ`. -/
theorem hasFDerivAt_g (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    (u : Lp U p μ) : HasFDerivAt (qoiLp μ (p := p) q' g) (fderivQoi μ p q' g u) u :=
  (h.diff_g u).hasFDerivAt

/-- Under `DifferentiabilityAssump`, for `z ∈ V`, `ξ ↦ g (s ((η_ε + tb) ξ) z)` agrees `μ`-a.e. with
`qoiLp` applied to `stateLp`. -/
theorem qoiLp_comp_stateLp_ae_eq (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) :
    (qoiLp μ q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z)) : Ξ → ℝ) =ᵐ[μ]
      fun ξ ↦ g (s ((η_ε + tb) ξ) z) := qoiLp_stateLp_ae_eq (h.memLp_s tb hz) (h.memLp_g _)

/-- Under `DifferentiabilityAssump`, for `z ∈ V`, `ξ ↦ g (s ((η_ε + tb) ξ) z)` lies in
`L^{q'}(Ξ, μ)`. -/
theorem memLp_qoi_comp_s (h : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    (tb : Lp Ξ q' μ) {z : Z} (hz : z ∈ V) : MemLp (fun ξ ↦ g (s ((η_ε + tb) ξ) z)) q' μ :=
  (Lp.memLp _).ae_eq (h.qoiLp_comp_stateLp_ae_eq tb hz)

end DifferentiabilityAssump

end DiffAssump

end DifferentiabilityFramework

/-! ### Fréchet differentiability of the smoothed positive-part integral functional -/

section SmoothedIntegralCalculus

private lemma continuous_smoothPosPart_aux {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothPosPart ζ δ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothPosPart hζ hδ t).continuousAt

private lemma continuous_smoothingDeriv_aux {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothingDeriv ζ δ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_smoothingDeriv hζ hδ t).continuousAt

private lemma abs_smoothingDeriv_sub_le_one {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : |smoothingDeriv ζ δ x - smoothingDeriv ζ δ y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [smoothingDeriv_nonneg hζ hδ x, smoothingDeriv_le_one hζ hδ y],
    by linarith [smoothingDeriv_le_one hζ hδ x, smoothingDeriv_nonneg hζ hδ y]⟩

private lemma abs_smoothingDeriv_sub_le_mul {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {C : ℝ} (hC : ∀ t, |ζ t| ≤ C) {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothingDeriv ζ δ x - smoothingDeriv ζ δ y| ≤ (max C 0 / δ) * |x - y| := by
  let K : NNReal := ⟨max C 0 / δ, div_nonneg (le_max_right C 0) hδ.le⟩
  have hlip : LipschitzWith K (smoothingDeriv ζ δ) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_smoothingDeriv hζ hδ t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_smoothingDeriv hζ hδ t).deriv]
    change ‖(1 / δ) * ζ (t / δ)‖ ≤ max C 0 / δ
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hδ), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0))
      (one_div_nonneg.mpr hδ.le)).trans_eq (by ring)
  have hdist := hlip.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq] at hdist

private lemma abs_smoothPosPart_taylor_le {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {C : ℝ} (hC : ∀ t, |ζ t| ≤ C) {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |smoothPosPart ζ δ (x + y) - smoothPosPart ζ δ x - smoothingDeriv ζ δ x * y| ≤
      min 1 ((max C 0 / δ) * |y|) * |y| := by
  have hg_diff : ∀ t ∈ uIcc x (x + y),
      DifferentiableAt ℝ (fun s ↦ smoothPosPart ζ δ s - smoothingDeriv ζ δ x * s) t :=
    fun t _ ↦ (hasDerivAt_smoothPosPart hζ hδ t).differentiableAt.sub
      (differentiableAt_id.const_mul (smoothingDeriv ζ δ x))
  have hg_deriv : ∀ t ∈ uIcc x (x + y),
      ‖deriv (fun s ↦ smoothPosPart ζ δ s - smoothingDeriv ζ δ x * s) t‖ ≤
        min 1 ((max C 0 / δ) * |y|) := by
    intro t ht
    have hd : HasDerivAt (fun s ↦ smoothPosPart ζ δ s - smoothingDeriv ζ δ x * s)
        (smoothingDeriv ζ δ t - smoothingDeriv ζ δ x) t := by
      convert (hasDerivAt_smoothPosPart hζ hδ t).sub
        ((hasDerivAt_id t).const_mul (smoothingDeriv ζ δ x)) using 1
      · rfl
      · ring
    rw [hd.deriv, Real.norm_eq_abs]
    refine le_min (abs_smoothingDeriv_sub_le_one hζ hδ t x) ?_
    have htx : |t - x| ≤ |y| := by
      rw [mem_uIcc] at ht
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact abs_le.mpr ⟨by linarith [le_abs_self y, neg_abs_le y],
          by linarith [le_abs_self y, neg_abs_le y]⟩
    exact (abs_smoothingDeriv_sub_le_mul hζ hC hδ t x).trans
      (mul_le_mul_of_nonneg_left htx (div_nonneg (le_max_right C 0) hδ.le))
  have hmv := (convex_uIcc x (x + y)).norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv
    left_mem_uIcc right_mem_uIcc
  rw [show (fun s ↦ smoothPosPart ζ δ s - smoothingDeriv ζ δ x * s) (x + y) -
        (fun s ↦ smoothPosPart ζ δ s - smoothingDeriv ζ δ x * s) x =
      smoothPosPart ζ δ (x + y) - smoothPosPart ζ δ x - smoothingDeriv ζ δ x * y by ring,
    show (x + y) - x = y by ring, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

section MeasureHelpers

variable {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} {S_set : Set Ξ}

/-- Under `SmoothingKernelAssump ζ` and Hölder-conjugate exponents `q', q`, if `X ∈ L^{q'}` on
`S_set` and `ρt ∈ L^q` is integrable on `S_set`, then `ξ ↦ smoothPosPart ζ δ (X ξ - γ) * ρt ξ`
is integrable on `S_set`. -/
theorem integrableOn_smoothPosPart_sub_mul {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {X : Ξ → ℝ} (hX : MemLp X q' (μ.restrict S_set))
    {ρt : Lp ℝ q μ} (hρt : IntegrableOn ρt S_set μ) (γ : ℝ) :
    IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ) * ρt ξ) S_set μ := by
  have haesm_sm : AEStronglyMeasurable (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ)) (μ.restrict S_set) :=
    ((continuous_smoothPosPart_aux hζ hδ).measurable.comp_aemeasurable
      (hX.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  have hdiff_mem : MemLp (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ) - smoothPosPart ζ δ (-γ))
      q' (μ.restrict S_set) := by
    refine hX.norm.mono' (haesm_sm.sub aestronglyMeasurable_const) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    simpa [sub_eq_add_neg] using abs_smoothPosPart_sub_le hζ hδ (X ξ - γ) (-γ)
  have hint1 : IntegrableOn
      (fun ξ ↦ (smoothPosPart ζ δ (X ξ - γ) - smoothPosPart ζ δ (-γ)) * ρt ξ) S_set μ :=
    hdiff_mem.integrable_mul ((Lp.memLp ρt).restrict S_set)
  have hint2 : IntegrableOn (fun ξ ↦ smoothPosPart ζ δ (-γ) * ρt ξ) S_set μ :=
    hρt.const_mul (smoothPosPart ζ δ (-γ))
  exact (hint1.add hint2).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- If `S_set` has finite `μ`-measure and `X ∈ L^{q'}(μ.restrict S_set)`, then under
`SmoothingKernelAssump ζ` the shifted smoothed positive part
`ξ ↦ smoothPosPart ζ δ (X ξ - γ)` also belongs to `L^{q'}(μ.restrict S_set)`. -/
theorem memLp_smoothPosPart_sub_of_finite {q' : ℝ≥0∞} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {X : Ξ → ℝ} (hX : MemLp X q' (μ.restrict S_set)) (γ : ℝ) :
    MemLp (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ)) q' (μ.restrict S_set) := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have haesm_sm : AEStronglyMeasurable (fun ξ ↦ smoothPosPart ζ δ (X ξ - γ)) (μ.restrict S_set) :=
    ((continuous_smoothPosPart_aux hζ hδ).measurable.comp_aemeasurable
      (hX.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  refine (hX.norm.add (memLp_const (|γ| + smoothPosPart ζ δ 0))).mono' haesm_sm
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (smoothPosPart_nonneg hζ hδ _), Pi.add_apply, Real.norm_eq_abs]
  linarith [smoothPosPart_le_abs_add_zero hζ hδ (X ξ - γ), abs_sub (X ξ) γ]

/-- For `ρt : Lp ℝ q μ` and `μ.restrict S_set`-almost-everywhere measurable `X`, multiplying `ρt`
by the bounded derivative factor `ξ ↦ smoothingDeriv ζ δ (X ξ - γ)` stays in
`L^q(μ.restrict S_set)`. -/
theorem memLp_mul_smoothingDeriv {q : ℝ≥0∞} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ)
    {δ : ℝ} (hδ : 0 < δ) {X : Ξ → ℝ} (hX : AEMeasurable X (μ.restrict S_set))
    (ρt : Lp ℝ q μ) (γ : ℝ) :
    MemLp (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (X ξ - γ)) q (μ.restrict S_set) := by
  have haesm_A : AEStronglyMeasurable (fun ξ ↦ smoothingDeriv ζ δ (X ξ - γ)) (μ.restrict S_set) :=
    ((continuous_smoothingDeriv_aux hζ hδ).measurable.comp_aemeasurable
      (hX.sub aemeasurable_const)).aestronglyMeasurable
  have hρt_mem : MemLp (fun ξ ↦ ρt ξ) q (μ.restrict S_set) := (Lp.memLp ρt).restrict S_set
  refine hρt_mem.norm.mono' (hρt_mem.aestronglyMeasurable.mul haesm_A)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothingDeriv_nonneg hζ hδ _), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (smoothingDeriv_le_one hζ hδ _)

private lemma memLp_abs_mul_min {q q' : ℝ≥0∞} (ρt : Lp ℝ q μ) {K : ℝ} (hK : 0 ≤ K)
    (h : Lp ℝ q' μ) : MemLp (fun ξ ↦ |ρt ξ| * min 1 (K * |h ξ|)) q (μ.restrict S_set) := by
  have hρ_aesm : AEStronglyMeasurable (fun ξ ↦ |ρt ξ|) (μ.restrict S_set) :=
    ((Lp.aestronglyMeasurable ρt).mono_measure Measure.restrict_le_self).norm
  have hh_aesm : AEStronglyMeasurable (fun ξ ↦ K * |h ξ|) (μ.restrict S_set) :=
    (((Lp.aestronglyMeasurable h).mono_measure Measure.restrict_le_self).norm).const_mul K
  have hmin_aesm : AEStronglyMeasurable (fun ξ ↦ min (1 : ℝ) (K * |h ξ|)) (μ.restrict S_set) :=
    (continuous_const.min continuous_id).comp_aestronglyMeasurable hh_aesm
  refine (((Lp.memLp ρt).restrict S_set).norm).mono' (hρ_aesm.mul hmin_aesm)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hmin0 : 0 ≤ min (1 : ℝ) (K * |h ξ|) := le_min zero_le_one (mul_nonneg hK (abs_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hmin0), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)

private lemma setIntegral_sub_sub_congr_ae {f₁ f₂ f₃ r : Ξ → ℝ}
    (h₁ : IntegrableOn f₁ S_set μ) (h₂ : IntegrableOn f₂ S_set μ) (h₃ : IntegrableOn f₃ S_set μ)
    (hr : ∀ᵐ ξ ∂(μ.restrict S_set), f₁ ξ - f₂ ξ - f₃ ξ = r ξ) :
    IntegrableOn r S_set μ ∧
      (∫ ξ in S_set, f₁ ξ ∂μ) - (∫ ξ in S_set, f₂ ξ ∂μ) - (∫ ξ in S_set, f₃ ξ ∂μ) =
        ∫ ξ in S_set, r ξ ∂μ := by
  have h12 : Integrable (fun ξ ↦ f₁ ξ - f₂ ξ) (μ.restrict S_set) := h₁.sub h₂
  have h123 : Integrable (fun ξ ↦ f₁ ξ - f₂ ξ - f₃ ξ) (μ.restrict S_set) := h12.sub h₃
  refine ⟨h123.congr hr, ?_⟩
  rw [← integral_sub h₁ h₂, ← integral_sub h12 h₃]
  exact integral_congr_ae hr

private lemma tendsto_eLpNorm_mul_min_zero {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hq : q ≠ ⊤) (S_set : Set Ξ) (ρt : Lp ℝ q μ) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun h : Lp ℝ q' μ ↦
      (eLpNorm (fun ξ ↦ |ρt ξ| * min 1 (K * |h ξ|)) q (μ.restrict S_set)).toReal) (𝓝 0) (𝓝 0) := by
  set ν := μ.restrict S_set
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  let φ : Lp ℝ q' μ → Ξ → ℝ := fun h ξ ↦ |ρt ξ| * min 1 (K * |h ξ|)
  have hφ_aesm : ∀ h, AEStronglyMeasurable (φ h) ν :=
    fun h ↦ (memLp_abs_mul_min ρt hK h).aestronglyMeasurable
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hns)).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hae_zero : ∀ᵐ ξ ∂ν, Tendsto (fun k ↦ u (ns (ms k)) ξ) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hms_ae, ae_restrict_of_ae (Lp.coeFn_zero ℝ q' μ)]
      with ξ hξ h0
    rwa [h0, Pi.zero_apply] at hξ
  let F : ℕ → Ξ → ℝ≥0∞ := fun k ξ ↦ ‖φ (u (ns (ms k))) ξ‖ₑ ^ q.toReal
  have hF_meas : ∀ k, AEMeasurable (F k) ν := fun k ↦ ((hφ_aesm _).eNorm).pow_const q.toReal
  have hF_bound : ∀ k, F k ≤ᵐ[ν] fun ξ ↦ ‖ρt ξ‖ₑ ^ q.toReal := fun k ↦
    Eventually.of_forall fun ξ ↦ by
      refine ENNReal.rpow_le_rpow ?_ hq_pos.le
      have hmin0 : 0 ≤ min (1 : ℝ) (K * |u (ns (ms k)) ξ|) :=
        le_min zero_le_one (mul_nonneg hK (abs_nonneg _))
      have hle : |φ (u (ns (ms k))) ξ| ≤ |ρt ξ| := by
        dsimp [φ]; rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) hmin0)]
        exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
      simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hle
  have hbound_fin : (∫⁻ ξ, ‖ρt ξ‖ₑ ^ q.toReal ∂ν) ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq
      ((Lp.memLp ρt).restrict S_set).eLpNorm_lt_top).ne
  have hF_lim : ∀ᵐ ξ ∂ν, Tendsto (fun k ↦ F k ξ) atTop (𝓝 0) := by
    filter_upwards [hae_zero] with ξ hξ
    have h1 : Tendsto (fun k ↦ K * |u (ns (ms k)) ξ|) atTop (𝓝 (K * |0|)) :=
      (continuous_abs.tendsto 0 |>.comp hξ).const_mul K
    rw [abs_zero, mul_zero] at h1
    have h2 : Tendsto (fun k ↦ min (1 : ℝ) (K * |u (ns (ms k)) ξ|)) atTop (𝓝 (min 1 0)) :=
      tendsto_const_nhds.min h1
    rw [min_eq_right zero_le_one] at h2
    have hφ_lim : Tendsto (fun k ↦ φ (u (ns (ms k))) ξ) atTop (𝓝 0) := by
      simpa [φ] using h2.const_mul |ρt ξ|
    have henorm : Tendsto (fun k ↦ ‖φ (u (ns (ms k))) ξ‖ₑ) atTop (𝓝 0) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]; simpa using ENNReal.tendsto_ofReal hφ_lim.abs
    have hrpow := (ENNReal.continuous_rpow_const (y := q.toReal)).tendsto 0 |>.comp henorm
    simpa [F, Function.comp_def, ENNReal.zero_rpow_of_pos hq_pos] using hrpow
  have hlint : Tendsto (fun k ↦ ∫⁻ ξ, F k ξ ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence'
      (fun ξ ↦ ‖ρt ξ‖ₑ ^ q.toReal) hF_meas hF_bound hbound_fin hF_lim
  have heLp : Tendsto (fun k ↦ eLpNorm (φ (u (ns (ms k)))) q ν) atTop (𝓝 0) := by
    have hrpow := (ENNReal.continuous_rpow_const (y := 1 / q.toReal)).tendsto 0 |>.comp hlint
    rw [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos)] at hrpow
    exact hrpow.congr fun k ↦ (eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq (hφ_aesm _)).symm
  exact ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp heLp

end MeasureHelpers

/-- Fréchet differentiability of `w ↦ ∫ ξ in S_set, smoothPosPart ζ δ (w ξ - γ) * ρt ξ ∂μ` on
`Lp ℝ q' μ` whenever `1 ≤ q < ⊤`, `q'` and `q` are Hölder conjugates, and `ρt` is integrable on
`S_set`. -/
theorem hasFDerivAt_integral_smoothPosPart_of_integrableOn {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {ρt : Lp ℝ q μ} (hρt : IntegrableOn ρt S_set μ) (γ : ℝ) (w : Lp ℝ q' μ) :
    HasFDerivAt
      (fun w' : Lp ℝ q' μ ↦ ∫ ξ in S_set, smoothPosPart ζ δ (w' ξ - γ) * ρt ξ ∂μ)
      (weightedSetIntegralCLM μ q q' S_set (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (w ξ - γ))) w := by
  obtain ⟨C, hC⟩ := hζ.bounded
  set K : ℝ := max C 0 / δ
  have hK : 0 ≤ K := div_nonneg (le_max_right C 0) hδ.le
  have hW_mem : MemLp (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (w ξ - γ)) q (μ.restrict S_set) :=
    memLp_mul_smoothingDeriv hζ hδ
      (((Lp.aestronglyMeasurable w).mono_measure Measure.restrict_le_self).aemeasurable) ρt γ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let c : Lp ℝ q' μ → ℝ :=
    fun h ↦ (eLpNorm (fun ξ ↦ |ρt ξ| * min 1 (K * |h ξ|)) q (μ.restrict S_set)).toReal
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [(tendsto_eLpNorm_mul_min_zero hq S_set ρt hK).eventually (ge_mem_nhds hε)]
    with h hc_le
  have hint_L : IntegrableOn (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (w ξ - γ) * h ξ) S_set μ :=
    hW_mem.integrable_mul ((Lp.memLp h).restrict S_set)
  obtain ⟨hint_rem, hrem_eq⟩ := setIntegral_sub_sub_congr_ae
    (integrableOn_smoothPosPart_sub_mul hζ hδ ((Lp.memLp (w + h)).restrict S_set) hρt γ)
    (integrableOn_smoothPosPart_sub_mul hζ hδ ((Lp.memLp w).restrict S_set) hρt γ) hint_L
    (r := fun ξ ↦ (smoothPosPart ζ δ (w ξ - γ + h ξ) - smoothPosPart ζ δ (w ξ - γ) -
      smoothingDeriv ζ δ (w ξ - γ) * h ξ) * ρt ξ)
    ((ae_restrict_of_ae (Lp.coeFn_add w h)).mono fun ξ hξ ↦ by
      rw [hξ, Pi.add_apply, show w ξ + h ξ - γ = w ξ - γ + h ξ by ring]; ring)
  have hφ_mem : MemLp (fun ξ ↦ |ρt ξ| * min 1 (K * |h ξ|)) q (μ.restrict S_set) :=
    memLp_abs_mul_min ρt hK h
  rw [weightedSetIntegralCLM_apply hW_mem h, hrem_eq]
  calc ‖∫ ξ in S_set,
        (smoothPosPart ζ δ (w ξ - γ + h ξ) - smoothPosPart ζ δ (w ξ - γ) -
          smoothingDeriv ζ δ (w ξ - γ) * h ξ) * ρt ξ ∂μ‖
      ≤ ∫ ξ in S_set,
          ‖(smoothPosPart ζ δ (w ξ - γ + h ξ) - smoothPosPart ζ δ (w ξ - γ) -
            smoothingDeriv ζ δ (w ξ - γ) * h ξ) * ρt ξ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S_set, ‖(|ρt ξ| * min 1 (K * |h ξ|)) * h ξ‖ ∂μ := by
        refine integral_mono hint_rem.norm
          (hφ_mem.integrable_mul ((Lp.memLp h).restrict S_set)).norm fun ξ ↦ ?_
        have hmin0 : 0 ≤ min (1 : ℝ) (K * |h ξ|) :=
          le_min zero_le_one (mul_nonneg hK (abs_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) hmin0)]
        linarith [mul_le_mul_of_nonneg_right
          (abs_smoothPosPart_taylor_le hζ hC hδ (w ξ - γ) (h ξ)) (abs_nonneg (ρt ξ))]
    _ ≤ c h * ‖h‖ := setIntegral_norm_mul_le_eLpNorm_mul_norm hφ_mem h
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg h)

/-- Fréchet differentiability of `w ↦ ∫ ξ in S_set, smoothPosPart ζ δ (w ξ) * ρt ξ ∂μ` on a set
`S_set` of finite `μ`-measure. -/
theorem hasFDerivAt_integral_smoothPosPart {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤) {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    (ρt : Lp ℝ q μ) (w : Lp ℝ q' μ) :
    HasFDerivAt
      (fun w' : Lp ℝ q' μ ↦ ∫ ξ in S_set, smoothPosPart ζ δ (w' ξ) * ρt ξ ∂μ)
      (weightedSetIntegralCLM μ q q' S_set (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (w ξ))) w := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  simpa only [sub_zero] using hasFDerivAt_integral_smoothPosPart_of_integrableOn hq hζ hδ
    (((Lp.memLp ρt).restrict S_set).integrable (Fact.out : 1 ≤ q)) 0 w

/-- Scalar derivative of `γ' ↦ ∫ ξ in S_set, smoothPosPart ζ δ (X ξ - γ') * ρt ξ ∂μ` when
`X ∈ L^{q'}(μ.restrict S_set)` and `ρt ∈ L^q` is integrable on `S_set`. -/
theorem hasDerivAt_integral_smoothPosPart_sub_scalar {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} {q q' : ℝ≥0∞} [ENNReal.HolderTriple q' q 1]
    {S_set : Set Ξ} {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {X : Ξ → ℝ} (hX : MemLp X q' (μ.restrict S_set))
    {ρt : Lp ℝ q μ} (hρt : IntegrableOn ρt S_set μ) (γ : ℝ) :
    HasDerivAt
      (fun γ' : ℝ ↦ ∫ ξ in S_set, smoothPosPart ζ δ (X ξ - γ') * ρt ξ ∂μ)
      (-∫ ξ in S_set, ρt ξ * smoothingDeriv ζ δ (X ξ - γ) ∂μ) γ := by
  obtain ⟨C, hC⟩ := hζ.bounded
  set K : ℝ := max C 0 / δ
  have haesm_A : AEStronglyMeasurable (fun ξ ↦ smoothingDeriv ζ δ (X ξ - γ)) (μ.restrict S_set) :=
    ((continuous_smoothingDeriv_aux hζ hδ).measurable.comp_aemeasurable
      (hX.aestronglyMeasurable.aemeasurable.sub aemeasurable_const)).aestronglyMeasurable
  have hint_A : IntegrableOn (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (X ξ - γ)) S_set μ := by
    refine hρt.norm.mono' (hρt.aestronglyMeasurable.mul haesm_A) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothingDeriv_nonneg hζ hδ _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (smoothingDeriv_le_one hζ hδ _)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set M : ℝ := K * ∫ ξ in S_set, ‖ρt ξ‖ ∂μ
  have hlim : Tendsto (fun dγ : ℝ ↦ M * |dγ|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto 0).const_mul M
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with dγ hdγ_le
  obtain ⟨hint_rem, hrem_eq⟩ := setIntegral_sub_sub_congr_ae
    (integrableOn_smoothPosPart_sub_mul hζ hδ hX hρt (γ + dγ))
    (integrableOn_smoothPosPart_sub_mul hζ hδ hX hρt γ) (hint_A.mul_const (-dγ))
    (r := fun ξ ↦ (smoothPosPart ζ δ ((X ξ - γ) + (-dγ)) - smoothPosPart ζ δ (X ξ - γ) -
      smoothingDeriv ζ δ (X ξ - γ) * (-dγ)) * ρt ξ)
    (Eventually.of_forall fun ξ ↦ by
      rw [show X ξ - (γ + dγ) = (X ξ - γ) + (-dγ) by ring]; ring)
  have hsmul : dγ • (-∫ ξ in S_set, ρt ξ * smoothingDeriv ζ δ (X ξ - γ) ∂μ) =
      ∫ ξ in S_set, (ρt ξ * smoothingDeriv ζ δ (X ξ - γ)) * (-dγ) ∂μ := by
    rw [smul_eq_mul, integral_mul_const]; ring
  rw [hsmul, hrem_eq]
  calc ‖∫ ξ in S_set,
        (smoothPosPart ζ δ ((X ξ - γ) + (-dγ)) - smoothPosPart ζ δ (X ξ - γ) -
          smoothingDeriv ζ δ (X ξ - γ) * (-dγ)) * ρt ξ ∂μ‖
      ≤ ∫ ξ in S_set,
          ‖(smoothPosPart ζ δ ((X ξ - γ) + (-dγ)) - smoothPosPart ζ δ (X ξ - γ) -
            smoothingDeriv ζ δ (X ξ - γ) * (-dγ)) * ρt ξ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S_set, (K * |dγ| * ‖dγ‖) * ‖ρt ξ‖ ∂μ := by
        refine integral_mono hint_rem.norm (hρt.norm.const_mul (K * |dγ| * ‖dγ‖)) fun ξ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have htay := abs_smoothPosPart_taylor_le hζ hC hδ (X ξ - γ) (-dγ)
        rw [abs_neg] at htay
        have htay' := htay.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg dγ))
        rw [Real.norm_eq_abs] at *
        exact mul_le_mul_of_nonneg_right htay' (abs_nonneg _)
    _ = (M * |dγ|) * ‖dγ‖ := by rw [integral_const_mul]; dsimp [M]; ring
    _ ≤ ε * ‖dγ‖ := mul_le_mul_of_nonneg_right hdγ_le (norm_nonneg dγ)

end SmoothedIntegralCalculus

/-! ### Partial Fréchet derivatives of the auxiliary Rockafellian functional -/

section PartialDerivatives

/-- Chain-rule Fréchet derivative of
`x' ↦ ∫ ξ in S_set, smoothPosPart ζ δ (g (ψ x' ξ) - γ) * ρt ξ ∂μ` when `ρt ∈ L^q(μ)` is integrable
on `S_set` (without requiring `μ S_set < ⊤`), `x' ↦ stateLp μ p (ψ x')` is Fréchet differentiable
at `x`, and `qoiLp μ q' g` is everywhere Fréchet differentiable. -/
theorem hasFDerivAt_integral_comp_stateLp_of_integrableOn {Ξ E U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤) {S_set : Set Ξ}
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} (hg_mem : ∀ u : Lp U p μ, MemLp (fun ξ ↦ g (u ξ)) q' μ)
    (hg_diff : Differentiable ℝ (qoiLp μ (p := p) q' g))
    {ψ : E → Ξ → U} {x : E} {G : E →L[ℝ] Lp U p μ}
    (hψ_diff : HasFDerivAt (fun x' ↦ stateLp μ p (ψ x')) G x)
    (hψ_mem : ∀ᶠ x' in 𝓝 x, MemLp (ψ x') p μ)
    {ρt : Lp ℝ q μ} (hρt : IntegrableOn ρt S_set μ) (γ : ℝ) :
    HasFDerivAt
      (fun x' ↦ ∫ ξ in S_set, smoothPosPart ζ δ (g (ψ x' ξ) - γ) * ρt ξ ∂μ)
      ((weightedSetIntegralCLM μ q q' S_set
        (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (g (ψ x ξ) - γ))).comp
          (clmAdjoint G (fderivQoi μ p q' g (stateLp μ p (ψ x))))) x := by
  let u := stateLp μ p (ψ x)
  let w := qoiLp μ (p := p) q' g u
  have hcomp : HasFDerivAt (fun x' ↦ qoiLp μ (p := p) q' g (stateLp μ p (ψ x')))
      (clmAdjoint G (fderivQoi μ p q' g u)) x := by
    rw [clmAdjoint_apply]; exact HasFDerivAt.comp x (hg_diff u).hasFDerivAt hψ_diff
  have hint_w := hasFDerivAt_integral_smoothPosPart_of_integrableOn hq hζ hδ hρt γ w
  have hae_x := qoiLp_stateLp_ae_eq hψ_mem.self_of_nhds (hg_mem u)
  have hW_eq : weightedSetIntegralCLM μ q q' S_set (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (w ξ - γ)) =
      weightedSetIntegralCLM μ q q' S_set (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (g (ψ x ξ) - γ)) :=
    weightedSetIntegralCLM_congr_ae
      ((ae_restrict_of_ae hae_x).mono fun _ hξ ↦ by dsimp only [w, u] at hξ ⊢; rw [hξ])
  rw [hW_eq] at hint_w
  refine (HasFDerivAt.comp x hint_w hcomp).congr_of_eventuallyEq ?_
  filter_upwards [hψ_mem] with x' hx'
  exact integral_congr_ae ((ae_restrict_of_ae (qoiLp_stateLp_ae_eq hx' (hg_mem _))).mono
    fun _ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])

/-- Chain-rule Fréchet derivative of
`x' ↦ ∫ ξ in S_set, smoothPosPart ζ δ (g (ψ x' ξ) - γ) * ρt ξ ∂μ` on a finite-measure set
`μ S_set < ⊤`. -/
theorem hasFDerivAt_integral_comp_stateLp {Ξ E U : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤) {S_set : Set Ξ} (hSfin : μ S_set < ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    {g : U → ℝ} (hg_mem : ∀ u : Lp U p μ, MemLp (fun ξ ↦ g (u ξ)) q' μ)
    (hg_diff : Differentiable ℝ (qoiLp μ (p := p) q' g))
    {ψ : E → Ξ → U} {x : E} {G : E →L[ℝ] Lp U p μ}
    (hψ_diff : HasFDerivAt (fun x' ↦ stateLp μ p (ψ x')) G x)
    (hψ_mem : ∀ᶠ x' in 𝓝 x, MemLp (ψ x') p μ) (ρt : Lp ℝ q μ) (γ : ℝ) :
    HasFDerivAt
      (fun x' ↦ ∫ ξ in S_set, smoothPosPart ζ δ (g (ψ x' ξ) - γ) * ρt ξ ∂μ)
      ((weightedSetIntegralCLM μ q q' S_set
        (fun ξ ↦ ρt ξ * smoothingDeriv ζ δ (g (ψ x ξ) - γ))).comp
          (clmAdjoint G (fderivQoi μ p q' g (stateLp μ p (ψ x))))) x := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  exact hasFDerivAt_integral_comp_stateLp_of_integrableOn hq hζ hδ hg_mem hg_diff hψ_diff hψ_mem
    (((Lp.memLp ρt).restrict S_set).integrable (Fact.out : 1 ≤ q)) γ

private lemma differentiableAt_integral_smoothPosPart_prod {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [ENNReal.HolderTriple q' q 1] (hq : q ≠ ⊤)
    {ζ : ℝ → ℝ} (hζ : SmoothingKernelAssump ζ) {δ : ℝ} (hδ : 0 < δ)
    (u₀ : Lp ℝ q' ν) (v₀ : Lp ℝ q ν) :
    DifferentiableAt ℝ
      (fun p : Lp ℝ q' ν × Lp ℝ q ν ↦ ∫ ξ, smoothPosPart ζ δ (p.1 ξ) * p.2 ξ ∂ν) (u₀, v₀) := by
  have h1 : DifferentiableAt ℝ
      (fun p : Lp ℝ q' ν × Lp ℝ q ν ↦ ∫ ξ, smoothPosPart ζ δ (p.1 ξ) * v₀ ξ ∂ν) (u₀, v₀) := by
    have hu : HasFDerivAt (fun u : Lp ℝ q' ν ↦ ∫ ξ, smoothPosPart ζ δ (u ξ) * v₀ ξ ∂ν)
        (weightedSetIntegralCLM ν q q' univ
          (fun ξ ↦ v₀ ξ * smoothingDeriv ζ δ (u₀ ξ))) u₀ := by
      simpa only [Measure.restrict_univ] using
        hasFDerivAt_integral_smoothPosPart (μ := ν) (S_set := univ) hq
          (measure_lt_top ν univ) hζ hδ v₀ u₀
    exact (hu.comp (u₀, v₀)
      (ContinuousLinearMap.fst ℝ (Lp ℝ q' ν) (Lp ℝ q ν)).hasFDerivAt).differentiableAt
  let L₂ := weightedSetIntegralCLM ν q' q univ (fun ξ ↦ smoothPosPart ζ δ (u₀ ξ))
  have hwu₀ : MemLp (fun ξ ↦ smoothPosPart ζ δ (u₀ ξ)) q' (ν.restrict univ) := by
    simpa only [sub_zero] using memLp_smoothPosPart_sub_of_finite (measure_lt_top ν univ) hζ hδ
      ((Lp.memLp u₀).restrict univ) 0
  have h2 : DifferentiableAt ℝ
      (fun p : Lp ℝ q' ν × Lp ℝ q ν ↦
        ∫ ξ, smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ ∂ν) (u₀, v₀) := by
    have heq : (fun p : Lp ℝ q' ν × Lp ℝ q ν ↦
          ∫ ξ, smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ ∂ν) =
        fun p ↦ L₂ p.2 - L₂ v₀ := funext fun p ↦ by
      have hsub := L₂.map_sub p.2 v₀
      rw [weightedSetIntegralCLM_apply hwu₀ (p.2 - v₀), Measure.restrict_univ] at hsub
      exact hsub
    rw [heq]
    exact ((L₂.comp (ContinuousLinearMap.snd ℝ (Lp ℝ q' ν) (Lp ℝ q ν))).differentiableAt).sub_const
      (L₂ v₀)
  have hcross : HasFDerivAt
      (fun p : Lp ℝ q' ν × Lp ℝ q ν ↦
        ∫ ξ, (smoothPosPart ζ δ (p.1 ξ) - smoothPosPart ζ δ (u₀ ξ)) *
          (p.2 - v₀ : Lp ℝ q ν) ξ ∂ν)
      (0 : Lp ℝ q' ν × Lp ℝ q ν →L[ℝ] ℝ) (u₀, v₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ q' ν × Lp ℝ q ν) hε] with d hd
    have hd_lt : ‖d‖ ≤ ε := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hd).le
    simp only [sub_self, zero_apply, zero_mul, integral_zero, sub_zero, Prod.fst_add,
      Prod.snd_add, add_sub_cancel_left]
    have hdiff_mem : MemLp
        (fun ξ ↦ smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)) q'
        (ν.restrict univ) := by
      have hsm1 : MemLp (fun ξ ↦ smoothPosPart ζ δ ((u₀ + d.1) ξ)) q' (ν.restrict univ) := by
        simpa only [sub_zero] using memLp_smoothPosPart_sub_of_finite (measure_lt_top ν univ) hζ hδ
          ((Lp.memLp (u₀ + d.1)).restrict univ) 0
      have hsm0 : MemLp (fun ξ ↦ smoothPosPart ζ δ (u₀ ξ)) q' (ν.restrict univ) := by
        simpa only [sub_zero] using memLp_smoothPosPart_sub_of_finite (measure_lt_top ν univ) hζ hδ
          ((Lp.memLp u₀).restrict univ) 0
      exact hsm1.sub hsm0
    have hle_eLp : (eLpNorm
        (fun ξ ↦ smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)) q'
        (ν.restrict univ)).toReal ≤ ‖d.1‖ := by
      have hae_lip : (fun ξ ↦ ‖smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)‖) ≤ᵐ[
          ν.restrict univ] fun ξ ↦ ‖d.1 ξ‖ := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add u₀ d.1)] with ξ hξ
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hξ, Pi.add_apply]
        exact abs_smoothPosPart_sub_le hζ hδ (u₀ ξ + d.1 ξ) (u₀ ξ) |>.trans_eq (by ring_nf)
      have hmono := eLpNorm_mono_ae (p := q') hdiff_mem.aestronglyMeasurable hae_lip
      rw [Measure.restrict_univ] at hmono
      rw [Measure.restrict_univ, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp d.1).eLpNorm_ne_top hmono
    calc ‖∫ ξ, (smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)) * d.2 ξ ∂ν‖
        ≤ ∫ ξ in univ,
            ‖(smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)) * d.2 ξ‖ ∂ν := by
          rw [Measure.restrict_univ]; exact norm_integral_le_integral_norm _
      _ ≤ (eLpNorm (fun ξ ↦ smoothPosPart ζ δ ((u₀ + d.1) ξ) - smoothPosPart ζ δ (u₀ ξ)) q'
            (ν.restrict univ)).toReal * ‖d.2‖ :=
          setIntegral_norm_mul_le_eLpNorm_mul_norm hdiff_mem d.2
      _ ≤ ‖d.1‖ * ‖d.2‖ := mul_le_mul_of_nonneg_right hle_eLp (norm_nonneg d.2)
      _ ≤ ‖d‖ * ‖d‖ := mul_le_mul (norm_fst_le d) (norm_snd_le d) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ε * ‖d‖ := mul_le_mul_of_nonneg_right hd_lt (norm_nonneg d)
  refine ((h1.add h2).add hcross.differentiableAt).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]
  have hp1_mem : MemLp (fun ξ ↦ smoothPosPart ζ δ (p.1 ξ)) q' ν := by
    simpa only [Measure.restrict_univ, sub_zero] using
      memLp_smoothPosPart_sub_of_finite (measure_lt_top ν univ) hζ hδ
        ((Lp.memLp p.1).restrict univ) 0
  have hwu₀_ν : MemLp (fun ξ ↦ smoothPosPart ζ δ (u₀ ξ)) q' ν := by
    simpa only [Measure.restrict_univ] using hwu₀
  have hi_u : Integrable (fun ξ ↦ smoothPosPart ζ δ (p.1 ξ) * v₀ ξ) ν :=
    hp1_mem.integrable_mul (Lp.memLp v₀)
  have hi_u₀ : Integrable (fun ξ ↦ smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ) ν :=
    hwu₀_ν.integrable_mul (Lp.memLp (p.2 - v₀))
  have hi_cr : Integrable (fun ξ ↦
      (smoothPosPart ζ δ (p.1 ξ) - smoothPosPart ζ δ (u₀ ξ)) * (p.2 - v₀ : Lp ℝ q ν) ξ) ν :=
    (hp1_mem.sub hwu₀_ν).integrable_mul (Lp.memLp (p.2 - v₀))
  have h12 : (∫ ξ, smoothPosPart ζ δ (p.1 ξ) * v₀ ξ ∂ν) +
      (∫ ξ, smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ ∂ν) =
      ∫ ξ, (smoothPosPart ζ δ (p.1 ξ) * v₀ ξ +
        smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ) ∂ν :=
    (integral_add hi_u hi_u₀).symm
  have hi_12 : Integrable (fun ξ ↦ smoothPosPart ζ δ (p.1 ξ) * v₀ ξ +
      smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ) ν := hi_u.add hi_u₀
  rw [h12, ← integral_add hi_12 hi_cr]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub p.2 v₀] with ξ hsub
  change _ = (smoothPosPart ζ δ (p.1 ξ) * v₀ ξ +
      smoothPosPart ζ δ (u₀ ξ) * (p.2 - v₀ : Lp ℝ q ν) ξ) +
    (smoothPosPart ζ δ (p.1 ξ) - smoothPosPart ζ δ (u₀ ξ)) * (p.2 - v₀ : Lp ℝ q ν) ξ
  rw [hsub, Pi.sub_apply]
  ring

variable {Ξ Z U : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {μ : Measure Ξ} {q q' p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ q')] [Fact (1 ≤ p)]
  [ENNReal.HolderTriple q' q 1]
  {S_set : Set Ξ} {ζ : ℝ → ℝ} {δ κ θ : ℝ}
  {f₀ : Z → ℝ} {g : U → ℝ} {s : Ξ → Z → U}
  {ρ_ε : Lp ℝ q μ} {η_ε : Lp Ξ q' μ} {H : Lp ℝ q μ × Lp Ξ q' μ → ℝ} {Z_ad V : Set Z}

/-- Partial Fréchet derivative of `smoothedCorruptedAuxObj` with respect to `z` at any `z ∈ V`. -/
theorem hasFDerivAt_auxObj_z (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    HasFDerivAt
      (fun z' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z' γ t tb)
      (fderiv ℝ f₀ z +
        κ • (weightedSetIntegralCLM μ q q' S_set
          (fun ξ ↦ ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ))).comp
            (clmAdjoint (fderivStateZ μ p s η_ε tb z)
              (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z))))) z := by
  have hint_z := hasFDerivAt_integral_comp_stateLp hq hSfin hζ hδ hdiff.memLp_g hdiff.diff_g
    (hdiff.hasFDerivAt_s_z tb hz)
    (Filter.mem_of_superset (hdiff.open_V.mem_nhds hz) fun _ hz' ↦ hdiff.memLp_s tb hz')
    (ρ_ε + t) γ
  exact ((((hdiff.hasFDerivAt_f₀ hz).add_const γ).add (hint_z.const_mul κ)).add_const
    (θ * H (t, tb))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [smoothedCorruptedAuxObj_def])

/-- Partial scalar derivative of `smoothedCorruptedAuxObj` with respect to `γ ∈ ℝ` for `z ∈ V`. -/
theorem hasDerivAt_auxObj_gamma (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    HasDerivAt
      (fun γ' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ' t tb)
      (1 - κ * ∫ ξ in S_set, ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ) ∂μ)
      γ := by
  have : IsFiniteMeasure (μ.restrict S_set) := isFiniteMeasure_restrict.2 hSfin.ne
  have hd_int := hasDerivAt_integral_smoothPosPart_sub_scalar hζ hδ
    ((hdiff.memLp_qoi_comp_s tb hz).restrict S_set)
    (((Lp.memLp (ρ_ε + t)).restrict S_set).integrable (Fact.out : 1 ≤ q)) γ
  convert (((hasDerivAt_id γ).const_add (f₀ z)).add (hd_int.const_mul κ)).add_const
    (θ * H (t, tb)) using 1
  · ext γ'; simp [smoothedCorruptedAuxObj_def]
  · ring

/-- Partial Fréchet derivative of `smoothedCorruptedAuxObj` with respect to `γ ∈ ℝ` for `z ∈ V`. -/
theorem hasFDerivAt_auxObj_gamma (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    HasFDerivAt
      (fun γ' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ' t tb)
      ((1 - κ * ∫ ξ in S_set,
          ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ) ∂μ) •
        ContinuousLinearMap.id ℝ ℝ) γ := by
  convert (hasDerivAt_auxObj_gamma (κ := κ) (θ := θ) (ρ_ε := ρ_ε)
    hSfin hζ hδ hdiff hz γ t tb).hasFDerivAt using 1
  ext; simp [mul_comm]

/-- Partial Fréchet derivative of `smoothedCorruptedAuxObj` with respect to `t` for `z ∈ V`. -/
theorem hasFDerivAt_auxObj_t (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ V) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    HasFDerivAt
      (fun t' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t' tb)
      (θ • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inl ℝ (Lp ℝ q μ) (Lp Ξ q' μ)) +
        κ • weightedSetIntegralCLM μ q' q S_set
          (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ))) t := by
  let Ψ : Ξ → ℝ := fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ)
  have hΨ := memLp_smoothPosPart_sub_of_finite hSfin hζ hδ
    ((hdiff.memLp_qoi_comp_s tb hz).restrict S_set) γ
  let L := weightedSetIntegralCLM μ q' q S_set Ψ
  have hlin : HasFDerivAt
      (fun t' : Lp ℝ q μ ↦ ∫ ξ in S_set, Ψ ξ * ((ρ_ε + t') ξ) ∂μ) L t := by
    have heq : (fun t' : Lp ℝ q μ ↦ ∫ ξ in S_set, Ψ ξ * ((ρ_ε + t') ξ) ∂μ) =
        fun t' ↦ L ρ_ε + L t' := funext fun t' ↦ by
      rw [← map_add, weightedSetIntegralCLM_apply hΨ (ρ_ε + t')]
    rw [heq]; exact L.hasFDerivAt.const_add (L ρ_ε)
  have hH_t := (hdiff.diff_H (t, tb)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t tb)
  convert (((hlin.const_mul κ).const_add (f₀ z + γ)).add (hH_t.const_mul θ)) using 1
  · ext t'; simp [smoothedCorruptedAuxObj_def, Ψ]
  · ext dt; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Partial Fréchet derivative of `smoothedCorruptedAuxObj` with respect to `tb` for `z ∈ Z_ad`. -/
theorem hasFDerivAt_auxObj_tb (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ Z_ad) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ) :
    HasFDerivAt
      (fun tb' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t tb')
      (θ • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inr ℝ (Lp ℝ q μ) (Lp Ξ q' μ)) +
        κ • (weightedSetIntegralCLM μ q q' S_set
          (fun ξ ↦ ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ))).comp
            (clmAdjoint (fderivStateTb μ p s η_ε tb z)
              (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z))))) tb := by
  have hint_tb := hasFDerivAt_integral_comp_stateLp hq hSfin hζ hδ hdiff.memLp_g hdiff.diff_g
    (hdiff.hasFDerivAt_s_tb tb hz)
    (Eventually.of_forall fun tb' ↦ hdiff.memLp_s tb' (hdiff.subset_V hz)) (ρ_ε + t) γ
  have hH_tb := (hdiff.diff_H (t, tb)).hasFDerivAt.comp tb (hasFDerivAt_prodMk_right (𝕜 := ℝ) t tb)
  convert (((hint_tb.const_mul κ).const_add (f₀ z + γ)).add (hH_tb.const_mul θ)) using 1
  · ext tb'; simp [smoothedCorruptedAuxObj_def]
  · ext dtb; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- Sharp repaired joint Fréchet derivative of `smoothedCorruptedAuxObj` on
`(Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)` (Lemma 4.1): when in addition to
`DifferentiabilityAssump`, the state map `(tb', z') ↦ stateLp μ p (fun ξ ↦ s ((η_ε + tb') ξ) z')`
is jointly Fréchet differentiable at `(tb, z)` (`z ∈ Z_ad`), `smoothedCorruptedAuxObj` is jointly
Fréchet differentiable at `((z, γ), (t, tb))` with derivative equal to the sum of the four partial
derivatives. -/
theorem hasFDerivAt_smoothedCorruptedAuxObj (hq : q ≠ ⊤) (hSfin : μ S_set < ⊤)
    (hζ : SmoothingKernelAssump ζ) (hδ : 0 < δ)
    (hdiff : DifferentiabilityAssump μ q q' p H f₀ g s η_ε Z_ad V)
    {z : Z} (hz : z ∈ Z_ad) (γ : ℝ) (t : Lp ℝ q μ) (tb : Lp Ξ q' μ)
    (hs_joint : DifferentiableAt ℝ
      (fun q'p : Lp Ξ q' μ × Z ↦ stateLp μ p (fun ξ ↦ s ((η_ε + q'p.1) ξ) q'p.2)) (tb, z)) :
    HasFDerivAt
      (fun x : (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ) ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
      ((fderiv ℝ f₀ z +
          κ • (weightedSetIntegralCLM μ q q' S_set
            (fun ξ ↦ ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ))).comp
              (clmAdjoint (fderivStateZ μ p s η_ε tb z)
                (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z))))).comp
        ((ContinuousLinearMap.fst ℝ Z ℝ).comp
          (ContinuousLinearMap.fst ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ))) +
      (((1 - κ * ∫ ξ in S_set,
            ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ) ∂μ) •
          ContinuousLinearMap.id ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ Z ℝ).comp
          (ContinuousLinearMap.fst ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ)))) +
      ((θ • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inl ℝ (Lp ℝ q μ) (Lp Ξ q' μ)) +
          κ • weightedSetIntegralCLM μ q' q S_set
            (fun ξ ↦ smoothPosPart ζ δ (g (s ((η_ε + tb) ξ) z) - γ))).comp
        ((ContinuousLinearMap.fst ℝ (Lp ℝ q μ) (Lp Ξ q' μ)).comp
          (ContinuousLinearMap.snd ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ)))) +
      ((θ • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inr ℝ (Lp ℝ q μ) (Lp Ξ q' μ)) +
          κ • (weightedSetIntegralCLM μ q q' S_set
            (fun ξ ↦ ((ρ_ε + t) ξ) * smoothingDeriv ζ δ (g (s ((η_ε + tb) ξ) z) - γ))).comp
              (clmAdjoint (fderivStateTb μ p s η_ε tb z)
                (fderivQoi μ p q' g (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z))))).comp
        ((ContinuousLinearMap.snd ℝ (Lp ℝ q μ) (Lp Ξ q' μ)).comp
          (ContinuousLinearMap.snd ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ)))))
      ((z, γ), (t, tb)) := by
  set ν := μ.restrict S_set
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hSfin.ne
  have hzV : z ∈ V := hdiff.subset_V hz
  let PSpace := (Z × ℝ) × (Lp ℝ q μ × Lp Ξ q' μ)
  let x₀ : PSpace := ((z, γ), (t, tb))
  let πZ : PSpace →L[ℝ] Z :=
    (ContinuousLinearMap.fst ℝ Z ℝ).comp (ContinuousLinearMap.fst ℝ (Z × ℝ) _)
  let πΓ : PSpace →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Z ℝ).comp (ContinuousLinearMap.fst ℝ (Z × ℝ) _)
  let πT : PSpace →L[ℝ] Lp ℝ q μ :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ q μ) _).comp (ContinuousLinearMap.snd ℝ (Z × ℝ) _)
  let πTb : PSpace →L[ℝ] Lp Ξ q' μ :=
    (ContinuousLinearMap.snd ℝ (Lp ℝ q μ) _).comp (ContinuousLinearMap.snd ℝ (Z × ℝ) _)
  let Rq' := LpToLpRestrictCLM Ξ ℝ ℝ μ q' S_set
  let Rq := LpToLpRestrictCLM Ξ ℝ ℝ μ q S_set
  let U_map : PSpace → Lp ℝ q' ν := fun x ↦
    Rq' (qoiLp μ (p := p) q' g (stateLp μ p (fun ξ ↦ s ((η_ε + x.2.2) ξ) x.1.1))) -
      Lp.constL q' ν ℝ x.1.2
  let V_map : PSpace → Lp ℝ q ν := fun x ↦ Rq (ρ_ε + x.2.1)
  have hU_diff : DifferentiableAt ℝ U_map x₀ := by
    have hst : HasFDerivAt
        (fun x : PSpace ↦ stateLp μ p (fun ξ ↦ s ((η_ε + x.2.2) ξ) x.1.1))
        ((fderiv ℝ (fun q'p : Lp Ξ q' μ × Z ↦ stateLp μ p (fun ξ ↦ s ((η_ε + q'p.1) ξ) q'p.2))
          (tb, z)).comp (πTb.prod πZ)) x₀ :=
      (hs_joint.hasFDerivAt.comp x₀ (πTb.prod πZ).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hqoi : HasFDerivAt
        (fun x : PSpace ↦
          qoiLp μ (p := p) q' g (stateLp μ p (fun ξ ↦ s ((η_ε + x.2.2) ξ) x.1.1)))
        ((fderiv ℝ (qoiLp μ (p := p) q' g)
          (stateLp μ p (fun ξ ↦ s ((η_ε + tb) ξ) z))).comp
            ((fderiv ℝ (fun q'p : Lp Ξ q' μ × Z ↦
              stateLp μ p (fun ξ ↦ s ((η_ε + q'p.1) ξ) q'p.2)) (tb, z)).comp (πTb.prod πZ)))
        x₀ :=
      (hdiff.diff_g _).hasFDerivAt.comp x₀ hst
    exact ((Rq'.hasFDerivAt.comp x₀ hqoi).sub
      ((Lp.constL q' ν ℝ).comp πΓ).hasFDerivAt).differentiableAt
  have hV_diff : DifferentiableAt ℝ V_map x₀ :=
    (Rq.hasFDerivAt.comp x₀ (πT.hasFDerivAt.const_add ρ_ε)).differentiableAt
  have hint_nhds : (fun x : PSpace ↦
      ∫ ξ in S_set,
        smoothPosPart ζ δ (g (s ((η_ε + x.2.2) ξ) x.1.1) - x.1.2) * ((ρ_ε + x.2.1) ξ) ∂μ) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ ξ, smoothPosPart ζ δ (U_map x ξ) * V_map x ξ ∂ν := by
    have hopen : IsOpen ((V ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (Lp ℝ q μ × Lp Ξ q' μ))) :=
      (hdiff.open_V.prod isOpen_univ).prod isOpen_univ
    filter_upwards [hopen.mem_nhds ⟨⟨hzV, mem_univ γ⟩, mem_univ (t, tb)⟩] with x hx
    refine integral_congr_ae ?_
    have hqoi_ae := ae_restrict_of_ae (s := S_set)
      (qoiLp_stateLp_ae_eq (hdiff.memLp_s x.2.2 hx.1.1) (hdiff.memLp_g _))
    filter_upwards [Lp.coeFn_sub
        (Rq' (qoiLp μ (p := p) q' g (stateLp μ p (fun ξ ↦ s ((η_ε + x.2.2) ξ) x.1.1))))
        (Lp.constL q' ν ℝ x.1.2),
      LpToLpRestrictCLM_coeFn ℝ S_set
        (qoiLp μ (p := p) q' g (stateLp μ p (fun ξ ↦ s ((η_ε + x.2.2) ξ) x.1.1))),
      Lp.coeFn_const q' ν x.1.2, hqoi_ae,
      LpToLpRestrictCLM_coeFn ℝ S_set (ρ_ε + x.2.1)] with ξ hsub hrq' hcst hgs hrq
    dsimp only [U_map, V_map] at hsub ⊢
    rw [hsub, Pi.sub_apply, hrq', Lp.constL_apply, hcst, Function.const_apply, hgs, hrq]
  have hint_diff : DifferentiableAt ℝ
      (fun x : PSpace ↦
        ∫ ξ in S_set,
          smoothPosPart ζ δ (g (s ((η_ε + x.2.2) ξ) x.1.1) - x.1.2) * ((ρ_ε + x.2.1) ξ) ∂μ) x₀ := by
    let F_prod : Lp ℝ q' ν × Lp ℝ q ν → ℝ :=
      fun p ↦ ∫ ξ, smoothPosPart ζ δ (p.1 ξ) * p.2 ξ ∂ν
    have hcomp : DifferentiableAt ℝ (F_prod ∘ fun x : PSpace ↦ (U_map x, V_map x)) x₀ :=
      (differentiableAt_integral_smoothPosPart_prod hq hζ hδ (U_map x₀) (V_map x₀)).comp x₀
        (hU_diff.prodMk hV_diff)
    exact hcomp.congr_of_eventuallyEq hint_nhds
  have hjoint_diff : DifferentiableAt ℝ
      (fun x : PSpace ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
      x₀ := by
    have hf₀_d : DifferentiableAt ℝ (fun x : PSpace ↦ f₀ x.1.1) x₀ :=
      ((hdiff.hasFDerivAt_f₀ hzV).differentiableAt.comp x₀
        πZ.differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hH_d : DifferentiableAt ℝ (fun x : PSpace ↦ H x.2) x₀ :=
      ((hdiff.diff_H (t, tb)).comp x₀
        (ContinuousLinearMap.snd ℝ (Z × ℝ) _).differentiableAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (((hf₀_d.add πΓ.differentiableAt).add (hint_diff.const_mul κ)).add
      (hH_d.const_mul θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        change smoothedCorruptedAuxObj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =
          f₀ x.1.1 + x.1.2 + _ + _
        rw [smoothedCorruptedAuxObj_def])
  have hD := hjoint_diff.hasFDerivAt
  let inZ : Z →L[ℝ] PSpace :=
    (ContinuousLinearMap.inl ℝ (Z × ℝ) _).comp (ContinuousLinearMap.inl ℝ Z ℝ)
  let inΓ : ℝ →L[ℝ] PSpace :=
    (ContinuousLinearMap.inl ℝ (Z × ℝ) _).comp (ContinuousLinearMap.inr ℝ Z ℝ)
  let inT : Lp ℝ q μ →L[ℝ] PSpace :=
    (ContinuousLinearMap.inr ℝ (Z × ℝ) _).comp (ContinuousLinearMap.inl ℝ _ _)
  let inTb : Lp Ξ q' μ →L[ℝ] PSpace :=
    (ContinuousLinearMap.inr ℝ (Z × ℝ) _).comp (ContinuousLinearMap.inr ℝ _ _)
  have hz_emb : HasFDerivAt (fun z' : Z ↦ (((z', γ), (t, tb)) : PSpace)) inZ z := by
    refine (inZ.hasFDerivAt.const_add (((0, γ), (t, tb)) : PSpace)).congr_of_eventuallyEq
      (Eventually.of_forall fun z' ↦ ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [inZ]
  have hγ_emb : HasFDerivAt (fun γ' : ℝ ↦ (((z, γ'), (t, tb)) : PSpace)) inΓ γ := by
    refine (inΓ.hasFDerivAt.const_add (((z, 0), (t, tb)) : PSpace)).congr_of_eventuallyEq
      (Eventually.of_forall fun γ' ↦ ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [inΓ]
  have ht_emb : HasFDerivAt (fun t' : Lp ℝ q μ ↦ (((z, γ), (t', tb)) : PSpace)) inT t := by
    refine (inT.hasFDerivAt.const_add (((z, γ), (0, tb)) : PSpace)).congr_of_eventuallyEq
      (Eventually.of_forall fun t' ↦ ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [inT]
  have htb_emb : HasFDerivAt (fun tb' : Lp Ξ q' μ ↦ (((z, γ), (t, tb')) : PSpace)) inTb tb := by
    refine (inTb.hasFDerivAt.const_add (((z, γ), (t, 0)) : PSpace)).congr_of_eventuallyEq
      (Eventually.of_forall fun tb' ↦ ?_)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [inTb]
  have hz_comp : HasFDerivAt
      (fun z' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z' γ t tb)
      ((fderiv ℝ (fun x : PSpace ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
        x₀).comp inZ) z :=
    (hD.comp z hz_emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hγ_comp : HasFDerivAt
      (fun γ' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ' t tb)
      ((fderiv ℝ (fun x : PSpace ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
        x₀).comp inΓ) γ :=
    (hD.comp γ hγ_emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have ht_comp : HasFDerivAt
      (fun t' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t' tb)
      ((fderiv ℝ (fun x : PSpace ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
        x₀).comp inT) t :=
    (hD.comp t ht_emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have htb_comp : HasFDerivAt
      (fun tb' ↦ smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H z γ t tb')
      ((fderiv ℝ (fun x : PSpace ↦
        smoothedCorruptedAuxObj μ q q' S_set ζ δ κ θ f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
        x₀).comp inTb) tb :=
    (hD.comp tb htb_emb).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hz_eq := hz_comp.unique
    (hasFDerivAt_auxObj_z (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hq hSfin hζ hδ hdiff hzV γ t tb)
  have hγ_eq := hγ_comp.unique
    (hasFDerivAt_auxObj_gamma (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hSfin hζ hδ hdiff hzV γ t tb)
  have ht_eq := ht_comp.unique
    (hasFDerivAt_auxObj_t (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hSfin hζ hδ hdiff hzV γ t tb)
  have htb_eq := htb_comp.unique
    (hasFDerivAt_auxObj_tb (κ := κ) (θ := θ) (ρ_ε := ρ_ε) hq hSfin hζ hδ hdiff hz γ t tb)
  refine hD.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨⟨dz, dγ⟩, ⟨dt, dtb⟩⟩
  have hsplit : (((dz, dγ), (dt, dtb)) : PSpace) =
      inZ dz + inΓ dγ + inT dt + inTb dtb := by
    dsimp only [PSpace, inZ, inΓ, inT, inTb, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, zero_add, true_and]
  conv_lhs => rw [hsplit]; simp only [map_add]
  have e1 := ContinuousLinearMap.ext_iff.mp hz_eq dz
  have e2 := ContinuousLinearMap.ext_iff.mp hγ_eq dγ
  have e3 := ContinuousLinearMap.ext_iff.mp ht_eq dt
  have e4 := ContinuousLinearMap.ext_iff.mp htb_eq dtb
  dsimp only [ContinuousLinearMap.comp_apply] at e1 e2 e3 e4
  conv_rhs =>
    rw [add_apply, add_apply, add_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ν]
  have hfst :
      (ContinuousLinearMap.fst ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ)) ((dz, dγ), (dt, dtb)) =
        (dz, dγ) := rfl
  have hsnd :
      (ContinuousLinearMap.snd ℝ (Z × ℝ) (Lp ℝ q μ × Lp Ξ q' μ)) ((dz, dγ), (dt, dtb)) =
        (dt, dtb) := rfl
  rw [hfst, hsnd, ← e1, ← e2, ← e3, ← e4]

end PartialDerivatives

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witness for Lemma 4.1 -/

section CalculusNonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Lemma 4.1
(`hasFDerivAt_auxObj_*` and `hasFDerivAt_smoothedCorruptedAuxObj`) on `μ = volume.restrict [0, 1]`,
`q = q' = p = 2`, `Z_ad = [-1, 1]`, `V = (-2, 2)`, `f₀ z = z ^ 2`, `g u = u`, `s ξ z = ξ + z`,
`H (t, tb) = ‖t‖ ^ 2 + ‖tb‖ ^ 2`, and `ζ = chenMangasarianKernel`, verifying both
`DifferentiabilityAssump` and joint Fréchet differentiability of `stateLp` and
`smoothedCorruptedAuxObj`. -/
theorem witness_hasFDerivAt_smoothedCorruptedAuxObj : (
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
    let V : Set ℝ := Ioo (-2 : ℝ) 2
    let f₀ : ℝ → ℝ := fun z ↦ z ^ 2
    let g : ℝ → ℝ := fun u ↦ u
    let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
    let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
    ∃ ρ_ε η_ε : Lp ℝ 2 μ,
      DifferentiabilityAssump μ 2 2 2 H f₀ g s η_ε Z_ad V ∧
      (∀ z ∈ Z_ad, ∀ (γ : ℝ) (t tb : Lp ℝ 2 μ),
        DifferentiableAt ℝ
          (fun q'p : Lp ℝ 2 μ × ℝ ↦ stateLp μ 2 (fun ξ ↦ s ((η_ε + q'p.1) ξ) q'p.2)) (tb, z) ∧
        HasFDerivAt
          (fun x : (ℝ × ℝ) × (Lp ℝ 2 μ × Lp ℝ 2 μ) ↦
            smoothedCorruptedAuxObj μ 2 2 (univ : Set ℝ) chenMangasarianKernel 1 2 1
              f₀ g s ρ_ε η_ε H x.1.1 x.1.2 x.2.1 x.2.2)
          ((fderiv ℝ f₀ z +
              (2 : ℝ) • (weightedSetIntegralCLM μ 2 2 (univ : Set ℝ)
                (fun ξ ↦ ((ρ_ε + t) ξ) *
                  smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tb) ξ) z) - γ))).comp
                  (clmAdjoint (fderivStateZ μ 2 s η_ε tb z)
                    (fderivQoi μ 2 2 g (stateLp μ 2 (fun ξ ↦ s ((η_ε + tb) ξ) z))))).comp
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Lp ℝ 2 μ × Lp ℝ 2 μ))) +
          (((1 - 2 * ∫ ξ in (univ : Set ℝ),
                ((ρ_ε + t) ξ) *
                  smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tb) ξ) z) - γ) ∂μ) •
              ContinuousLinearMap.id ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Lp ℝ 2 μ × Lp ℝ 2 μ)))) +
          (((1 : ℝ) • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)) +
              (2 : ℝ) • weightedSetIntegralCLM μ 2 2 (univ : Set ℝ)
                (fun ξ ↦ smoothPosPart chenMangasarianKernel 1
                  (g (s ((η_ε + tb) ξ) z) - γ))).comp
            ((ContinuousLinearMap.fst ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)).comp
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Lp ℝ 2 μ × Lp ℝ 2 μ)))) +
          (((1 : ℝ) • (fderiv ℝ H (t, tb)).comp (ContinuousLinearMap.inr ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)) +
              (2 : ℝ) • (weightedSetIntegralCLM μ 2 2 (univ : Set ℝ)
                (fun ξ ↦ ((ρ_ε + t) ξ) *
                  smoothingDeriv chenMangasarianKernel 1 (g (s ((η_ε + tb) ξ) z) - γ))).comp
                  (clmAdjoint (fderivStateTb μ 2 s η_ε tb z)
                    (fderivQoi μ 2 2 g (stateLp μ 2 (fun ξ ↦ s ((η_ε + tb) ξ) z))))).comp
            ((ContinuousLinearMap.snd ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)).comp
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Lp ℝ 2 μ × Lp ℝ 2 μ)))))
          ((z, γ), (t, tb)))) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  let ρ_ε : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let Z_ad : Set ℝ := Icc (-1 : ℝ) 1
  let V : Set ℝ := Ioo (-2 : ℝ) 2
  let f₀ : ℝ → ℝ := fun z ↦ z ^ 2
  let g : ℝ → ℝ := fun u ↦ u
  let s : ℝ → ℝ → ℝ := fun ξ z ↦ ξ + z
  let H : Lp ℝ 2 μ × Lp ℝ 2 μ → ℝ := fun p ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  have hmem_s : ∀ (ω : Lp ℝ 2 μ) (z : ℝ), MemLp (fun ξ ↦ s (ω ξ) z) 2 μ := fun ω z ↦
    (Lp.memLp ω).add (memLp_const z)
  have hstate_eq : ∀ (ω : Lp ℝ 2 μ) (z : ℝ),
      stateLp μ 2 (fun ξ ↦ s (ω ξ) z) = ω + Lp.constL 2 μ ℝ z := fun ω z ↦ by
    refine Lp.ext ?_
    filter_upwards [stateLp_ae_eq (hmem_s ω z), Lp.coeFn_add ω (Lp.constL 2 μ ℝ z),
      Lp.coeFn_const 2 μ z] with ξ e1 e2 e3
    rw [e1, e2, Pi.add_apply]
    exact congrArg (ω ξ + ·) e3.symm
  have hqoi_eq : qoiLp μ (p := 2) 2 g = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
    ext1 u
    exact Lp.ext (qoiLp_ae_eq (Lp.memLp u))
  have hdiff : DifferentiabilityAssump μ 2 2 2 H f₀ g s ρ_ε Z_ad V :=
    { diff_H := (differentiable_fst.norm_sq ℝ).add (differentiable_snd.norm_sq ℝ)
      memLp_s := fun tb {z} _ ↦ hmem_s (ρ_ε + tb) z
      open_V := isOpen_Ioo
      subset_V := Icc_subset_Ioo (by norm_num) (by norm_num)
      diffOn_f₀ := (differentiable_pow 2).differentiableOn
      diff_s_tb := fun tb {z} _ ↦ by
        have hfun : (fun tb' ↦ stateLp μ 2 (fun ξ ↦ s ((ρ_ε + tb') ξ) z)) =
            fun tb' ↦ (ρ_ε + Lp.constL 2 μ ℝ z) + tb' :=
          funext fun tb' ↦ by rw [hstate_eq (ρ_ε + tb') z]; abel
        rw [hfun]; exact differentiableAt_id.const_add _
      diff_s_z := fun tb {z} _ ↦ by
        have hfun : (fun z' ↦ stateLp μ 2 (fun ξ ↦ s ((ρ_ε + tb) ξ) z')) =
            fun z' ↦ (ρ_ε + tb) + Lp.constL 2 μ ℝ z' :=
          funext (hstate_eq (ρ_ε + tb))
        rw [hfun]; exact (Lp.constL 2 μ ℝ).differentiableAt.const_add (ρ_ε + tb)
      memLp_g := Lp.memLp
      diff_g := by rw [hqoi_eq]; exact (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)).differentiable }
  refine ⟨ρ_ε, ρ_ε, hdiff, fun z hz γ t tb ↦ ?_⟩
  have hs_joint : DifferentiableAt ℝ
      (fun q'p : Lp ℝ 2 μ × ℝ ↦ stateLp μ 2 (fun ξ ↦ s ((ρ_ε + q'p.1) ξ) q'p.2)) (tb, z) := by
    have hfun : (fun q'p : Lp ℝ 2 μ × ℝ ↦ stateLp μ 2 (fun ξ ↦ s ((ρ_ε + q'p.1) ξ) q'p.2)) =
        fun q'p ↦ ρ_ε + (q'p.1 + Lp.constL 2 μ ℝ q'p.2) :=
      funext fun q'p ↦ by rw [hstate_eq (ρ_ε + q'p.1) q'p.2]; abel
    rw [hfun]
    exact (differentiableAt_fst.add
      ((Lp.constL 2 μ ℝ).differentiableAt.comp (tb, z) differentiableAt_snd)).const_add ρ_ε
  exact ⟨hs_joint, hasFDerivAt_smoothedCorruptedAuxObj (by norm_num) (hμ_univ ▸ ENNReal.one_lt_top)
    smoothingKernelAssump_chenMangasarian zero_lt_one hdiff hz γ t tb hs_joint⟩

end CalculusNonVacuityWitness

end Papers.arxiv_2604_00226
