module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2607_15802.StaticResponse
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases

/-!
# State Hilbert Space and Unbounded Timoshenko Differential Operator

Formalization of Remark 2.1 (`Preprint.tex:192-211`) of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `beamMeasure`, `L2Beam`, `TimoshenkoStateSpace`: concrete Hilbert state space
  `\mathcal{H} = (L²([0, ℓ]; ℂ))⁴ × ℂ²` (`Preprint.tex:196-203`) with components
  `(u, v, f, g, p, q) = (w, \dot w, ψ, \dot ψ, w(\ell_0), \dot w(\ell_0))`.
- `TimoshenkoDomainData`, `timoshenkoOperatorDomain`, `timoshenkoOperator`: domain submodule
  `D(\mathrm{A}) ⊂ \mathcal{H}` encoding boundary conditions `(2.2)` and interface transmission
  conditions `(2.3)` together with `p = u(\ell_0)`, and the unbounded second-order differential
  operator `\mathrm{A} : \mathcal{H} →ₗ.[ℂ] \mathcal{H}` (`Preprint.tex:196-203`).

See `ResolventBVP.lean` for `embedLaplaceBVP`, `unique_laplaceBVP_of_resolvent`, and the
non-vacuity witness `0 ∈ (timoshenkoOperator P).resolventSet`.

## Source correspondence

- `Preprint.tex:192-211` (Remark 2.1): `TimoshenkoStateSpace`, `timoshenkoOperator`.

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open Filter MeasureTheory NormedSpace Set Matrix Topology

section StateSpace

/-- Lebesgue measure restricted to the spatial beam interval `[0, ℓ]`. -/
noncomputable abbrev beamMeasure (P : TimoshenkoBeamParams) : Measure ℝ :=
  volume.restrict (Icc 0 P.length)

lemma ae_beamMeasure_iff {P : TimoshenkoBeamParams} {p : ℝ → Prop} :
    (∀ᵐ x ∂(beamMeasure P), p x) ↔ ∀ᵐ x ∂volume, x ∈ Icc 0 P.length → p x := by
  dsimp only [beamMeasure]
  exact ae_restrict_iff' measurableSet_Icc

lemma isFiniteMeasure_beamMeasure (P : TimoshenkoBeamParams) :
    IsFiniteMeasure (beamMeasure P) :=
  ⟨by
    dsimp only [beamMeasure]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩

lemma ae_mono_le {μ ν : Measure ℝ} (h : μ ≤ ν) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂μ, p x :=
  ae_iff.mpr (nonpos_iff_eq_zero.mp ((h _).trans (ae_iff.mp hp).le))

lemma eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hIoo : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  intro x hx
  have hxcl : x ∈ closure (Ioo a b) := closure_Ioo (ne_of_lt hab) ▸ hx
  have : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have htf : Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have htg : Tendsto g (𝓝[Ioo a b] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have htg' : Tendsto f (𝓝[Ioo a b] x) (𝓝 (g x)) :=
    htg.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hIoo hy).symm)
  exact tendsto_nhds_unique htf htg'

/-- Square-integrable complex functions `L²([0, ℓ]; ℂ)` on the beam interval. -/
noncomputable abbrev L2Beam (P : TimoshenkoBeamParams) : Type :=
  MeasureTheory.Lp ℂ 2 (beamMeasure P)

/-- State Hilbert space `\mathcal{H} = (L²([0, ℓ]; ℂ))⁴ × ℂ²` for Remark 2.1
(`Preprint.tex:196-203`), carrying
`(u, v, f, g, p, q) = (w, \dot{w}, ψ, \dot{ψ}, w(\ell_0), \dot{w}(\ell_0))`. -/
noncomputable abbrev TimoshenkoStateSpace (P : TimoshenkoBeamParams) : Type :=
  WithLp 2 (L2Beam P × WithLp 2 (L2Beam P × WithLp 2 (L2Beam P ×
    WithLp 2 (L2Beam P × WithLp 2 (ℂ × ℂ)))))

/-- Construct a state vector `(u, v, f, g, p, q) ∈ \mathcal{H}`. -/
noncomputable def mkState {P : TimoshenkoBeamParams}
    (u v f g : L2Beam P) (p q : ℂ) : TimoshenkoStateSpace P :=
  WithLp.toLp 2 (u, WithLp.toLp 2 (v, WithLp.toLp 2 (f, WithLp.toLp 2 (g, WithLp.toLp 2 (p, q)))))

/-- Extract component `u` (`w`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateU {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : L2Beam P :=
  (WithLp.ofLp ξ).1

/-- Extract component `v` (`\dot{w}`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateV {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : L2Beam P :=
  (WithLp.ofLp (WithLp.ofLp ξ).2).1

/-- Extract component `f` (`ψ`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateF {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : L2Beam P :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp ξ).2).2).1

/-- Extract component `g` (`\dot{ψ}`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateG {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : L2Beam P :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp ξ).2).2).2).1

/-- Extract component `p` (`w(\ell_0)`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateP {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : ℂ :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp ξ).2).2).2).2).1

/-- Extract component `q` (`\dot{w}(\ell_0)`) from a state vector `ξ ∈ \mathcal{H}`. -/
noncomputable def stateQ {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) : ℂ :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp ξ).2).2).2).2).2

@[simp] theorem stateU_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateU (mkState u v f g p q) = u := by unfold stateU mkState; rfl
@[simp] theorem stateV_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateV (mkState u v f g p q) = v := by unfold stateV mkState; rfl
@[simp] theorem stateF_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateF (mkState u v f g p q) = f := by unfold stateF mkState; rfl
@[simp] theorem stateG_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateG (mkState u v f g p q) = g := by unfold stateG mkState; rfl
@[simp] theorem stateP_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateP (mkState u v f g p q) = p := by unfold stateP mkState; rfl
@[simp] theorem stateQ_mkState {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    stateQ (mkState u v f g p q) = q := by unfold stateQ mkState; rfl

@[ext]
theorem state_ext {P : TimoshenkoBeamParams} {ξ₁ ξ₂ : TimoshenkoStateSpace P}
    (hu : stateU ξ₁ = stateU ξ₂) (hv : stateV ξ₁ = stateV ξ₂)
    (hf : stateF ξ₁ = stateF ξ₂) (hg : stateG ξ₁ = stateG ξ₂)
    (hp : stateP ξ₁ = stateP ξ₂) (hq : stateQ ξ₁ = stateQ ξ₂) : ξ₁ = ξ₂ := by
  unfold stateU at hu; unfold stateV at hv; unfold stateF at hf
  unfold stateG at hg; unfold stateP at hp; unfold stateQ at hq
  apply WithLp.ofLp_injective
  ext1
  · exact hu
  · apply WithLp.ofLp_injective; ext1
    · exact hv
    · apply WithLp.ofLp_injective; ext1
      · exact hf
      · apply WithLp.ofLp_injective; ext1
        · exact hg
        · apply WithLp.ofLp_injective; ext1
          · exact hp
          · exact hq

@[simp] theorem stateU_zero {P : TimoshenkoBeamParams} :
    stateU (0 : TimoshenkoStateSpace P) = 0 := by unfold stateU; rfl
@[simp] theorem stateV_zero {P : TimoshenkoBeamParams} :
    stateV (0 : TimoshenkoStateSpace P) = 0 := by unfold stateV; rfl
@[simp] theorem stateF_zero {P : TimoshenkoBeamParams} :
    stateF (0 : TimoshenkoStateSpace P) = 0 := by unfold stateF; rfl
@[simp] theorem stateG_zero {P : TimoshenkoBeamParams} :
    stateG (0 : TimoshenkoStateSpace P) = 0 := by unfold stateG; rfl
@[simp] theorem stateP_zero {P : TimoshenkoBeamParams} :
    stateP (0 : TimoshenkoStateSpace P) = 0 := by unfold stateP; rfl
@[simp] theorem stateQ_zero {P : TimoshenkoBeamParams} :
    stateQ (0 : TimoshenkoStateSpace P) = 0 := by unfold stateQ; rfl

@[simp] theorem stateU_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateU (ξ₁ + ξ₂) = stateU ξ₁ + stateU ξ₂ := by unfold stateU; rfl
@[simp] theorem stateV_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateV (ξ₁ + ξ₂) = stateV ξ₁ + stateV ξ₂ := by unfold stateV; rfl
@[simp] theorem stateF_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateF (ξ₁ + ξ₂) = stateF ξ₁ + stateF ξ₂ := by unfold stateF; rfl
@[simp] theorem stateG_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateG (ξ₁ + ξ₂) = stateG ξ₁ + stateG ξ₂ := by unfold stateG; rfl
@[simp] theorem stateP_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateP (ξ₁ + ξ₂) = stateP ξ₁ + stateP ξ₂ := by unfold stateP; rfl
@[simp] theorem stateQ_add {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateQ (ξ₁ + ξ₂) = stateQ ξ₁ + stateQ ξ₂ := by unfold stateQ; rfl

@[simp] theorem stateU_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateU (ξ₁ - ξ₂) = stateU ξ₁ - stateU ξ₂ := by unfold stateU; rfl
@[simp] theorem stateV_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateV (ξ₁ - ξ₂) = stateV ξ₁ - stateV ξ₂ := by unfold stateV; rfl
@[simp] theorem stateF_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateF (ξ₁ - ξ₂) = stateF ξ₁ - stateF ξ₂ := by unfold stateF; rfl
@[simp] theorem stateG_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateG (ξ₁ - ξ₂) = stateG ξ₁ - stateG ξ₂ := by unfold stateG; rfl
@[simp] theorem stateP_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateP (ξ₁ - ξ₂) = stateP ξ₁ - stateP ξ₂ := by unfold stateP; rfl
@[simp] theorem stateQ_sub {P : TimoshenkoBeamParams} (ξ₁ ξ₂ : TimoshenkoStateSpace P) :
    stateQ (ξ₁ - ξ₂) = stateQ ξ₁ - stateQ ξ₂ := by unfold stateQ; rfl

@[simp] theorem stateU_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateU (c • ξ) = c • stateU ξ := by unfold stateU; rfl
@[simp] theorem stateV_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateV (c • ξ) = c • stateV ξ := by unfold stateV; rfl
@[simp] theorem stateF_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateF (c • ξ) = c • stateF ξ := by unfold stateF; rfl
@[simp] theorem stateG_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateG (c • ξ) = c • stateG ξ := by unfold stateG; rfl
@[simp] theorem stateP_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateP (c • ξ) = c * stateP ξ := by unfold stateP; rfl
@[simp] theorem stateQ_smul {P : TimoshenkoBeamParams} (c : ℂ) (ξ : TimoshenkoStateSpace P) :
    stateQ (c • ξ) = c * stateQ ξ := by unfold stateQ; rfl

lemma piecewise_eqOn_of_ae_eq {P : TimoshenkoBeamParams} {hL₁ hR₁ hL₂ hR₂ : ℝ → ℂ}
    (hcL₁ : ContinuousOn hL₁ (Icc 0 P.shakerPos))
    (hcR₁ : ContinuousOn hR₁ (Icc P.shakerPos P.length))
    (hcL₂ : ContinuousOn hL₂ (Icc 0 P.shakerPos))
    (hcR₂ : ContinuousOn hR₂ (Icc P.shakerPos P.length))
    (hae : (fun x ↦ if x ≤ P.shakerPos then hL₁ x else hR₁ x) =ᵐ[beamMeasure P]
      (fun x ↦ if x ≤ P.shakerPos then hL₂ x else hR₂ x)) :
    EqOn hL₁ hL₂ (Icc 0 P.shakerPos) ∧ EqOn hR₁ hR₂ (Icc P.shakerPos P.length) := by
  have hL_ae : hL₁ =ᵐ[volume.restrict (Icc 0 P.shakerPos)] hL₂ := by
    have hsub : volume.restrict (Icc 0 P.shakerPos) ≤ beamMeasure P := by
      dsimp only [beamMeasure]
      exact Measure.restrict_mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)) le_rfl
    filter_upwards [ae_mono_le hsub hae, ae_restrict_mem measurableSet_Icc] with x hx hmem
    simpa [hmem.2] using hx
  have hR_ae : hR₁ =ᵐ[volume.restrict (Ioo P.shakerPos P.length)] hR₂ := by
    have hsub : volume.restrict (Ioo P.shakerPos P.length) ≤ beamMeasure P := by
      dsimp only [beamMeasure]
      exact Measure.restrict_mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos))) le_rfl
    filter_upwards [ae_mono_le hsub hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hnot : ¬ x ≤ P.shakerPos := not_le.mpr hmem.1
    simpa [hnot] using hx
  refine ⟨Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt P.shakerPos_pos) hL_ae hcL₁ hcL₂, ?_⟩
  have hIoo : EqOn hR₁ hR₂ (Ioo P.shakerPos P.length) :=
    Measure.eqOn_Ioo_of_ae_eq volume hR_ae
      (hcR₁.mono Ioo_subset_Icc_self) (hcR₂.mono Ioo_subset_Icc_self)
  exact eqOn_Icc_of_eqOn_Ioo P.shakerPos_lt_length hcR₁ hcR₂ hIoo

lemma intervalIntegral_piecewise_left {P : TimoshenkoBeamParams}
    {u : L2Beam P} {fL fR : ℝ → ℂ}
    (hae : (u : ℝ → ℂ) =ᵐ[beamMeasure P] (fun t ↦ if t ≤ P.shakerPos then fL t else fR t))
    {x : ℝ} (hx : x ∈ Icc 0 P.shakerPos) :
    ∫ t in (0 : ℝ)..x, (u : ℝ → ℂ) t = ∫ t in (0 : ℝ)..x, fL t := by
  have hsub : volume.restrict (Ioc 0 x) ≤ beamMeasure P := by
    dsimp only [beamMeasure]
    exact Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_right (le_trans hx.2 (le_of_lt P.shakerPos_lt_length)))) le_rfl
  have hae_uIoc : (u : ℝ → ℂ) =ᵐ[volume.restrict (uIoc 0 x)] fL := by
    rw [uIoc_of_le hx.1]
    filter_upwards [ae_mono_le hsub hae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    simpa [le_trans hmem.2 hx.2] using ht
  exact intervalIntegral.integral_congr_ae_restrict hae_uIoc

lemma intervalIntegral_piecewise_right {P : TimoshenkoBeamParams}
    {u : L2Beam P} {fL fR : ℝ → ℂ}
    (hae : (u : ℝ → ℂ) =ᵐ[beamMeasure P] (fun t ↦ if t ≤ P.shakerPos then fL t else fR t))
    {x : ℝ} (hx : x ∈ Icc P.shakerPos P.length) :
    ∫ t in x..P.length, (u : ℝ → ℂ) t = ∫ t in x..P.length, fR t := by
  have hsub : volume.restrict (Ioc x P.length) ≤ beamMeasure P := by
    dsimp only [beamMeasure]
    exact Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc_left (le_trans (le_of_lt P.shakerPos_pos) hx.1))) le_rfl
  have hae_uIoc : (u : ℝ → ℂ) =ᵐ[volume.restrict (uIoc x P.length)] fR := by
    rw [uIoc_of_le hx.2]
    filter_upwards [ae_mono_le hsub hae, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hgt : ¬ t ≤ P.shakerPos := not_le.mpr (lt_of_le_of_lt hx.1 hmem.1)
    simpa [hgt] using ht
  exact intervalIntegral.integral_congr_ae_restrict hae_uIoc

end StateSpace

/-- Piecewise `W^{2,2}` data reconstructing `(u, u', f, f')` on `[0, ℓ₀]` and `[ℓ₀, ℓ]` from
second derivatives `(u'', f'') ∈ (L²([0, ℓ]; ℂ))²` and boundary traces `(c₁, c₂, f₀, fℓ)` so that
`u(0) = 0`, `u(ℓ) = 0`, `f'(0) = 0`, and `f'(ℓ) = 0` hold identically. -/
structure TimoshenkoDomainData (P : TimoshenkoBeamParams) where
  /-- Second spatial derivative `u''` in `L²([0, ℓ]; ℂ)`. -/
  uxx : L2Beam P
  /-- Second spatial derivative `f''` in `L²([0, ℓ]; ℂ)`. -/
  fxx : L2Beam P
  /-- Left endpoint slope `u'(0)`. -/
  c₁ : ℂ
  /-- Right endpoint slope `u'(ℓ)`. -/
  c₂ : ℂ
  /-- Left endpoint rotation `f(0)`. -/
  f₀ : ℂ
  /-- Right endpoint rotation `f(ℓ)`. -/
  fℓ : ℂ

namespace TimoshenkoDomainData

variable {P : TimoshenkoBeamParams} (d : TimoshenkoDomainData P)

lemma intervalIntegrable_beam (u : L2Beam P) {a b : ℝ}
    (ha : a ∈ Icc 0 P.length) (hb : b ∈ Icc 0 P.length) :
    IntervalIntegrable (fun x ↦ (u : ℝ → ℂ) x) volume a b := by
  have := isFiniteMeasure_beamMeasure P
  have hint : IntegrableOn (fun x ↦ (u : ℝ → ℂ) x) (Icc 0 P.length) volume :=
    (Lp.memLp u).integrable one_le_two
  exact (hint.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

lemma memLp_piecewise_of_continuousOn {hL hR : ℝ → ℂ}
    (hcL : ContinuousOn hL (Icc 0 P.shakerPos))
    (hcR : ContinuousOn hR (Icc P.shakerPos P.length)) :
    MemLp (fun x ↦ if x ≤ P.shakerPos then hL x else hR x) 2 (beamMeasure P) := by
  have := isFiniteMeasure_beamMeasure P
  obtain ⟨CL, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcL
  obtain ⟨CR, hCR⟩ := isCompact_Icc.exists_bound_of_continuousOn hcR
  have hmeasL : AEStronglyMeasurable hL ((beamMeasure P).restrict (Iic P.shakerPos)) := by
    have hsub : (beamMeasure P).restrict (Iic P.shakerPos) ≤
        volume.restrict (Icc 0 P.shakerPos) := by
      dsimp only [beamMeasure]
      rw [Measure.restrict_restrict measurableSet_Iic]
      have hss : Iic P.shakerPos ∩ Icc 0 P.length ⊆ Icc 0 P.shakerPos :=
        fun x hx ↦ ⟨hx.2.1, hx.1⟩
      exact Measure.restrict_mono hss le_rfl
    exact (hcL.aestronglyMeasurable measurableSet_Icc).mono_measure hsub
  have hmeasR : AEStronglyMeasurable hR ((beamMeasure P).restrict (Iic P.shakerPos)ᶜ) := by
    have hsub : (beamMeasure P).restrict (Iic P.shakerPos)ᶜ ≤
        volume.restrict (Icc P.shakerPos P.length) := by
      dsimp only [beamMeasure]
      rw [Measure.restrict_restrict measurableSet_Iic.compl]
      have hss : (Iic P.shakerPos)ᶜ ∩ Icc 0 P.length ⊆ Icc P.shakerPos P.length := fun x hx ↦
        ⟨le_of_lt (not_le.mp hx.1), hx.2.2⟩
      exact Measure.restrict_mono hss le_rfl
    exact (hcR.aestronglyMeasurable measurableSet_Icc).mono_measure hsub
  have hae : AEStronglyMeasurable (fun x ↦ if x ≤ P.shakerPos then hL x else hR x)
      (beamMeasure P) := by
    change AEStronglyMeasurable ((Iic P.shakerPos).piecewise hL hR) (beamMeasure P)
    exact AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet hmeasL hmeasR
  refine (memLp_top_of_bound hae (max CL CR) ?_).mono_exponent (by simp)
  dsimp only [beamMeasure]
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp only [hle, ↓reduceIte]
    exact le_trans (hCL x ⟨hx.1, hle⟩) (le_max_left _ _)
  · simp only [hle, ↓reduceIte]
    exact le_trans (hCR x ⟨le_of_not_ge hle, hx.2⟩) (le_max_right _ _)

/-- Left-span slope `u'(x) = c₁ + ∫₀ˣ u''(t) dt` on `[0, ℓ₀]`. -/
noncomputable def uxL (x : ℝ) : ℂ := d.c₁ + ∫ t in (0 : ℝ)..x, (d.uxx : ℝ → ℂ) t

/-- Left-span displacement `u(x) = ∫₀ˣ u'(t) dt` on `[0, ℓ₀]` (satisfying `u(0) = 0`). -/
noncomputable def uL (x : ℝ) : ℂ := ∫ t in (0 : ℝ)..x, d.uxL t

/-- Right-span slope `u'(x) = c₂ - ∫ₓ^ℓ u''(t) dt` on `[ℓ₀, ℓ]`. -/
noncomputable def uxR (x : ℝ) : ℂ := d.c₂ - ∫ t in x..P.length, (d.uxx : ℝ → ℂ) t

/-- Right-span displacement `u(x) = -∫ₓ^ℓ u'(t) dt` on `[ℓ₀, ℓ]` (satisfying `u(ℓ) = 0`). -/
noncomputable def uR (x : ℝ) : ℂ := -(∫ t in x..P.length, d.uxR t)

/-- Left-span curvature `f'(x) = ∫₀ˣ f''(t) dt` on `[0, ℓ₀]` (satisfying `f'(0) = 0`). -/
noncomputable def fxL (x : ℝ) : ℂ := ∫ t in (0 : ℝ)..x, (d.fxx : ℝ → ℂ) t

/-- Left-span rotation `f(x) = f₀ + ∫₀ˣ f'(t) dt` on `[0, ℓ₀]`. -/
noncomputable def fL (x : ℝ) : ℂ := d.f₀ + ∫ t in (0 : ℝ)..x, d.fxL t

/-- Right-span curvature `f'(x) = -∫ₓ^ℓ f''(t) dt` on `[ℓ₀, ℓ]` (satisfying `f'(ℓ) = 0`). -/
noncomputable def fxR (x : ℝ) : ℂ := -(∫ t in x..P.length, (d.fxx : ℝ → ℂ) t)

/-- Right-span rotation `f(x) = f_ℓ - ∫ₓ^ℓ f'(t) dt` on `[ℓ₀, ℓ]`. -/
noncomputable def fR (x : ℝ) : ℂ := d.fℓ - ∫ t in x..P.length, d.fxR t

theorem uxL_def (x : ℝ) : d.uxL x = d.c₁ + ∫ t in (0 : ℝ)..x, (d.uxx : ℝ → ℂ) t := by
  unfold uxL; rfl
theorem uL_def (x : ℝ) : d.uL x = ∫ t in (0 : ℝ)..x, d.uxL t := by
  unfold uL; rfl
theorem uxR_def (x : ℝ) : d.uxR x = d.c₂ - ∫ t in x..P.length, (d.uxx : ℝ → ℂ) t := by
  unfold uxR; rfl
theorem uR_def (x : ℝ) : d.uR x = -(∫ t in x..P.length, d.uxR t) := by
  unfold uR; rfl
theorem fxL_def (x : ℝ) : d.fxL x = ∫ t in (0 : ℝ)..x, (d.fxx : ℝ → ℂ) t := by
  unfold fxL; rfl
theorem fL_def (x : ℝ) : d.fL x = d.f₀ + ∫ t in (0 : ℝ)..x, d.fxL t := by
  unfold fL; rfl
theorem fxR_def (x : ℝ) : d.fxR x = -(∫ t in x..P.length, (d.fxx : ℝ → ℂ) t) := by
  unfold fxR; rfl
theorem fR_def (x : ℝ) : d.fR x = d.fℓ - ∫ t in x..P.length, d.fxR t := by
  unfold fR; rfl

lemma continuousOn_uxL : ContinuousOn d.uxL (Icc 0 P.length) := by
  have hint : IntegrableOn (fun x ↦ (d.uxx : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    have := isFiniteMeasure_beamMeasure P
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp d.uxx).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.add hprim

lemma continuousOn_uxR : ContinuousOn d.uxR (Icc 0 P.length) := by
  have hint : IntegrableOn (fun x ↦ (d.uxx : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    have := isFiniteMeasure_beamMeasure P
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp d.uxx).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.sub hprim

lemma continuousOn_fxL : ContinuousOn d.fxL (Icc 0 P.length) := by
  have hint : IntegrableOn (fun x ↦ (d.fxx : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    have := isFiniteMeasure_beamMeasure P
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp d.fxx).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le (le_of_lt P.length_pos)] at hprim

lemma continuousOn_fxR : ContinuousOn d.fxR (Icc 0 P.length) := by
  have hint : IntegrableOn (fun x ↦ (d.fxx : ℝ → ℂ) x) (uIcc 0 P.length) volume := by
    have := isFiniteMeasure_beamMeasure P
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact (Lp.memLp d.fxx).integrable one_le_two
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact hprim.neg

lemma continuousOn_uL : ContinuousOn d.uL (Icc 0 P.length) := by
  have hint : IntegrableOn d.uxL (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact d.continuousOn_uxL.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le (le_of_lt P.length_pos)] at hprim

lemma continuousOn_uR : ContinuousOn d.uR (Icc 0 P.length) := by
  have hint : IntegrableOn d.uxR (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact d.continuousOn_uxR.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact hprim.neg

lemma continuousOn_fL : ContinuousOn d.fL (Icc 0 P.length) := by
  have hint : IntegrableOn d.fxL (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact d.continuousOn_fxL.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.add hprim

lemma continuousOn_fR : ContinuousOn d.fR (Icc 0 P.length) := by
  have hint : IntegrableOn d.fxR (uIcc 0 P.length) volume := by
    rw [uIcc_of_le (le_of_lt P.length_pos)]
    exact d.continuousOn_fxR.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
  rw [uIcc_of_le (le_of_lt P.length_pos)] at hprim
  exact continuousOn_const.sub hprim

/-- Interface transmission conditions `(2.3)` at `x = \ell_0`. -/
def IsAdmissible : Prop :=
  d.uL P.shakerPos = d.uR P.shakerPos ∧
    d.fL P.shakerPos = d.fR P.shakerPos ∧
    d.fxL P.shakerPos = d.fxR P.shakerPos

/-- `L²([0, ℓ]; ℂ)` class of the reconstructed displacement `u`. -/
noncomputable def uLp : L2Beam P :=
  (memLp_piecewise_of_continuousOn
    (d.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _

/-- `L²([0, ℓ]; ℂ)` class of the reconstructed spatial slope `u'`. -/
noncomputable def uxLp : L2Beam P :=
  (memLp_piecewise_of_continuousOn
    (d.continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _

/-- `L²([0, ℓ]; ℂ)` class of the reconstructed rotation `f`. -/
noncomputable def fLp : L2Beam P :=
  (memLp_piecewise_of_continuousOn
    (d.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _

/-- `L²([0, ℓ]; ℂ)` class of the reconstructed flexural curvature `f'`. -/
noncomputable def fxLp : L2Beam P :=
  (memLp_piecewise_of_continuousOn
    (d.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _

theorem uLp_def :
    d.uLp =
      (memLp_piecewise_of_continuousOn
        (d.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
        (d.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _ := by
  unfold uLp; rfl

theorem fLp_def :
    d.fLp =
      (memLp_piecewise_of_continuousOn
        (d.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
        (d.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _ := by
  unfold fLp; rfl

theorem fxLp_def :
    d.fxLp =
      (memLp_piecewise_of_continuousOn
        (d.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
        (d.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))).toLp _ := by
  unfold fxLp; rfl

theorem isAdmissible_iff :
    d.IsAdmissible ↔
      d.uL P.shakerPos = d.uR P.shakerPos ∧
        d.fL P.shakerPos = d.fR P.shakerPos ∧
        d.fxL P.shakerPos = d.fxR P.shakerPos := by
  unfold IsAdmissible; rfl

theorem uLp_coeFn :
    (d.uLp : ℝ → ℂ) =ᵐ[beamMeasure P] fun x ↦ if x ≤ P.shakerPos then d.uL x else d.uR x := by
  unfold uLp; exact MemLp.coeFn_toLp _

theorem uxLp_coeFn :
    (d.uxLp : ℝ → ℂ) =ᵐ[beamMeasure P] fun x ↦ if x ≤ P.shakerPos then d.uxL x else d.uxR x := by
  unfold uxLp; exact MemLp.coeFn_toLp _

theorem fLp_coeFn :
    (d.fLp : ℝ → ℂ) =ᵐ[beamMeasure P] fun x ↦ if x ≤ P.shakerPos then d.fL x else d.fR x := by
  unfold fLp; exact MemLp.coeFn_toLp _

theorem fxLp_coeFn :
    (d.fxLp : ℝ → ℂ) =ᵐ[beamMeasure P] fun x ↦ if x ≤ P.shakerPos then d.fxL x else d.fxR x := by
  unfold fxLp; exact MemLp.coeFn_toLp _

theorem fxLp_eq_of_fxx_eq {d₁ d₂ : TimoshenkoDomainData P} (h : d₁.fxx = d₂.fxx) :
    d₁.fxLp = d₂.fxLp := by
  apply Lp.ext
  refine d₁.fxLp_coeFn.trans (.trans ?_ d₂.fxLp_coeFn.symm)
  rw [Filter.EventuallyEq, ae_beamMeasure_iff]
  exact Filter.Eventually.of_forall fun x _ ↦ by
    have hL : d₁.fxL x = d₂.fxL x := by simp only [fxL_def, h]
    have hR : d₁.fxR x = d₂.fxR x := by simp only [fxR_def, h]
    by_cases hle : x ≤ P.shakerPos <;> simp [hle, hL, hR]

theorem toLp_eq_uLp {f : ℝ → ℂ} (hf : MemLp f 2 (beamMeasure P))
    (hL : ∀ x ∈ Icc 0 P.shakerPos, f x = d.uL x)
    (hR : ∀ x ∈ Icc P.shakerPos P.length, f x = d.uR x) :
    hf.toLp f = d.uLp := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp hf).trans (.trans ?_ d.uLp_coeFn.symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp [hle, hL x ⟨hx.1, hle⟩]
  · simp [hle, hR x ⟨le_of_not_ge hle, hx.2⟩]

theorem toLp_eq_fLp {f : ℝ → ℂ} (hf : MemLp f 2 (beamMeasure P))
    (hL : ∀ x ∈ Icc 0 P.shakerPos, f x = d.fL x)
    (hR : ∀ x ∈ Icc P.shakerPos P.length, f x = d.fR x) :
    hf.toLp f = d.fLp := by
  apply Lp.ext
  refine (MemLp.coeFn_toLp hf).trans (.trans ?_ d.fLp_coeFn.symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  by_cases hle : x ≤ P.shakerPos
  · simp [hle, hL x ⟨hx.1, hle⟩]
  · simp [hle, hR x ⟨le_of_not_ge hle, hx.2⟩]

noncomputable instance instZeroTimoshenkoDomainData : Zero (TimoshenkoDomainData P) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

noncomputable instance instAddTimoshenkoDomainData : Add (TimoshenkoDomainData P) where
  add d₁ d₂ :=
    ⟨d₁.uxx + d₂.uxx, d₁.fxx + d₂.fxx, d₁.c₁ + d₂.c₁, d₁.c₂ + d₂.c₂, d₁.f₀ + d₂.f₀,
      d₁.fℓ + d₂.fℓ⟩

noncomputable instance instNegTimoshenkoDomainData : Neg (TimoshenkoDomainData P) where
  neg d := ⟨-d.uxx, -d.fxx, -d.c₁, -d.c₂, -d.f₀, -d.fℓ⟩

noncomputable instance instSubTimoshenkoDomainData : Sub (TimoshenkoDomainData P) where
  sub d₁ d₂ :=
    ⟨d₁.uxx - d₂.uxx, d₁.fxx - d₂.fxx, d₁.c₁ - d₂.c₁, d₁.c₂ - d₂.c₂, d₁.f₀ - d₂.f₀,
      d₁.fℓ - d₂.fℓ⟩

noncomputable instance instSMulTimoshenkoDomainData : SMul ℂ (TimoshenkoDomainData P) where
  smul c d := ⟨c • d.uxx, c • d.fxx, c * d.c₁, c * d.c₂, c * d.f₀, c * d.fℓ⟩

lemma intervalIntegral_beam_add (u₁ u₂ : L2Beam P) {a b : ℝ}
    (ha : a ∈ Icc 0 P.length) (hb : b ∈ Icc 0 P.length) :
    ∫ t in a..b, ((u₁ + u₂ : L2Beam P) : ℝ → ℂ) t =
      (∫ t in a..b, (u₁ : ℝ → ℂ) t) + ∫ t in a..b, (u₂ : ℝ → ℂ) t := by
  have hae : (fun t ↦ ((u₁ + u₂ : L2Beam P) : ℝ → ℂ) t) =ᵐ[beamMeasure P]
      (fun t ↦ (u₁ : ℝ → ℂ) t + (u₂ : ℝ → ℂ) t) := Lp.coeFn_add u₁ u₂
  have hsub : volume.restrict (uIoc a b) ≤ beamMeasure P := by
    dsimp only [beamMeasure]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl
  rw [intervalIntegral.integral_congr_ae_restrict (ae_mono_le hsub hae)]
  exact intervalIntegral.integral_add
    (intervalIntegrable_beam u₁ ha hb) (intervalIntegrable_beam u₂ ha hb)

lemma intervalIntegral_beam_smul (c : ℂ) (u : L2Beam P) {a b : ℝ}
    (ha : a ∈ Icc 0 P.length) (hb : b ∈ Icc 0 P.length) :
    ∫ t in a..b, ((c • u : L2Beam P) : ℝ → ℂ) t = c * ∫ t in a..b, (u : ℝ → ℂ) t := by
  have hae : (fun t ↦ ((c • u : L2Beam P) : ℝ → ℂ) t) =ᵐ[beamMeasure P]
      (fun t ↦ c * (u : ℝ → ℂ) t) := Lp.coeFn_smul c u
  have hsub : volume.restrict (uIoc a b) ≤ beamMeasure P := by
    dsimp only [beamMeasure]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl
  rw [intervalIntegral.integral_congr_ae_restrict (ae_mono_le hsub hae)]
  exact intervalIntegral.integral_const_mul c _

lemma intervalIntegral_beam_zero {a b : ℝ}
    (ha : a ∈ Icc 0 P.length) (hb : b ∈ Icc 0 P.length) :
    ∫ t in a..b, ((0 : L2Beam P) : ℝ → ℂ) t = 0 := by
  have hae : (fun t ↦ ((0 : L2Beam P) : ℝ → ℂ) t) =ᵐ[beamMeasure P] 0 := Lp.coeFn_zero _ _ _
  have hsub : volume.restrict (uIoc a b) ≤ beamMeasure P := by
    dsimp only [beamMeasure]
    exact Measure.restrict_mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) le_rfl
  rw [intervalIntegral.integral_congr_ae_restrict (ae_mono_le hsub hae)]
  simp

lemma zero_mem_beam : (0 : ℝ) ∈ Icc 0 P.length := ⟨le_rfl, le_of_lt P.length_pos⟩
lemma length_mem_beam : P.length ∈ Icc 0 P.length := ⟨le_of_lt P.length_pos, le_rfl⟩
lemma shaker_mem_beam : P.shakerPos ∈ Icc 0 P.length :=
  ⟨le_of_lt P.shakerPos_pos, le_of_lt P.shakerPos_lt_length⟩

private lemma uxL_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).uxL x = 0 := by
  change (0 : ℂ) + ∫ t in (0 : ℝ)..x, ((0 : L2Beam P) : ℝ → ℂ) t = 0
  rw [intervalIntegral_beam_zero zero_mem_beam hx, add_zero]

lemma uL_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).uL x = 0 := by
  change ∫ t in (0 : ℝ)..x, (0 : TimoshenkoDomainData P).uxL t = 0
  rw [intervalIntegral.integral_congr
    (fun t ht ↦ uxL_zero (uIcc_subset_Icc zero_mem_beam hx ht))]
  simp

private lemma uxR_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).uxR x = 0 := by
  change (0 : ℂ) - ∫ t in x..P.length, ((0 : L2Beam P) : ℝ → ℂ) t = 0
  rw [intervalIntegral_beam_zero hx length_mem_beam, sub_zero]

private lemma uR_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).uR x = 0 := by
  change -(∫ t in x..P.length, (0 : TimoshenkoDomainData P).uxR t) = 0
  rw [intervalIntegral.integral_congr
    (fun t ht ↦ uxR_zero (uIcc_subset_Icc hx length_mem_beam ht))]
  simp

private lemma fxL_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).fxL x = 0 := by
  change ∫ t in (0 : ℝ)..x, ((0 : L2Beam P) : ℝ → ℂ) t = 0
  exact intervalIntegral_beam_zero zero_mem_beam hx

private lemma fL_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).fL x = 0 := by
  change (0 : ℂ) + ∫ t in (0 : ℝ)..x, (0 : TimoshenkoDomainData P).fxL t = 0
  rw [intervalIntegral.integral_congr
    (fun t ht ↦ fxL_zero (uIcc_subset_Icc zero_mem_beam hx ht))]
  simp

private lemma fxR_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).fxR x = 0 := by
  change -(∫ t in x..P.length, ((0 : L2Beam P) : ℝ → ℂ) t) = 0
  rw [intervalIntegral_beam_zero hx length_mem_beam, neg_zero]

private lemma fR_zero {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (0 : TimoshenkoDomainData P).fR x = 0 := by
  change (0 : ℂ) - ∫ t in x..P.length, (0 : TimoshenkoDomainData P).fxR t = 0
  rw [intervalIntegral.integral_congr
    (fun t ht ↦ fxR_zero (uIcc_subset_Icc hx length_mem_beam ht))]
  simp

lemma uxL_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).uxL x = d₁.uxL x + d₂.uxL x := by
  change (d₁.c₁ + d₂.c₁) + ∫ t in (0 : ℝ)..x, ((d₁.uxx + d₂.uxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_add d₁.uxx d₂.uxx zero_mem_beam hx]; simp [uxL]; ring

lemma uxR_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).uxR x = d₁.uxR x + d₂.uxR x := by
  change (d₁.c₂ + d₂.c₂) - ∫ t in x..P.length, ((d₁.uxx + d₂.uxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_add d₁.uxx d₂.uxx hx length_mem_beam]; simp [uxR]; ring

lemma fxL_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).fxL x = d₁.fxL x + d₂.fxL x := by
  change ∫ t in (0 : ℝ)..x, ((d₁.fxx + d₂.fxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_add d₁.fxx d₂.fxx zero_mem_beam hx]; rfl

lemma fxR_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).fxR x = d₁.fxR x + d₂.fxR x := by
  change -(∫ t in x..P.length, ((d₁.fxx + d₂.fxx : L2Beam P) : ℝ → ℂ) t) = _
  rw [intervalIntegral_beam_add d₁.fxx d₂.fxx hx length_mem_beam]; simp [fxR]; ring

lemma uL_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).uL x = d₁.uL x + d₂.uL x := by
  simp only [uL]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    uxL_add d₁ d₂ (uIcc_subset_Icc zero_mem_beam hx ht))]
  exact intervalIntegral.integral_add
    ((d₁.continuousOn_uxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((d₂.continuousOn_uxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)

lemma uR_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).uR x = d₁.uR x + d₂.uR x := by
  simp only [uR]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    uxR_add d₁ d₂ (uIcc_subset_Icc hx length_mem_beam ht))]
  rw [intervalIntegral.integral_add
    ((d₁.continuousOn_uxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    ((d₂.continuousOn_uxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
  ring

lemma fL_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).fL x = d₁.fL x + d₂.fL x := by
  change (d₁.f₀ + d₂.f₀) + ∫ t in (0 : ℝ)..x, (d₁ + d₂).fxL t = _
  rw [intervalIntegral.integral_congr (fun t ht ↦
    fxL_add d₁ d₂ (uIcc_subset_Icc zero_mem_beam hx ht))]
  rw [intervalIntegral.integral_add
    ((d₁.continuousOn_fxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    ((d₂.continuousOn_fxL.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)]
  simp [fL]; ring

lemma fR_add (d₁ d₂ : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (d₁ + d₂).fR x = d₁.fR x + d₂.fR x := by
  change (d₁.fℓ + d₂.fℓ) - ∫ t in x..P.length, (d₁ + d₂).fxR t = _
  rw [intervalIntegral.integral_congr (fun t ht ↦
    fxR_add d₁ d₂ (uIcc_subset_Icc hx length_mem_beam ht))]
  rw [intervalIntegral.integral_add
    ((d₁.continuousOn_fxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)
    ((d₂.continuousOn_fxR.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2)]
  simp [fR]; ring

lemma uxL_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).uxL x = c * d.uxL x := by
  change c * d.c₁ + ∫ t in (0 : ℝ)..x, ((c • d.uxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_smul c d.uxx zero_mem_beam hx]; simp [uxL]; ring

lemma uxR_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).uxR x = c * d.uxR x := by
  change c * d.c₂ - ∫ t in x..P.length, ((c • d.uxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_smul c d.uxx hx length_mem_beam]; simp [uxR]; ring

lemma fxL_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).fxL x = c * d.fxL x := by
  change ∫ t in (0 : ℝ)..x, ((c • d.fxx : L2Beam P) : ℝ → ℂ) t = _
  rw [intervalIntegral_beam_smul c d.fxx zero_mem_beam hx]; rfl

lemma fxR_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).fxR x = c * d.fxR x := by
  change -(∫ t in x..P.length, ((c • d.fxx : L2Beam P) : ℝ → ℂ) t) = _
  rw [intervalIntegral_beam_smul c d.fxx hx length_mem_beam]; simp [fxR]

lemma uL_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).uL x = c * d.uL x := by
  simp only [uL]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    uxL_smul c d (uIcc_subset_Icc zero_mem_beam hx ht)), intervalIntegral.integral_const_mul c]

lemma uR_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).uR x = c * d.uR x := by
  simp only [uR]
  rw [intervalIntegral.integral_congr (fun t ht ↦
    uxR_smul c d (uIcc_subset_Icc hx length_mem_beam ht)), intervalIntegral.integral_const_mul c]
  ring

lemma fL_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).fL x = c * d.fL x := by
  change c * d.f₀ + ∫ t in (0 : ℝ)..x, (c • d).fxL t = _
  rw [intervalIntegral.integral_congr (fun t ht ↦
    fxL_smul c d (uIcc_subset_Icc zero_mem_beam hx ht)), intervalIntegral.integral_const_mul c]
  simp [fL]; ring

lemma fR_smul (c : ℂ) (d : TimoshenkoDomainData P) {x : ℝ} (hx : x ∈ Icc 0 P.length) :
    (c • d).fR x = c * d.fR x := by
  change c * d.fℓ - ∫ t in x..P.length, (c • d).fxR t = _
  rw [intervalIntegral.integral_congr (fun t ht ↦
    fxR_smul c d (uIcc_subset_Icc hx length_mem_beam ht)), intervalIntegral.integral_const_mul c]
  simp [fR]; ring

lemma piecewise_toLp_add {hL₁ hR₁ hL₂ hR₂ hL₁₂ hR₁₂ : ℝ → ℂ}
    (hcL₁ : ContinuousOn hL₁ (Icc 0 P.shakerPos))
    (hcR₁ : ContinuousOn hR₁ (Icc P.shakerPos P.length))
    (hcL₂ : ContinuousOn hL₂ (Icc 0 P.shakerPos))
    (hcR₂ : ContinuousOn hR₂ (Icc P.shakerPos P.length))
    (hcL₁₂ : ContinuousOn hL₁₂ (Icc 0 P.shakerPos))
    (hcR₁₂ : ContinuousOn hR₁₂ (Icc P.shakerPos P.length))
    (hL : ∀ x ∈ Icc 0 P.length, hL₁₂ x = hL₁ x + hL₂ x)
    (hR : ∀ x ∈ Icc 0 P.length, hR₁₂ x = hR₁ x + hR₂ x) :
    (memLp_piecewise_of_continuousOn hcL₁₂ hcR₁₂).toLp _ =
      (memLp_piecewise_of_continuousOn hcL₁ hcR₁).toLp _ +
        (memLp_piecewise_of_continuousOn hcL₂ hcR₂).toLp _ := by
  apply Lp.ext
  have hae12 := MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn hcL₁₂ hcR₁₂)
  have hae1 := MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn hcL₁ hcR₁)
  have hae2 := MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn hcL₂ hcR₂)
  have hadd := Lp.coeFn_add
    ((memLp_piecewise_of_continuousOn hcL₁ hcR₁).toLp _)
    ((memLp_piecewise_of_continuousOn hcL₂ hcR₂).toLp _)
  refine hae12.trans (.trans ?_ hadd.symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae1 hae2 ⊢
  filter_upwards [hae1, hae2] with x hx1 hx2 hx
  rw [Pi.add_apply, hx1 hx, hx2 hx]
  by_cases hle : x ≤ P.shakerPos <;> simp [hle, hL x hx, hR x hx]

lemma piecewise_toLp_smul (c : ℂ) {hL hR hcL hcR : ℝ → ℂ}
    (hcontL : ContinuousOn hL (Icc 0 P.shakerPos))
    (hcontR : ContinuousOn hR (Icc P.shakerPos P.length))
    (hcontcL : ContinuousOn hcL (Icc 0 P.shakerPos))
    (hcontcR : ContinuousOn hcR (Icc P.shakerPos P.length))
    (hL_eq : ∀ x ∈ Icc 0 P.length, hcL x = c * hL x)
    (hR_eq : ∀ x ∈ Icc 0 P.length, hcR x = c * hR x) :
    (memLp_piecewise_of_continuousOn hcontcL hcontcR).toLp _ =
      c • (memLp_piecewise_of_continuousOn hcontL hcontR).toLp _ := by
  apply Lp.ext
  have haec := MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn hcontcL hcontcR)
  have hae := MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn hcontL hcontR)
  have hsm := Lp.coeFn_smul c ((memLp_piecewise_of_continuousOn hcontL hcontR).toLp _)
  refine haec.trans (.trans ?_ hsm.symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae] with x hx1 hx
  rw [Pi.smul_apply, smul_eq_mul, hx1 hx]
  by_cases hle : x ≤ P.shakerPos <;> simp [hle, hL_eq x hx, hR_eq x hx]

lemma uLp_zero : (0 : TimoshenkoDomainData P).uLp = 0 := by
  unfold uLp; apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans (.trans ?_ (Lp.coeFn_zero ℂ 2 (beamMeasure P)).symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Icc (a := (0 : ℝ)))]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    by_cases hle : x ≤ P.shakerPos <;> simp [hle, uL_zero hx, uR_zero hx]

lemma fLp_zero : (0 : TimoshenkoDomainData P).fLp = 0 := by
  unfold fLp; apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans (.trans ?_ (Lp.coeFn_zero ℂ 2 (beamMeasure P)).symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Icc (a := (0 : ℝ)))]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    by_cases hle : x ≤ P.shakerPos <;> simp [hle, fL_zero hx, fR_zero hx]

lemma fxLp_zero : (0 : TimoshenkoDomainData P).fxLp = 0 := by
  unfold fxLp; apply Lp.ext
  refine (MemLp.coeFn_toLp _).trans (.trans ?_ (Lp.coeFn_zero ℂ 2 (beamMeasure P)).symm)
  dsimp only [beamMeasure]
  simp only [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Icc (a := (0 : ℝ)))]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    by_cases hle : x ≤ P.shakerPos <;> simp [hle, fxL_zero hx, fxR_zero hx]

lemma uLp_add (d₁ d₂ : TimoshenkoDomainData P) : (d₁ + d₂).uLp = d₁.uLp + d₂.uLp := by
  unfold uLp
  exact piecewise_toLp_add
    (d₁.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₁.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (d₂.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₂.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((d₁ + d₂).continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((d₁ + d₂).continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ uL_add d₁ d₂ hx) (fun _ hx ↦ uR_add d₁ d₂ hx)

lemma uxLp_add (d₁ d₂ : TimoshenkoDomainData P) : (d₁ + d₂).uxLp = d₁.uxLp + d₂.uxLp := by
  unfold uxLp
  exact piecewise_toLp_add
    (d₁.continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₁.continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (d₂.continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₂.continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((d₁ + d₂).continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((d₁ + d₂).continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ uxL_add d₁ d₂ hx) (fun _ hx ↦ uxR_add d₁ d₂ hx)

lemma fLp_add (d₁ d₂ : TimoshenkoDomainData P) : (d₁ + d₂).fLp = d₁.fLp + d₂.fLp := by
  unfold fLp
  exact piecewise_toLp_add
    (d₁.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₁.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (d₂.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₂.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((d₁ + d₂).continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((d₁ + d₂).continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ fL_add d₁ d₂ hx) (fun _ hx ↦ fR_add d₁ d₂ hx)

lemma fxLp_add (d₁ d₂ : TimoshenkoDomainData P) : (d₁ + d₂).fxLp = d₁.fxLp + d₂.fxLp := by
  unfold fxLp
  exact piecewise_toLp_add
    (d₁.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₁.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (d₂.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d₂.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((d₁ + d₂).continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((d₁ + d₂).continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ fxL_add d₁ d₂ hx) (fun _ hx ↦ fxR_add d₁ d₂ hx)

lemma uLp_smul (c : ℂ) (d : TimoshenkoDomainData P) : (c • d).uLp = c • d.uLp := by
  unfold uLp
  exact piecewise_toLp_smul c
    (d.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((c • d).continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((c • d).continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ uL_smul c d hx) (fun _ hx ↦ uR_smul c d hx)

lemma uxLp_smul (c : ℂ) (d : TimoshenkoDomainData P) : (c • d).uxLp = c • d.uxLp := by
  unfold uxLp
  exact piecewise_toLp_smul c
    (d.continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((c • d).continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((c • d).continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ uxL_smul c d hx) (fun _ hx ↦ uxR_smul c d hx)

lemma fLp_smul (c : ℂ) (d : TimoshenkoDomainData P) : (c • d).fLp = c • d.fLp := by
  unfold fLp
  exact piecewise_toLp_smul c
    (d.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((c • d).continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((c • d).continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ fL_smul c d hx) (fun _ hx ↦ fR_smul c d hx)

lemma fxLp_smul (c : ℂ) (d : TimoshenkoDomainData P) : (c • d).fxLp = c • d.fxLp := by
  unfold fxLp
  exact piecewise_toLp_smul c
    (d.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    ((c • d).continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    ((c • d).continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun _ hx ↦ fxL_smul c d hx) (fun _ hx ↦ fxR_smul c d hx)

private lemma isAdmissible_zero : (0 : TimoshenkoDomainData P).IsAdmissible := by
  simp [IsAdmissible, uL_zero shaker_mem_beam, uR_zero shaker_mem_beam,
    fL_zero shaker_mem_beam, fR_zero shaker_mem_beam,
    fxL_zero shaker_mem_beam, fxR_zero shaker_mem_beam]

lemma isAdmissible_add {d₁ d₂ : TimoshenkoDomainData P}
    (h₁ : d₁.IsAdmissible) (h₂ : d₂.IsAdmissible) : (d₁ + d₂).IsAdmissible := by
  refine ⟨?_, ?_, ?_⟩
  · rw [uL_add d₁ d₂ shaker_mem_beam, uR_add d₁ d₂ shaker_mem_beam, h₁.1, h₂.1]
  · rw [fL_add d₁ d₂ shaker_mem_beam, fR_add d₁ d₂ shaker_mem_beam, h₁.2.1, h₂.2.1]
  · rw [fxL_add d₁ d₂ shaker_mem_beam, fxR_add d₁ d₂ shaker_mem_beam, h₁.2.2, h₂.2.2]

lemma isAdmissible_smul (c : ℂ) {d : TimoshenkoDomainData P}
    (h : d.IsAdmissible) : (c • d).IsAdmissible := by
  refine ⟨?_, ?_, ?_⟩
  · rw [uL_smul c d shaker_mem_beam, uR_smul c d shaker_mem_beam, h.1]
  · rw [fL_smul c d shaker_mem_beam, fR_smul c d shaker_mem_beam, h.2.1]
  · rw [fxL_smul c d shaker_mem_beam, fxR_smul c d shaker_mem_beam, h.2.2]

lemma eq_zero_of_integral_right_eq_zero {g : ℝ → ℂ} {a b : ℝ} (_hab : a < b)
    (hint : IntervalIntegrable g volume a b)
    (hzero : ∀ x ∈ Icc a b, ∫ t in a..x, g t = 0) :
    g =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hae := hint.ae_hasDerivAt_integral
  have hIoo : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      HasDerivAt (fun y ↦ ∫ t in a..y, g t) (g x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine hae.mono fun x hx hx_mem ↦
      hx (Icc_subset_uIcc (Ioo_subset_Icc_self hx_mem)) a left_mem_uIcc
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  rw [ae_restrict_iff' measurableSet_Ioo] at hIoo
  refine hIoo.mono fun x hx hx_mem ↦ ?_
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℂ)) 0 x := hasDerivAt_const x 0
  have hev : (fun y ↦ ∫ t in a..y, g t) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact hzero y (Ioo_subset_Icc_self hy)
  exact ((hx hx_mem).congr_of_eventuallyEq hev.symm).unique hd0

private lemma eq_zero_of_integral_left_eq_zero {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hint : IntervalIntegrable g volume a b)
    (hzero : ∀ x ∈ Icc a b, ∫ t in x..b, g t = 0) :
    g =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hright : ∀ x ∈ Icc a b, ∫ t in a..x, g t = 0 := by
    intro x hx
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx)))
      (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) right_mem_uIcc))
    rw [hzero x hx, add_zero] at hsplit
    rw [hsplit, hzero a (left_mem_Icc.mpr (le_of_lt hab))]
  exact eq_zero_of_integral_right_eq_zero hab hint hright

private lemma eqOn_zero_of_integral_right {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b))
    (hzero : ∀ x ∈ Icc a b, ∫ t in a..x, g t = 0) :
    EqOn g 0 (Icc a b) := by
  have hae0 := eq_zero_of_integral_right_eq_zero hab
    (hcont.intervalIntegrable_of_Icc (le_of_lt hab)) hzero
  have hIoo : EqOn g 0 (Ioo a b) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae0 (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  exact eqOn_Icc_of_eqOn_Ioo hab hcont continuousOn_const hIoo

private lemma eqOn_zero_of_integral_left {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b))
    (hzero : ∀ x ∈ Icc a b, ∫ t in x..b, g t = 0) :
    EqOn g 0 (Icc a b) := by
  have hae0 := eq_zero_of_integral_left_eq_zero hab
    (hcont.intervalIntegrable_of_Icc (le_of_lt hab)) hzero
  have hIoo : EqOn g 0 (Ioo a b) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae0 (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  exact eqOn_Icc_of_eqOn_Ioo hab hcont continuousOn_const hIoo

private lemma eq_zero_of_lp_eq_zero (hu : d.uLp = 0) (hf : d.fLp = 0) :
    d.uxx = 0 ∧ d.fxx = 0 ∧ d.c₁ = 0 ∧ d.c₂ = 0 ∧ d.f₀ = 0 ∧ d.fℓ = 0 := by
  have hu_ae : (fun x ↦ if x ≤ P.shakerPos then d.uL x else d.uR x) =ᵐ[beamMeasure P]
      (fun x ↦ if x ≤ P.shakerPos then (0 : ℂ) else 0) := by
    have h1 := (MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn
      (d.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
      (d.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos))))).symm
    have h2 : ((d.uLp : L2Beam P) : ℝ → ℂ) =ᵐ[beamMeasure P] 0 := by
      rw [hu]; exact Lp.coeFn_zero _ _ _
    unfold uLp at h2
    refine (h1.trans h2).mono fun x hx ↦ ?_
    simp only [ite_self] at hx ⊢; exact hx
  have hf_ae : (fun x ↦ if x ≤ P.shakerPos then d.fL x else d.fR x) =ᵐ[beamMeasure P]
      (fun x ↦ if x ≤ P.shakerPos then (0 : ℂ) else 0) := by
    have h1 := (MemLp.coeFn_toLp (memLp_piecewise_of_continuousOn
      (d.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
      (d.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos))))).symm
    have h2 : ((d.fLp : L2Beam P) : ℝ → ℂ) =ᵐ[beamMeasure P] 0 := by
      rw [hf]; exact Lp.coeFn_zero _ _ _
    unfold fLp at h2
    refine (h1.trans h2).mono fun x hx ↦ ?_
    simp only [ite_self] at hx ⊢; exact hx
  obtain ⟨huL_zero, huR_zero⟩ := piecewise_eqOn_of_ae_eq
    (d.continuousOn_uL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_uR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    continuousOn_const continuousOn_const hu_ae
  obtain ⟨hfL_zero, hfR_zero⟩ := piecewise_eqOn_of_ae_eq
    (d.continuousOn_fL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (d.continuousOn_fR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    continuousOn_const continuousOn_const hf_ae
  have hf0 : d.f₀ = 0 := by simpa [fL] using hfL_zero ⟨le_rfl, le_of_lt P.shakerPos_pos⟩
  have hfl : d.fℓ = 0 := by simpa [fR] using hfR_zero ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩
  have huxL_zero := eqOn_zero_of_integral_right P.shakerPos_pos
    (d.continuousOn_uxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (fun x hx ↦ huL_zero hx)
  have huxR_zero := eqOn_zero_of_integral_left P.shakerPos_lt_length
    (d.continuousOn_uxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun x hx ↦ by simpa [uR] using neg_eq_zero.mp (huR_zero hx))
  have hfxL_zero := eqOn_zero_of_integral_right P.shakerPos_pos
    (d.continuousOn_fxL.mono (Icc_subset_Icc_right (le_of_lt P.shakerPos_lt_length)))
    (fun x hx ↦ by simpa [fL, hf0] using hfL_zero hx)
  have hfxR_zero := eqOn_zero_of_integral_left P.shakerPos_lt_length
    (d.continuousOn_fxR.mono (Icc_subset_Icc_left (le_of_lt P.shakerPos_pos)))
    (fun x hx ↦ by
      have := hfR_zero hx; simp only [fR, hfl, zero_sub, neg_eq_zero] at this; exact this)
  have hc1 : d.c₁ = 0 := by simpa [uxL] using huxL_zero ⟨le_rfl, le_of_lt P.shakerPos_pos⟩
  have hc2 : d.c₂ = 0 := by simpa [uxR] using huxR_zero ⟨le_of_lt P.shakerPos_lt_length, le_rfl⟩
  have huxxL : (d.uxx : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 P.shakerPos)] 0 :=
    eq_zero_of_integral_right_eq_zero P.shakerPos_pos
      (intervalIntegrable_beam d.uxx zero_mem_beam shaker_mem_beam)
      (fun x hx ↦ by simpa [uxL, hc1] using huxL_zero hx)
  have huxxR : (d.uxx : ℝ → ℂ) =ᵐ[volume.restrict (Ioo P.shakerPos P.length)] 0 :=
    eq_zero_of_integral_left_eq_zero P.shakerPos_lt_length
      (intervalIntegrable_beam d.uxx shaker_mem_beam length_mem_beam)
      (fun x hx ↦ by
        have := huxR_zero hx; simp only [uxR, hc2, zero_sub] at this; exact neg_eq_zero.mp this)
  have hfxxL : (d.fxx : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 P.shakerPos)] 0 :=
    eq_zero_of_integral_right_eq_zero P.shakerPos_pos
      (intervalIntegrable_beam d.fxx zero_mem_beam shaker_mem_beam) (fun x hx ↦ hfxL_zero hx)
  have hfxxR : (d.fxx : ℝ → ℂ) =ᵐ[volume.restrict (Ioo P.shakerPos P.length)] 0 :=
    eq_zero_of_integral_left_eq_zero P.shakerPos_lt_length
      (intervalIntegrable_beam d.fxx shaker_mem_beam length_mem_beam)
      (fun x hx ↦ by simpa [fxR] using neg_eq_zero.mp (hfxR_zero hx))
  have combine_ae {g : L2Beam P}
      (hL : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 P.shakerPos)] 0)
      (hR : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo P.shakerPos P.length)] 0) : g = 0 := by
    apply Lp.ext
    have hsplit : (g : ℝ → ℂ) =ᵐ[beamMeasure P] 0 := by
      dsimp only [beamMeasure]
      simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hL hR
      have hn0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
      have hnl0 : ∀ᵐ t ∂volume, t ≠ P.shakerPos := by simp [ae_iff]
      have hnl : ∀ᵐ t ∂volume, t ≠ P.length := by simp [ae_iff]
      filter_upwards [hL, hR, hn0, hnl0, hnl] with t htL htR hne0 hnel0 hnel ht
      rcases lt_or_gt_of_ne hnel0 with hlt | hgt
      · exact htL ⟨lt_of_le_of_ne ht.1 hne0.symm, hlt⟩
      · exact htR ⟨hgt, lt_of_le_of_ne ht.2 hnel⟩
    exact hsplit.trans (Lp.coeFn_zero _ _ _).symm
  exact ⟨combine_ae huxxL huxxR, combine_ae hfxxL hfxxR, hc1, hc2, hf0, hfl⟩

lemma eq_of_lp_eq {d₁ d₂ : TimoshenkoDomainData P}
    (hu : d₁.uLp = d₂.uLp) (hf : d₁.fLp = d₂.fLp) : d₁ = d₂ := by
  have heq : ∀ a b : TimoshenkoDomainData P,
      a = ⟨a.uxx - b.uxx, a.fxx - b.fxx, a.c₁ - b.c₁, a.c₂ - b.c₂,
        a.f₀ - b.f₀, a.fℓ - b.fℓ⟩ + b := by
    rintro ⟨u₁, f₁, c₁₁, c₂₁, f₀₁, fℓ₁⟩ ⟨u₂, f₂, c₁₂, c₂₂, f₀₂, fℓ₂⟩
    change TimoshenkoDomainData.mk u₁ f₁ c₁₁ c₂₁ f₀₁ fℓ₁ =
      TimoshenkoDomainData.mk ((u₁ - u₂) + u₂) ((f₁ - f₂) + f₂) ((c₁₁ - c₁₂) + c₁₂)
        ((c₂₁ - c₂₂) + c₂₂) ((f₀₁ - f₀₂) + f₀₂) ((fℓ₁ - fℓ₂) + fℓ₂)
    rw [sub_add_cancel, sub_add_cancel, sub_add_cancel, sub_add_cancel, sub_add_cancel,
      sub_add_cancel]
  have hsub : d₁ = (d₁ - d₂) + d₂ := heq d₁ d₂
  have hu0 : (d₁ - d₂).uLp = 0 := by
    have hu' : (d₁ - d₂).uLp + d₂.uLp = d₂.uLp := by
      rw [← uLp_add, ← hsub]; exact hu
    exact add_eq_right.mp hu'
  have hf0 : (d₁ - d₂).fLp = 0 := by
    have hf' : (d₁ - d₂).fLp + d₂.fLp = d₂.fLp := by
      rw [← fLp_add, ← hsub]; exact hf
    exact add_eq_right.mp hf'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := eq_zero_of_lp_eq_zero (d₁ - d₂) hu0 hf0
  cases d₁; cases d₂
  simp only [HSub.hSub, Sub.sub] at h1 h2 h3 h4 h5 h6
  simp [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3,
    sub_eq_zero.mp h4, sub_eq_zero.mp h5, sub_eq_zero.mp h6]

/-- Action of the second-order Timoshenko differential operator `\mathrm{A}` on a state vector
`ξ` with domain data `d`. -/
noncomputable def applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    TimoshenkoStateSpace P :=
  mkState
    (stateV ξ)
    (((P.shearStiffness : ℂ) / P.linearDensity) • (d.uxx - d.fxLp))
    (stateG ξ)
    (((P.bendingStiffness : ℂ) / P.rotaryInertia) • d.fxx +
      ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d.uxLp - d.fLp))
    (stateQ ξ)
    (-((P.springStiffness : ℂ) / P.shakerMass) * stateP ξ -
      ((P.dampingCoeff : ℂ) / P.shakerMass) * stateQ ξ -
      ((P.shearStiffness : ℂ) / P.shakerMass) * (d.uxL P.shakerPos - d.uxR P.shakerPos))

@[simp] theorem stateU_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateU (applyWithData ξ d) = stateV ξ :=
  (by unfold applyWithData; simp : stateU (applyWithData ξ d) = _)
@[simp] theorem stateV_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateV (applyWithData ξ d) =
      ((P.shearStiffness : ℂ) / P.linearDensity) • (d.uxx - d.fxLp) :=
  (by unfold applyWithData; simp : stateV (applyWithData ξ d) = _)
@[simp] theorem stateF_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateF (applyWithData ξ d) = stateG ξ :=
  (by unfold applyWithData; simp : stateF (applyWithData ξ d) = _)
@[simp] theorem stateG_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateG (applyWithData ξ d) =
      ((P.bendingStiffness : ℂ) / P.rotaryInertia) • d.fxx +
        ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d.uxLp - d.fLp) :=
  (by unfold applyWithData; simp : stateG (applyWithData ξ d) = _)
@[simp] theorem stateP_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateP (applyWithData ξ d) = stateQ ξ :=
  (by unfold applyWithData; simp : stateP (applyWithData ξ d) = _)
@[simp] theorem stateQ_applyWithData (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P) :
    stateQ (applyWithData ξ d) =
      -((P.springStiffness : ℂ) / P.shakerMass) * stateP ξ -
        ((P.dampingCoeff : ℂ) / P.shakerMass) * stateQ ξ -
        ((P.shearStiffness : ℂ) / P.shakerMass) * (d.uxL P.shakerPos - d.uxR P.shakerPos) :=
  (by unfold applyWithData; simp : stateQ (applyWithData ξ d) = _)

end TimoshenkoDomainData

/-- Domain submodule `D(\mathrm{A}) \subset \mathcal{H}` of the unbounded Timoshenko
operator (`Preprint.tex:203`), incorporating boundary conditions `(2.2)` and interface
transmission conditions `(2.3)` together with `p = u(\ell_0)`. -/
noncomputable def timoshenkoOperatorDomain (P : TimoshenkoBeamParams) :
    Submodule ℂ (TimoshenkoStateSpace P) where
  carrier := {ξ | ∃ d : TimoshenkoDomainData P, d.IsAdmissible ∧
    stateU ξ = d.uLp ∧ stateF ξ = d.fLp ∧ stateP ξ = d.uL P.shakerPos}
  zero_mem' := ⟨0, TimoshenkoDomainData.isAdmissible_zero,
    TimoshenkoDomainData.uLp_zero.symm, TimoshenkoDomainData.fLp_zero.symm,
    (TimoshenkoDomainData.uL_zero TimoshenkoDomainData.shaker_mem_beam).symm⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨d₁, h1, hu1, hf1, hp1⟩ ⟨d₂, h2, hu2, hf2, hp2⟩
    refine ⟨d₁ + d₂, TimoshenkoDomainData.isAdmissible_add h1 h2, ?_, ?_, ?_⟩
    · rw [stateU_add, hu1, hu2, TimoshenkoDomainData.uLp_add]
    · rw [stateF_add, hf1, hf2, TimoshenkoDomainData.fLp_add]
    · rw [stateP_add, hp1, hp2, TimoshenkoDomainData.uL_add d₁ d₂
        TimoshenkoDomainData.shaker_mem_beam]
  smul_mem' := by
    rintro c ξ ⟨d, h, hu, hf, hp⟩
    refine ⟨c • d, TimoshenkoDomainData.isAdmissible_smul c h, ?_, ?_, ?_⟩
    · rw [stateU_smul, hu, TimoshenkoDomainData.uLp_smul]
    · rw [stateF_smul, hf, TimoshenkoDomainData.fLp_smul]
    · rw [stateP_smul, hp, TimoshenkoDomainData.uL_smul c d TimoshenkoDomainData.shaker_mem_beam]

theorem mem_timoshenkoOperatorDomain_iff {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ξ ∈ timoshenkoOperatorDomain P ↔ ∃ d : TimoshenkoDomainData P, d.IsAdmissible ∧
      stateU ξ = d.uLp ∧ stateF ξ = d.fLp ∧ stateP ξ = d.uL P.shakerPos := by
  unfold timoshenkoOperatorDomain
  rfl

/-- Unbounded second-order differential operator
`\mathrm{A} : \mathcal{H} \to_{\mathbb{C}}. \mathcal{H}` (`LinearPMap`) representing the
Timoshenko beam-shaker PDE system `(2.1)`–`(2.4)` in Remark 2.1 (`Preprint.tex:196-203`). -/
noncomputable def timoshenkoOperator (P : TimoshenkoBeamParams) :
    TimoshenkoStateSpace P →ₗ.[ℂ] TimoshenkoStateSpace P where
  domain := timoshenkoOperatorDomain P
  toFun :=
    { toFun := fun ξ ↦
        TimoshenkoDomainData.applyWithData ξ.1
          ((mem_timoshenkoOperatorDomain_iff ξ.1).mp ξ.2).choose
      map_add' := by
        intro ξ₁ ξ₂
        let d₁ := ((mem_timoshenkoOperatorDomain_iff ξ₁.1).mp ξ₁.2).choose
        let d₂ := ((mem_timoshenkoOperatorDomain_iff ξ₂.1).mp ξ₂.2).choose
        have h1 : d₁.IsAdmissible ∧ stateU ξ₁.1 = d₁.uLp ∧ stateF ξ₁.1 = d₁.fLp ∧
            stateP ξ₁.1 = d₁.uL P.shakerPos :=
          ((mem_timoshenkoOperatorDomain_iff ξ₁.1).mp ξ₁.2).choose_spec
        have h2 : d₂.IsAdmissible ∧ stateU ξ₂.1 = d₂.uLp ∧ stateF ξ₂.1 = d₂.fLp ∧
            stateP ξ₂.1 = d₂.uL P.shakerPos :=
          ((mem_timoshenkoOperatorDomain_iff ξ₂.1).mp ξ₂.2).choose_spec
        have h12 := ((mem_timoshenkoOperatorDomain_iff (ξ₁ + ξ₂).1).mp (ξ₁ + ξ₂).2).choose_spec
        have hsum :
            ((mem_timoshenkoOperatorDomain_iff (ξ₁ + ξ₂).1).mp (ξ₁ + ξ₂).2).choose =
              d₁ + d₂ := by
          refine TimoshenkoDomainData.eq_of_lp_eq
            (h12.2.1.symm.trans ?_) (h12.2.2.1.symm.trans ?_)
          · rw [Submodule.coe_add, stateU_add, TimoshenkoDomainData.uLp_add]
            exact congrArg₂ (· + ·) h1.2.1 h2.2.1
          · rw [Submodule.coe_add, stateF_add, TimoshenkoDomainData.fLp_add]
            exact congrArg₂ (· + ·) h1.2.2.1 h2.2.2.1
        rw [hsum]
        apply state_ext <;> simp only [TimoshenkoDomainData.applyWithData, stateU_mkState,
          stateV_mkState, stateF_mkState, stateG_mkState, stateP_mkState, stateQ_mkState,
          stateU_add, stateV_add, stateF_add, stateG_add, stateP_add, stateQ_add,
          Submodule.coe_add]
        · change ((P.shearStiffness : ℂ) / P.linearDensity) •
              ((d₁.uxx + d₂.uxx) - (d₁ + d₂).fxLp) =
            ((P.shearStiffness : ℂ) / P.linearDensity) • (d₁.uxx - d₁.fxLp) +
            ((P.shearStiffness : ℂ) / P.linearDensity) • (d₂.uxx - d₂.fxLp)
          rw [TimoshenkoDomainData.fxLp_add, ← smul_add]; congr 1; abel
        · change ((P.bendingStiffness : ℂ) / P.rotaryInertia) • (d₁.fxx + d₂.fxx) +
            ((P.shearStiffness : ℂ) / P.rotaryInertia) • ((d₁ + d₂).uxLp - (d₁ + d₂).fLp) =
            (((P.bendingStiffness : ℂ) / P.rotaryInertia) • d₁.fxx +
              ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d₁.uxLp - d₁.fLp)) +
            (((P.bendingStiffness : ℂ) / P.rotaryInertia) • d₂.fxx +
              ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d₂.uxLp - d₂.fLp))
          rw [TimoshenkoDomainData.uxLp_add, TimoshenkoDomainData.fLp_add, smul_add,
            add_sub_add_comm, smul_add]; abel
        · rw [TimoshenkoDomainData.uxL_add _ _ TimoshenkoDomainData.shaker_mem_beam,
            TimoshenkoDomainData.uxR_add _ _ TimoshenkoDomainData.shaker_mem_beam]
          ring
      map_smul' := by
        intro c ξ
        let d := ((mem_timoshenkoOperatorDomain_iff ξ.1).mp ξ.2).choose
        have h1 : d.IsAdmissible ∧ stateU ξ.1 = d.uLp ∧ stateF ξ.1 = d.fLp ∧
            stateP ξ.1 = d.uL P.shakerPos :=
          ((mem_timoshenkoOperatorDomain_iff ξ.1).mp ξ.2).choose_spec
        have hc := ((mem_timoshenkoOperatorDomain_iff (c • ξ).1).mp (c • ξ).2).choose_spec
        have hsm :
            ((mem_timoshenkoOperatorDomain_iff (c • ξ).1).mp (c • ξ).2).choose = c • d := by
          refine TimoshenkoDomainData.eq_of_lp_eq
            (hc.2.1.symm.trans ?_) (hc.2.2.1.symm.trans ?_)
          · rw [SetLike.val_smul, stateU_smul, TimoshenkoDomainData.uLp_smul]
            exact congrArg (c • ·) h1.2.1
          · rw [SetLike.val_smul, stateF_smul, TimoshenkoDomainData.fLp_smul]
            exact congrArg (c • ·) h1.2.2.1
        rw [hsm]
        apply state_ext <;> simp only [TimoshenkoDomainData.applyWithData, stateU_mkState,
          stateV_mkState, stateF_mkState, stateG_mkState, stateP_mkState, stateQ_mkState,
          stateU_smul, stateV_smul, stateF_smul, stateG_smul, stateP_smul, stateQ_smul,
          SetLike.val_smul, RingHom.id_apply]
        · change ((P.shearStiffness : ℂ) / P.linearDensity) •
              (c • d.uxx - (c • d).fxLp) =
            c • (((P.shearStiffness : ℂ) / P.linearDensity) • (d.uxx - d.fxLp))
          rw [TimoshenkoDomainData.fxLp_smul, ← smul_sub, smul_comm]
        · change ((P.bendingStiffness : ℂ) / P.rotaryInertia) • (c • d.fxx) +
            ((P.shearStiffness : ℂ) / P.rotaryInertia) • ((c • d).uxLp - (c • d).fLp) =
            c • (((P.bendingStiffness : ℂ) / P.rotaryInertia) • d.fxx +
              ((P.shearStiffness : ℂ) / P.rotaryInertia) • (d.uxLp - d.fLp))
          rw [TimoshenkoDomainData.uxLp_smul, TimoshenkoDomainData.fLp_smul, ← smul_sub,
            smul_add]
          congr 1 <;> rw [smul_smul, mul_comm _ c, ← smul_smul]
        · rw [TimoshenkoDomainData.uxL_smul c _ TimoshenkoDomainData.shaker_mem_beam,
            TimoshenkoDomainData.uxR_smul c _ TimoshenkoDomainData.shaker_mem_beam]
          ring }

theorem timoshenkoOperator_domain_eq (P : TimoshenkoBeamParams) :
    (timoshenkoOperator P).domain = timoshenkoOperatorDomain P :=
  (by unfold timoshenkoOperator; rfl : (timoshenkoOperator P).domain = _)

theorem timoshenkoOperator_apply_eq {P : TimoshenkoBeamParams}
    (ξ : TimoshenkoStateSpace P) (d : TimoshenkoDomainData P)
    (hadm : d.IsAdmissible) (hu : stateU ξ = d.uLp) (hf : stateF ξ = d.fLp)
    (hp : stateP ξ = d.uL P.shakerPos) :
    have hmem : ξ ∈ (timoshenkoOperator P).domain :=
      (timoshenkoOperator_domain_eq P).symm ▸ (mem_timoshenkoOperatorDomain_iff ξ).mpr
        ⟨d, hadm, hu, hf, hp⟩
    timoshenkoOperator P ⟨ξ, hmem⟩ = TimoshenkoDomainData.applyWithData ξ d := by
  intro hmem
  have hmem' : ξ ∈ timoshenkoOperatorDomain P := (timoshenkoOperator_domain_eq P) ▸ hmem
  have hspec := ((mem_timoshenkoOperatorDomain_iff ξ).mp hmem').choose_spec
  have hd : ((mem_timoshenkoOperatorDomain_iff ξ).mp hmem').choose = d :=
    TimoshenkoDomainData.eq_of_lp_eq (hspec.2.1.symm.trans hu) (hspec.2.2.1.symm.trans hf)
  have hval : timoshenkoOperator P ⟨ξ, hmem⟩ =
      TimoshenkoDomainData.applyWithData ξ
        ((mem_timoshenkoOperatorDomain_iff ξ).mp hmem').choose := by
    unfold timoshenkoOperator; rfl
  rw [hval, hd]

private lemma norm_withLp_fst_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (x : WithLp 2 (A × B)) : ‖(WithLp.ofLp x).1‖ ≤ ‖x‖ := by
  have hsq : ‖(WithLp.ofLp x).1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_withLp_snd_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (x : WithLp 2 (A × B)) : ‖(WithLp.ofLp x).2‖ ≤ ‖x‖ := by
  have hsq : ‖(WithLp.ofLp x).2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_withLp_toLp_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
    nlinarith [norm_nonneg a, norm_nonneg b]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma norm_stateU_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateU ξ‖ ≤ ‖ξ‖ := by
  unfold stateU; exact norm_withLp_fst_le ξ

lemma norm_stateV_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateV ξ‖ ≤ ‖ξ‖ := by
  unfold stateV; exact (norm_withLp_fst_le _).trans (norm_withLp_snd_le ξ)

lemma norm_stateF_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateF ξ‖ ≤ ‖ξ‖ := by
  unfold stateF
  exact (norm_withLp_fst_le _).trans ((norm_withLp_snd_le _).trans (norm_withLp_snd_le ξ))

lemma norm_stateG_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateG ξ‖ ≤ ‖ξ‖ := by
  unfold stateG
  exact (norm_withLp_fst_le _).trans
    ((norm_withLp_snd_le _).trans ((norm_withLp_snd_le _).trans (norm_withLp_snd_le ξ)))

lemma norm_stateP_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateP ξ‖ ≤ ‖ξ‖ := by
  unfold stateP
  exact (norm_withLp_fst_le _).trans ((norm_withLp_snd_le _).trans
    ((norm_withLp_snd_le _).trans ((norm_withLp_snd_le _).trans (norm_withLp_snd_le ξ))))

lemma norm_stateQ_le {P : TimoshenkoBeamParams} (ξ : TimoshenkoStateSpace P) :
    ‖stateQ ξ‖ ≤ ‖ξ‖ := by
  unfold stateQ
  exact (norm_withLp_snd_le _).trans ((norm_withLp_snd_le _).trans
    ((norm_withLp_snd_le _).trans ((norm_withLp_snd_le _).trans (norm_withLp_snd_le ξ))))

lemma norm_mkState_le {P : TimoshenkoBeamParams} (u v f g : L2Beam P) (p q : ℂ) :
    ‖mkState u v f g p q‖ ≤ ‖u‖ + ‖v‖ + ‖f‖ + ‖g‖ + ‖p‖ + ‖q‖ := by
  unfold mkState
  have h1 := norm_withLp_toLp_le u
    (WithLp.toLp 2 (v, WithLp.toLp 2 (f, WithLp.toLp 2 (g, WithLp.toLp 2 (p, q)))))
  have h2 := norm_withLp_toLp_le v (WithLp.toLp 2 (f, WithLp.toLp 2 (g, WithLp.toLp 2 (p, q))))
  have h3 := norm_withLp_toLp_le f (WithLp.toLp 2 (g, WithLp.toLp 2 (p, q)))
  have h4 := norm_withLp_toLp_le g (WithLp.toLp 2 (p, q))
  have h5 := norm_withLp_toLp_le p q
  linarith

end Papers.arxiv_2607_15802

end
