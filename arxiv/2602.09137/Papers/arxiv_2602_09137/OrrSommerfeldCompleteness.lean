module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Papers.arxiv_2602_09137.PoiseuilleFreqResp
public import Papers.arxiv_2602_09137.SquireBasisCompactness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Orr--Sommerfeld Energy Hilbert Basis, Spectral Exhaustion, and Modal Completeness

This module formalizes Appendix H (`\label{app.OS-Sq-modes}`, line 2713) of Božić, Dwivedi, and
Jovanović (`arXiv:2602.09137v3`), proving under standard Lean axioms that for every positive
spanwise wavenumber $k_z > 0$, the normalized streamwise-constant Orr--Sommerfeld eigenfunctions
$\{\phi_m(\cdot, k_z)\}_{m \ge 1}$ form a complete orthonormal basis (`HilbertBasis`) with respect
to the $H_0^1(-1, 1; \mathbb{C})$ energy inner product
$\langle u, v \rangle_{\mathrm{OS}} = \int_{-1}^1 (\overline{u'} v' + k_z^2 \overline{u} v)\,dy$:

1. **Sobolev embedding of Orr--Sommerfeld eigenmodes** (`osModeH2`, `osModeH1`,
   `osEnergyInner_osModeH1`): zero-extension of $\phi_{m+1}(\cdot, k_z)$ into `H2ZeroComplex` and
   `H1ZeroComplex`, preserving the clamped boundary conditions and energy orthonormality.
2. **Closed energy subspace & compact symmetric resolvent** (`osEnergySubspace`, `osEnergyEquiv`,
   `osResolvH1`, `osResolvEnergy`): closedness and completeness of `range (helmholtzEnergyMap ξ)`
   in `WithLp 2 (CrossSectionL2 × CrossSectionL2)`, isometric equivalence with `(H₀¹, ⟨·,·⟩_{OS})`,
   and compactness, symmetry, and trivial kernel of the conjugated Orr--Sommerfeld resolvent.
3. **Complete eigenvector classification** (`osResolvH1_osModeH1`,
   `exists_osModeH1_of_osResolvH1_eq_smul`): every nonzero eigenvector of `osResolvH1 kz`
   ($k_z > 0$) has eigenvalue $\lambda_{m+1}(k_z)^{-1} = -(p_{m+1}^2(k_z) + k_z^2)^{-1}$ and is a
   scalar multiple of `osModeH1 m hkz`, established via $\Delta_{k_z}(H_0^2)^\perp =
   \mathrm{span}\{\cosh(k_z y), \sinh(k_z y)\}$, Wronskian ODE uniqueness, and transcendental root
   exhaustiveness.
4. **Energy completeness, Parseval's identity, and modal `H₀¹` expansion**
   (`eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero`,
   `eq_zero_of_forall_integral_osMode_energy_eq_zero`, `osEnergyHilbertBasis`,
   `hasSum_osModeH1_energy_sq`, `hasSum_osModeH1_expansion`).

## Main declarations

* Embedded modes: `osModeH2`, `osModeH1`, `osModeH2_apply_of_mem`, `osModeH1_apply_of_mem`,
  `osEnergyInner_osModeH1`.
* Energy Hilbert space & resolvent: `osEnergySubspace`, `isClosed_osEnergySubspace`,
  `instCompleteSpaceOsEnergySubspace`, `osEnergyEquiv`, `inner_osEnergyEquiv`, `osResolvH1`,
  `osResolvEnergy`, `isCompactOperator_osResolvH1`, `isCompactOperator_osResolvEnergy`,
  `isSymmetric_osResolvEnergy`, `ker_osResolvH1_eq_bot`, `ker_osResolvEnergy_eq_bot`.
* Spectral exhaustion & completeness: `osResolvH1_osModeH1`,
  `exists_osModeH1_of_osResolvH1_eq_smul`, `eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero`,
  `eq_zero_of_forall_integral_osMode_energy_eq_zero`, `osEnergyHilbertBasis`,
  `osEnergyHilbertBasis_apply`, `hasSum_osModeH1_energy_sq`, `hasSum_osModeH1_expansion`.

## Source correspondence

From `PRF2026_channel_wnl_arxiv_final.tex` (`arXiv:2602.09137v3`):
* `\label{app.OS-Sq-modes}` (`\label{eq.os-modes}`, `\label{eq.Am}`, `\label{eq.Bm}`,
  `\label{eq.os-lam}`, line 2713): orthonormal basis property of $\{\phi_m\}_{m \ge 1}$ in the
  Orr--Sommerfeld energy inner product, justifying the modal series in `\label{eq.Galerkin}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Sobolev Embedding of Orr--Sommerfeld Modes and Energy Orthonormality -/

private def osModeExt (m : ℕ) (kz y : ℝ) : ℂ :=
  if y ∈ Set.Icc (-1 : ℝ) 1 then (osMode (m + 1) kz y : ℂ) else 0

private lemma osModeExt_eq_of_mem (m : ℕ) (kz : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    osModeExt m kz y = (osMode (m + 1) kz y : ℂ) :=
  ite_eq_left_iff.mpr fun hn ↦ (hn hy).elim

private lemma osModeExt_isInH2Zero (m : ℕ) {kz : ℝ} (hkz : 0 < kz) :
    TauCeti.PDE.ChannelStokes.IsInH2ZeroInterval (osModeExt m kz) := by
  let u₀ : ℝ → ℂ := fun y ↦ (osMode (m + 1) kz y : ℂ)
  have hu3 := isInH3ZeroInterval_ofReal_osMode (m + 1) hkz
  have hu2z : TauCeti.PDE.ChannelStokes.IsInH2ZeroInterval u₀ :=
    (TauCeti.PDE.ChannelStokes.isInH3ZeroInterval_iff.1 hu3).2
  obtain ⟨hu2, hneg1, hpos1, hdneg1, hdpos1⟩ :=
    TauCeti.PDE.ChannelStokes.isInH2ZeroInterval_iff.1 hu2z
  have heq : Set.EqOn u₀ (osModeExt m kz) (Set.Icc (-1 : ℝ) 1) :=
    fun y hy ↦ (osModeExt_eq_of_mem m kz hy).symm
  have hm_neg1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, neg_one_le_one_channel⟩
  have hm_pos1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_one_le_one_channel, le_rfl⟩
  refine TauCeti.PDE.ChannelStokes.isInH2ZeroInterval_iff.2
    ⟨hu2.congr_on_Icc heq, ?_, ?_, ?_, ?_⟩
  · rw [← heq hm_neg1, hneg1]
  · rw [← heq hm_pos1, hpos1]
  · rw [derivWithin_congr heq.symm (heq hm_neg1).symm, hdneg1]
  · rw [derivWithin_congr heq.symm (heq hm_pos1).symm, hdpos1]

/-- Zero-extended `(m + 1)`-st Orr--Sommerfeld eigenfunction $\phi_{m+1}(\cdot, k_z)$ in
`H2ZeroComplex` for $k_z > 0$. -/
def osModeH2 (m : ℕ) {kz : ℝ} (hkz : 0 < kz) : TauCeti.PDE.ChannelStokes.H2ZeroComplex where
  val := osModeExt m kz
  isInH2Zero := osModeExt_isInH2Zero m hkz
  eq_zero_of_notMem := fun _ hy ↦ ite_eq_right_iff.mpr fun hm ↦ (hy hm).elim

/-- Zero-extended `(m + 1)`-st Orr--Sommerfeld eigenfunction $\phi_{m+1}(\cdot, k_z)$ in
`H1ZeroComplex` for $k_z > 0$. -/
def osModeH1 (m : ℕ) {kz : ℝ} (hkz : 0 < kz) : TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
  TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osModeH2 m hkz)

/-- Pointwise evaluation of `osModeH2 m hkz` on `[-1, 1]`. -/
theorem osModeH2_apply_of_mem {kz : ℝ} (hkz : 0 < kz) (m : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (osModeH2 m hkz).1 y = (osMode (m + 1) kz y : ℂ) :=
  osModeExt_eq_of_mem m kz hy

/-- Pointwise evaluation of `osModeH1 m hkz` on `[-1, 1]`. -/
theorem osModeH1_apply_of_mem {kz : ℝ} (hkz : 0 < kz) (m : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (osModeH1 m hkz).1 y = (osMode (m + 1) kz y : ℂ) :=
  osModeExt_eq_of_mem m kz hy

private lemma deriv_ofReal_osMode (m : ℕ) (kz y : ℝ) :
    deriv (fun t : ℝ ↦ (osMode m kz t : ℂ)) y = ((deriv (osMode m kz) y : ℝ) : ℂ) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, (hasDerivAt_osMode m kz y).deriv]
    using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_osMode m kz y)).deriv

private lemma deriv2_ofReal_osMode (m : ℕ) (kz y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (osMode m kz t : ℂ))) y =
      ((deriv (deriv (osMode m kz)) y : ℝ) : ℂ) := by
  rw [show deriv (fun t : ℝ ↦ (osMode m kz t : ℂ)) =
      fun t : ℝ ↦ ((deriv (osMode m kz) t : ℝ) : ℂ) from funext (deriv_ofReal_osMode m kz)]
  have hd2 : HasDerivAt (deriv (osMode m kz)) (deriv (deriv (osMode m kz)) y) y :=
    ((contDiff_osMode m kz (n := 2)).differentiable_deriv_two y).hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply]
    using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).deriv

private lemma deriv_osModeExt_of_mem_Ioo (m : ℕ) (kz : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (osModeExt m kz) y = ((deriv (osMode (m + 1) kz) y : ℝ) : ℂ) := by
  have heq : osModeExt m kz =ᶠ[𝓝 y] fun t : ℝ ↦ (osMode (m + 1) kz t : ℂ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      osModeExt_eq_of_mem m kz (Ioo_subset_Icc_self ht)
  rw [heq.deriv_eq, deriv_ofReal_osMode]

private lemma deriv2_osModeExt_of_mem_Ioo (m : ℕ) (kz : ℝ) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (osModeExt m kz)) y = ((deriv (deriv (osMode (m + 1) kz)) y : ℝ) : ℂ) := by
  have heq : osModeExt m kz =ᶠ[𝓝 y] fun t : ℝ ↦ (osMode (m + 1) kz t : ℂ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
      osModeExt_eq_of_mem m kz (Ioo_subset_Icc_self ht)
  rw [heq.deriv.deriv_eq, deriv2_ofReal_osMode]

/-- Energy orthonormality of `{osModeH1 m hkz}_{m : ℕ}` in `H1ZeroComplex` with respect to
`osEnergyInner kz` for $k_z > 0$. -/
theorem osEnergyInner_osModeH1 {kz : ℝ} (hkz : 0 < kz) (m n : ℕ) :
    osEnergyInner kz (osModeH1 m hkz) (osModeH1 n hkz) = if m = n then 1 else 0 := by
  rw [osEnergyInner_def]
  have hcongr : ∫ y in (-1 : ℝ)..1,
        (star (deriv (osModeH1 m hkz).1 y) * deriv (osModeH1 n hkz).1 y +
          (kz : ℂ) ^ 2 * (star ((osModeH1 m hkz).1 y) * (osModeH1 n hkz).1 y)) =
      ∫ y in (-1 : ℝ)..1,
        (((deriv (osMode (m + 1) kz) y * deriv (osMode (n + 1) kz) y +
          kz ^ 2 * (osMode (m + 1) kz y * osMode (n + 1) kz y) : ℝ) : ℂ)) := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hm_val : (osModeH1 m hkz).1 = osModeExt m kz := rfl
    have hn_val : (osModeH1 n hkz).1 = osModeExt n kz := rfl
    rw [hm_val, hn_val, deriv_osModeExt_of_mem_Ioo m kz hy, deriv_osModeExt_of_mem_Ioo n kz hy,
      osModeExt_eq_of_mem m kz (Ioo_subset_Icc_self hy),
      osModeExt_eq_of_mem n kz (Ioo_subset_Icc_self hy),
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; ring
  rw [hcongr, intervalIntegral.integral_ofReal,
    integral_osMode_energy_eq_ite (Nat.le_add_left 1 m) (Nat.le_add_left 1 n) hkz]
  have heq : (m + 1 = n + 1) ↔ m = n := Nat.add_right_cancel_iff
  by_cases hmn : m = n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (heq.2 hmn)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hmn).elim, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmn (heq.1 h)).elim,
      ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, Complex.ofReal_zero]

/-! ### Section 2: Closed Energy Subspace and Compact Symmetric Orr--Sommerfeld Resolvent -/

/-- Closed range of `helmholtzEnergyMap ξ` inside `WithLp 2 (CrossSectionL2 × CrossSectionL2)`,
carrying the Hilbert-space inner product equal to `osEnergyInner ξ`. -/
def osEnergySubspace (ξ : ℝ) :
    Submodule ℂ (WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
      TauCeti.PDE.ChannelStokes.CrossSectionL2)) :=
  LinearMap.range (helmholtzEnergyMap ξ).toLinearMap

private lemma antilipschitz_helmholtzEnergyMap (ξ : ℝ) :
    AntilipschitzWith 1 (helmholtzEnergyMap ξ) :=
  AddMonoidHomClass.antilipschitz_of_bound (helmholtzEnergyMap ξ) fun u ↦ by
    simpa only [NNReal.coe_one, one_mul] using helmholtzEnergyMap_coercive ξ u

private lemma isComplete_osEnergySubspace (ξ : ℝ) :
    IsComplete (osEnergySubspace ξ :
      Set (WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2))) :=
  ((antilipschitz_helmholtzEnergyMap ξ).isUniformInducing
    (helmholtzEnergyMap ξ).uniformContinuous).isComplete_range

/-- `osEnergySubspace ξ` is a closed linear subspace of
`WithLp 2 (CrossSectionL2 × CrossSectionL2)`. -/
theorem isClosed_osEnergySubspace (ξ : ℝ) :
    IsClosed (osEnergySubspace ξ :
      Set (WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2))) :=
  (isComplete_osEnergySubspace ξ).isClosed

/-- Completeness of `osEnergySubspace ξ` as a Hilbert space. -/
scoped instance instCompleteSpaceOsEnergySubspace (ξ : ℝ) :
    CompleteSpace (osEnergySubspace ξ) :=
  (isComplete_osEnergySubspace ξ).completeSpace_coe

/-- Continuous linear equivalence between `H1ZeroComplex` and `osEnergySubspace ξ` induced by
`helmholtzEnergyMap ξ`, transporting the `L² × L²` inner product to `osEnergyInner ξ`. -/
def osEnergyEquiv (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex ≃L[ℂ] osEnergySubspace ξ :=
  let e_lin : TauCeti.PDE.ChannelStokes.H1ZeroComplex ≃ₗ[ℂ] osEnergySubspace ξ :=
    LinearEquiv.ofInjective (helmholtzEnergyMap ξ).toLinearMap
      (antilipschitz_helmholtzEnergyMap ξ).injective
  LinearEquiv.toContinuousLinearEquivOfBounds e_lin ‖helmholtzEnergyMap ξ‖ 1
    (fun x ↦ by
      change ‖helmholtzEnergyMap ξ x‖ ≤ ‖helmholtzEnergyMap ξ‖ * ‖x‖
      exact (helmholtzEnergyMap ξ).le_opNorm x)
    (fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      have heq : e_lin.symm y = x := e_lin.symm_apply_eq.2 (Subtype.ext hx.symm)
      rw [heq, one_mul]
      refine (helmholtzEnergyMap_coercive ξ x).trans ?_
      have hx' : helmholtzEnergyMap ξ x = y.1 := hx
      change ‖helmholtzEnergyMap ξ x‖ ≤ ‖y.1‖
      rw [hx'])

@[simp, grind =]
theorem osEnergyEquiv_apply_coe (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ((osEnergyEquiv ξ u : osEnergySubspace ξ) :
      WithLp 2 (TauCeti.PDE.ChannelStokes.CrossSectionL2 ×
        TauCeti.PDE.ChannelStokes.CrossSectionL2)) =
      helmholtzEnergyMap ξ u := by
  rfl

/-- The Hilbert-space inner product on `osEnergySubspace ξ` pulls back via `osEnergyEquiv ξ` to
`osEnergyInner ξ`. -/
theorem inner_osEnergyEquiv (ξ : ℝ) (u v : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    ⟪osEnergyEquiv ξ u, osEnergyEquiv ξ v⟫_ℂ = osEnergyInner ξ u v :=
  helmholtzEnergyMap_inner ξ u v

/-- Bounded Orr--Sommerfeld resolvent on `H1ZeroComplex`:
`u ↦ h2ZeroToH1ZeroL (osInvH2 ξ (h1ZeroToCrossL2 u))`. -/
def osResolvH1 (ξ : ℝ) :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
  TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL.comp ((osInvH2 ξ).comp h1ZeroToCrossL2)

/-- Pointwise evaluation formula for `osResolvH1`. -/
@[simp, grind =]
theorem osResolvH1_apply (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osResolvH1 ξ u = TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL (osInvH2 ξ (h1ZeroToCrossL2 u)) := by
  rfl

/-- Conjugated Orr--Sommerfeld resolvent on the Hilbert space `osEnergySubspace ξ`. -/
def osResolvEnergy (ξ : ℝ) : osEnergySubspace ξ →L[ℂ] osEnergySubspace ξ :=
  (osEnergyEquiv ξ).toContinuousLinearMap.comp
    ((osResolvH1 ξ).comp (osEnergyEquiv ξ).symm.toContinuousLinearMap)

/-- Pointwise evaluation formula for `osResolvEnergy`. -/
@[simp, grind =]
theorem osResolvEnergy_apply (ξ : ℝ) (z : osEnergySubspace ξ) :
    osResolvEnergy ξ z = osEnergyEquiv ξ (osResolvH1 ξ ((osEnergyEquiv ξ).symm z)) := by
  rfl

/-- Intertwining identity for `osResolvEnergy` and `osResolvH1` via `osEnergyEquiv`. -/
theorem osResolvEnergy_osEnergyEquiv (ξ : ℝ) (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    osResolvEnergy ξ (osEnergyEquiv ξ u) = osEnergyEquiv ξ (osResolvH1 ξ u) := by
  rw [osResolvEnergy_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- `osResolvH1 ξ` is a compact operator on `H1ZeroComplex`. -/
theorem isCompactOperator_osResolvH1 (ξ : ℝ) : IsCompactOperator (osResolvH1 ξ) := by
  let post : TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ]
      TauCeti.PDE.ChannelStokes.H1ZeroComplex :=
    TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL.comp (osInvH2 ξ)
  change IsCompactOperator (⇑post ∘ ⇑h1ZeroToCrossL2)
  exact isCompactOperator_h1ZeroToCrossL2.continuous_comp post.continuous

/-- `osResolvEnergy ξ` is a compact operator on `osEnergySubspace ξ`. -/
theorem isCompactOperator_osResolvEnergy (ξ : ℝ) : IsCompactOperator (osResolvEnergy ξ) := by
  have h1 : IsCompactOperator ((osResolvH1 ξ).comp (osEnergyEquiv ξ).symm.toContinuousLinearMap) :=
    (isCompactOperator_osResolvH1 ξ).comp_clm (osEnergyEquiv ξ).symm.toContinuousLinearMap
  change IsCompactOperator
    (⇑(osEnergyEquiv ξ).toContinuousLinearMap ∘
      ⇑((osResolvH1 ξ).comp (osEnergyEquiv ξ).symm.toContinuousLinearMap))
  exact h1.continuous_comp (osEnergyEquiv ξ).continuous

/-- `osResolvEnergy ξ` is symmetric with respect to the energy Hilbert inner product. -/
theorem isSymmetric_osResolvEnergy (ξ : ℝ) :
    (osResolvEnergy ξ : osEnergySubspace ξ →ₗ[ℂ] osEnergySubspace ξ).IsSymmetric := by
  intro x y
  obtain ⟨u, rfl⟩ := (osEnergyEquiv ξ).surjective x
  obtain ⟨v, rfl⟩ := (osEnergyEquiv ξ).surjective y
  change ⟪osResolvEnergy ξ (osEnergyEquiv ξ u), osEnergyEquiv ξ v⟫_ℂ =
    ⟪osEnergyEquiv ξ u, osResolvEnergy ξ (osEnergyEquiv ξ v)⟫_ℂ
  rw [osResolvEnergy_osEnergyEquiv, osResolvEnergy_osEnergyEquiv, inner_osEnergyEquiv,
    inner_osEnergyEquiv]
  exact osEnergyInner_osInvH2_symm ξ u v

private lemma h2ZeroToH1ZeroL_injective :
    Function.Injective TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL := by
  intro u v huv
  ext y
  exact congrArg (fun w : TauCeti.PDE.ChannelStokes.H1ZeroComplex ↦ w.1 y) huv

private lemma eqOn_Icc_of_ae_eq_Ioo {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hae : f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g) :
    Set.EqOn f g (Set.Icc (-1 : ℝ) 1) := by
  have hIoo : Set.EqOn f g (Set.Ioo (-1 : ℝ) 1) := by
    intro y hy
    by_contra hne
    let S : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ {t | f t ≠ g t}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hdf : ContinuousAt (fun s ↦ f s - g s) t :=
        ((hf.sub hg).mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht.1)
      have hnh : {s | f s ≠ g s} ∈ 𝓝 t :=
        Filter.eventually_iff.mp
          ((hdf.eventually_ne (sub_ne_zero.2 ht.2)).mono fun _ hs ↦ sub_ne_zero.mp hs)
      exact Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) hnh
    have hpos : 0 < volume S := hS_open.measure_pos volume ⟨y, hy, hne⟩
    have hzero : volume S = 0 := by
      have hsub : S = {a | a ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ f a = g a} := by ext x; simp [S]
      rw [hsub]
      simpa only [EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff, not_imp] using hae
    exact hpos.ne' hzero
  refine hIoo.of_subset_closure hf hg Ioo_subset_Icc_self ?_
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- For $\xi \ne 0$, `osResolvH1 ξ` has trivial kernel on `H1ZeroComplex`. -/
theorem ker_osResolvH1_eq_bot {ξ : ℝ} (hξ : ξ ≠ 0) :
    LinearMap.ker (osResolvH1 ξ :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex) =
      ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hψ0 : osInvH2 ξ (h1ZeroToCrossL2 u) = 0 :=
    h2ZeroToH1ZeroL_injective (by simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      osResolvH1_apply, map_zero] using hu)
  have horth : ∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
      ⟪h1ZeroToCrossL2 u, osLapMap ξ v⟫_ℂ = 0 := fun v ↦ by
    have h := (osInvH2_spec ξ (h1ZeroToCrossL2 u) v).symm
    rwa [hψ0, map_zero, inner_zero_left] at h
  obtain ⟨c₁, c₂, hc⟩ := mem_span_cosh_sinh_of_inner_osLapMap_eq_zero hξ horth
  let h : ℝ → ℂ := fun y ↦ c₁ * (Real.cosh (ξ * y) : ℂ) + c₂ * (Real.sinh (ξ * y) : ℂ)
  have hae : u.1 =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] h := by
    have hLp : (h1ZeroToCrossL2 u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        ((c₁ • coshCrossL2 ξ + c₂ • sinhCrossL2 ξ :
          TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) := by rw [hc]
    filter_upwards [h1ZeroToCrossL2_coeFn u, hLp,
      MeasureTheory.Lp.coeFn_add (c₁ • coshCrossL2 ξ) (c₂ • sinhCrossL2 ξ),
      MeasureTheory.Lp.coeFn_smul c₁ (coshCrossL2 ξ),
      MeasureTheory.Lp.coeFn_smul c₂ (sinhCrossL2 ξ),
      coshCrossL2_coeFn ξ, sinhCrossL2_coeFn ξ] with y hu_y hLp_y hadd hsm1 hsm2 hch hsh
    rw [← hu_y, hLp_y, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hch, hsh]
  have hh_cont : ContinuousOn h (Set.Icc (-1 : ℝ) 1) :=
    Continuous.continuousOn (by dsimp [h]; fun_prop)
  have heq : Set.EqOn u.1 h (Set.Icc (-1 : ℝ) 1) :=
    eqOn_Icc_of_ae_eq_Ioo u.2.isInH1Interval.continuousOn hh_cont hae
  have hb_pos : h 1 = 0 := by
    rw [← heq ⟨neg_one_le_one_channel, le_rfl⟩]; exact u.2.right_eq_zero
  have hb_neg : h (-1) = 0 := by
    rw [← heq ⟨le_rfl, neg_one_le_one_channel⟩]; exact u.2.left_eq_zero
  dsimp only [h] at hb_pos hb_neg
  simp only [mul_one, mul_neg, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, mul_neg]
    at hb_pos hb_neg
  have hcosh0 : (Real.cosh ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cosh_pos ξ).ne'
  have hsinh0 : (Real.sinh ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_ne_zero.2 hξ)
  have hc₁ : c₁ = 0 := mul_right_cancel₀ hcosh0 (by linear_combination (hb_pos + hb_neg) / 2)
  have hc₂ : c₂ = 0 := mul_right_cancel₀ hsinh0 (by linear_combination (hb_pos - hb_neg) / 2)
  ext y
  by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
  · rw [heq hy]
    change c₁ * (Real.cosh (ξ * y) : ℂ) + c₂ * (Real.sinh (ξ * y) : ℂ) = 0
    simp [hc₁, hc₂]
  · exact u.3 y hy

/-- For $\xi \ne 0$, `osResolvEnergy ξ` has trivial kernel on `osEnergySubspace ξ`. -/
theorem ker_osResolvEnergy_eq_bot {ξ : ℝ} (hξ : ξ ≠ 0) :
    LinearMap.ker (osResolvEnergy ξ : osEnergySubspace ξ →ₗ[ℂ] osEnergySubspace ξ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨u, rfl⟩ := (osEnergyEquiv ξ).surjective z
  have hu0 : osResolvH1 ξ u = 0 := (osEnergyEquiv ξ).injective <| by
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, osResolvEnergy_osEnergyEquiv,
      map_zero] using hz
  have hu_ker : u ∈ LinearMap.ker (osResolvH1 ξ :
      TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex) :=
    LinearMap.mem_ker.mpr hu0
  rw [ker_osResolvH1_eq_bot hξ, Submodule.mem_bot] at hu_ker
  rw [hu_ker, map_zero]

/-! ### Section 3: Eigenvector Classification for `osResolvH1` ($k_z > 0$) -/

private lemma osEigenvalue_succ_neg {kz : ℝ} (hkz : 0 < kz) (m : ℕ) :
    osEigenvalue (m + 1) kz < 0 := by
  rw [osEigenvalue_def]
  have hp := osRoot_pos (Nat.le_add_left 1 m) hkz
  nlinarith

/-- Forward eigenvalue identity: each embedded mode `osModeH1 m hkz` ($k_z > 0$) is an
eigenvector of `osResolvH1 kz` with eigenvalue `((osEigenvalue (m + 1) kz : ℂ))⁻¹`. -/
theorem osResolvH1_osModeH1 {kz : ℝ} (hkz : 0 < kz) (m : ℕ) :
    osResolvH1 kz (osModeH1 m hkz) =
      ((osEigenvalue (m + 1) kz : ℂ))⁻¹ • osModeH1 m hkz := by
  set lam : ℝ := osEigenvalue (m + 1) kz
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (osEigenvalue_succ_neg hkz m).ne
  suffices hH2 : osInvH2 kz (h1ZeroToCrossL2 (osModeH1 m hkz)) =
      (lam : ℂ)⁻¹ • osModeH2 m hkz by
    rw [osResolvH1_apply, hH2, map_smul]; rfl
  symm
  refine osInvH2_unique kz (h1ZeroToCrossL2 (osModeH1 m hkz)) fun v ↦ ?_
  let p : ℝ := osRoot (m + 1) kz
  let A : ℝ := osEvenCoeff (m + 1) kz
  let B : ℝ := osOddCoeff (m + 1) kz
  let g : ℝ → ℂ := fun y ↦ ((A * Real.cos (p * y) + B * Real.sin (p * y) : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ 2 g :=
    Complex.ofRealCLM.contDiff.comp <|
      (contDiff_const.mul (contDiff_const.mul contDiff_id).cos).add
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)
  have hg2 : TauCeti.PDE.ChannelStokes.IsInH2Interval g :=
    TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff hg_cd
  have hg_real : ∀ y, star (g y) = g y := fun _ ↦ Complex.conj_ofReal _
  have hg_ode : ∀ y, deriv (deriv g) y = -((p : ℂ) ^ 2) * g y := fun y ↦ by
    have hd1 : ∀ t, HasDerivAt (fun s : ℝ ↦ A * Real.cos (p * s) + B * Real.sin (p * s))
        (A * (-p * Real.sin (p * t)) + B * (p * Real.cos (p * t))) t := fun t ↦
      (((hasDerivAt_id' t).const_mul p).cos.const_mul A).fun_add
        ((((hasDerivAt_id' t).const_mul p).sin).const_mul B) |>.congr_deriv (by ring)
    have hd1C : deriv g = fun t ↦
        (((A * (-p * Real.sin (p * t)) + B * (p * Real.cos (p * t)) : ℝ) : ℂ)) :=
      funext fun t ↦ by
        simpa only [g, Function.comp_def, Complex.ofRealCLM_apply]
          using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t)).deriv
    rw [hd1C]
    have hd2 : HasDerivAt (fun t : ℝ ↦ A * (-p * Real.sin (p * t)) + B * (p * Real.cos (p * t)))
        (-(p ^ 2) * (A * Real.cos (p * y) + B * Real.sin (p * y))) y :=
      (((((hasDerivAt_id' y).const_mul p).sin.const_mul (-p)).const_mul A).fun_add
        (((((hasDerivAt_id' y).const_mul p).cos.const_mul p)).const_mul B)).congr_deriv (by ring)
    have hd2C := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).deriv
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, g, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow] using hd2C
  have hLap_mode : (osLapMap kz (osModeH2 m hkz) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (lam : ℂ) * g y := by
    filter_upwards [osLapMap_coeFn kz (osModeH2 m hkz), ae_restrict_mem measurableSet_Ioo]
      with y hy hyO
    rw [hy]
    change deriv (deriv (osModeExt m kz)) y - (kz : ℂ) ^ 2 * osModeExt m kz y = _
    rw [deriv2_osModeExt_of_mem_Ioo m kz hyO, osModeExt_eq_of_mem m kz (Ioo_subset_Icc_self hyO)]
    have hreal := osMode_laplacian_eq (m + 1) kz y
    dsimp only [lam, g, A, B, p]
    exact_mod_cast hreal
  have hibp1 := congrArg star (TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero
    hg2 v.2.isInH1ZeroInterval)
  have hibp2 := congrArg star (TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one_channel
    hg2.1 v.2.isInH1ZeroInterval_derivWithin)
  rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at hibp1 hibp2
  have hL1 : ∫ y in (-1 : ℝ)..1, star (deriv (deriv g) y * star (v.1 y)) =
      ∫ y in (-1 : ℝ)..1, -((p : ℂ) ^ 2) * (g y * v.1 y) := by
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    rw [star_mul', star_star, hg_ode y, star_mul', star_neg, star_pow, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, hg_real y, mul_assoc]
  have hR1 : ∫ y in (-1 : ℝ)..1, star (deriv g y * star (deriv v.1 y)) =
      ∫ y in (-1 : ℝ)..1, star (deriv g y) * deriv v.1 y :=
    intervalIntegral_congr_Ioo fun _ _ ↦ by rw [star_mul', star_star]
  have hL2 : ∫ y in (-1 : ℝ)..1,
        star (deriv g y * star (derivWithin v.1 (Set.Icc (-1 : ℝ) 1) y)) =
      ∫ y in (-1 : ℝ)..1, star (deriv g y) * deriv v.1 y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd : derivWithin v.1 (Set.Icc (-1 : ℝ) 1) y = deriv v.1 y :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
    rw [star_mul', star_star, hd]
  have hR2 : ∫ y in (-1 : ℝ)..1,
        star (g y * star (deriv (derivWithin v.1 (Set.Icc (-1 : ℝ) 1)) y)) =
      ∫ y in (-1 : ℝ)..1, g y * deriv (deriv v.1) y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd2 : deriv (derivWithin v.1 (Set.Icc (-1 : ℝ) 1)) y = deriv (deriv v.1) y :=
      Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    rw [star_mul', star_star, hg_real y, hd2]
  rw [hL1, hR1] at hibp1
  rw [hL2, hR2] at hibp2
  have hgv_d2 : ∫ y in (-1 : ℝ)..1, g y * deriv (deriv v.1) y =
      ∫ y in (-1 : ℝ)..1, -((p : ℂ) ^ 2) * (g y * v.1 y) := by
    calc ∫ y in (-1 : ℝ)..1, g y * deriv (deriv v.1) y
        = -∫ y in (-1 : ℝ)..1, star (deriv g y) * deriv v.1 y := by rw [hibp2, neg_neg]
      _ = ∫ y in (-1 : ℝ)..1, -((p : ℂ) ^ 2) * (g y * v.1 y) := hibp1.symm
  have hlam_eq : -((p : ℂ) ^ 2) - (kz : ℂ) ^ 2 = (lam : ℂ) := by
    dsimp only [lam, p]; rw [osEigenvalue_def]; push_cast; ring
  have hlhs : ⟪osLapMap kz ((lam : ℂ)⁻¹ • osModeH2 m hkz), osLapMap kz v⟫_ℂ =
      (lam : ℂ) * ∫ y in (-1 : ℝ)..1, g y * v.1 y := by
    rw [map_smul, inner_smul_left, map_inv₀, Complex.conj_ofReal, crossSectionL2_inner_eq]
    have hae : (fun y ↦ star ((osLapMap kz (osModeH2 m hkz) : ℝ → ℂ) y) *
          (osLapMap kz v : ℝ → ℂ) y) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ (lam : ℂ) * (g y * deriv (deriv v.1) y - (kz : ℂ) ^ 2 * (g y * v.1 y)) := by
      filter_upwards [hLap_mode, osLapMap_coeFn kz v] with y h1 h2
      rw [h1, h2, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hg_real y]
      ring
    rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ hlam_ne, one_mul]
    have i1 := intervalIntegrable_mul_of_isInL2 hg2.1.isInL2Interval
      v.2.isInH2Interval.isInL2Interval_deriv2
    have i2 := intervalIntegrable_mul_of_isInL2 hg2.1.isInL2Interval
      v.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), hgv_d2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← sub_mul,
      hlam_eq]
  have hrhs : ⟪h1ZeroToCrossL2 (osModeH1 m hkz), osLapMap kz v⟫_ℂ =
      (lam : ℂ) * ∫ y in (-1 : ℝ)..1, g y * v.1 y := by
    have h1 := osLapMap_inner_h1Zero kz v (osModeH1 m hkz)
    have h2 := osLapMap_inner_h1Zero kz (osModeH2 m hkz)
      (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL v)
    have hsym : ⟪h1ZeroToCrossL2 (osModeH1 m hkz), osLapMap kz v⟫_ℂ =
        ⟪osLapMap kz (osModeH2 m hkz), h2ZeroToCrossL2 v⟫_ℂ := by
      calc ⟪h1ZeroToCrossL2 (osModeH1 m hkz), osLapMap kz v⟫_ℂ
          = star ⟪osLapMap kz v, h1ZeroToCrossL2 (osModeH1 m hkz)⟫_ℂ :=
            (inner_conj_symm _ _).symm
        _ = -osEnergyInner kz (osModeH1 m hkz) (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL v) := by
            rw [h1, star_neg, osEnergyInner_conj_symm]
        _ = ⟪osLapMap kz (osModeH2 m hkz), h2ZeroToCrossL2 v⟫_ℂ := h2.symm
    rw [hsym, crossSectionL2_inner_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [hLap_mode, h2ZeroToCrossL2_coeFn v] with y hm hv
    rw [hm, hv, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hg_real y,
      mul_assoc]
  rw [hlhs, hrhs]

private lemma eigenvalue_inv_eq_neg_sq_add_of_osResolvH1 {kz : ℝ} (hkz : 0 < kz)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex} (hu : u ≠ 0) {μ : ℂ}
    (hμ : osResolvH1 kz u = μ • u) :
    let ψ := osInvH2 kz (h1ZeroToCrossL2 u)
    μ ≠ 0 ∧ ψ ≠ 0 ∧ u = μ⁻¹ • TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ ∧
      ∃ p : ℝ, 0 < p ∧ μ⁻¹ = -((p ^ 2 + kz ^ 2 : ℝ) : ℂ) := by
  intro ψ
  have hres_ne : osResolvH1 kz u ≠ 0 := fun h0 ↦ hu <| by
    have hk : u ∈ LinearMap.ker (osResolvH1 kz :
        TauCeti.PDE.ChannelStokes.H1ZeroComplex →ₗ[ℂ] TauCeti.PDE.ChannelStokes.H1ZeroComplex) :=
      LinearMap.mem_ker.mpr h0
    rwa [ker_osResolvH1_eq_bot hkz.ne', Submodule.mem_bot] at hk
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hres_ne (by rw [hμ, h0, zero_smul])
  have hψ_eq : TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ = μ • u := hμ
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ hres_ne <| by
    change TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ = 0
    rw [h0, map_zero]
  have hu_eq : u = μ⁻¹ • TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ := by
    rw [hψ_eq, inv_smul_smul₀ hμ_ne]
  let ψ1 := TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ
  let E : ℝ := (osEnergyInner kz ψ1 ψ1).re
  have hE_pos : 0 < E := by
    have hψ1_ne : ψ1 ≠ 0 := fun h0 ↦ hψ_ne (h2ZeroToH1ZeroL_injective (h0.trans (map_zero _).symm))
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hψ1_ne)) (osEnergyInner_self_re_ge kz ψ1)
  have hE_C : osEnergyInner kz ψ1 ψ1 = (E : ℂ) := by
    dsimp only [E]; rw [osEnergyInner_self, Complex.ofReal_re]
  have hrel : ((‖osLapMap kz ψ‖ ^ 2 : ℝ) : ℂ) = -star μ⁻¹ * (E : ℂ) := by
    have h1 := osInvH2_spec kz (h1ZeroToCrossL2 u) ψ
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h1
    rw [h1, ← inner_conj_symm, hu_eq, map_smul, inner_smul_right, osLapMap_inner_h1Zero]
    change star (μ⁻¹ * -osEnergyInner kz ψ1 ψ1) = -star μ⁻¹ * (E : ℂ)
    rw [hE_C, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    ring
  let Λ : ℝ := ‖osLapMap kz ψ‖ ^ 2 / E
  have hEC_ne : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE_pos.ne'
  have hstar_inv : -star μ⁻¹ = (Λ : ℂ) := by
    dsimp only [Λ]
    rw [Complex.ofReal_div]
    exact eq_div_of_mul_eq hEC_ne hrel.symm
  have hμ_inv_Λ : μ⁻¹ = -(Λ : ℂ) := by
    have hs := congrArg star hstar_inv
    rw [star_neg, star_star, Complex.star_def, Complex.conj_ofReal] at hs
    linear_combination -hs
  have hΛ_gt : kz ^ 2 < Λ := by
    dsimp only [Λ]
    rw [lt_div_iff₀ hE_pos]
    have hE_int : E = ∫ y in (-1 : ℝ)..1, (‖deriv ψ.1 y‖ ^ 2 + kz ^ 2 * ‖ψ.1 y‖ ^ 2) := by
      dsimp only [E, ψ1]; rw [osEnergyInner_self, Complex.ofReal_re]; rfl
    rw [hE_int, osLapMap_norm_sq]
    have hi_d2 : IntervalIntegrable (fun y ↦ ‖deriv (deriv ψ.1) y‖ ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          ψ.2.isInH2Interval.isInL2Interval_deriv2).2
    have hi_d1 : IntervalIntegrable (fun y ↦ ‖deriv ψ.1 y‖ ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          (TauCeti.isInL2Interval_iff.2 ψ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv)).2
    have hi_0 : IntervalIntegrable (fun y ↦ ‖ψ.1 y‖ ^ 2) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one_channel).2
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval).2
    rw [intervalIntegral.integral_add hi_d1 (hi_0.const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hi_d2.add (hi_d1.const_mul _)) (hi_0.const_mul _),
      intervalIntegral.integral_add hi_d2 (hi_d1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hd2_pos : 0 < ∫ y in (-1 : ℝ)..1, ‖deriv (deriv ψ.1) y‖ ^ 2 := by
      rw [← TauCeti.PDE.ChannelStokes.h2ZeroComplex_norm_sq_apply]
      exact sq_pos_of_pos (norm_pos_iff.2 hψ_ne)
    have hd1_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv ψ.1 y‖ ^ 2 :=
      intervalIntegral.integral_nonneg neg_one_le_one_channel fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg kz]
  let p : ℝ := Real.sqrt (Λ - kz ^ 2)
  have hp_pos : 0 < p := Real.sqrt_pos.2 (sub_pos.2 hΛ_gt)
  have hp_sq : p ^ 2 + kz ^ 2 = Λ := by
    dsimp only [p]; rw [Real.sq_sqrt (sub_pos.2 hΛ_gt).le]; ring
  exact ⟨hμ_ne, hψ_ne, hu_eq, p, hp_pos, by rw [hp_sq, hμ_inv_Λ]⟩

private lemma exists_osEvenRoot_of_sin_cosh_add_cos_sinh_eq_zero {kz p : ℝ}
    (hkz : 0 < kz) (hp : 0 < p)
    (heq : p * Real.sin p * Real.cosh kz + kz * Real.cos p * Real.sinh kz = 0) :
    ∃ k : ℕ, p = osEvenRoot k kz := by
  have hcos : Real.cos p ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero, zero_mul, add_zero] at heq
    have hsin0 : Real.sin p = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 heq).resolve_right (Real.cosh_pos kz).ne')).resolve_left hp.ne'
    have h1 := Real.sin_sq_add_cos_sq p
    rw [hsin0, hc0] at h1; norm_num at h1
  have htan : p * Real.tan p = -kz * Real.tanh kz := by
    rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh kz ≠ 0 := (Real.cosh_pos kz).ne'
    field_simp [hcos, hch]; linarith
  let k : ℕ := ⌊p / Real.pi⌋₊
  have hdiv : 0 ≤ p / Real.pi := div_nonneg hp.le Real.pi_pos.le
  have hk_le : (k : ℝ) * Real.pi ≤ p :=
    (le_div_iff₀ Real.pi_pos).1 (Nat.floor_le hdiv)
  have hp_lt : p < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).1 (Nat.lt_floor_add_one (p / Real.pi))
  by_cases hmid : p < (k : ℝ) * Real.pi + Real.pi / 2
  · exact absurd htan (no_osEvenRoot_Ico k hkz ⟨hk_le, hmid⟩)
  · have hge : (k : ℝ) * Real.pi + Real.pi / 2 ≤ p := le_of_not_gt hmid
    have hne : p ≠ (k : ℝ) * Real.pi + Real.pi / 2 := by
      intro h0
      apply hcos
      rw [h0, show (k : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + (k : ℝ) * Real.pi by ring,
        Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    exact ⟨k, (osEvenRoot_eq_of_mem_Ioo hkz ⟨lt_of_le_of_ne hge hne.symm, hp_lt⟩ htan).symm⟩

private lemma exists_osOddRoot_of_cos_sinh_sub_sin_cosh_eq_zero {kz p : ℝ}
    (hkz : 0 < kz) (hp : 0 < p)
    (heq : p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz = 0) :
    ∃ k : ℕ, p = osOddRoot k kz := by
  let n : ℕ := ⌊p / Real.pi⌋₊
  have hdiv : 0 ≤ p / Real.pi := div_nonneg hp.le Real.pi_pos.le
  have hn_le : (n : ℝ) * Real.pi ≤ p :=
    (le_div_iff₀ Real.pi_pos).1 (Nat.floor_le hdiv)
  have hp_lt : p < ((n : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).1 (Nat.lt_floor_add_one (p / Real.pi))
  by_cases hmid : (n : ℝ) * Real.pi + Real.pi / 2 ≤ p
  · exact absurd heq (no_osOddRoot_Icc n hkz ⟨hmid, hp_lt.le⟩)
  · have hlt_mid : p < (n : ℝ) * Real.pi + Real.pi / 2 := lt_of_not_ge hmid
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_add, one_mul] at hp_lt
      exact absurd heq (no_osOddRoot_first hkz ⟨hp, hp_lt⟩)
    · have hne : p ≠ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        intro h0
        rw [h0, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, zero_mul, sub_zero] at heq
        have h1 := (mul_eq_zero.1 heq).resolve_right (Real.sinh_pos_iff.mpr hkz).ne'
        have h2 := (mul_eq_zero.1 h1).resolve_right (pow_ne_zero (k + 1) (by norm_num))
        have hpos : 0 < ((k + 1 : ℕ) : ℝ) * Real.pi := by positivity
        exact hpos.ne' h2
      have hk_gt : ((k : ℝ) + 1) * Real.pi < p := by
        have hle' : ((k : ℝ) + 1) * Real.pi ≤ p := by push_cast at hn_le; exact hn_le
        refine lt_of_le_of_ne hle' fun h0 ↦ hne ?_
        push_cast; exact h0.symm
      have hlt_mid' : p < ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by
        push_cast at hlt_mid; exact hlt_mid
      exact ⟨k, (osOddRoot_eq_of_mem_Ioo hkz ⟨hk_gt, hlt_mid'⟩ heq).symm⟩

private lemma deriv_cosh_sinh_combo (kz : ℝ) (a b : ℂ) (y : ℝ) :
    deriv (fun t : ℝ ↦ a * (Real.cosh (kz * t) : ℂ) + b * (Real.sinh (kz * t) : ℂ)) y =
      (kz : ℂ) * (a * (Real.sinh (kz * y) : ℂ) + b * (Real.cosh (kz * y) : ℂ)) := by
  have hd_ch : HasDerivAt (fun t : ℝ ↦ (Real.cosh (kz * t) : ℂ))
      ((kz : ℂ) * (Real.sinh (kz * y) : ℂ)) y := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cosh (kz * t)) (kz * Real.sinh (kz * y)) y :=
      (((hasDerivAt_id' y).const_mul kz).cosh).congr_deriv (by ring)
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
  have hd_sh : HasDerivAt (fun t : ℝ ↦ (Real.sinh (kz * t) : ℂ))
      ((kz : ℂ) * (Real.cosh (kz * y) : ℂ)) y := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.sinh (kz * t)) (kz * Real.cosh (kz * y)) y :=
      (((hasDerivAt_id' y).const_mul kz).sinh).congr_deriv (by ring)
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
  exact ((hd_ch.const_mul a).fun_add (hd_sh.const_mul b)).congr_deriv (by ring) |>.deriv

/-- **Complete eigenvector classification for `osResolvH1`** ($k_z > 0$): every nonzero eigenvector
`u ∈ H₀¹(-1, 1; ℂ)` solving `osResolvH1 kz u = μ • u` has eigenvalue `μ = λ_{m+1}(k_z)⁻¹` and is a
nonzero scalar multiple of `osModeH1 m hkz`. -/
theorem exists_osModeH1_of_osResolvH1_eq_smul {kz : ℝ} (hkz : 0 < kz)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex} (hu : u ≠ 0) {μ : ℂ}
    (hμ : osResolvH1 kz u = μ • u) :
    ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧
      μ = ((osEigenvalue (m + 1) kz : ℂ))⁻¹ ∧
      u = c • osModeH1 m hkz := by
  let ψ := osInvH2 kz (h1ZeroToCrossL2 u)
  obtain ⟨hμ_ne, hψ_ne, hu_eq, p, hp_pos, hμ_inv⟩ :=
    eigenvalue_inv_eq_neg_sq_add_of_osResolvH1 hkz hu hμ
  let lam : ℝ := -(p ^ 2 + kz ^ 2)
  have hlam_C : (lam : ℂ) = μ⁻¹ := by
    dsimp only [lam]; rw [Complex.ofReal_neg]; exact hμ_inv.symm
  have horth : ∀ v : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
      ⟪osLapMap kz ψ - (lam : ℂ) • h2ZeroToCrossL2 ψ, osLapMap kz v⟫_ℂ = 0 := fun v ↦ by
    rw [inner_sub_left, osInvH2_spec kz (h1ZeroToCrossL2 u) v, hu_eq, map_smul, inner_smul_left,
      inner_smul_left]
    have hcoe : h1ZeroToCrossL2 (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ) =
        h2ZeroToCrossL2 ψ := by
      apply MeasureTheory.Lp.ext
      filter_upwards [h1ZeroToCrossL2_coeFn (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ),
        h2ZeroToCrossL2_coeFn ψ] with y h1 h2
      exact h1.trans h2.symm
    rw [hcoe, ← hlam_C]; simp only [Complex.conj_ofReal]; ring
  obtain ⟨c₁, c₂, hc⟩ := mem_span_cosh_sinh_of_inner_osLapMap_eq_zero hkz.ne' horth
  have hden_pos : 0 < p ^ 2 + kz ^ 2 := by positivity
  have hden_ne : ((p ^ 2 + kz ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hden_pos.ne'
  let a : ℂ := c₁ / ((p ^ 2 + kz ^ 2 : ℝ) : ℂ)
  let b : ℂ := c₂ / ((p ^ 2 + kz ^ 2 : ℝ) : ℂ)
  let h : ℝ → ℂ := fun y ↦ a * (Real.cosh (kz * y) : ℂ) + b * (Real.sinh (kz * y) : ℂ)
  let w : ℝ → ℂ := fun y ↦ ψ.1 y - h y
  have hh_cd : ContDiff ℝ ⊤ h := by
    dsimp only [h]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))))
  have hh_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval h :=
    TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff (hh_cd.of_le le_top)
  have hw_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval w := ψ.2.isInH2Interval.sub hh_h2
  have hh_d2 : ∀ y : ℝ, deriv (deriv h) y = (kz : ℂ) ^ 2 * h y := fun y ↦ by
    rw [show deriv h = fun t ↦ (kz : ℂ) * (a * (Real.sinh (kz * t) : ℂ) +
        b * (Real.cosh (kz * t) : ℂ)) from funext (deriv_cosh_sinh_combo kz a b)]
    have hd_sh : HasDerivAt (fun t : ℝ ↦ (Real.sinh (kz * t) : ℂ))
        ((kz : ℂ) * (Real.cosh (kz * y) : ℂ)) y := by
      have h0 : HasDerivAt (fun t : ℝ ↦ Real.sinh (kz * t)) (kz * Real.cosh (kz * y)) y :=
        (((hasDerivAt_id' y).const_mul kz).sinh).congr_deriv (by ring)
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
    have hd_ch : HasDerivAt (fun t : ℝ ↦ (Real.cosh (kz * t) : ℂ))
        ((kz : ℂ) * (Real.sinh (kz * y) : ℂ)) y := by
      have h0 : HasDerivAt (fun t : ℝ ↦ Real.cosh (kz * t)) (kz * Real.sinh (kz * y)) y :=
        (((hasDerivAt_id' y).const_mul kz).cosh).congr_deriv (by ring)
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
    exact (((hd_sh.const_mul a).fun_add (hd_ch.const_mul b)).const_mul (kz : ℂ)).congr_deriv
      (by dsimp only [h]; ring) |>.deriv
  have hw_ode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv w) y + (p : ℂ) ^ 2 * w y = 0 := by
    have hLp : ((osLapMap kz ψ - (lam : ℂ) • h2ZeroToCrossL2 ψ :
          TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        ((c₁ • coshCrossL2 kz + c₂ • sinhCrossL2 kz :
          TauCeti.PDE.ChannelStokes.CrossSectionL2) : ℝ → ℂ) := by rw [hc]
    have hd2_sub : deriv (deriv w) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        deriv (deriv ψ.1) - deriv (deriv h) := by
      have hw_eq : w = ψ.1 + (-1 : ℂ) • h := funext fun y ↦ by dsimp [w]; ring
      rw [hw_eq]
      filter_upwards [deriv2_add_ae_of_isInH2 ψ.2.isInH2Interval (hh_h2.const_smul (-1 : ℂ)),
        deriv2_smul_ae_of_isInH2 hh_h2 (-1 : ℂ)] with y h1 h2
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
    filter_upwards [hd2_sub, hLp,
      MeasureTheory.Lp.coeFn_sub (osLapMap kz ψ) ((lam : ℂ) • h2ZeroToCrossL2 ψ),
      osLapMap_coeFn kz ψ, MeasureTheory.Lp.coeFn_smul (lam : ℂ) (h2ZeroToCrossL2 ψ),
      h2ZeroToCrossL2_coeFn ψ,
      MeasureTheory.Lp.coeFn_add (c₁ • coshCrossL2 kz) (c₂ • sinhCrossL2 kz),
      MeasureTheory.Lp.coeFn_smul c₁ (coshCrossL2 kz),
      MeasureTheory.Lp.coeFn_smul c₂ (sinhCrossL2 kz),
      coshCrossL2_coeFn kz, sinhCrossL2_coeFn kz] with
      y hd2 hy_eq hsub hlap hsm_lam hψ_coe hadd hsm1 hsm2 hch hsh
    rw [hsub, Pi.sub_apply, hlap, hsm_lam, Pi.smul_apply, smul_eq_mul, hψ_coe,
      hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hch, hsh] at hy_eq
    have hc1 : c₁ = ((p ^ 2 + kz ^ 2 : ℝ) : ℂ) * a := by
      dsimp only [a]; rw [mul_div_cancel₀ _ hden_ne]
    have hc2 : c₂ = ((p ^ 2 + kz ^ 2 : ℝ) : ℂ) * b := by
      dsimp only [b]; rw [mul_div_cancel₀ _ hden_ne]
    rw [hd2, Pi.sub_apply, hh_d2 y]
    dsimp only [w, h, lam] at hy_eq ⊢
    rw [hc1, hc2] at hy_eq
    push_cast at hy_eq ⊢
    linear_combination hy_eq
  have hm_neg1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, neg_one_le_one_channel⟩
  have hm_pos1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨neg_one_le_one_channel, le_rfl⟩
  obtain ⟨_, hψ_neg1, hψ_pos1, hdψ_neg1, hdψ_pos1⟩ :=
    TauCeti.PDE.ChannelStokes.isInH2ZeroInterval_iff.1 ψ.2
  have hw_pos1 : w 1 = -(a * (Real.cosh kz : ℂ) + b * (Real.sinh kz : ℂ)) := by
    dsimp only [w, h]; rw [hψ_pos1, mul_one]; ring
  have hw_neg1 : w (-1) = -(a * (Real.cosh kz : ℂ) - b * (Real.sinh kz : ℂ)) := by
    dsimp only [w, h]
    rw [hψ_neg1, mul_neg, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]; ring
  have hdw_eq : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin w (Set.Icc (-1 : ℝ) 1) y =
        derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1) y - deriv h y := fun y hy ↦ by
    have hd_ψ : HasDerivWithinAt ψ.1 (derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1) y)
        (Set.Icc (-1 : ℝ) 1) y :=
      ψ.2.isInH2Interval.hasDerivWithinAt hy
    have hd_h : HasDerivWithinAt h (deriv h y) (Set.Icc (-1 : ℝ) 1) y :=
      ((hh_cd.of_le le_top : ContDiff ℝ 1 h).differentiable
        one_ne_zero y).hasDerivAt.hasDerivWithinAt
    exact (hd_ψ.sub hd_h).derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy)
  have hdw_pos1 : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 =
      -(kz : ℂ) * (a * (Real.sinh kz : ℂ) + b * (Real.cosh kz : ℂ)) := by
    rw [hdw_eq 1 hm_pos1, hdψ_pos1, deriv_cosh_sinh_combo kz a b 1, mul_one]; ring
  have hdw_neg1 : derivWithin w (Set.Icc (-1 : ℝ) 1) (-1) =
      -(kz : ℂ) * (-a * (Real.sinh kz : ℂ) + b * (Real.cosh kz : ℂ)) := by
    rw [hdw_eq (-1) hm_neg1, hdψ_neg1, deriv_cosh_sinh_combo kz a b (-1), mul_neg,
      Real.sinh_neg, Real.cosh_neg, Complex.ofReal_neg]; ring
  have hwr := wronskian_const_of_d2_add_sq_mul_eq_zero p hw_h2 hw_ode hm_neg1 hm_pos1
  rw [hw_neg1, hw_pos1, hdw_neg1, hdw_pos1] at hwr
  simp only [mul_one, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at hwr
  have heq_a : (2 : ℂ) * a *
      (((p * Real.sin p * Real.cosh kz + kz * Real.cos p * Real.sinh kz : ℝ) : ℂ)) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul]; linear_combination hwr.2
  have heq_b : (2 : ℂ) * b *
      (((p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz : ℝ) : ℂ)) = 0 := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]; linear_combination hwr.1
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hab0
    push Not at hab0
    obtain ⟨ha0, hb0⟩ := hab0
    have hw1_0 : w 1 = 0 := by rw [hw_pos1, ha0, hb0]; ring
    have hdw1_0 : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 = 0 := by rw [hdw_pos1, ha0, hb0]; ring
    have hw_zero := eq_zero_of_d2_add_sq_mul_eq_zero_ivp hp_pos.ne' hw_h2 hw_ode hw1_0 hdw1_0
    apply hψ_ne
    ext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have hwy : ψ.1 y - h y = 0 := hw_zero hy
      have hhy : h y = 0 := by dsimp [h]; rw [ha0, hb0]; ring
      exact sub_eq_zero.1 (by rwa [hhy] at hwy)
    · exact ψ.3 y hy
  let F_ev : ℝ := p * Real.sin p * Real.cosh kz + kz * Real.cos p * Real.sinh kz
  let F_od : ℝ := p * Real.cos p * Real.sinh kz - kz * Real.sin p * Real.cosh kz
  rcases hab_ne with ha_ne | hb_ne
  · have hF_ev : F_ev = 0 := by
      have hC : (F_ev : ℂ) = 0 :=
        (mul_eq_zero.1 heq_a).resolve_left (mul_ne_zero two_ne_zero ha_ne)
      exact Complex.ofReal_eq_zero.1 hC
    obtain ⟨k, rfl⟩ := exists_osEvenRoot_of_sin_cosh_add_cos_sinh_eq_zero hkz hp_pos hF_ev
    have hb0 : b = 0 := by
      have hmem_k := osEvenRoot_mem_Ioo k hkz
      have hF_od_ne : F_od ≠ 0 :=
        no_osOddRoot_Icc k hkz ⟨hmem_k.1.le, hmem_k.2.le⟩
      have h2b : (2 : ℂ) * b = 0 :=
        (mul_eq_zero.1 heq_b).resolve_right (Complex.ofReal_ne_zero.2 hF_od_ne)
      exact (mul_eq_zero.1 h2b).resolve_left two_ne_zero
    let m : ℕ := 2 * k
    have hm_odd : Odd (m + 1) := ⟨k, rfl⟩
    have hp_m : osRoot (m + 1) kz = osEvenRoot k kz := osRoot_two_mul_add_one k kz
    have hA_pos : 0 < osEvenCoeff (m + 1) kz := osEvenCoeff_pos hm_odd hkz
    have hcos_ne : Real.cos (osEvenRoot k kz) ≠ 0 := osEvenRoot_cos_ne_zero k hkz
    have hch_ne : Real.cosh kz ≠ 0 := (Real.cosh_pos kz).ne'
    let α : ℂ := -a * (Real.cosh kz : ℂ) /
      ((osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz) : ℝ) : ℂ)
    have hα_ne : α ≠ 0 := div_ne_zero
      (mul_ne_zero (neg_ne_zero.2 ha_ne) (Complex.ofReal_ne_zero.2 hch_ne))
      (Complex.ofReal_ne_zero.2 (mul_ne_zero hA_pos.ne' hcos_ne))
    have hψ_eq_mode : ψ = α • osModeH2 m hkz := by
      let W : ℝ → ℂ := fun y ↦ w y - α * ((osEvenCoeff (m + 1) kz *
        Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ)
      have htrig_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦
          α * ((osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))
      have hW_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval W :=
        hw_h2.sub (TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff (htrig_cd.of_le le_top))
      have htrig_d1 : ∀ y : ℝ, deriv (fun t : ℝ ↦
          α * ((osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz * t) : ℝ) : ℂ)) y =
          α * ((-osEvenCoeff (m + 1) kz * osEvenRoot k kz *
            Real.sin (osEvenRoot k kz * y) : ℝ) : ℂ) := fun y ↦ by
        have h0 : HasDerivAt (fun t : ℝ ↦ osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz * t))
            (-osEvenCoeff (m + 1) kz * osEvenRoot k kz * Real.sin (osEvenRoot k kz * y)) y :=
          (((hasDerivAt_id' y).const_mul (osEvenRoot k kz)).cos.const_mul
            (osEvenCoeff (m + 1) kz)).congr_deriv (by ring)
        exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul α).deriv
      have htrig_d2 : ∀ y : ℝ, deriv (deriv (fun t : ℝ ↦
          α * ((osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz * t) : ℝ) : ℂ))) y =
          -((osEvenRoot k kz : ℂ) ^ 2) * (α * ((osEvenCoeff (m + 1) kz *
            Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ)) := fun y ↦ by
        rw [funext htrig_d1]
        have h0 : HasDerivAt (fun t : ℝ ↦ -osEvenCoeff (m + 1) kz * osEvenRoot k kz *
              Real.sin (osEvenRoot k kz * t))
            (-(osEvenRoot k kz ^ 2) * (osEvenCoeff (m + 1) kz *
              Real.cos (osEvenRoot k kz * y))) y :=
          (((hasDerivAt_id' y).const_mul (osEvenRoot k kz)).sin.const_mul
            (-osEvenCoeff (m + 1) kz * osEvenRoot k kz)).congr_deriv (by ring)
        have hd : deriv (fun t : ℝ ↦ α * ((-osEvenCoeff (m + 1) kz * osEvenRoot k kz *
              Real.sin (osEvenRoot k kz * t) : ℝ) : ℂ)) y =
            α * ((-(osEvenRoot k kz ^ 2) * (osEvenCoeff (m + 1) kz *
              Real.cos (osEvenRoot k kz * y)) : ℝ) : ℂ) :=
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul α).deriv
        rw [hd]; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring
      have hW_ode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          deriv (deriv W) y + (osEvenRoot k kz : ℂ) ^ 2 * W y = 0 := by
        let trig := fun y : ℝ ↦ α * ((osEvenCoeff (m + 1) kz *
          Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ)
        have htrig_h2 := TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff
          (htrig_cd.of_le le_top)
        have hW_add : W = w + (-1 : ℂ) • trig := funext fun y ↦ by dsimp [W, trig]; ring
        filter_upwards [hw_ode,
          hW_add ▸ deriv2_add_ae_of_isInH2 hw_h2 (htrig_h2.const_smul (-1 : ℂ)),
          deriv2_smul_ae_of_isInH2 htrig_h2 (-1 : ℂ)] with y hwo hd_add hd_sm
        rw [hd_add, Pi.add_apply, hd_sm, Pi.smul_apply, smul_eq_mul, htrig_d2 y]
        dsimp only [W, trig]
        linear_combination hwo
      have hW_pos1 : W 1 = 0 := by
        dsimp only [W, α]
        rw [hw_pos1, hb0, zero_mul, add_zero, mul_one]
        have h1 : ((osEvenCoeff (m + 1) kz * Real.cos (osEvenRoot k kz) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (mul_ne_zero hA_pos.ne' hcos_ne)
        field_simp [h1]; ring
      have hdW_pos1 : derivWithin W (Set.Icc (-1 : ℝ) 1) 1 = 0 := by
        let trig := fun y : ℝ ↦ α * ((osEvenCoeff (m + 1) kz *
          Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ)
        have hd_w : HasDerivWithinAt w (derivWithin w (Set.Icc (-1 : ℝ) 1) 1)
            (Set.Icc (-1 : ℝ) 1) 1 :=
          hw_h2.hasDerivWithinAt hm_pos1
        have hd_t : HasDerivWithinAt trig (deriv trig 1) (Set.Icc (-1 : ℝ) 1) 1 :=
          ((htrig_cd.of_le le_top : ContDiff ℝ 1 trig).differentiable
            one_ne_zero 1).hasDerivAt.hasDerivWithinAt
        have hdW := (hd_w.sub hd_t).derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 hm_pos1)
        change derivWithin (w - trig) (Set.Icc (-1 : ℝ) 1) 1 = 0
        rw [hdW, hdw_pos1, hb0, zero_mul, add_zero, htrig_d1 1, mul_one]
        dsimp only [α]
        have hAC : (osEvenCoeff (m + 1) kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA_pos.ne'
        have hcosC : (Real.cos (osEvenRoot k kz) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcos_ne
        have hF_C : ((osEvenRoot k kz * Real.sin (osEvenRoot k kz) * Real.cosh kz +
            kz * Real.cos (osEvenRoot k kz) * Real.sinh kz : ℝ) : ℂ) = 0 := by
          exact_mod_cast hF_ev
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] at hF_C ⊢
        field_simp [hAC, hcosC]
        linear_combination -a * hF_C
      have hW_zero := eq_zero_of_d2_add_sq_mul_eq_zero_ivp (osEvenRoot_pos k hkz).ne'
        hW_h2 hW_ode hW_pos1 hdW_pos1
      ext y
      by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · have hWy : w y - α * ((osEvenCoeff (m + 1) kz *
            Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ) = 0 := hW_zero hy
        have hψy : ψ.1 y = h y + α * ((osEvenCoeff (m + 1) kz *
            Real.cos (osEvenRoot k kz * y) : ℝ) : ℂ) := by
          dsimp only [w] at hWy; linear_combination hWy
        change ψ.1 y = α * (osModeH2 m hkz).1 y
        rw [osModeH2_apply_of_mem hkz m hy, osMode_of_odd hm_odd, hp_m, hψy]
        dsimp only [h, α]
        rw [hb0, zero_mul, add_zero]
        have hAC : (osEvenCoeff (m + 1) kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA_pos.ne'
        have hcosC : (Real.cos (osEvenRoot k kz) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcos_ne
        have hchC : (Real.cosh kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hch_ne
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
        field_simp [hAC, hcosC, hchC]; ring
      · change ψ.1 y = α * (osModeH2 m hkz).1 y
        rw [ψ.3 y hy, (osModeH2 m hkz).3 y hy, mul_zero]
    refine ⟨m, μ⁻¹ * α, mul_ne_zero (inv_ne_zero hμ_ne) hα_ne, ?_, ?_⟩
    · have hlam_m : osEigenvalue (m + 1) kz = lam := by
        rw [osEigenvalue_def, hp_m]
      rw [hlam_m, hlam_C, inv_inv]
    · rw [hu_eq]; change μ⁻¹ • TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ = _
      rw [hψ_eq_mode, map_smul, smul_smul]; rfl
  · have hF_od : F_od = 0 := by
      have hC : (F_od : ℂ) = 0 :=
        (mul_eq_zero.1 heq_b).resolve_left (mul_ne_zero two_ne_zero hb_ne)
      exact Complex.ofReal_eq_zero.1 hC
    obtain ⟨k, rfl⟩ := exists_osOddRoot_of_cos_sinh_sub_sin_cosh_eq_zero hkz hp_pos hF_od
    have ha0 : a = 0 := by
      have hmem_k := osOddRoot_mem_Ioo k hkz
      have hmem_Ico : osOddRoot k kz ∈
          Set.Ico (((k + 1 : ℕ) : ℝ) * Real.pi) (((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) :=
        ⟨by push_cast; exact hmem_k.1.le, by push_cast; exact hmem_k.2⟩
      have htan_ne := no_osEvenRoot_Ico (k + 1) hkz hmem_Ico
      have hF_ev_ne : F_ev ≠ 0 := by
        intro h0
        apply htan_ne
        have hcos : Real.cos (osOddRoot k kz) ≠ 0 := by
          intro hc0
          dsimp only [F_ev] at h0
          rw [hc0, mul_zero, zero_mul, add_zero] at h0
          have hs0 : Real.sin (osOddRoot k kz) = 0 :=
            (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right
              (Real.cosh_pos kz).ne')).resolve_left (osOddRoot_pos k hkz).ne'
          exact osOddRoot_sin_ne_zero k hkz hs0
        have hch := (Real.cosh_pos kz).ne'
        rw [Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
        field_simp [hcos, hch]; dsimp only [F_ev] at h0; linarith
      have h2a : (2 : ℂ) * a = 0 :=
        (mul_eq_zero.1 heq_a).resolve_right (Complex.ofReal_ne_zero.2 hF_ev_ne)
      exact (mul_eq_zero.1 h2a).resolve_left two_ne_zero
    let m : ℕ := 2 * k + 1
    have hm_even : Even (m + 1) := ⟨k + 1, by dsimp [m]; ring⟩
    have hm2 : 2 ≤ m + 1 := by dsimp [m]; omega
    have hp_m : osRoot (m + 1) kz = osOddRoot k kz := by
      dsimp [m]; exact osRoot_two_mul_add_two k kz
    have hB_pos : 0 < osOddCoeff (m + 1) kz := osOddCoeff_pos hm2 hm_even hkz
    have hsin_ne : Real.sin (osOddRoot k kz) ≠ 0 := osOddRoot_sin_ne_zero k hkz
    have hsh_ne : Real.sinh kz ≠ 0 := (Real.sinh_pos_iff.mpr hkz).ne'
    let β : ℂ := -b * (Real.sinh kz : ℂ) /
      ((osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz) : ℝ) : ℂ)
    have hβ_ne : β ≠ 0 := div_ne_zero
      (mul_ne_zero (neg_ne_zero.2 hb_ne) (Complex.ofReal_ne_zero.2 hsh_ne))
      (Complex.ofReal_ne_zero.2 (mul_ne_zero hB_pos.ne' hsin_ne))
    have hψ_eq_mode : ψ = β • osModeH2 m hkz := by
      let W : ℝ → ℂ := fun y ↦ w y - β * ((osOddCoeff (m + 1) kz *
        Real.sin (osOddRoot k kz * y) : ℝ) : ℂ)
      have htrig_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦
          β * ((osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz * y) : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
      have hW_h2 : TauCeti.PDE.ChannelStokes.IsInH2Interval W :=
        hw_h2.sub (TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff (htrig_cd.of_le le_top))
      have htrig_d1 : ∀ y : ℝ, deriv (fun t : ℝ ↦
          β * ((osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz * t) : ℝ) : ℂ)) y =
          β * ((osOddCoeff (m + 1) kz * osOddRoot k kz *
            Real.cos (osOddRoot k kz * y) : ℝ) : ℂ) := fun y ↦ by
        have h0 : HasDerivAt (fun t : ℝ ↦ osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz * t))
            (osOddCoeff (m + 1) kz * osOddRoot k kz * Real.cos (osOddRoot k kz * y)) y :=
          (((hasDerivAt_id' y).const_mul (osOddRoot k kz)).sin.const_mul
            (osOddCoeff (m + 1) kz)).congr_deriv (by ring)
        exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul β).deriv
      have htrig_d2 : ∀ y : ℝ, deriv (deriv (fun t : ℝ ↦
          β * ((osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz * t) : ℝ) : ℂ))) y =
          -((osOddRoot k kz : ℂ) ^ 2) * (β * ((osOddCoeff (m + 1) kz *
            Real.sin (osOddRoot k kz * y) : ℝ) : ℂ)) := fun y ↦ by
        rw [funext htrig_d1]
        have h0 : HasDerivAt (fun t : ℝ ↦ osOddCoeff (m + 1) kz * osOddRoot k kz *
              Real.cos (osOddRoot k kz * t))
            (-(osOddRoot k kz ^ 2) * (osOddCoeff (m + 1) kz *
              Real.sin (osOddRoot k kz * y))) y :=
          (((hasDerivAt_id' y).const_mul (osOddRoot k kz)).cos.const_mul
            (osOddCoeff (m + 1) kz * osOddRoot k kz)).congr_deriv (by ring)
        have hd : deriv (fun t : ℝ ↦ β * ((osOddCoeff (m + 1) kz * osOddRoot k kz *
              Real.cos (osOddRoot k kz * t) : ℝ) : ℂ)) y =
            β * ((-(osOddRoot k kz ^ 2) * (osOddCoeff (m + 1) kz *
              Real.sin (osOddRoot k kz * y)) : ℝ) : ℂ) :=
          ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).const_mul β).deriv
        rw [hd]; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring
      have hW_ode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
          deriv (deriv W) y + (osOddRoot k kz : ℂ) ^ 2 * W y = 0 := by
        let trig := fun y : ℝ ↦ β * ((osOddCoeff (m + 1) kz *
          Real.sin (osOddRoot k kz * y) : ℝ) : ℂ)
        have htrig_h2 := TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff
          (htrig_cd.of_le le_top)
        have hW_add : W = w + (-1 : ℂ) • trig := funext fun y ↦ by dsimp [W, trig]; ring
        filter_upwards [hw_ode,
          hW_add ▸ deriv2_add_ae_of_isInH2 hw_h2 (htrig_h2.const_smul (-1 : ℂ)),
          deriv2_smul_ae_of_isInH2 htrig_h2 (-1 : ℂ)] with y hwo hd_add hd_sm
        rw [hd_add, Pi.add_apply, hd_sm, Pi.smul_apply, smul_eq_mul, htrig_d2 y]
        dsimp only [W, trig]
        linear_combination hwo
      have hW_pos1 : W 1 = 0 := by
        dsimp only [W, β]
        rw [hw_pos1, ha0, zero_mul, zero_add, mul_one]
        have h1 : ((osOddCoeff (m + 1) kz * Real.sin (osOddRoot k kz) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (mul_ne_zero hB_pos.ne' hsin_ne)
        field_simp [h1]; ring
      have hdW_pos1 : derivWithin W (Set.Icc (-1 : ℝ) 1) 1 = 0 := by
        let trig := fun y : ℝ ↦ β * ((osOddCoeff (m + 1) kz *
          Real.sin (osOddRoot k kz * y) : ℝ) : ℂ)
        have hd_w : HasDerivWithinAt w (derivWithin w (Set.Icc (-1 : ℝ) 1) 1)
            (Set.Icc (-1 : ℝ) 1) 1 :=
          hw_h2.hasDerivWithinAt hm_pos1
        have hd_t : HasDerivWithinAt trig (deriv trig 1) (Set.Icc (-1 : ℝ) 1) 1 :=
          ((htrig_cd.of_le le_top : ContDiff ℝ 1 trig).differentiable
            one_ne_zero 1).hasDerivAt.hasDerivWithinAt
        have hdW := (hd_w.sub hd_t).derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 hm_pos1)
        change derivWithin (w - trig) (Set.Icc (-1 : ℝ) 1) 1 = 0
        rw [hdW, hdw_pos1, ha0, zero_mul, zero_add, htrig_d1 1, mul_one]
        dsimp only [β]
        have hBC : (osOddCoeff (m + 1) kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB_pos.ne'
        have hsinC : (Real.sin (osOddRoot k kz) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin_ne
        have hF_C : ((osOddRoot k kz * Real.cos (osOddRoot k kz) * Real.sinh kz -
            kz * Real.sin (osOddRoot k kz) * Real.cosh kz : ℝ) : ℂ) = 0 := by
          exact_mod_cast hF_od
        simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hF_C ⊢
        field_simp [hBC, hsinC]
        linear_combination b * hF_C
      have hW_zero := eq_zero_of_d2_add_sq_mul_eq_zero_ivp (osOddRoot_pos k hkz).ne'
        hW_h2 hW_ode hW_pos1 hdW_pos1
      ext y
      by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · have hWy : w y - β * ((osOddCoeff (m + 1) kz *
            Real.sin (osOddRoot k kz * y) : ℝ) : ℂ) = 0 := hW_zero hy
        have hψy : ψ.1 y = h y + β * ((osOddCoeff (m + 1) kz *
            Real.sin (osOddRoot k kz * y) : ℝ) : ℂ) := by
          dsimp only [w] at hWy; linear_combination hWy
        change ψ.1 y = β * (osModeH2 m hkz).1 y
        rw [osModeH2_apply_of_mem hkz m hy, osMode_of_even hm_even, hp_m, hψy]
        dsimp only [h, β]
        rw [ha0, zero_mul, zero_add]
        have hBC : (osOddCoeff (m + 1) kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hB_pos.ne'
        have hsinC : (Real.sin (osOddRoot k kz) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin_ne
        have hshC : (Real.sinh kz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsh_ne
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
        field_simp [hBC, hsinC, hshC]; ring
      · change ψ.1 y = β * (osModeH2 m hkz).1 y
        rw [ψ.3 y hy, (osModeH2 m hkz).3 y hy, mul_zero]
    refine ⟨m, μ⁻¹ * β, mul_ne_zero (inv_ne_zero hμ_ne) hβ_ne, ?_, ?_⟩
    · have hlam_m : osEigenvalue (m + 1) kz = lam := by
        rw [osEigenvalue_def, hp_m]
      rw [hlam_m, hlam_C, inv_inv]
    · rw [hu_eq]; change μ⁻¹ • TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL ψ = _
      rw [hψ_eq_mode, map_smul, smul_smul]; rfl

/-! ### Section 4: Energy Completeness, `HilbertBasis`, Parseval's Identity & Modal Expansion -/

/-- Embedded Orr--Sommerfeld mode in the Hilbert space `osEnergySubspace kz`. -/
def osEnergyBasisVec {kz : ℝ} (hkz : 0 < kz) (m : ℕ) : osEnergySubspace kz :=
  osEnergyEquiv kz (osModeH1 m hkz)

/-- Orthonormality of `{osEnergyBasisVec hkz m}_{m : ℕ}` in `osEnergySubspace kz`. -/
theorem orthonormal_osEnergyBasisVec {kz : ℝ} (hkz : 0 < kz) :
    Orthonormal ℂ (osEnergyBasisVec hkz) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [osEnergyBasisVec, osEnergyBasisVec, inner_osEnergyEquiv, osEnergyInner_osModeH1]

/-- **Energy completeness in `H₀¹(-1, 1; ℂ)`** (`App. H`, line 2713): if `u ∈ H1ZeroComplex` is
orthogonal to every `osModeH1 m hkz` ($k_z > 0$) in `osEnergyInner kz`, then `u = 0`. -/
theorem eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero {kz : ℝ} (hkz : 0 < kz)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex}
    (horth : ∀ m : ℕ, osEnergyInner kz (osModeH1 m hkz) u = 0) : u = 0 := by
  obtain ⟨s, b, nu, hb_coe, _, h_eig⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_osResolvEnergy kz)
      (isSymmetric_osResolvEnergy kz)
      (ker_osResolvEnergy_eq_bot hkz.ne')
  let z : osEnergySubspace kz := osEnergyEquiv kz u
  have hz_orth : ∀ i : s, ⟪b i, z⟫_ℂ = 0 := fun i ↦ by
    obtain ⟨hmem_eig, hne_i⟩ := h_eig i
    have hi_eq : osResolvEnergy kz (i : osEnergySubspace kz) = nu i • (i : osEnergySubspace kz) :=
      Module.End.mem_eigenspace_iff.1 hmem_eig
    obtain ⟨w, hw⟩ := (osEnergyEquiv kz).surjective (i : osEnergySubspace kz)
    have hw_ne : w ≠ 0 := fun h0 ↦ hne_i (by rw [← hw, h0, map_zero])
    have hw_eig : osResolvH1 kz w = nu i • w := (osEnergyEquiv kz).injective <| by
      rw [← osResolvEnergy_osEnergyEquiv, hw, hi_eq, map_smul, hw]
    obtain ⟨m, c, _, _, rfl⟩ := exists_osModeH1_of_osResolvH1_eq_smul hkz hw_ne hw_eig
    have hbi : b i = c • osEnergyBasisVec hkz m := by
      rw [hb_coe, ← hw, map_smul]; rfl
    rw [hbi, inner_smul_left, osEnergyBasisVec, inner_osEnergyEquiv, horth m, mul_zero]
  have hz0 : z = 0 := b.repr.injective <| Subtype.ext <| funext fun i ↦ by
    rw [b.repr_apply_apply, hz_orth i, map_zero]; rfl
  exact (osEnergyEquiv kz).injective (by simpa only [z, map_zero] using hz0)

/-- Integral-form completeness of `{osMode m kz}_{m ≥ 1}` on `H1ZeroComplex` for $k_z > 0$. -/
theorem eq_zero_of_forall_integral_osMode_energy_eq_zero {kz : ℝ} (hkz : 0 < kz)
    {u : TauCeti.PDE.ChannelStokes.H1ZeroComplex}
    (horth : ∀ m : ℕ, 1 ≤ m →
      ∫ y in (-1 : ℝ)..1,
        (((deriv (osMode m kz) y : ℝ) : ℂ) * deriv u.1 y +
          (kz : ℂ) ^ 2 * (((osMode m kz y : ℝ) : ℂ) * u.1 y)) = 0) :
    u = 0 := by
  refine eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero hkz fun m ↦ ?_
  rw [osEnergyInner_def, ← horth (m + 1) (Nat.le_add_left 1 m)]
  refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
  have hm_val : (osModeH1 m hkz).1 = osModeExt m kz := rfl
  rw [hm_val, deriv_osModeExt_of_mem_Ioo m kz hy,
    osModeExt_eq_of_mem m kz (Ioo_subset_Icc_self hy),
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Orthogonal complement of `span {osEnergyBasisVec hkz m}` in `osEnergySubspace kz` is `⊥`. -/
theorem orthogonal_span_osEnergyBasisVec_eq_bot {kz : ℝ} (hkz : 0 < kz) :
    (Submodule.span ℂ (Set.range (osEnergyBasisVec hkz)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨u, rfl⟩ := (osEnergyEquiv kz).surjective z
  have hu0 : u = 0 := eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero hkz fun m ↦ by
    have h0 : ⟪osEnergyBasisVec hkz m, osEnergyEquiv kz u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hz (osEnergyBasisVec hkz m)
        (Submodule.subset_span ⟨m, rfl⟩)
    rwa [osEnergyBasisVec, inner_osEnergyEquiv] at h0
  rw [hu0, map_zero]

/-- **Orr--Sommerfeld energy `HilbertBasis`** (`App. H`, line 2713): the embedded Orr--Sommerfeld
eigenmodes form a complete orthonormal `HilbertBasis` of `osEnergySubspace kz` for every $k_z > 0$.
-/
def osEnergyHilbertBasis {kz : ℝ} (hkz : 0 < kz) :
    HilbertBasis ℕ ℂ (osEnergySubspace kz) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_osEnergyBasisVec hkz)
    (orthogonal_span_osEnergyBasisVec_eq_bot hkz)

@[simp, grind =]
theorem osEnergyHilbertBasis_apply {kz : ℝ} (hkz : 0 < kz) (m : ℕ) :
    osEnergyHilbertBasis hkz m = osEnergyBasisVec hkz m := by
  rw [osEnergyHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Orr--Sommerfeld energy Parseval identity**: for every `u ∈ H₀¹(-1, 1; ℂ)` and $k_z > 0$,
`∑_{m ≥ 0} ‖⟨φ_{m+1}, u⟩_{OS}‖² = ⟨u, u⟩_{OS}`. -/
theorem hasSum_osModeH1_energy_sq {kz : ℝ} (hkz : 0 < kz)
    (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    HasSum (fun m : ℕ ↦ ‖osEnergyInner kz (osModeH1 m hkz) u‖ ^ 2)
      (osEnergyInner kz u u).re := by
  have hparseval := (osEnergyHilbertBasis hkz).hasSum_norm_sq_inner (osEnergyEquiv kz u)
  have hcoef : (fun m : ℕ ↦ ‖⟪osEnergyHilbertBasis hkz m, osEnergyEquiv kz u⟫_ℂ‖ ^ 2) =
      fun m : ℕ ↦ ‖osEnergyInner kz (osModeH1 m hkz) u‖ ^ 2 := funext fun m ↦ by
    rw [osEnergyHilbertBasis_apply, osEnergyBasisVec, inner_osEnergyEquiv]
  have hnorm : ‖osEnergyEquiv kz u‖ ^ 2 = (osEnergyInner kz u u).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_osEnergyEquiv, RCLike.re_to_complex]
  rwa [hcoef, hnorm] at hparseval

/-- **Unconditional `H₀¹` modal expansion in Orr--Sommerfeld eigenfunctions** (`\label{eq.Galerkin}`
foundation): every `u ∈ H1ZeroComplex` expands unconditionally in `H1ZeroComplex` norm as
`∑_{m ≥ 0} ⟨φ_{m+1}, u⟩_{OS} • φ_{m+1}`. -/
theorem hasSum_osModeH1_expansion {kz : ℝ} (hkz : 0 < kz)
    (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) :
    HasSum (fun m : ℕ ↦ osEnergyInner kz (osModeH1 m hkz) u • osModeH1 m hkz) u := by
  have hsum := (osEnergyHilbertBasis hkz).hasSum_repr (osEnergyEquiv kz u)
  have mapped := hsum.map (osEnergyEquiv kz).symm.toContinuousLinearMap
    (osEnergyEquiv kz).symm.continuous
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, map_smul,
    osEnergyHilbertBasis_apply, HilbertBasis.repr_apply_apply, osEnergyBasisVec,
    inner_osEnergyEquiv, ContinuousLinearEquiv.symm_apply_apply] using mapped

end Papers.arxiv_2602_09137

end
