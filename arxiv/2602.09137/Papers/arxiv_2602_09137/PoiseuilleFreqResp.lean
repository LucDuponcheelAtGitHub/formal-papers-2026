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

public import Papers.arxiv_2602_09137.HelmholtzDerivOps
public import Papers.arxiv_2602_09137.PoiseuilleOperatorParity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Poiseuille Streamwise-Constant Frequency-Response Operator, Range, and ODE Uniqueness

Formalization of the bounded `3 × 3` Poiseuille channel frequency-response operator at
`(k_x = 0, ω = 0)` (`poiseuilleFreqRespZero`), its checkerboard parity structure and Hilbert
adjoint invariance (`App. G`, Eqs. `(G2)`–`(G4)`), its PDE solution property, the orthogonal
complement of `Δ_ξ(H₀²)` (`span {cosh(ξ y), sinh(ξ y)}`), and `H²` Wronskian ODE uniqueness for
`w'' + p² w = 0`, proved under standard Lean axioms.

## Main declarations

* `poiseuilleFreqRespZeroMat`, `poiseuilleFreqRespZero`, `poiseuilleFreqRespZeroLp`:
  bounded `(u, v, w)` Poiseuille frequency-response operator at `k_x = 0, c = 0`.
* `isParityBlock3_poiseuilleFreqRespZero`, `isParityBlock3_poiseuilleFreqRespZero_comp_adjoint`,
  `isEvenOp_diagScale3_poiseuilleFreqRespZero`, `isEvenOp_signedParity3Lp_poiseuilleFreqRespZero`,
  `poiseuilleFreqRespZero_simple_eigenmode_parity`:
  checkerboard parity, `diag(I, Q_*, I)` similarity, `G`, `G ∘ G†`, `G† ∘ G` invariance, and
  simple-eigenmode wall-normal parity on Poiseuille flow.
* `poiseuilleFreqRespZero_strong_sol`: weak biharmonic `(1/Re) Δ² v = k_z² d_v + i k_z ∂_y d_w`,
  strong streamwise momentum `(1/Re) Δ u + 2 y v + d_u = 0`, and `∂_y v + i k_z w = 0`.
* `coshCrossL2`, `sinhCrossL2`, `orth_range_osLapMap_eq_span_cosh_sinh`: exact orthogonal
  complement of `range (osLapMap ξ)` in `CrossSectionL2`.
* `eq_zero_of_d2_add_sq_mul_eq_zero_ivp`, `eq_zero_of_d2_add_sq_mul_eq_zero_bvp`:
  `H²(-1, 1; ℂ)` Wronskian uniqueness for `w'' + p² w = 0`.

## Source correspondence

* Appendix G (`\label{app.GalilTrEven}`, Eqs. `(G2)`–`(G4)`) and Appendix H
  (`\label{app.OS-Sq-modes}`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Bounded `3 × 3` Poiseuille Frequency-Response Operator at `k_x = 0, c = 0` -/

section PoiseuilleFreqRespZero

/-- Componentwise bounded `3 × 3` Poiseuille frequency-response matrix at `(k_x = 0, ω = 0)`
mapping `(d_u, d_v, d_w) ↦ (u, v, w)` without division by `Re` or `k_z` (`App. G`). -/
def poiseuilleFreqRespZeroMat (Re k_z : ℝ) :
    Fin 3 → Fin 3 →
      (TauCeti.PDE.ChannelStokes.CrossSectionL2 →L[ℂ]
        TauCeti.PDE.ChannelStokes.CrossSectionL2)
  | 0, 0 => (-(Re : ℂ)) • squireInv k_z
  | 0, 1 => ((-(Re ^ 2 * k_z : ℝ) : ℂ)) •
      (squireInv k_z).comp ((poiseuilleLiftUp k_z).comp ((osInv k_z).comp (squireInv k_z)))
  | 0, 2 => (-Complex.I * ((Re ^ 2 : ℝ) : ℂ)) •
      (squireInv k_z).comp ((poiseuilleLiftUp k_z).comp ((osInv k_z).comp
        (helmholtzDerivInvL k_z)))
  | 1, 0 => 0
  | 1, 1 => ((Re * k_z ^ 2 : ℝ) : ℂ) • (osInv k_z).comp (squireInv k_z)
  | 1, 2 => (Complex.I * ((Re * k_z : ℝ) : ℂ)) • (osInv k_z).comp (helmholtzDerivInvL k_z)
  | 2, 0 => 0
  | 2, 1 => (Complex.I * ((Re * k_z : ℝ) : ℂ)) • (osDeriv1L k_z).comp (squireInv k_z)
  | 2, 2 => (-(Re : ℂ)) • (osDeriv1L k_z).comp (helmholtzDerivInvL k_z)

/-- Bounded `(Fin 3 → CrossSectionL2)` Poiseuille frequency-response operator at
`(k_x = 0, ω = 0)`. -/
def poiseuilleFreqRespZero (Re k_z : ℝ) :
    (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) :=
  blockMatrixOp3 (poiseuilleFreqRespZeroMat Re k_z)

/-- Hilbert-space `WithLp 2 (Fin 3 → CrossSectionL2)` version of `poiseuilleFreqRespZero`. -/
def poiseuilleFreqRespZeroLp (Re k_z : ℝ) :
    WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) →L[ℂ]
      WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) :=
  blockMatrixOp3Lp (poiseuilleFreqRespZeroMat Re k_z)

@[simp, grind =]
theorem poiseuilleFreqRespZero_apply (Re k_z : ℝ)
    (d : Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2) (i : Fin 3) :
    poiseuilleFreqRespZero Re k_z d i =
      ∑ j : Fin 3, poiseuilleFreqRespZeroMat Re k_z i j (d j) :=
  blockMatrixOp3_apply _ d i

@[simp, grind =]
theorem poiseuilleFreqRespZeroLp_apply (Re k_z : ℝ)
    (d : WithLp 2 (Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2)) (i : Fin 3) :
    poiseuilleFreqRespZeroLp Re k_z d i =
      ∑ j : Fin 3, poiseuilleFreqRespZeroMat Re k_z i j (d j) :=
  blockMatrixOp3Lp_apply _ d i

/-- **Appendix G checkerboard parity (`Eq. (G3)`)**: `poiseuilleFreqRespZeroMat Re k_z`
is a `3 × 3` parity-block operator with respect to wall-normal reflection `crossReflectL`. -/
theorem isParityBlock3_poiseuilleFreqRespZero (Re k_z : ℝ) :
    IsParityBlock3 crossReflectL (poiseuilleFreqRespZeroMat Re k_z) := by
  have hS := isEvenOp_squireInv k_z
  have hL := isEvenOp_osInv k_z
  have hC := isOddOp_poiseuilleLiftUp k_z
  have hH := isOddOp_helmholtzDerivInvL k_z
  have hD := isOddOp_osDeriv1L k_z
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, poiseuilleFreqRespZeroMat]
  · exact isEvenOp_smul _ hS
  · exact isOddOp_smul _ (hS.comp_odd (hC.comp_even (hL.comp_even hS)))
  · exact isEvenOp_smul _ (hS.comp_even (hC.comp_odd (hL.comp_odd hH)))
  · exact isOddOp_zero
  · exact isEvenOp_smul _ (hL.comp_even hS)
  · exact isOddOp_smul _ (hL.comp_odd hH)
  · exact isEvenOp_zero
  · exact isOddOp_smul _ (hD.comp_even hS)
  · exact isEvenOp_smul _ (hD.comp_odd hH)

/-- Block-matrix parity closure for `G ∘ G†` on `poiseuilleFreqRespZeroMat`. -/
theorem isParityBlock3_poiseuilleFreqRespZero_comp_adjoint (Re k_z : ℝ) :
    IsParityBlock3 crossReflectL
      (blockMatrixMul3 (poiseuilleFreqRespZeroMat Re k_z)
        (adjointMatrix3 (poiseuilleFreqRespZeroMat Re k_z))) :=
  isParityBlock3_comp_adjoint isParityInvolution_crossReflectL
    (isParityBlock3_poiseuilleFreqRespZero Re k_z)

/-- Similarity conjugation by `diagScale3 signFlipCrossL = diag(I, sgn(y), I)` makes
`poiseuilleFreqRespZero Re k_z` even with respect to `diagParity3 crossReflectL` (`Eq. (G4)`). -/
theorem isEvenOp_diagScale3_poiseuilleFreqRespZero (Re k_z : ℝ) :
    IsEvenOp (diagParity3 crossReflectL)
      ((diagScale3 signFlipCrossL).comp
        ((poiseuilleFreqRespZero Re k_z).comp (diagScale3 signFlipCrossL))) :=
  isEvenOp_diagScale3_conj (isParityBlock3_poiseuilleFreqRespZero Re k_z)
    isOddOp_signFlipCrossL signFlipCrossL_involutive signFlipCrossL_involutive

/-- Hilbert-space parity closure (`Eqs. (G3)–(G4)`): `G`, `G ∘ G†`, and `G† ∘ G` for
`G = poiseuilleFreqRespZeroLp Re k_z` all commute with `signedParity3Lp crossReflectL =
diag(-Π, Π, -Π)`. -/
theorem isEvenOp_signedParity3Lp_poiseuilleFreqRespZero (Re k_z : ℝ) :
    IsEvenOp (signedParity3Lp crossReflectL) (poiseuilleFreqRespZeroLp Re k_z) ∧
      IsEvenOp (signedParity3Lp crossReflectL)
        ((poiseuilleFreqRespZeroLp Re k_z).comp (poiseuilleFreqRespZeroLp Re k_z).adjoint) ∧
      IsEvenOp (signedParity3Lp crossReflectL)
        ((poiseuilleFreqRespZeroLp Re k_z).adjoint.comp (poiseuilleFreqRespZeroLp Re k_z)) :=
  isEvenOp_signedParity3Lp_comp_adjoint isParityInvolution_crossReflectL
    (isParityBlock3_poiseuilleFreqRespZero Re k_z)

private lemma inner_squireInv_osLapMap (ξ : ℝ)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (φ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪squireInv ξ f, osLapMap ξ φ⟫_ℂ = ⟪f, h2ZeroToCrossL2 φ⟫_ℂ := by
  have h0 : ⟪osLapMap ξ φ, h1ZeroToCrossL2 (squireInvH1 ξ f)⟫_ℂ =
      -osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) (squireInvH1 ξ f) :=
    osLapMap_inner_h1Zero ξ φ (squireInvH1 ξ f)
  have h1 : ⟪squireInv ξ f, osLapMap ξ φ⟫_ℂ =
      -osEnergyInner ξ (squireInvH1 ξ f) (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) := by
    calc ⟪squireInv ξ f, osLapMap ξ φ⟫_ℂ
        = star ⟪osLapMap ξ φ, h1ZeroToCrossL2 (squireInvH1 ξ f)⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = -star (osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)
          (squireInvH1 ξ f)) := by rw [h0, star_neg]
      _ = -osEnergyInner ξ (squireInvH1 ξ f) (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) := by
          rw [osEnergyInner_conj_symm]
  set u := squireInvH1 ξ f
  have hu2 := squireInvH1_isInH2 ξ f
  have h2 : osEnergyInner ξ u (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) =
      -⟪f, h2ZeroToCrossL2 φ⟫_ℂ := by
    have hφval : (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ).1 = φ.1 := rfl
    rw [crossSectionL2_inner_eq, osEnergyInner_def]
    simp only [hφval]
    have hae : (fun y ↦ star ((f : ℝ → ℂ) y) * (h2ZeroToCrossL2 φ : ℝ → ℂ) y) =ᵐ[
        volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ (star (deriv (deriv u.1) y) - (ξ : ℂ) ^ 2 * star (u.1 y)) * φ.1 y := by
      filter_upwards [squireInvH1_ae_eq ξ f, h2ZeroToCrossL2_coeFn φ] with y hy1 hy2
      rw [← hy1, hy2, star_sub, star_mul', Complex.star_def, map_pow, Complex.conj_ofReal]
    rw [intervalIntegral_congr_ae_Ioo hae]
    have hibp : ∫ y in (-1 : ℝ)..1, star (deriv (deriv u.1) y) * φ.1 y =
        -∫ y in (-1 : ℝ)..1, star (deriv u.1 y) * deriv φ.1 y := by
      have h := congrArg star (TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero
        hu2 φ.2.isInH1ZeroInterval)
      rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
      simpa [star_mul', star_star] using h
    have i1 := intervalIntegrable_mul_of_isInL2 hu2.isInL2Interval_deriv2.star
      φ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval
    have i2 := (intervalIntegrable_mul_of_isInL2 u.2.isInH1Interval.isInL2Interval.star
      φ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
    have hsplit : (fun y ↦ (star (deriv (deriv u.1) y) - (ξ : ℂ) ^ 2 * star (u.1 y)) * φ.1 y) =
        fun y ↦ star (deriv (deriv u.1) y) * φ.1 y - (ξ : ℂ) ^ 2 * (star (u.1 y) * φ.1 y) :=
      funext fun _ ↦ by ring
    have i_d := intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 u.2.isInH1Interval.memLp_deriv).star
      (TauCeti.isInL2Interval_iff.2 φ.2.isInH1ZeroInterval.isInH1Interval.memLp_deriv)
    rw [hsplit, intervalIntegral.integral_sub i1 i2, hibp, intervalIntegral.integral_add i_d i2]
    ring
  rw [h1, h2, neg_neg]

private lemma inner_helmholtzDerivInvL_osLapMap (ξ : ℝ)
    (f : TauCeti.PDE.ChannelStokes.CrossSectionL2)
    (φ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪helmholtzDerivInvL ξ f, osLapMap ξ φ⟫_ℂ =
      -⟪f, h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)⟫_ℂ := by
  have h0 : ⟪osLapMap ξ φ, h1ZeroToCrossL2 (helmholtzDerivInvH1 ξ f)⟫_ℂ =
      -osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) (helmholtzDerivInvH1 ξ f) :=
    osLapMap_inner_h1Zero ξ φ (helmholtzDerivInvH1 ξ f)
  calc ⟪helmholtzDerivInvL ξ f, osLapMap ξ φ⟫_ℂ
      = star ⟪osLapMap ξ φ, h1ZeroToCrossL2 (helmholtzDerivInvH1 ξ f)⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = -star (osEnergyInner ξ (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)
        (helmholtzDerivInvH1 ξ f)) := by rw [h0, star_neg]
    _ = -osEnergyInner ξ (helmholtzDerivInvH1 ξ f)
        (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ) := by rw [osEnergyInner_conj_symm]
    _ = -⟪f, h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)⟫_ℂ := by
        rw [helmholtzDerivInvH1_spec]

/-- **PDE solution property of `poiseuilleFreqRespZero`**: for `Re ≠ 0`, `k_z ≠ 0`, and
forcing `d` with `d 2` represented on `(-1, 1)` by an `H¹(-1, 1; ℂ)` function `dw`, the output
`y = poiseuilleFreqRespZero Re k_z d` has `H₀¹ ∩ H²` streamwise velocity `u` and `H₀²` normal
velocity `v` satisfying weakly `(1/Re) Δ² v = k_z² d_v + i k_z ∂_y d_w`, a.e.-strongly
`(1/Re) Δ u + 2 y v + d_u = 0`, and divergence-freeness `∂_y v + i k_z w = 0`. -/
theorem poiseuilleFreqRespZero_strong_sol {Re k_z : ℝ} (hRe : Re ≠ 0) (hkz : k_z ≠ 0)
    (d : Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2)
    {dw : ℝ → ℂ} (hdw : TauCeti.IsInH1Interval (-1) 1 dw)
    (hdw_ae : (d 2 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] dw) :
    let y := poiseuilleFreqRespZero Re k_z d
    let dw' := toCrossSectionL2 (TauCeti.isInL2Interval_iff.2 hdw.memLp_deriv)
    ∃ (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) (v : TauCeti.PDE.ChannelStokes.H2ZeroComplex),
      TauCeti.PDE.ChannelStokes.IsInH2Interval u.1 ∧
      y 0 = h1ZeroToCrossL2 u ∧
      y 1 = h2ZeroToCrossL2 v ∧
      (∀ φ : TauCeti.PDE.ChannelStokes.H2ZeroComplex,
        ((1 / Re : ℝ) : ℂ) * ⟪osLapMap k_z v, osLapMap k_z φ⟫_ℂ =
          ⟪((k_z ^ 2 : ℝ) : ℂ) • d 1 + (Complex.I * (k_z : ℂ)) • dw',
            h2ZeroToCrossL2 φ⟫_ℂ) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        ((1 / Re : ℝ) : ℂ) * (deriv (deriv u.1) t - (k_z : ℂ) ^ 2 * u.1 t) +
          ((2 * t : ℝ) : ℂ) * v.1 t + (d 0 : ℝ → ℂ) t = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        deriv v.1 t + Complex.I * (k_z : ℂ) * (y 2 : ℝ → ℂ) t = 0) := by
  intro y dw'
  let v : TauCeti.PDE.ChannelStokes.H2ZeroComplex :=
    osInvH2 k_z (((Re * k_z ^ 2 : ℝ) : ℂ) • squireInv k_z (d 1) +
      (Complex.I * ((Re * k_z : ℝ) : ℂ)) • helmholtzDerivInvL k_z (d 2))
  have hv_eq : y 1 = h2ZeroToCrossL2 v := by
    dsimp only [y, v]
    rw [poiseuilleFreqRespZero_apply, Fin.sum_univ_three]
    simp only [poiseuilleFreqRespZeroMat, zero_apply, zero_add, smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul, osInv_apply]
  let fu : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    (-(Re : ℂ)) • d 0 - ((Re / k_z : ℝ) : ℂ) • poiseuilleLiftUp k_z (h2ZeroToCrossL2 v)
  let u : TauCeti.PDE.ChannelStokes.H1ZeroComplex := squireInvH1 k_z fu
  have hu_eq : y 0 = h1ZeroToCrossL2 u := by
    dsimp only [y, u, fu]
    rw [poiseuilleFreqRespZero_apply, Fin.sum_univ_three]
    simp only [poiseuilleFreqRespZeroMat, smul_apply, ContinuousLinearMap.comp_apply]
    have hsub : h1ZeroToCrossL2 (squireInvH1 k_z ((-(Re : ℂ)) • d 0 -
        ((Re / k_z : ℝ) : ℂ) • poiseuilleLiftUp k_z (h2ZeroToCrossL2 v))) =
        squireInv k_z ((-(Re : ℂ)) • d 0 -
        ((Re / k_z : ℝ) : ℂ) • poiseuilleLiftUp k_z (h2ZeroToCrossL2 v)) := rfl
    rw [hsub, ← hv_eq]
    have hy1 : y 1 = ((Re * k_z ^ 2 : ℝ) : ℂ) • osInv k_z (squireInv k_z (d 1)) +
        (Complex.I * ((Re * k_z : ℝ) : ℂ)) • osInv k_z (helmholtzDerivInvL k_z (d 2)) := by
      rw [hv_eq]; dsimp only [v]
      simp only [osInv_apply, map_add, map_smul]
    rw [hy1, map_add, map_smul, map_smul, sub_eq_add_neg, map_add, map_smul, map_neg, map_smul,
      map_add, map_smul, map_smul, smul_add, neg_add, smul_smul, smul_smul, ← neg_smul, ← neg_smul,
      add_assoc]
    congr 1; congr 1
    · congr 1; push_cast; field_simp [hkz]
    · congr 1; push_cast; field_simp [hkz]
  refine ⟨u, v, squireInvH1_isInH2 k_z fu, hu_eq, hv_eq, ?_, ?_, ?_⟩
  · intro φ
    have hspec := osInvH2_spec k_z (((Re * k_z ^ 2 : ℝ) : ℂ) • squireInv k_z (d 1) +
      (Complex.I * ((Re * k_z : ℝ) : ℂ)) • helmholtzDerivInvL k_z (d 2)) φ
    change ⟪osLapMap k_z v, osLapMap k_z φ⟫_ℂ = _ at hspec
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_squireInv_osLapMap,
      inner_helmholtzDerivInvL_osLapMap] at hspec
    have hibp : -⟪d 2, h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)⟫_ℂ =
        ⟪dw', h2ZeroToCrossL2 φ⟫_ℂ := by
      have h := congrArg star (TauCeti.integral_deriv_mul_star_of_h1Zero
        neg_one_le_one_channel hdw φ.2.isInH1ZeroInterval)
      rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at h
      have hL : ⟪dw', h2ZeroToCrossL2 φ⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (deriv dw y) * φ.1 y := by
        rw [crossSectionL2_inner_eq]
        exact intervalIntegral_congr_ae_Ioo <| by
          filter_upwards [toCrossSectionL2_coeFn (TauCeti.isInL2Interval_iff.2 hdw.memLp_deriv),
            h2ZeroToCrossL2_coeFn φ] with t ht1 ht2; rw [ht1, ht2]
      have hR : ⟪d 2, h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)⟫_ℂ =
          ∫ y in (-1 : ℝ)..1, star (dw y) * deriv φ.1 y := by
        rw [crossSectionL2_inner_eq]
        exact intervalIntegral_congr_ae_Ioo <| by
          filter_upwards [hdw_ae, h1ZeroDerivL_coeFn
            (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL φ)] with t ht1 ht2
          rw [ht1, ht2]; rfl
      have hL' : ∫ t in (-1 : ℝ)..1, star (deriv dw t * star (φ.1 t)) =
          ∫ t in (-1 : ℝ)..1, star (deriv dw t) * φ.1 t :=
        intervalIntegral_congr_Ioo fun t _ ↦ by rw [star_mul', star_star]
      have hR' : ∫ t in (-1 : ℝ)..1, star (dw t * star (deriv φ.1 t)) =
          ∫ t in (-1 : ℝ)..1, star (dw t) * deriv φ.1 t :=
        intervalIntegral_congr_Ioo fun t _ ↦ by rw [star_mul', star_star]
      rw [hL', hR'] at h
      rw [hL, hR, h]
    rw [hibp] at hspec
    rw [hspec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hReC : (Re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRe
    push_cast; field_simp [hReC]
  · have hReC : (Re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRe
    filter_upwards [squireInvH1_ae_eq k_z fu,
      MeasureTheory.Lp.coeFn_sub ((-(Re : ℂ)) • d 0)
        (((Re / k_z : ℝ) : ℂ) • poiseuilleLiftUp k_z (h2ZeroToCrossL2 v)),
      MeasureTheory.Lp.coeFn_smul (-(Re : ℂ)) (d 0),
      MeasureTheory.Lp.coeFn_smul ((Re / k_z : ℝ) : ℂ) (poiseuilleLiftUp k_z (h2ZeroToCrossL2 v)),
      poiseuilleLiftUp_coeFn k_z (h2ZeroToCrossL2 v),
      h2ZeroToCrossL2_coeFn v] with t h1 h2 h3 h4 h5 h6
    have hfu : (fu : ℝ → ℂ) t =
        -(Re : ℂ) * (d 0 : ℝ → ℂ) t - ((2 * Re * t : ℝ) : ℂ) * v.1 t := by
      dsimp only [fu]
      rw [h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul, h5,
        h6]
      push_cast; field_simp [hkz]
    rw [h1, hfu]
    push_cast; field_simp [hReC]; ring
  · have hy2 : y 2 = (Complex.I / (k_z : ℂ)) •
        h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL v) := by
      dsimp only [y, v]
      rw [poiseuilleFreqRespZero_apply, Fin.sum_univ_three]
      simp only [poiseuilleFreqRespZeroMat, zero_apply, zero_add, smul_apply,
        ContinuousLinearMap.comp_apply, osDeriv1L_apply, map_add, map_smul]
      rw [smul_add, smul_smul, smul_smul]
      have hkC : (k_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkz
      congr 1
      · congr 1; push_cast; field_simp [hkC]
      · congr 1
        push_cast; field_simp [hkC]
        linear_combination -(Re : ℂ) * Complex.I_sq
    filter_upwards [MeasureTheory.Lp.coeFn_smul (Complex.I / (k_z : ℂ))
        (h1ZeroDerivL (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL v)),
      h1ZeroDerivL_coeFn (TauCeti.PDE.ChannelStokes.h2ZeroToH1ZeroL v)] with t h1 h2
    have hkt : (y 2 : ℝ → ℂ) t = (Complex.I / (k_z : ℂ)) * deriv v.1 t := by
      rw [hy2, h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
    rw [hkt]
    have hkC : (k_z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkz
    field_simp [hkC]; simp [Complex.I_sq]

/-- **Poiseuille simple eigenmode parity (`App. G`, `eq.Oeps-symmetry`)**: any simple eigenmode
`[u₁, v₁, w₁]ᵀ` of `poiseuilleFreqRespZero Re k_z` (or of `G ∘ G†` via
`isParityBlock3_poiseuilleFreqRespZero_comp_adjoint`) satisfies either `(u₁, w₁` even, `v₁` odd`)`
or `(u₁, w₁` odd, `v₁` even`)`. -/
theorem poiseuilleFreqRespZero_simple_eigenmode_parity (Re k_z : ℝ)
    {μ : ℂ} {u₁ v₁ w₁ : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    (hv : ![u₁, v₁, w₁] ≠ 0)
    (heig : poiseuilleFreqRespZero Re k_z ![u₁, v₁, w₁] = μ • ![u₁, v₁, w₁])
    (hsimple : ∀ y : Fin 3 → TauCeti.PDE.ChannelStokes.CrossSectionL2,
      poiseuilleFreqRespZero Re k_z y = μ • y → ∃ c : ℂ, y = c • ![u₁, v₁, w₁]) :
    (crossReflectL u₁ = u₁ ∧ crossReflectL v₁ = -v₁ ∧ crossReflectL w₁ = w₁) ∨
      (crossReflectL u₁ = -u₁ ∧ crossReflectL v₁ = v₁ ∧ crossReflectL w₁ = -w₁) :=
  obliqueWave_simple_eigenmode_parity isParityInvolution_crossReflectL.1
    (isParityBlock3_poiseuilleFreqRespZero Re k_z) isOddOp_signFlipCrossL
    signFlipCrossL_involutive signFlipCrossL_involutive hv heig hsimple

end PoiseuilleFreqRespZero

/-! ### Section 2: Orthogonal Complement of `Δ_ξ(H₀²)` and `H²` Wronskian ODE Uniqueness -/

section OrrSommerfeldRangeAndWronskian

/-- Square-integrability of `y ↦ cosh(ξ y)` on `(-1, 1)`. -/
lemma coshFun_isInL2 (ξ : ℝ) :
    TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (Real.cosh (ξ * y) : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn (Complex.continuous_ofReal.comp
    (Real.continuous_cosh.comp (continuous_const_mul ξ))).continuousOn

/-- Square-integrability of `y ↦ sinh(ξ y)` on `(-1, 1)`. -/
lemma sinhFun_isInL2 (ξ : ℝ) :
    TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (Real.sinh (ξ * y) : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn (Complex.continuous_ofReal.comp
    (Real.continuous_sinh.comp (continuous_const_mul ξ))).continuousOn

/-- Hyperbolic cosine basis vector `y ↦ cosh(ξ y)` in `CrossSectionL2`. -/
def coshCrossL2 (ξ : ℝ) : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  toCrossSectionL2 (coshFun_isInL2 ξ)

/-- Hyperbolic sine basis vector `y ↦ sinh(ξ y)` in `CrossSectionL2`. -/
def sinhCrossL2 (ξ : ℝ) : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  toCrossSectionL2 (sinhFun_isInL2 ξ)

theorem coshCrossL2_coeFn (ξ : ℝ) :
    (coshCrossL2 ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (Real.cosh (ξ * y) : ℂ) :=
  toCrossSectionL2_coeFn (coshFun_isInL2 ξ)

theorem sinhCrossL2_coeFn (ξ : ℝ) :
    (sinhCrossL2 ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ (Real.sinh (ξ * y) : ℂ) :=
  toCrossSectionL2_coeFn (sinhFun_isInL2 ξ)

theorem coshCrossL2_even (ξ : ℝ) : crossReflectL (coshCrossL2 ξ) = coshCrossL2 ξ :=
  crossReflectL_toCrossSectionL2_eq_self_of_even (coshFun_isInL2 ξ) fun y ↦ by
    simp [Real.cosh_neg]

theorem sinhCrossL2_odd (ξ : ℝ) : crossReflectL (sinhCrossL2 ξ) = -sinhCrossL2 ξ := by
  unfold sinhCrossL2
  exact crossReflectL_toCrossSectionL2_eq_neg_of_odd (sinhFun_isInL2 ξ) fun y ↦ by
    simp [Real.sinh_neg]

theorem coshCrossL2_ne_zero (ξ : ℝ) : coshCrossL2 ξ ≠ 0 := by
  intro h0
  have hsq : ‖coshCrossL2 ξ‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [coshCrossL2, toCrossSectionL2_norm_sq] at hsq
  have hpos : 0 < ∫ y in (-1 : ℝ)..1, ‖(Real.cosh (ξ * y) : ℂ)‖ ^ 2 :=
    intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      (Continuous.continuousOn (by fun_prop)) (fun _ _ ↦ sq_nonneg _)
      ⟨0, by norm_num, by simp⟩
  linarith

theorem sinhCrossL2_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) : sinhCrossL2 ξ ≠ 0 := by
  intro h0
  have hsq : ‖sinhCrossL2 ξ‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [sinhCrossL2, toCrossSectionL2_norm_sq] at hsq
  have hpos : 0 < ∫ y in (-1 : ℝ)..1, ‖(Real.sinh (ξ * y) : ℂ)‖ ^ 2 :=
    intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      (Continuous.continuousOn (by fun_prop)) (fun _ _ ↦ sq_nonneg _)
      ⟨1 / 2, by norm_num, by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact sq_pos_of_ne_zero (Real.sinh_ne_zero.2 (by positivity [hξ]))⟩
  linarith

private lemma coshFun_cd (ξ : ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ (Real.cosh (ξ * y) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))

private lemma sinhFun_cd (ξ : ℝ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ (Real.sinh (ξ * y) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

private lemma coshFun_deriv2 (ξ y : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (Real.cosh (ξ * s) : ℂ))) y =
      ((ξ : ℂ) ^ 2) * (Real.cosh (ξ * y) : ℂ) := by
  have hd1 : deriv (fun s : ℝ ↦ (Real.cosh (ξ * s) : ℂ)) =
      fun s ↦ (ξ : ℂ) * (Real.sinh (ξ * s) : ℂ) := funext fun s ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cosh (ξ * t)) (ξ * Real.sinh (ξ * s)) s :=
      (((hasDerivAt_id' s).const_mul ξ).cosh).congr_deriv (by ring)
    simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0).deriv
  rw [hd1]
  have h2 : HasDerivAt (fun t : ℝ ↦ (ξ : ℂ) * (Real.sinh (ξ * t) : ℂ))
      ((ξ : ℂ) ^ 2 * (Real.cosh (ξ * y) : ℂ)) y := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.sinh (ξ * t)) (ξ * Real.cosh (ξ * y)) y :=
      (((hasDerivAt_id' y).const_mul ξ).sinh).congr_deriv (by ring)
    have h0C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
    simpa [Function.comp_def, mul_assoc, pow_two] using h0C.const_mul (ξ : ℂ)
  exact h2.deriv

private lemma sinhFun_deriv2 (ξ y : ℝ) :
    deriv (deriv (fun s : ℝ ↦ (Real.sinh (ξ * s) : ℂ))) y =
      ((ξ : ℂ) ^ 2) * (Real.sinh (ξ * y) : ℂ) := by
  have hd1 : deriv (fun s : ℝ ↦ (Real.sinh (ξ * s) : ℂ)) =
      fun s ↦ (ξ : ℂ) * (Real.cosh (ξ * s) : ℂ) := funext fun s ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.sinh (ξ * t)) (ξ * Real.cosh (ξ * s)) s :=
      (((hasDerivAt_id' s).const_mul ξ).sinh).congr_deriv (by ring)
    simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0).deriv
  rw [hd1]
  have h2 : HasDerivAt (fun t : ℝ ↦ (ξ : ℂ) * (Real.cosh (ξ * t) : ℂ))
      ((ξ : ℂ) ^ 2 * (Real.sinh (ξ * y) : ℂ)) y := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cosh (ξ * t)) (ξ * Real.sinh (ξ * y)) y :=
      (((hasDerivAt_id' y).const_mul ξ).cosh).congr_deriv (by ring)
    have h0C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0
    simpa [Function.comp_def, mul_assoc, pow_two] using h0C.const_mul (ξ : ℂ)
  exact h2.deriv

private lemma inner_helmholtzBasis_osLapMap {h : ℝ → ℂ} {ξ : ℝ}
    (hh_l2 : TauCeti.IsInL2Interval (-1) 1 h)
    (hh_cd : ContDiff ℝ 2 h) (hh_real : ∀ y, star (h y) = h y)
    (hh_ode : ∀ y, deriv (deriv h) y = (ξ : ℂ) ^ 2 * h y)
    (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪toCrossSectionL2 hh_l2, osLapMap ξ ψ⟫_ℂ = 0 := by
  rw [crossSectionL2_inner_eq]
  have hae : (fun y ↦ star ((toCrossSectionL2 hh_l2 : ℝ → ℂ) y) * (osLapMap ξ ψ : ℝ → ℂ) y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ h y * deriv (deriv ψ.1) y - (ξ : ℂ) ^ 2 * (h y * ψ.1 y) := by
    filter_upwards [toCrossSectionL2_coeFn hh_l2, osLapMap_coeFn ξ ψ] with y hy1 hy2
    rw [hy1, hh_real y, hy2]; ring
  rw [intervalIntegral_congr_ae_Ioo hae]
  have hh2 : TauCeti.PDE.ChannelStokes.IsInH2Interval h :=
    TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff hh_cd
  have hibp1 := congrArg star (TauCeti.PDE.ChannelStokes.integral_deriv2_mul_star_of_h1Zero
    hh2 ψ.2.isInH1ZeroInterval)
  have hibp2 := congrArg star (TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one_channel
    hh2.1 ψ.2.isInH1ZeroInterval_derivWithin)
  rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at hibp1 hibp2
  have hL1 : ∫ y in (-1 : ℝ)..1, star (deriv (deriv h) y * star (ψ.1 y)) =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (h y * ψ.1 y) := by
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    rw [star_mul', star_star, hh_ode y, star_mul', star_pow, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, hh_real y, mul_assoc]
  have hR1 : ∫ y in (-1 : ℝ)..1, star (deriv h y * star (deriv ψ.1 y)) =
      ∫ y in (-1 : ℝ)..1, star (deriv h y) * deriv ψ.1 y :=
    intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star]
  have hL2 : ∫ y in (-1 : ℝ)..1,
        star (deriv h y * star (derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1) y)) =
      ∫ y in (-1 : ℝ)..1, star (deriv h y) * deriv ψ.1 y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd : derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1) y = deriv ψ.1 y :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
    rw [star_mul', star_star, hd]
  have hR2 : ∫ y in (-1 : ℝ)..1,
        star (h y * star (deriv (derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1)) y)) =
      ∫ y in (-1 : ℝ)..1, h y * deriv (deriv ψ.1) y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd2 : deriv (derivWithin ψ.1 (Set.Icc (-1 : ℝ) 1)) y = deriv (deriv ψ.1) y :=
      Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    rw [star_mul', star_star, hh_real y, hd2]
  rw [hL1, hR1] at hibp1
  rw [hL2, hR2] at hibp2
  have heq : ∫ y in (-1 : ℝ)..1, h y * deriv (deriv ψ.1) y =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (h y * ψ.1 y) := by
    calc ∫ y in (-1 : ℝ)..1, h y * deriv (deriv ψ.1) y
        = -∫ y in (-1 : ℝ)..1, star (deriv h y) * deriv ψ.1 y := by
          rw [hibp2, neg_neg]
      _ = ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (h y * ψ.1 y) := hibp1.symm
  have i1 := intervalIntegrable_mul_of_isInL2 hh_l2 ψ.2.isInH2Interval.isInL2Interval_deriv2
  have i2 := (intervalIntegrable_mul_of_isInL2 hh_l2
    ψ.2.isInH1ZeroInterval.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
  rw [intervalIntegral.integral_sub i1 i2, heq, sub_self]

theorem inner_coshCrossL2_osLapMap (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪coshCrossL2 ξ, osLapMap ξ ψ⟫_ℂ = 0 := by
  unfold coshCrossL2
  exact inner_helmholtzBasis_osLapMap (coshFun_isInL2 ξ) ((coshFun_cd ξ).of_le le_top)
    (fun _ ↦ Complex.conj_ofReal _) (coshFun_deriv2 ξ) ψ

theorem inner_sinhCrossL2_osLapMap (ξ : ℝ) (ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex) :
    ⟪sinhCrossL2 ξ, osLapMap ξ ψ⟫_ℂ = 0 := by
  unfold sinhCrossL2
  exact inner_helmholtzBasis_osLapMap (sinhFun_isInL2 ξ) ((sinhFun_cd ξ).of_le le_top)
    (fun _ ↦ Complex.conj_ofReal _) (sinhFun_deriv2 ξ) ψ

private lemma inner_helmholtzBasis_squire {h : ℝ → ℂ} {ξ : ℝ}
    (hh_l2 : TauCeti.IsInL2Interval (-1) 1 h)
    (hh_cd : ContDiff ℝ 2 h) (hh_real : ∀ y, star (h y) = h y)
    (hh_ode : ∀ y, deriv (deriv h) y = (ξ : ℂ) ^ 2 * h y)
    (R : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    let g := squireInvH1 ξ R
    let g' := derivWithin g.1 (Set.Icc (-1 : ℝ) 1)
    ⟪toCrossSectionL2 hh_l2, R⟫_ℂ =
      g' 1 * h 1 - g' (-1) * h (-1) := by
  intro g g'
  have hh2 : TauCeti.PDE.ChannelStokes.IsInH2Interval h :=
    TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff hh_cd
  have hg2 := squireInvH1_isInH2 ξ R
  have hae : (fun y ↦ star ((toCrossSectionL2 hh_l2 : ℝ → ℂ) y) * (R : ℝ → ℂ) y) =ᵐ[
      volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y ↦ h y * deriv (deriv g.1) y - (ξ : ℂ) ^ 2 * (h y * g.1 y) := by
    filter_upwards [toCrossSectionL2_coeFn hh_l2, squireInvH1_ae_eq ξ R] with y hy1 hy2
    rw [hy1, hh_real y, ← hy2]; ring
  rw [crossSectionL2_inner_eq, intervalIntegral_congr_ae_Ioo hae]
  have hstar_dh : ∀ y, star (deriv h y) = deriv h y := fun y ↦ by
    rw [← TauCeti.deriv_star_complex]
    simp only [hh_real]
  have hibp1 := TauCeti.integral_deriv_mul_star_eq_sub neg_one_le_one_channel hg2.2 hh2.1
  have hL1 : ∫ y in (-1 : ℝ)..1, deriv g' y * star (h y) =
      ∫ y in (-1 : ℝ)..1, h y * deriv (deriv g.1) y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd2 : deriv g' y = deriv (deriv g.1) y :=
      Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    rw [hd2, hh_real y, mul_comm]
  have hR1 : ∫ y in (-1 : ℝ)..1, g' y * star (deriv h y) =
      ∫ y in (-1 : ℝ)..1, deriv h y * deriv g.1 y := by
    refine intervalIntegral_congr_Ioo fun y hy ↦ ?_
    have hd1 : g' y = deriv g.1 y :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)
    rw [hd1, hstar_dh y, mul_comm]
  rw [hL1, hR1, hh_real 1, hh_real (-1)] at hibp1
  have hdh_h1 : TauCeti.IsInH1Interval (-1) 1 (deriv h) :=
    TauCeti.isInH1Interval_of_contDiff (hh_cd.deriv' (n := 1))
  have hibp2 := congrArg star (TauCeti.integral_deriv_mul_star_of_h1Zero
    neg_one_le_one_channel hdh_h1 g.2)
  rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at hibp2
  have hL2 : ∫ y in (-1 : ℝ)..1, star (deriv (deriv h) y * star (g.1 y)) =
      ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (h y * g.1 y) := by
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_
    rw [star_mul', star_star, hh_ode y, star_mul', star_pow, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, hh_real y, mul_assoc]
  have hR2 : ∫ y in (-1 : ℝ)..1, star (deriv h y * star (deriv g.1 y)) =
      ∫ y in (-1 : ℝ)..1, deriv h y * deriv g.1 y :=
    intervalIntegral_congr_Ioo fun y _ ↦ by rw [star_mul', star_star, hstar_dh y]
  rw [hL2, hR2] at hibp2
  have i1 := intervalIntegrable_mul_of_isInL2 hh_l2 hg2.isInL2Interval_deriv2
  have i2 := (intervalIntegrable_mul_of_isInL2 hh_l2
    g.2.isInH1Interval.isInL2Interval).const_mul ((ξ : ℂ) ^ 2)
  rw [intervalIntegral.integral_sub i1 i2, hibp1, hibp2]
  dsimp only [g', g]
  ring

/-- Every `F ∈ CrossSectionL2` orthogonal to `range (osLapMap ξ)` (`ξ ≠ 0`) lies in
`span {cosh(ξ y), sinh(ξ y)}`. -/
theorem mem_span_cosh_sinh_of_inner_osLapMap_eq_zero {ξ : ℝ} (hξ : ξ ≠ 0)
    {F : TauCeti.PDE.ChannelStokes.CrossSectionL2}
    (hF : ∀ ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex, ⟪F, osLapMap ξ ψ⟫_ℂ = 0) :
    ∃ c₁ c₂ : ℂ, F = c₁ • coshCrossL2 ξ + c₂ • sinhCrossL2 ξ := by
  let cL := coshCrossL2 ξ
  let sL := sinhCrossL2 ξ
  have hcs : ⟪cL, sL⟫_ℂ = 0 := by
    have h1 : ⟪cL, sL⟫_ℂ = -⟪cL, sL⟫_ℂ := calc
      ⟪cL, sL⟫_ℂ = ⟪crossReflectL cL, sL⟫_ℂ := by rw [coshCrossL2_even]
      _ = ⟪cL, crossReflectL sL⟫_ℂ := crossReflectL_inner cL sL
      _ = ⟪cL, -sL⟫_ℂ := by rw [sinhCrossL2_odd]
      _ = -⟪cL, sL⟫_ℂ := inner_neg_right _ _
    exact CharZero.eq_neg_self_iff.1 h1
  have hsc : ⟪sL, cL⟫_ℂ = 0 := by rw [← inner_conj_symm, hcs, map_zero]
  let c₁ : ℂ := ⟪cL, F⟫_ℂ / ((‖cL‖ ^ 2 : ℝ) : ℂ)
  let c₂ : ℂ := ⟪sL, F⟫_ℂ / ((‖sL‖ ^ 2 : ℝ) : ℂ)
  let R : TauCeti.PDE.ChannelStokes.CrossSectionL2 := F - c₁ • cL - c₂ • sL
  have hc_norm : ((‖cL‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (coshCrossL2_ne_zero ξ))
  have hs_norm : ((‖sL‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sinhCrossL2_ne_zero hξ))
  have hcR : ⟪cL, R⟫_ℂ = 0 := by
    dsimp only [R, c₁]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hcs,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      div_mul_cancel₀ _ hc_norm, mul_zero, sub_self, sub_zero]
  have hsR : ⟪sL, R⟫_ℂ = 0 := by
    dsimp only [R, c₂]
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hsc,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      div_mul_cancel₀ _ hs_norm, mul_zero, sub_zero, sub_self]
  have hRLap : ∀ ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex, ⟪R, osLapMap ξ ψ⟫_ℂ = 0 := by
    intro ψ
    dsimp only [R]
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      hF ψ, inner_coshCrossL2_osLapMap, inner_sinhCrossL2_osLapMap]
    ring
  let g := squireInvH1 ξ R
  let g' := derivWithin g.1 (Set.Icc (-1 : ℝ) 1)
  have hb_c : g' 1 * (Real.cosh (ξ * 1) : ℂ) - g' (-1) * (Real.cosh (ξ * (-1)) : ℂ) = 0 := by
    have h := inner_helmholtzBasis_squire (coshFun_isInL2 ξ) ((coshFun_cd ξ).of_le le_top)
      (fun _ ↦ Complex.conj_ofReal _) (coshFun_deriv2 ξ) R
    have hcR' : ⟪toCrossSectionL2 (coshFun_isInL2 ξ), R⟫_ℂ = 0 := hcR
    exact h.symm.trans hcR'
  have hb_s : g' 1 * (Real.sinh (ξ * 1) : ℂ) - g' (-1) * (Real.sinh (ξ * (-1)) : ℂ) = 0 := by
    have h := inner_helmholtzBasis_squire (sinhFun_isInL2 ξ) ((sinhFun_cd ξ).of_le le_top)
      (fun _ ↦ Complex.conj_ofReal _) (sinhFun_deriv2 ξ) R
    have hsR' : ⟪toCrossSectionL2 (sinhFun_isInL2 ξ), R⟫_ℂ = 0 := hsR
    exact h.symm.trans hsR'
  simp only [mul_one, mul_neg, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, mul_neg,
    sub_neg_eq_add] at hb_c hb_s
  have hcosh0 : (Real.cosh ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cosh_pos ξ).ne'
  have hsinh0 : (Real.sinh ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sinh_ne_zero.2 hξ)
  have hg_sub : g' 1 - g' (-1) = 0 :=
    mul_right_cancel₀ hcosh0 (by linear_combination hb_c)
  have hg_add : g' 1 + g' (-1) = 0 :=
    mul_right_cancel₀ hsinh0 (by linear_combination hb_s)
  have hg_neg1 : g' (-1) = 0 := by linear_combination (hg_add - hg_sub) / 2
  have hg_pos1 : g' 1 = 0 := by linear_combination (hg_add + hg_sub) / 2
  let ψ_g : TauCeti.PDE.ChannelStokes.H2ZeroComplex :=
    ⟨g.1, ⟨squireInvH1_isInH2 ξ R, g.2.left_eq_zero, g.2.right_eq_zero, hg_neg1, hg_pos1⟩, g.3⟩
  have hLap_eq : osLapMap ξ ψ_g = R := by
    apply MeasureTheory.Lp.ext
    filter_upwards [osLapMap_coeFn ξ ψ_g, squireInvH1_ae_eq ξ R] with y hy1 hy2
    exact hy1.trans hy2
  have hR0 : R = 0 := by
    have h0 : ⟪R, R⟫_ℂ = 0 := by
      have h1 := hRLap ψ_g
      rwa [hLap_eq] at h1
    exact inner_self_eq_zero.1 h0
  refine ⟨c₁, c₂, ?_⟩
  rw [show F = R + (c₁ • cL + c₂ • sL) by dsimp only [R]; abel, hR0, zero_add]

/-- Exact orthogonal complement of `range (osLapMap ξ)` (`ξ ≠ 0`) in `CrossSectionL2`. -/
theorem orth_range_osLapMap_eq_span_cosh_sinh {ξ : ℝ} (hξ : ξ ≠ 0)
    (F : TauCeti.PDE.ChannelStokes.CrossSectionL2) :
    (∀ ψ : TauCeti.PDE.ChannelStokes.H2ZeroComplex, ⟪F, osLapMap ξ ψ⟫_ℂ = 0) ↔
      F ∈ Submodule.span ℂ ({coshCrossL2 ξ, sinhCrossL2 ξ} :
        Set TauCeti.PDE.ChannelStokes.CrossSectionL2) := by
  constructor
  · intro hF
    obtain ⟨c₁, c₂, rfl⟩ := mem_span_cosh_sinh_of_inner_osLapMap_eq_zero hξ hF
    exact Submodule.mem_span_pair.2 ⟨c₁, c₂, rfl⟩
  · intro hF ψ
    rw [Submodule.mem_span_pair] at hF
    obtain ⟨c₁, c₂, rfl⟩ := hF
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_coshCrossL2_osLapMap,
      inner_sinhCrossL2_osLapMap, mul_zero, mul_zero, add_zero]

private lemma contDiff_mul_h1_eq_sub {g u : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hu : TauCeti.IsInH1Interval (-1) 1 u) {s t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hst : s ≤ t) :
    g t * u t - g s * u s =
      ∫ r in s..t, (deriv g r * u r + g r * deriv u r) := by
  have hsub : Set.uIcc s t ⊆ Set.uIcc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le neg_one_le_one_channel]
    exact Set.Icc_subset_Icc hs.1 ht.2
  have hg_ac : AbsolutelyContinuousOnInterval g s t :=
    ((TauCeti.isInH1Interval_of_contDiff hg).absolutelyContinuousOnInterval
      neg_one_le_one_channel).mono hsub
  have hu_ac : AbsolutelyContinuousOnInterval u s t :=
    (hu.absolutelyContinuousOnInterval neg_one_le_one_channel).mono hsub
  have hg_d : ∀ᵐ r, r ∈ Set.uIoc s t → HasDerivAt g (deriv g r) r :=
    Eventually.of_forall fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt
  have hu_d : ∀ᵐ r, r ∈ Set.uIoc s t → HasDerivAt u (deriv u r) r := by
    filter_upwards [hu.ae_hasDerivAt neg_one_le_one_channel] with r hr hm
    rw [Set.uIoc_of_le hst] at hm
    rw [Set.uIoc_of_le neg_one_le_one_channel] at hr
    exact hr (Set.Ioc_subset_Ioc hs.1 ht.2 hm)
  have hibp := hg_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu_ac hg_d hu_d
  have h1 : IntervalIntegrable (fun r ↦ deriv g r * u r) volume s t := by
    have hi : IntervalIntegrable (fun r ↦ deriv g r * u r) volume (-1) 1 :=
      intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_of_continuousOn (a := -1) (b := 1)
          (hg.continuous_deriv le_rfl).continuousOn)
        hu.isInL2Interval
    exact hi.mono_set hsub
  have h2 : IntervalIntegrable (fun r ↦ g r * deriv u r) volume s t := by
    have hi : IntervalIntegrable (fun r ↦ g r * deriv u r) volume (-1) 1 :=
      intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_of_continuousOn (a := -1) (b := 1) hg.continuous.continuousOn)
        (TauCeti.isInL2Interval_iff.2 hu.memLp_deriv)
    exact hi.mono_set hsub
  rw [intervalIntegral.integral_add h1 h2]
  linear_combination -hibp

private lemma real_cos_cd (p : ℝ) : ContDiff ℝ 1 (fun y : ℝ ↦ (Real.cos (p * y) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma real_sin_cd (p : ℝ) : ContDiff ℝ 1 (fun y : ℝ ↦ (Real.sin (p * y) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma deriv_real_cos_mul (p y : ℝ) :
    deriv (fun t : ℝ ↦ (Real.cos (p * t) : ℂ)) y = -(p : ℂ) * (Real.sin (p * y) : ℂ) := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos (p * t)) (-p * Real.sin (p * y)) y :=
    (((hasDerivAt_id' y).const_mul p).cos).congr_deriv (by ring)
  simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).deriv

private lemma deriv_real_sin_mul (p y : ℝ) :
    deriv (fun t : ℝ ↦ (Real.sin (p * t) : ℂ)) y = (p : ℂ) * (Real.cos (p * y) : ℂ) := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Real.sin (p * t)) (p * Real.cos (p * y)) y :=
    (((hasDerivAt_id' y).const_mul p).sin).congr_deriv (by ring)
  simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y h0).deriv

/-- Wronskian invariance on `[-1, 1]` for any `H²(-1, 1; ℂ)` solution of `w'' + p² w = 0`. -/
theorem wronskian_const_of_d2_add_sq_mul_eq_zero (p : ℝ) {w : ℝ → ℂ}
    (hw : TauCeti.PDE.ChannelStokes.IsInH2Interval w)
    (hode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv w) y + (p : ℂ) ^ 2 * w y = 0)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ((p : ℂ) * (Real.cos (p * s) : ℂ) * w s -
        (Real.sin (p * s) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) s =
      (p : ℂ) * (Real.cos (p * t) : ℂ) * w t -
        (Real.sin (p * t) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) t) ∧
    ((p : ℂ) * (Real.sin (p * s) : ℂ) * w s +
        (Real.cos (p * s) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) s =
      (p : ℂ) * (Real.sin (p * t) : ℂ) * w t +
        (Real.cos (p * t) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) t) := by
  let w' := derivWithin w (Set.Icc (-1 : ℝ) 1)
  let W₁ : ℝ → ℂ := fun y ↦
    (p : ℂ) * (Real.cos (p * y) : ℂ) * w y - (Real.sin (p * y) : ℂ) * w' y
  let W₂ : ℝ → ℂ := fun y ↦
    (p : ℂ) * (Real.sin (p * y) : ℂ) * w y + (Real.cos (p * y) : ℂ) * w' y
  suffices hle : ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → a ≤ b →
      W₁ a = W₁ b ∧ W₂ a = W₂ b by
    rcases le_total s t with hst | hts
    · exact hle s t hs ht hst
    · exact ⟨(hle t s ht hs hts).1.symm, (hle t s ht hs hts).2.symm⟩
  intro a b ha hb hab
  have hae_ode : ∀ᵐ r, r ∈ Set.Ioo (-1 : ℝ) 1 → deriv (deriv w) r + (p : ℂ) ^ 2 * w r = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).1 hode
  have hae_uIoc : ∀ᵐ r ∂(volume.restrict (Set.uIoc a b)),
      w' r = deriv w r ∧ deriv w' r = -((p : ℂ) ^ 2 * w r) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_ode, volume.ae_ne (1 : ℝ)] with r hode_r hr1 hm
    rw [Set.uIoc_of_le hab] at hm
    have hrO : r ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_lt ha.1 hm.1, lt_of_le_of_ne (hm.2.trans hb.2) hr1⟩
    have hd1 : w' r = deriv w r :=
      derivWithin_of_mem_nhds
        (Filter.mem_of_superset (Ioo_mem_nhds hrO.1 hrO.2) Ioo_subset_Icc_self)
    have hd2 : deriv w' r = deriv (deriv w) r :=
      Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hrO.1 hrO.2) fun q hq ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2) Ioo_subset_Icc_self)
    exact ⟨hd1, by rw [hd2]; linear_combination hode_r hrO⟩
  have hc_cd : ContDiff ℝ 1 (fun y : ℝ ↦ (p : ℂ) * (Real.cos (p * y) : ℂ)) :=
    contDiff_const.mul (real_cos_cd p)
  have hs_cd : ContDiff ℝ 1 (fun y : ℝ ↦ (p : ℂ) * (Real.sin (p * y) : ℂ)) :=
    contDiff_const.mul (real_sin_cd p)
  have h1 := contDiff_mul_h1_eq_sub hc_cd hw.1 ha hb hab
  have h2 := contDiff_mul_h1_eq_sub (real_sin_cd p) hw.2 ha hb hab
  have h3 := contDiff_mul_h1_eq_sub hs_cd hw.1 ha hb hab
  have h4 := contDiff_mul_h1_eq_sub (real_cos_cd p) hw.2 ha hb hab
  have hd_pc : ∀ r, deriv (fun y : ℝ ↦ (p : ℂ) * (Real.cos (p * y) : ℂ)) r =
      -((p : ℂ) ^ 2) * (Real.sin (p * r) : ℂ) := fun r ↦ by
    rw [deriv_const_mul _ ((real_cos_cd p).differentiable one_ne_zero r), deriv_real_cos_mul]
    ring
  have hd_ps : ∀ r, deriv (fun y : ℝ ↦ (p : ℂ) * (Real.sin (p * y) : ℂ)) r =
      (p : ℂ) ^ 2 * (Real.cos (p * r) : ℂ) := fun r ↦ by
    rw [deriv_const_mul _ ((real_sin_cd p).differentiable one_ne_zero r), deriv_real_sin_mul]
    ring
  have heq1 : ∫ r in a..b, (deriv (fun y ↦ (p : ℂ) * (Real.cos (p * y) : ℂ)) r * w r +
        (p : ℂ) * (Real.cos (p * r) : ℂ) * deriv w r) =
      ∫ r in a..b, (deriv (fun y ↦ (Real.sin (p * y) : ℂ)) r * w' r +
        (Real.sin (p * r) : ℂ) * deriv w' r) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 hae_uIoc] with r hr hm
    obtain ⟨hr1, hr2⟩ := hr hm
    rw [hd_pc, deriv_real_sin_mul, hr1, hr2]; ring
  have heq2 : ∫ r in a..b, (deriv (fun y ↦ (p : ℂ) * (Real.sin (p * y) : ℂ)) r * w r +
        (p : ℂ) * (Real.sin (p * r) : ℂ) * deriv w r) =
      -∫ r in a..b, (deriv (fun y ↦ (Real.cos (p * y) : ℂ)) r * w' r +
        (Real.cos (p * r) : ℂ) * deriv w' r) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).1 hae_uIoc] with r hr hm
    obtain ⟨hr1, hr2⟩ := hr hm
    rw [hd_ps, deriv_real_cos_mul, hr1, hr2]; ring
  have hw1 : W₁ b - W₁ a = 0 := by
    dsimp only [W₁, w'] at heq1 ⊢
    linear_combination h1 - h2 + heq1
  have hw2 : W₂ b - W₂ a = 0 := by
    dsimp only [W₂, w'] at heq2 ⊢
    linear_combination h3 + h4 + heq2
  exact ⟨(sub_eq_zero.1 hw1).symm, (sub_eq_zero.1 hw2).symm⟩

/-- Initial-value ODE uniqueness in `H²(-1, 1; ℂ)`: `p ≠ 0`, `w'' + p² w = 0`, `w(1) = 0`, and
`w'(1) = 0` imply `w = 0` on `[-1, 1]`. -/
theorem eq_zero_of_d2_add_sq_mul_eq_zero_ivp {p : ℝ} (hp : p ≠ 0) {w : ℝ → ℂ}
    (hw : TauCeti.PDE.ChannelStokes.IsInH2Interval w)
    (hode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv w) y + (p : ℂ) ^ 2 * w y = 0)
    (hw1 : w 1 = 0) (hdw1 : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 = 0) :
    Set.EqOn w 0 (Set.Icc (-1 : ℝ) 1) := by
  intro y hy
  have hwr := wronskian_const_of_d2_add_sq_mul_eq_zero p hw hode hy
    ⟨neg_one_le_one_channel, le_rfl⟩
  rw [hw1, hdw1, mul_zero, mul_zero, sub_zero, mul_zero, mul_zero, add_zero] at hwr
  have htrig : ((Real.cos (p * y) ^ 2 + Real.sin (p * y) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hpw : (p : ℂ) * w y = 0 := by
    calc (p : ℂ) * w y =
          (Real.cos (p * y) : ℂ) * ((p : ℂ) * (Real.cos (p * y) : ℂ) * w y -
            (Real.sin (p * y) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) y) +
          (Real.sin (p * y) : ℂ) * ((p : ℂ) * (Real.sin (p * y) : ℂ) * w y +
            (Real.cos (p * y) : ℂ) * derivWithin w (Set.Icc (-1 : ℝ) 1) y) := by
          have hid : (Real.cos (p * y) : ℂ) ^ 2 + (Real.sin (p * y) : ℂ) ^ 2 = 1 := by
            simpa only [Complex.ofReal_add, Complex.ofReal_pow] using htrig
          linear_combination -((p : ℂ) * w y) * hid
      _ = 0 := by rw [hwr.1, hwr.2, mul_zero, mul_zero, add_zero]
  exact mul_eq_zero.1 hpw |>.resolve_left (Complex.ofReal_ne_zero.2 hp)

/-- Boundary-value ODE uniqueness in `H²(-1, 1; ℂ)`: `p ≠ 0`, `sin p ≠ 0`, `cos p ≠ 0`,
`w'' + p² w = 0`, and `w(±1) = 0` imply `w = 0` on `[-1, 1]`. -/
theorem eq_zero_of_d2_add_sq_mul_eq_zero_bvp {p : ℝ} (hp : p ≠ 0)
    (hsin : Real.sin p ≠ 0) (hcos : Real.cos p ≠ 0) {w : ℝ → ℂ}
    (hw : TauCeti.PDE.ChannelStokes.IsInH2Interval w)
    (hode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      deriv (deriv w) y + (p : ℂ) ^ 2 * w y = 0)
    (hw_neg : w (-1) = 0) (hw_pos : w 1 = 0) :
    Set.EqOn w 0 (Set.Icc (-1 : ℝ) 1) := by
  have hwr := wronskian_const_of_d2_add_sq_mul_eq_zero p hw hode
    ⟨le_rfl, neg_one_le_one_channel⟩ ⟨neg_one_le_one_channel, le_rfl⟩
  simp only [hw_neg, hw_pos, mul_zero, mul_one, mul_neg, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, zero_sub, zero_add, neg_mul, neg_neg] at hwr
  have hsinC : (Real.sin p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
  have hcosC : (Real.cos p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcos
  have hadd : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 +
      derivWithin w (Set.Icc (-1 : ℝ) 1) (-1) = 0 :=
    mul_left_cancel₀ hsinC (by linear_combination hwr.1)
  have hsub : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 -
      derivWithin w (Set.Icc (-1 : ℝ) 1) (-1) = 0 :=
    mul_left_cancel₀ hcosC (by linear_combination -hwr.2)
  have hdw1 : derivWithin w (Set.Icc (-1 : ℝ) 1) 1 = 0 := by
    linear_combination (hadd + hsub) / 2
  exact eq_zero_of_d2_add_sq_mul_eq_zero_ivp hp hw hode hw_pos hdw1

end OrrSommerfeldRangeAndWronskian

end Papers.arxiv_2602_09137

end
