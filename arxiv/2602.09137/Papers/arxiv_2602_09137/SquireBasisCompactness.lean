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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2602_09137.HelmholtzDerivOps
public import Papers.arxiv_2602_09137.SpectralModes

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Squire Orthonormal Hilbert Basis and Rellich Compactness on `[-1, 1]`

This module formalizes the Hilbert-space packaging of the streamwise-constant Squire eigenmodes
$\{\varphi_m\}_{m \ge 1}$ in $L^2(-1, 1; \mathbb{C})$ (`CrossSectionL2`), their exact diagonal
action under the bounded Squire inverse `squireInv`, and Rellich--Kondrachov compactness of the
Sobolev inclusion `h1ZeroToCrossL2 : H1ZeroComplex →L[ℂ] CrossSectionL2` via explicit finite-rank
Fourier-sine projections and cosine derivative Bessel bounds.

## Main declarations

* Squire `L²` basis & diagonalization: `squireBasisVec`, `squireBasisVec_coeFn`,
  `orthonormal_squireBasisVec`, `orthogonal_span_squireBasisVec_eq_bot`, `squireHilbertBasis`,
  `squireHilbertBasis_apply`, `squireModeH1`, `squireInvH1_squireBasisVec`,
  `squireInv_squireBasisVec`.
* Cosine derivative system & Rellich compactness: `cosBasisVec`, `orthonormal_cosBasisVec`,
  `inner_squireBasisVec_h1ZeroToCrossL2`, `isCompactOperator_h1ZeroToCrossL2`.

## Source correspondence

From `PRF2026_channel_wnl_arxiv_final.tex` (`arXiv:2602.09137v3`):
* `\label{app.OS-Sq-modes}` (`\label{eq.eigSquire}`): `squireBasisVec`, `squireHilbertBasis`,
  `squireInv_squireBasisVec`.
* Compact Sobolev embedding underlying the discrete Orr--Sommerfeld spectrum in
  `\label{app.OS-Sq-modes}`: `isCompactOperator_h1ZeroToCrossL2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### Section 1: Squire `HilbertBasis` in `CrossSectionL2` and `squireInv` Diagonalization -/

private lemma squireMode_complex_isInL2 (m : ℕ) :
    TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (squireMode m y : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn
    (Complex.continuous_ofReal.comp (contDiff_squireMode m (n := 1)).continuous).continuousOn

/-- The `0`-based `CrossSectionL2` vector representing the `(m + 1)`-st Squire eigenfunction
$\varphi_{m+1}(y) = \sin(\frac{(m+1)\pi}{2}(y + 1))$ on `(-1, 1)`. -/
def squireBasisVec (m : ℕ) : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  toCrossSectionL2 (squireMode_complex_isInL2 (m + 1))

/-- Almost-everywhere evaluation of `squireBasisVec m` on `(-1, 1)`. -/
theorem squireBasisVec_coeFn (m : ℕ) :
    (squireBasisVec m : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun y : ℝ ↦ (squireMode (m + 1) y : ℂ) :=
  toCrossSectionL2_coeFn (squireMode_complex_isInL2 (m + 1))

/-- Orthonormality of `{squireBasisVec m}_{m : ℕ}` in `CrossSectionL2`. -/
theorem orthonormal_squireBasisVec : Orthonormal ℂ squireBasisVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [squireBasisVec, squireBasisVec, toCrossSectionL2_inner]
  have heq : (fun y : ℝ ↦ star (squireMode (m + 1) y : ℂ) * (squireMode (n + 1) y : ℂ)) =
      fun y : ℝ ↦ ((squireMode (m + 1) y * squireMode (n + 1) y : ℝ) : ℂ) :=
    funext fun y ↦ by rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [heq, intervalIntegral.integral_ofReal, integral_squireMode_mul_squireMode m n]
  split_ifs <;> simp

/-- Density/completeness of `{squireBasisVec m}_{m : ℕ}` in `CrossSectionL2`: its span has
trivial orthogonal complement. -/
theorem orthogonal_span_squireBasisVec_eq_bot :
    (Submodule.span ℂ (Set.range squireBasisVec))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth : ∀ m : ℕ, ∫ y in (-1 : ℝ)..1, (f : ℝ → ℂ) y * (squireMode (m + 1) y : ℂ) = 0 := by
    intro m
    have h0 : ⟪squireBasisVec m, f⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ f).1 hf (squireBasisVec m) (Submodule.subset_span ⟨m, rfl⟩)
    rw [crossSectionL2_inner_eq] at h0
    rw [← h0]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [squireBasisVec_coeFn m] with y hy
    rw [hy, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hmeas_eq : volume.restrict (Set.Ioc (-1 : ℝ) 1) = volume.restrict (Set.Ioo (-1 : ℝ) 1) :=
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  have hf_mem : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    rw [hmeas_eq]
    exact MeasureTheory.Lp.memLp f
  have hRe_mem : MemLp (fun y ↦ ((f : ℝ → ℂ) y).re) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    Complex.reCLM.comp_memLp' hf_mem
  have hIm_mem : MemLp (fun y ↦ ((f : ℝ → ℂ) y).im) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    Complex.imCLM.comp_memLp' hf_mem
  have hint (m : ℕ) : IntervalIntegrable
      (fun y : ℝ ↦ (f : ℝ → ℂ) y * (squireMode (m + 1) y : ℂ)) volume (-1) 1 :=
    intervalIntegrable_mul_of_isInL2 (crossSectionL2_isInL2 f) (squireMode_complex_isInL2 (m + 1))
  have hRe_orth : ∀ k : ℕ, 0 < k →
      ∫ y in (-1 : ℝ)..1, ((f : ℝ → ℂ) y).re * squireMode k y = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint m)
    simp only [Complex.reCLM_apply, horth m, Complex.zero_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hcomm
    exact hcomm
  have hIm_orth : ∀ k : ℕ, 0 < k →
      ∫ y in (-1 : ℝ)..1, ((f : ℝ → ℂ) y).im * squireMode k y = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint m)
    simp only [Complex.imCLM_apply, horth m, Complex.zero_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hcomm
    exact hcomm
  have hRe_ae := ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero hRe_mem hRe_orth
  have hIm_ae := ae_eq_zero_of_forall_integral_mul_squireMode_eq_zero hIm_mem hIm_orth
  rw [hmeas_eq] at hRe_ae hIm_ae
  apply MeasureTheory.Lp.ext
  filter_upwards [hRe_ae, hIm_ae, MeasureTheory.Lp.coeFn_zero ℂ 2
    (volume.restrict (Set.Ioo (-1 : ℝ) 1))] with y hyRe hyIm hy0
  rw [hy0, Pi.zero_apply]
  exact Complex.ext hyRe hyIm

/-- The orthonormal `HilbertBasis` of `CrossSectionL2` formed by the Squire eigenmodes
`squireBasisVec`. -/
def squireHilbertBasis : HilbertBasis ℕ ℂ TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_squireBasisVec orthogonal_span_squireBasisVec_eq_bot

@[simp, grind =]
theorem squireHilbertBasis_apply (m : ℕ) : squireHilbertBasis m = squireBasisVec m := by
  rw [squireHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

private def squireModeExt (m : ℕ) (y : ℝ) : ℂ :=
  if y ∈ Set.Icc (-1 : ℝ) 1 then (squireMode (m + 1) y : ℂ) else 0

private lemma squireModeExt_isInH2 (m : ℕ) :
    TauCeti.PDE.ChannelStokes.IsInH2Interval (squireModeExt m) := by
  have hcd : ContDiff ℝ 2 (fun y : ℝ ↦ (squireMode (m + 1) y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_squireMode (m + 1))
  exact (TauCeti.PDE.ChannelStokes.isInH2Interval_of_contDiff hcd).congr_on_Icc
    fun y hy ↦ by simp [squireModeExt, hy]

/-- Zero-extended `(m + 1)`-st Squire eigenfunction in `H1ZeroComplex`. -/
def squireModeH1 (m : ℕ) : TauCeti.PDE.ChannelStokes.H1ZeroComplex where
  val := squireModeExt m
  isInH1Zero := TauCeti.isInH1ZeroInterval_iff.2
    ⟨(squireModeExt_isInH2 m).isInH1Interval, by simp [squireModeExt], by simp [squireModeExt]⟩
  eq_zero_of_notMem := fun y hy ↦ ite_eq_right_iff.mpr fun hm ↦ (hy hm).elim

@[simp]
theorem squireModeH1_toCrossL2 (m : ℕ) : h1ZeroToCrossL2 (squireModeH1 m) = squireBasisVec m := by
  apply MeasureTheory.Lp.ext
  filter_upwards [h1ZeroToCrossL2_coeFn (squireModeH1 m), squireBasisVec_coeFn m,
    ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hyO
  rw [hy1, hy2]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn (Ioo_subset_Icc_self hyO)).elim

private lemma deriv2_ofReal_squireMode (m : ℕ) (y : ℝ) :
    deriv (deriv (fun t : ℝ ↦ (squireMode m t : ℂ))) y =
      ((deriv (deriv (squireMode m)) y : ℝ) : ℂ) := by
  have hd1 : deriv (fun t : ℝ ↦ (squireMode m t : ℂ)) =
      fun t : ℝ ↦ ((deriv (squireMode m) t : ℝ) : ℂ) := funext fun t ↦ by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, (hasDerivAt_squireMode m t).deriv]
      using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_squireMode m t)).deriv
  rw [hd1]
  have hd2 : HasDerivAt (deriv (squireMode m)) (deriv (deriv (squireMode m)) y) y :=
    ((contDiff_squireMode m (n := 2)).differentiable_deriv_two y).hasDerivAt
  simpa only [Function.comp_def, Complex.ofRealCLM_apply]
    using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).deriv

private lemma squireEigenvalue_succ_neg (m : ℕ) (ξ : ℝ) : squireEigenvalue (m + 1) ξ < 0 := by
  rw [squireEigenvalue_def]
  have h1 : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by positivity
  have h2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
  linarith

/-- Exact eigenfunction formula for `squireInvH1 ξ` on `squireBasisVec m`. -/
theorem squireInvH1_squireBasisVec (ξ : ℝ) (m : ℕ) :
    squireInvH1 ξ (squireBasisVec m) =
      ((squireEigenvalue (m + 1) ξ : ℂ))⁻¹ • squireModeH1 m := by
  set c : ℂ := ((squireEigenvalue (m + 1) ξ : ℂ))⁻¹
  have hγ_ne : (squireEigenvalue (m + 1) ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (squireEigenvalue_succ_neg m ξ).ne
  symm
  refine squireInvH1_unique ξ (squireBasisVec m) ((squireModeExt_isInH2 m).const_smul c) ?_
  filter_upwards [deriv2_smul_ae_of_isInH2 (squireModeExt_isInH2 m) c, squireBasisVec_coeFn m,
    ae_restrict_mem measurableSet_Ioo] with y hy_smul hy_vec hyO
  have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hyO
  have heq_nhds : squireModeExt m =ᶠ[𝓝 y] fun t : ℝ ↦ (squireMode (m + 1) t : ℂ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hyO.1 hyO.2) fun t ht ↦
      ite_eq_left_iff.mpr fun hn ↦ (hn (Ioo_subset_Icc_self ht)).elim
  have hd2 : deriv (deriv (squireModeExt m)) y =
      ((deriv (deriv (squireMode (m + 1))) y : ℝ) : ℂ) := by
    rw [heq_nhds.deriv.deriv_eq, deriv2_ofReal_squireMode]
  have hval_y : squireModeExt m y = (squireMode (m + 1) y : ℂ) :=
    ite_eq_left_iff.mpr fun hn ↦ (hn hyIcc).elim
  change deriv (deriv (c • squireModeExt m)) y - (ξ : ℂ) ^ 2 * (c * squireModeExt m y) = _
  rw [hy_smul, Pi.smul_apply, smul_eq_mul, hd2, hval_y, hy_vec]
  have heig : ((deriv (deriv (squireMode (m + 1))) y : ℝ) : ℂ) -
      (ξ : ℂ) ^ 2 * (squireMode (m + 1) y : ℂ) =
      (squireEigenvalue (m + 1) ξ : ℂ) * (squireMode (m + 1) y : ℂ) := by
    exact_mod_cast squireMode_eigen_eq (m + 1) ξ y
  calc c * ((deriv (deriv (squireMode (m + 1))) y : ℝ) : ℂ) -
        (ξ : ℂ) ^ 2 * (c * (squireMode (m + 1) y : ℂ))
      = c * (((deriv (deriv (squireMode (m + 1))) y : ℝ) : ℂ) -
          (ξ : ℂ) ^ 2 * (squireMode (m + 1) y : ℂ)) := by ring
    _ = c * ((squireEigenvalue (m + 1) ξ : ℂ) * (squireMode (m + 1) y : ℂ)) := by rw [heig]
    _ = (squireMode (m + 1) y : ℂ) := by
      dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul]

/-- Exact diagonalization of `squireInv ξ` on the Squire `HilbertBasis` vectors:
`S_ξ⁻¹ φ_{m+1} = γ_{m+1}(ξ)⁻¹ φ_{m+1}`. -/
theorem squireInv_squireBasisVec (ξ : ℝ) (m : ℕ) :
    squireInv ξ (squireBasisVec m) =
      ((squireEigenvalue (m + 1) ξ : ℂ))⁻¹ • squireBasisVec m := by
  rw [squireInv_apply, squireInvH1_squireBasisVec, map_smul, squireModeH1_toCrossL2]

/-! ### Section 2: Orthonormal Cosine System & Rellich Compactness of `h1ZeroToCrossL2` -/

private def cosModeFun (m : ℕ) (y : ℝ) : ℝ :=
  Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi / 2 * (y + 1))

private lemma cosModeFun_cd (m : ℕ) : ContDiff ℝ ∞ (fun y : ℝ ↦ (cosModeFun m y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp <|
    (contDiff_const.mul (contDiff_id.add contDiff_const)).cos

private lemma cosModeFun_isInL2 (m : ℕ) :
    TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (cosModeFun m y : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn (cosModeFun_cd m).continuous.continuousOn

/-- Normalized cosine vector `y ↦ cos(((m + 1)π/2)(y + 1))` in `CrossSectionL2` paired with
derivatives of `H₀¹` functions. -/
def cosBasisVec (m : ℕ) : TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  toCrossSectionL2 (cosModeFun_isInL2 m)

/-- Orthonormality of `{cosBasisVec m}_{m : ℕ}` in `CrossSectionL2`. -/
theorem orthonormal_cosBasisVec : Orthonormal ℂ cosBasisVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [cosBasisVec, cosBasisVec, toCrossSectionL2_inner]
  have heq : (fun y : ℝ ↦ star (cosModeFun m y : ℂ) * (cosModeFun n y : ℂ)) =
      fun y : ℝ ↦ ((cosModeFun m y * cosModeFun n y : ℝ) : ℂ) :=
    funext fun y ↦ by rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [heq, intervalIntegral.integral_ofReal]
  have hsub : ∀ y : ℝ, cosModeFun m y * cosModeFun n y =
      (fun θ ↦ Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ))
        (Real.pi / 2 * y + Real.pi / 2) := fun y ↦ by
    simp only [cosModeFun, Nat.cast_add, Nat.cast_one]; congr 2 <;> ring
  have hcongr : ∫ y in (-1 : ℝ)..1, cosModeFun m y * cosModeFun n y =
      ∫ y in (-1 : ℝ)..1,
        (fun θ ↦ Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ))
          (Real.pi / 2 * y + Real.pi / 2) :=
    intervalIntegral.integral_congr fun y _ ↦ hsub y
  rw [hcongr, intervalIntegral.integral_comp_mul_add
    (f := fun θ ↦ Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ))
    (c := Real.pi / 2) (d := Real.pi / 2) (by positivity)]
  rw [show Real.pi / 2 * (-1 : ℝ) + Real.pi / 2 = 0 by ring,
    show Real.pi / 2 * (1 : ℝ) + Real.pi / 2 = Real.pi by ring, smul_eq_mul, inv_div]
  have hprod : (fun θ : ℝ ↦ Real.cos (((m : ℝ) + 1) * θ) * Real.cos (((n : ℝ) + 1) * θ)) =
      fun θ : ℝ ↦ (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) +
        Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ)) := funext fun θ ↦ by
    have h2 := Real.two_mul_cos_mul_cos (((m : ℝ) + 1) * θ) (((n : ℝ) + 1) * θ)
    have hd : ((m : ℝ) + 1) * θ - ((n : ℝ) + 1) * θ = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ := by
      push_cast; ring
    have hs : ((m : ℝ) + 1) * θ + ((n : ℝ) + 1) * θ = (((m + n + 2 : ℕ) : ℤ) : ℝ) * θ := by
      push_cast; ring
    linarith [h2, hd ▸ hs ▸ h2]
  rw [hprod, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ)).intervalIntegrable 0 Real.pi),
    TauCeti.integral_cos_int_mul ((m : ℤ) - (n : ℤ)),
    TauCeti.integral_cos_int_mul ((m + n + 2 : ℕ) : ℤ)]
  have hsum_ne : ((m + n + 2 : ℕ) : ℤ) ≠ 0 := by omega
  have hdiff_iff : ((m : ℤ) - (n : ℤ)) = 0 ↔ m = n := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hsum_ne h).elim, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hmn : m = n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h (hdiff_iff.2 hmn)).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hmn).elim]
    have h1 : 2 / Real.pi * (1 / 2 * Real.pi) = (1 : ℝ) := by field_simp [hpi]
    exact_mod_cast h1
  · have hdnz : ((m : ℤ) - (n : ℤ)) ≠ 0 := mt hdiff_iff.1 hmn
    rw [ite_eq_right_iff.mpr fun h ↦ (hdnz h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, mul_zero, mul_zero, Complex.ofReal_zero]

private lemma deriv_cosModeFun_complex (m : ℕ) (y : ℝ) :
    deriv (fun t : ℝ ↦ (cosModeFun m t : ℂ)) y =
      -((((m + 1 : ℕ) : ℝ) * Real.pi / 2 : ℝ) : ℂ) * (squireMode (m + 1) y : ℂ) := by
  let k : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / 2
  have hlin : HasDerivAt (fun t : ℝ ↦ k * (t + 1)) k y :=
    (((hasDerivAt_id' y).add_const (1 : ℝ)).const_mul k).congr_deriv (by ring)
  have hcos : HasDerivAt (cosModeFun m) (-k * squireMode (m + 1) y) y := by
    have hfun : cosModeFun m = fun t : ℝ ↦ Real.cos (k * (t + 1)) := rfl
    rw [hfun, squireMode_def]
    exact hlin.cos.congr_deriv (by dsimp [k]; ring)
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg]
    using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hcos).deriv

/-- Integration-by-parts identity expressing Fourier-sine coefficients of `u ∈ H₀¹(-1, 1; ℂ)` in
terms of Fourier-cosine coefficients of `u'`:
`⟪squireBasisVec m, h1ZeroToCrossL2 u⟫_ℂ = (2 / ((m + 1)π)) * ⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ`. -/
theorem inner_squireBasisVec_h1ZeroToCrossL2 (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex)
    (m : ℕ) :
    ⟪squireBasisVec m, h1ZeroToCrossL2 u⟫_ℂ =
      ((2 / (((m + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) * ⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ := by
  let k : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / 2
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk_pos.ne'
  have hg_h1 : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (cosModeFun m y : ℂ)) :=
    TauCeti.isInH1Interval_of_contDiff ((cosModeFun_cd m).of_le (by simp))
  have hibp := congrArg star
    (TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one_channel hg_h1 u.2)
  rw [← intervalIntegral_star_eq, star_neg, ← intervalIntegral_star_eq] at hibp
  have hL : ∫ y in (-1 : ℝ)..1,
        star (deriv (fun t : ℝ ↦ (cosModeFun m t : ℂ)) y * star (u.1 y)) =
      -(k : ℂ) * ⟪squireBasisVec m, h1ZeroToCrossL2 u⟫_ℂ := by
    rw [crossSectionL2_inner_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [squireBasisVec_coeFn m, h1ZeroToCrossL2_coeFn u] with y hs hu
    rw [star_mul', star_star, deriv_cosModeFun_complex, hs, hu, star_mul', star_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    dsimp only [k]; ring
  have hR : ∫ y in (-1 : ℝ)..1,
        star ((cosModeFun m y : ℂ) * star (deriv u.1 y)) =
      ⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ := by
    rw [crossSectionL2_inner_eq]
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [toCrossSectionL2_coeFn (cosModeFun_isInL2 m), h1ZeroDerivL_coeFn u]
      with y hc hd
    change _ = star ((toCrossSectionL2 (cosModeFun_isInL2 m) : ℝ → ℂ) y) * _
    rw [hc, hd, star_mul', star_star]
  rw [hL, hR] at hibp
  have heq : (k : ℂ) * ⟪squireBasisVec m, h1ZeroToCrossL2 u⟫_ℂ =
      ⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ := by linear_combination -hibp
  have hinv : ((2 / (((m + 1 : ℕ) : ℝ) * Real.pi) : ℝ) : ℂ) = (k : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]
    congr 1
    dsimp [k]
    field_simp [Real.pi_pos.ne']
  rw [hinv, ← heq, inv_mul_cancel_left₀ hkC]

private def squireTruncProj (N : ℕ) :
    TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
  ∑ m ∈ Finset.range N,
    ContinuousLinearMap.smulRight
      ((innerSL ℂ (squireBasisVec m)).comp h1ZeroToCrossL2) (squireBasisVec m)

private lemma isCompactOperator_squireTruncProj (N : ℕ) :
    IsCompactOperator (squireTruncProj N) := by
  change squireTruncProj N ∈
    compactOperator (RingHom.id ℂ) TauCeti.PDE.ChannelStokes.H1ZeroComplex
      TauCeti.PDE.ChannelStokes.CrossSectionL2
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  let φ : TauCeti.PDE.ChannelStokes.H1ZeroComplex →L[ℂ] ℂ :=
    (innerSL ℂ (squireBasisVec m)).comp h1ZeroToCrossL2
  let ψ : ℂ →L[ℂ] TauCeti.PDE.ChannelStokes.CrossSectionL2 :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (squireBasisVec m)
  have hφ : IsCompactOperator φ := isCompactOperator_of_locallyCompactSpace_dom φ
  change IsCompactOperator (⇑ψ ∘ ⇑φ)
  exact hφ.continuous_comp ψ.continuous

private lemma inner_squireBasisVec_squireTruncProj_sub (N : ℕ)
    (u : TauCeti.PDE.ChannelStokes.H1ZeroComplex) (m : ℕ) :
    ⟪squireBasisVec m, (squireTruncProj N - h1ZeroToCrossL2) u⟫_ℂ =
      if m < N then 0 else -⟪squireBasisVec m, h1ZeroToCrossL2 u⟫_ℂ := by
  rw [sub_apply, inner_sub_right]
  have hsum : ⟪squireBasisVec m, squireTruncProj N u⟫_ℂ =
      ∑ k ∈ Finset.range N,
        ⟪squireBasisVec k, h1ZeroToCrossL2 u⟫_ℂ * ⟪squireBasisVec m, squireBasisVec k⟫_ℂ := by
    simp only [squireTruncProj, sum_apply, inner_sum, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_smul_right]
  rw [hsum]
  have horth (k : ℕ) : ⟪squireBasisVec m, squireBasisVec k⟫_ℂ = if k = m then 1 else 0 := by
    rw [orthonormal_iff_ite.1 orthonormal_squireBasisVec m k]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hkm : k ≠ m := Ne.symm hmk
      simp [hmk, hkm]
  simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> ring

private lemma norm_squireTruncProj_sub_le (N : ℕ) :
    ‖squireTruncProj N - h1ZeroToCrossL2‖ ≤ 2 / (((N + 1 : ℕ) : ℝ) * Real.pi) := by
  let C : ℝ := 2 / (((N + 1 : ℕ) : ℝ) * Real.pi)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun u ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)), mul_pow,
    ← squireHilbertBasis.tsum_norm_sq_inner ((squireTruncProj N - h1ZeroToCrossL2) u)]
  have hterm (m : ℕ) :
      ‖⟪squireHilbertBasis m, (squireTruncProj N - h1ZeroToCrossL2) u⟫_ℂ‖ ^ 2 ≤
        C ^ 2 * ‖⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ‖ ^ 2 := by
    rw [squireHilbertBasis_apply, inner_squireBasisVec_squireTruncProj_sub]
    split_ifs with hm
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
    · have hNm : N ≤ m := Nat.le_of_not_lt hm
      rw [norm_neg, inner_squireBasisVec_h1ZeroToCrossL2, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have hcoef : 2 / (((m + 1 : ℕ) : ℝ) * Real.pi) ≤ C := by
        dsimp [C]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hNm 1
        exact mul_le_mul_of_nonneg_right hcast Real.pi_pos.le
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hcoef 2) (sq_nonneg _)
  have hsum_cos : Summable (fun m : ℕ ↦ ‖⟪cosBasisVec m, h1ZeroDerivL u⟫_ℂ‖ ^ 2) :=
    orthonormal_cosBasisVec.inner_products_summable (h1ZeroDerivL u)
  have htsum_le := Summable.tsum_le_tsum hterm
    (squireHilbertBasis.summable_norm_sq_inner ((squireTruncProj N - h1ZeroToCrossL2) u))
    (hsum_cos.mul_left (C ^ 2))
  rw [tsum_mul_left] at htsum_le
  refine htsum_le.trans ?_
  rw [← h1ZeroDerivL_norm u]
  exact mul_le_mul_of_nonneg_left
    (orthonormal_cosBasisVec.tsum_inner_products_le (h1ZeroDerivL u)) (sq_nonneg C)

/-- **Rellich--Kondrachov compactness on `(-1, 1)`**: the Sobolev inclusion
`h1ZeroToCrossL2 : H1ZeroComplex →L[ℂ] CrossSectionL2` is a compact operator. -/
theorem isCompactOperator_h1ZeroToCrossL2 : IsCompactOperator h1ZeroToCrossL2 := by
  have htend_bound : Tendsto (fun N : ℕ ↦ 2 / (((N + 1 : ℕ) : ℝ) * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) * Real.pi)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const Real.pi_pos
    exact tendsto_const_nhds.div_atTop h1
  have htend_norm : Tendsto (fun N : ℕ ↦ ‖squireTruncProj N - h1ZeroToCrossL2‖) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ ContinuousLinearMap.opNorm_nonneg (squireTruncProj N - h1ZeroToCrossL2))
      norm_squireTruncProj_sub_le htend_bound
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.2 htend_norm)
    (Filter.Eventually.of_forall isCompactOperator_squireTruncProj)

end Papers.arxiv_2602_09137

end
