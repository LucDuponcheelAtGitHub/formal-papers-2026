module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2609_16481.LpCalculus
public import Papers.arxiv_2609_16481.RadialSpaces

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2609_16481.BanachSubmanifold

/-!
# Finite-Codimension Banach Lagrange Multiplier Rule and $L^p_w$ Dual Utilities

Banach-space Lagrange multiplier theory for finite-codimension $C^1$ level sets, weighted $L^p_w$
integral orthogonality and step-jump linear independence, and pointwise $\varphi_p$ inversion for
Zhibo Cheng, Yuchao He, Sunan Wang, and Yonghui Xia, *Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching*
(`arXiv:2609.16481v2`, `radial_inverse_nodal260916.tex`).

## Main declarations

- **Finite-codimension Banach Lagrange multiplier rule**:
  `surjective_pi_clm_iff_linearIndependent`, `lagrange_multiplier_rule_clm`,
  `lagrange_multiplier_rule`, `lagrange_multiplier_rule_of_isLocalMinOn`,
  `lagrange_multiplier_rule_of_linearIndependent`, `lagrange_multiplier_real`.
- **$L^p_w$ dual orthogonality & step-jump linear independence**:
  `ae_eq_zero_of_integral_mul_eq_zero_of_locallyIntegrableOn`,
  `ae_eq_zero_of_integral_mul_eq_zero_of_integrable`,
  `ae_eq_zero_of_integral_mul_eq_zero_Lp`, `eq_zero_of_stepJump_ae_eq_zero`,
  `linearIndependent_dual_of_stepJump_mul`.
- **Algebraic $\varphi_p$ inversion**: `eq_smul_phiP_of_phiP_eq`, `eq_smul_rpow_of_phiP_eq`,
  `phiP_conjugateExp_mul_sq`, `eq_smul_rpow_mul_sq_of_phiP_eq`.
- **Intended-domain sanity check**: `exists_radialLp3_lagrange_witness`.

## Source correspondence

Corresponds to `radial_inverse_nodal260916.tex`
(`arXiv:2609.16481v2`):
- Section 3 (`\label{lem:independent}`, lines 1525--1548):
  `surjective_pi_clm_iff_linearIndependent`, `ae_eq_zero_of_integral_mul_eq_zero_Lp`,
  `eq_zero_of_stepJump_ae_eq_zero`, `linearIndependent_dual_of_stepJump_mul`.
- Section 4 (`\label{thm:EL-full}`, lines 1684--1730): `lagrange_multiplier_rule`,
  `ae_eq_zero_of_integral_mul_eq_zero_Lp`, `eq_smul_rpow_of_phiP_eq`,
  `eq_smul_rpow_mul_sq_of_phiP_eq`.
- Section 4 (`\label{thm:single-critical}`, lines 1740--1824): `lagrange_multiplier_real`,
  `eq_smul_rpow_mul_sq_of_phiP_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Finite-Codimension Banach Lagrange Multiplier Rule -/

section BanachLagrange

/-- A continuous linear map `f' : E →L[ℝ] (Fin N → ℝ)` is surjective if and only if its
coordinate functionals `(ContinuousLinearMap.proj j).comp f'` are linearly independent over `ℝ`.
-/
theorem surjective_pi_clm_iff_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} (f' : E →L[ℝ] (Fin N → ℝ)) :
    Function.Surjective f' ↔
      LinearIndependent ℝ (fun j : Fin N ↦ (ContinuousLinearMap.proj j).comp f') := by
  constructor
  · intro hsurj
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    obtain ⟨x, hx⟩ := hsurj (Pi.single j (1 : ℝ))
    have h0 : (∑ i : Fin N, c i • ((ContinuousLinearMap.proj i).comp f')) x = 0 := by
      rw [hc, zero_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hx] at h0
    simpa [Pi.single_apply] using h0
  · intro hli
    by_contra hnsurj
    let W : Submodule ℝ (Fin N → ℝ) := LinearMap.range f'.toLinearMap
    have hW_ne : W ≠ ⊤ := fun htop ↦ hnsurj (LinearMap.range_eq_top.mp htop)
    have hann_ne : W.dualAnnihilator ≠ ⊥ := by
      rwa [ne_eq, Submodule.dualAnnihilator_eq_bot_iff]
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
    let c : Fin N → ℝ := fun j ↦ φ (Pi.single j (1 : ℝ))
    have hφ_eval : ∀ v : Fin N → ℝ, φ v = ∑ j : Fin N, c j * v j := fun v ↦ by
      have hv : v = ∑ j : Fin N, v j • Pi.single j (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
    have hsum_zero : ∑ j : Fin N, c j • ((ContinuousLinearMap.proj j).comp f') = 0 := by
      ext x
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        zero_apply, ← hφ_eval (f' x)]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ_mem (f' x) ⟨x, rfl⟩
    have hc0 : ∀ j : Fin N, c j = 0 := Fintype.linearIndependent_iff.mp hli c hsum_zero
    apply hφ_ne
    ext j
    exact hc0 j

/-- **Finite-codimension Banach Lagrange multiplier rule** (arbitrary finite-dimensional
codomain): if `x₀` is a local minimizer of `J : E → ℝ` on `{x | f x = f x₀}`, where `f : E → F`
is `C¹` at `x₀` with surjective Fréchet derivative `Df` onto a finite-dimensional space `F`, and
`HasFDerivAt J DJ x₀`, then there exists `Λ : F →L[ℝ] ℝ` such that `∀ h : E, DJ h = Λ (Df h)`. -/
theorem lagrange_multiplier_rule_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {J : E → ℝ} {f : E → F} {x₀ : E} {DJ : E →L[ℝ] ℝ} {Df : E →L[ℝ] F}
    (hmin : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, f x = f x₀ → J x₀ ≤ J x)
    (hJ : HasFDerivAt J DJ x₀) (hf : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f Df x₀)
    (hsurj : Function.Surjective Df) :
    ∃ Λ : F →L[ℝ] ℝ, ∀ h : E, DJ h = Λ (Df h) := by
  obtain ⟨U, hU_nhds, hU_min⟩ := hmin
  have hDf_eq : fderiv ℝ f x₀ = Df := hf'.fderiv
  have hsurj' : Function.Surjective (fderiv ℝ f x₀) := hDf_eq ▸ hsurj
  obtain ⟨e, hx₀_e, he_x₀, _, _, he_slice, hderiv⟩ :=
    exists_sliceChart_preimage_of_surjective hf rfl hsurj'
  have hker : ∀ v : E, v ∈ Df.ker → DJ v = 0 := by
    intro v hv
    let v' : (fderiv ℝ f x₀).ker := ⟨v, hDf_eq ▸ hv⟩
    let γ : ℝ → E := fun t ↦ e.symm (t • v', (0 : F))
    have hγ0 : γ 0 = x₀ := by
      simp only [γ, zero_smul, ← he_x₀, e.left_inv hx₀_e]
    have hγ_deriv : HasDerivAt γ v 0 := hderiv v'
    have h0_target : (0, (0 : F)) ∈ e.target := by
      simpa [he_x₀] using e.map_source hx₀_e
    have hcurve_cont : Continuous (fun t : ℝ ↦ (t • v', (0 : F))) :=
      (continuous_id.smul continuous_const).prodMk continuous_const
    have h_target : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t • v', (0 : F)) ∈ e.target :=
      hcurve_cont.continuousAt.preimage_mem_nhds
        (by simpa only [zero_smul] using e.open_target.mem_nhds h0_target)
    have h_mem_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), γ t ∈ U :=
      hγ_deriv.continuousAt.preimage_mem_nhds (hγ0 ▸ hU_nhds)
    have h_local_min : IsLocalMin (J ∘ γ) 0 := by
      filter_upwards [h_target, h_mem_U] with t ht_tgt ht_U
      have hlevel : f (γ t) = f x₀ := by
        simpa [γ] using he_slice.symm_mk_zero_mem ht_tgt
      simpa [Function.comp_apply, hγ0] using hU_min (γ t) ht_U hlevel
    have hJγ : HasDerivAt (J ∘ γ) (DJ v) 0 :=
      (hγ0.symm ▸ hJ).comp_hasDerivAt 0 hγ_deriv
    exact h_local_min.hasDerivAt_eq_zero hJγ
  let Φ : E ≃L[ℝ] Df.ker × F := equivKerProdOfSurjective Df hsurj
  refine ⟨DJ.comp (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Df.ker F)),
    fun h ↦ ?_⟩
  let r : E := Φ.symm (0, Df h)
  have hsub_ker : h - r ∈ Df.ker := by
    rw [LinearMap.mem_ker]
    change Df (h - r) = 0
    rw [map_sub]
    have hDr : Df r = Df h := by
      calc Df r = (Φ r).2 := (equivKerProdOfSurjective_snd Df hsurj r).symm
        _ = Df h := by simp [r]
    rw [hDr, sub_self]
  have hDJ_sub : DJ (h - r) = 0 := hker (h - r) hsub_ker
  rw [map_sub, sub_eq_zero] at hDJ_sub
  exact hDJ_sub

/-- **Finite-codimension Banach Lagrange multiplier rule** in `ℝᴺ`: if `x₀` is a local minimizer
of `J : E → ℝ` on `{x | f x = f x₀}`, where `f : E → (Fin N → ℝ)` is `C¹` at `x₀` with
surjective Fréchet derivative `Df`, and `HasFDerivAt J DJ x₀`, then there exist multipliers
`c : Fin N → ℝ` such that `DJ h = ∑ j : Fin N, c j * Df h j` for all `h : E`. -/
theorem lagrange_multiplier_rule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ} {J : E → ℝ} {f : E → (Fin N → ℝ)} {x₀ : E}
    {DJ : E →L[ℝ] ℝ} {Df : E →L[ℝ] (Fin N → ℝ)}
    (hmin : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, f x = f x₀ → J x₀ ≤ J x)
    (hJ : HasFDerivAt J DJ x₀) (hf : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f Df x₀)
    (hsurj : Function.Surjective Df) :
    ∃ c : Fin N → ℝ, ∀ h : E, DJ h = ∑ j : Fin N, c j * Df h j := by
  obtain ⟨Λ, hΛ⟩ := lagrange_multiplier_rule_clm hmin hJ hf hf' hsurj
  refine ⟨fun j ↦ Λ (Pi.single j (1 : ℝ)), fun h ↦ ?_⟩
  rw [hΛ h]
  have hrep : Df h = ∑ j : Fin N, Df h j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hrep]
  simp [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Variant of `lagrange_multiplier_rule` taking `IsLocalMinOn J {x | f x = f x₀} x₀`. -/
theorem lagrange_multiplier_rule_of_isLocalMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} {J : E → ℝ} {f : E → (Fin N → ℝ)} {x₀ : E}
    {DJ : E →L[ℝ] ℝ} {Df : E →L[ℝ] (Fin N → ℝ)}
    (hmin : IsLocalMinOn J {x | f x = f x₀} x₀)
    (hJ : HasFDerivAt J DJ x₀) (hf : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f Df x₀)
    (hsurj : Function.Surjective Df) :
    ∃ c : Fin N → ℝ, ∀ h : E, DJ h = ∑ j : Fin N, c j * Df h j :=
  lagrange_multiplier_rule ⟨_, eventually_nhdsWithin_iff.mp hmin, fun _ hx ↦ hx⟩
    hJ hf hf' hsurj

/-- Variant of `lagrange_multiplier_rule` assuming linear independence of the coordinate
differentials `(ContinuousLinearMap.proj j).comp Df`. -/
theorem lagrange_multiplier_rule_of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {N : ℕ} {J : E → ℝ} {f : E → (Fin N → ℝ)} {x₀ : E}
    {DJ : E →L[ℝ] ℝ} {Df : E →L[ℝ] (Fin N → ℝ)}
    (hmin : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, f x = f x₀ → J x₀ ≤ J x)
    (hJ : HasFDerivAt J DJ x₀) (hf : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f Df x₀)
    (hli : LinearIndependent ℝ (fun j : Fin N ↦ (ContinuousLinearMap.proj j).comp Df)) :
    ∃ c : Fin N → ℝ, ∀ h : E, DJ h = ∑ j : Fin N, c j * Df h j :=
  lagrange_multiplier_rule hmin hJ hf hf' ((surjective_pi_clm_iff_linearIndependent Df).mpr hli)

/-- **Scalar Banach Lagrange multiplier rule** (`F = ℝ`): if `x₀` is a local minimizer of
`J : E → ℝ` on `{x | f x = f x₀}`, where `f : E → ℝ` is `C¹` at `x₀` with nonzero Fréchet
derivative `Df ≠ 0`, and `HasFDerivAt J DJ x₀`, then there exists `c : ℝ` such that
`DJ h = c * Df h` for all `h : E`. -/
theorem lagrange_multiplier_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {J f : E → ℝ} {x₀ : E} {DJ Df : E →L[ℝ] ℝ}
    (hmin : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, f x = f x₀ → J x₀ ≤ J x)
    (hJ : HasFDerivAt J DJ x₀) (hf : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f Df x₀)
    (hDf : Df ≠ 0) :
    ∃ c : ℝ, ∀ h : E, DJ h = c * Df h := by
  have hsurj : Function.Surjective Df := by
    obtain ⟨v, hv⟩ : ∃ v : E, Df v ≠ 0 := by
      by_contra h
      push Not at h
      exact hDf (ContinuousLinearMap.ext h)
    intro y
    refine ⟨(y / Df v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  obtain ⟨Λ, hΛ⟩ := lagrange_multiplier_rule_clm hmin hJ hf hf' hsurj
  refine ⟨Λ 1, fun h ↦ ?_⟩
  rw [hΛ h]
  have h1 : Df h = Df h • (1 : ℝ) := by simp
  conv_lhs => rw [h1, map_smul, smul_eq_mul, mul_comm]

end BanachLagrange

/-! ### 2. `L^p_w` Dual Orthogonality and Step-Jump Linear Independence -/

section LpOrthogonality

/-- If `r ^ (n - 1) * g r` is locally integrable on `(0, R)` and `g` is orthogonal in
`radialMeasure n R` to every element of `Lp ℝ p (radialMeasure n R)`, then `g = 0` almost
everywhere with respect to `radialMeasure n R`. -/
theorem ae_eq_zero_of_integral_mul_eq_zero_of_locallyIntegrableOn {n : ℕ} {R : ℝ} {p : ℝ≥0∞}
    {g : ℝ → ℝ}
    (hloc : LocallyIntegrableOn (fun r ↦ r ^ (n - 1) * g r) (Ioo 0 R) volume)
    (hzero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0) :
    g =ᵐ[radialMeasure n R] 0 := by
  have hae_w : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 R → r ^ (n - 1) * g r = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun φ hφ_cd hφ_supp hsub ↦ ?_
    have hφ_mem : MemLp φ p (radialMeasure n R) :=
      hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
    let h : Lp ℝ p (radialMeasure n R) := hφ_mem.toLp φ
    have hh_zero : ∫ r, g r * h r ∂(radialMeasure n R) = 0 := hzero h
    have hφ_zero : ∫ r, g r * φ r ∂(radialMeasure n R) = 0 := by
      rw [← hh_zero]
      exact integral_congr_ae (hφ_mem.coeFn_toLp.symm.mono fun r hr ↦ by dsimp only; rw [hr])
    rw [integral_radialMeasure] at hφ_zero
    have hcompl : ∀ r ∉ Ioo 0 R, φ r • (r ^ (n - 1) * g r) = 0 := fun r hr ↦ by
      have hnot : r ∉ tsupport φ := fun hmem ↦ hr (hsub hmem)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    calc ∫ r, φ r • (r ^ (n - 1) * g r)
        = ∫ r in Ioo 0 R, φ r • (r ^ (n - 1) * g r) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
      _ = ∫ r in Ioo 0 R, r ^ (n - 1) • (g r * φ r) :=
          setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
            simp only [smul_eq_mul]
            ring
      _ = 0 := hφ_zero
  rw [Filter.EventuallyEq, ae_radialMeasure_iff]
  filter_upwards [hae_w] with r hr hrI
  have hw0 : r ^ (n - 1) ≠ 0 := (pow_pos hrI.1 _).ne'
  exact (mul_eq_zero.mp (hr hrI)).resolve_left hw0

/-- If `g` is integrable with respect to `radialMeasure n R` and orthogonal to every element of
`Lp ℝ p (radialMeasure n R)`, then `g = 0` almost everywhere wrt `radialMeasure n R`. -/
theorem ae_eq_zero_of_integral_mul_eq_zero_of_integrable {n : ℕ} {R : ℝ} {p : ℝ≥0∞} {g : ℝ → ℝ}
    (hg : Integrable g (radialMeasure n R))
    (hzero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0) :
    g =ᵐ[radialMeasure n R] 0 := by
  have hIoo : IntegrableOn (fun r ↦ r ^ (n - 1) * g r) (Ioo 0 R) volume := by
    simpa only [smul_eq_mul] using (integrable_radialMeasureOn_iff le_rfl).mp hg
  exact ae_eq_zero_of_integral_mul_eq_zero_of_locallyIntegrableOn hIoo.locallyIntegrableOn hzero

/-- If `1 ≤ p`, `g ∈ L^{p†}_w(0, R)`, and `∫ r, g r * h r ∂(radialMeasure n R) = 0` for all
`h : Lp ℝ p (radialMeasure n R)`, then `g = 0` a.e. wrt `radialMeasure n R`. -/
theorem ae_eq_zero_of_integral_mul_eq_zero_Lp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : MemLp g p.conjExponent (radialMeasure n R))
    (hzero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0) :
    g =ᵐ[radialMeasure n R] 0 := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let _ : p.HolderConjugate p.conjExponent := .conjExponent hp
  have hq1 : 1 ≤ p.conjExponent := ENNReal.HolderConjugate.one_le p.conjExponent p
  exact ae_eq_zero_of_integral_mul_eq_zero_of_integrable
    (memLp_one_iff_integrable.mp (hg.mono_exponent hq1)) hzero

/-- **Step-jump linear independence** on `(0, R)`: if a finite family `H : Fin N → ℝ → ℝ` has
strictly ordered jump points `0 < T 0 < ⋯ < T (N - 1) < R` such that `H j` takes constant value
`a j` on `(0, T j)` and `b j ≠ a j` on `(T j, R)`, then `(∑ j, c j * H j ·) =ᵐ[radialMeasure n R]
0` implies `c j = 0` for all `j`. -/
theorem eq_zero_of_stepJump_ae_eq_zero {n : ℕ} {R : ℝ} {N : ℕ} {T : Fin N → ℝ}
    (hT_mono : StrictMono T) (hT_mem : ∀ j : Fin N, T j ∈ Ioo 0 R)
    {H : Fin N → ℝ → ℝ} {a b : Fin N → ℝ}
    (hH_left : ∀ j : Fin N, ∀ r ∈ Ioo 0 (T j), H j r = a j)
    (hH_right : ∀ j : Fin N, ∀ r ∈ Ioo (T j) R, H j r = b j)
    (hab : ∀ j : Fin N, a j ≠ b j) {c : Fin N → ℝ}
    (hsum : (fun r ↦ ∑ j : Fin N, c j * H j r) =ᵐ[radialMeasure n R] 0) :
    ∀ j : Fin N, c j = 0 := by
  have hae : ∀ᵐ r : ℝ ∂volume, r ∈ Ioo 0 R → ∑ k : Fin N, c k * H k r = 0 :=
    ae_radialMeasure_iff.mp hsum
  have exists_zero_in : ∀ {x y : ℝ}, x < y → Ioo x y ⊆ Ioo 0 R →
      ∃ r ∈ Ioo x y, ∑ k : Fin N, c k * H k r = 0 := by
    intro x y hxy hsub
    by_contra hnone
    push Not at hnone
    have hnull : Ioo x y ⊆ {r : ℝ | ¬ (r ∈ Ioo 0 R → ∑ k : Fin N, c k * H k r = 0)} :=
      fun r hr h ↦ hnone r hr (h (hsub hr))
    have hvol0 : volume (Ioo x y) = 0 := measure_mono_null hnull (ae_iff.mp hae)
    have hvol_pos : volume (Ioo x y) ≠ 0 := by simp [Real.volume_Ioo, hxy]
    exact hvol_pos hvol0
  intro j
  let l : ℝ := if h0 : 0 < j.val then T ⟨j.val - 1, by omega⟩ else 0
  let u : ℝ := if hu : j.val + 1 < N then T ⟨j.val + 1, hu⟩ else R
  have hl_nonneg : 0 ≤ l := by
    by_cases h0 : 0 < j.val
    · simp only [l, h0, ↓reduceDIte]
      exact (hT_mem _).1.le
    · simp [l, h0]
  have hl_lt : l < T j := by
    by_cases h0 : 0 < j.val
    · simp only [l, h0, ↓reduceDIte]
      exact hT_mono (Fin.mk_lt_mk.mpr (by omega))
    · simp only [l, h0, ↓reduceDIte]
      exact (hT_mem j).1
  have hu_le : u ≤ R := by
    by_cases hu : j.val + 1 < N
    · simp only [u, hu, ↓reduceDIte]
      exact (hT_mem _).2.le
    · simp [u, hu]
  have hu_gt : T j < u := by
    by_cases hu : j.val + 1 < N
    · simp only [u, hu, ↓reduceDIte]
      exact hT_mono (Fin.mk_lt_mk.mpr (by omega))
    · simp only [u, hu, ↓reduceDIte]
      exact (hT_mem j).2
  have hl_sub : Ioo l (T j) ⊆ Ioo 0 R := fun r hr ↦
    ⟨lt_of_le_of_lt hl_nonneg hr.1, hr.2.trans (hT_mem j).2⟩
  have hu_sub : Ioo (T j) u ⊆ Ioo 0 R := fun r hr ↦
    ⟨lt_trans (hT_mem j).1 hr.1, hr.2.trans_le hu_le⟩
  obtain ⟨r₁, hr₁_mem, hr₁_sum⟩ := exists_zero_in hl_lt hl_sub
  obtain ⟨r₂, hr₂_mem, hr₂_sum⟩ := exists_zero_in hu_gt hu_sub
  have hjump : ∀ k : Fin N, H k r₂ - H k r₁ = if k = j then b j - a j else 0 := by
    intro k
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hk0 : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hkj
      have hTk_le : T k ≤ l := by
        simp only [l, hk0, ↓reduceDIte]
        have hle : k ≤ ⟨j.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        exact hT_mono.monotone hle
      have hr₁k : r₁ ∈ Ioo (T k) R := ⟨hTk_le.trans_lt hr₁_mem.1, (hl_sub hr₁_mem).2⟩
      have hr₂k : r₂ ∈ Ioo (T k) R :=
        ⟨(hTk_le.trans_lt hl_lt).trans hr₂_mem.1, (hu_sub hr₂_mem).2⟩
      rw [hH_right k r₁ hr₁k, hH_right k r₂ hr₂k, sub_self,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.ne)]
    · have hr₁j : r₁ ∈ Ioo 0 (T k) := ⟨(hl_sub hr₁_mem).1, hr₁_mem.2⟩
      have hr₂j : r₂ ∈ Ioo (T k) R := ⟨hr₂_mem.1, (hu_sub hr₂_mem).2⟩
      rw [hH_left k r₁ hr₁j, hH_right k r₂ hr₂j, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · have hku : j.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.isLt
      have hu_le_Tk : u ≤ T k := by
        simp only [u, hku, ↓reduceDIte]
        have hle : ⟨j.val + 1, hku⟩ ≤ k := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hjk)
        exact hT_mono.monotone hle
      have hr₁k : r₁ ∈ Ioo 0 (T k) :=
        ⟨(hl_sub hr₁_mem).1, hr₁_mem.2.trans (hu_gt.trans_le hu_le_Tk)⟩
      have hr₂k : r₂ ∈ Ioo 0 (T k) :=
        ⟨(hu_sub hr₂_mem).1, hr₂_mem.2.trans_le hu_le_Tk⟩
      rw [hH_left k r₁ hr₁k, hH_left k r₂ hr₂k, sub_self,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjk.ne')]
  have hdiff : ∑ k : Fin N, c k * (H k r₂ - H k r₁) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hr₂_sum, hr₁_sum, sub_self]
  have hcj : c j * (b j - a j) = 0 := by
    simpa [hjump, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hdiff
  exact (mul_eq_zero.mp hcj).resolve_right (sub_ne_zero.mpr (hab j).symm)

/-- **Linear independence of dual functionals represented by step-jump kernels** on `L^p_w(0, R)`:
if `D j h = ∫ r, H j r * W r * h r ∂(radialMeasure n R)` where `H j` has a nonzero jump at `T j`
and vanishes outside `(0, R)` with `W ≠ 0` a.e. wrt `radialMeasure n R`, then `D` is linearly
independent over `ℝ`. -/
theorem linearIndependent_dual_of_stepJump_mul {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {N : ℕ} (D : Fin N → (Lp ℝ p (radialMeasure n R) →L[ℝ] ℝ))
    {T : Fin N → ℝ} (hT_mono : StrictMono T) (hT_mem : ∀ j : Fin N, T j ∈ Ioo 0 R)
    {H : Fin N → ℝ → ℝ} {a b : Fin N → ℝ}
    (hH_left : ∀ j : Fin N, ∀ r ∈ Ioo 0 (T j), H j r = a j)
    (hH_right : ∀ j : Fin N, ∀ r ∈ Ioo (T j) R, H j r = b j)
    (hab : ∀ j : Fin N, a j ≠ b j)
    {W : ℝ → ℝ} (hW_ne : ∀ᵐ r ∂(radialMeasure n R), W r ≠ 0)
    (hmem : ∀ j : Fin N, MemLp (fun r ↦ H j r * W r) p.conjExponent (radialMeasure n R))
    (hD : ∀ j : Fin N, ∀ h : Lp ℝ p (radialMeasure n R),
      D j h = ∫ r, H j r * W r * h r ∂(radialMeasure n R)) :
    LinearIndependent ℝ D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let _ : p.HolderConjugate p.conjExponent := .conjExponent Fact.out
  let g : ℝ → ℝ := fun r ↦ (∑ j : Fin N, c j * H j r) * W r
  have hg_eq : g = ∑ j : Fin N, c j • (fun r ↦ H j r * W r) := by
    ext r
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hg_mem : MemLp g p.conjExponent (radialMeasure n R) := by
    rw [hg_eq]
    exact memLp_finsetSum' _ fun j _ ↦ (hmem j).const_smul (c j)
  have hg_zero : ∀ h : Lp ℝ p (radialMeasure n R), ∫ r, g r * h r ∂(radialMeasure n R) = 0 := by
    intro h
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun r ↦ c j * (H j r * W r * h r)) (radialMeasure n R) := fun j _ ↦
      ((hmem j).integrable_mul (Lp.memLp h)).const_mul (c j)
    have hfun : (fun r ↦ g r * h r) = fun r ↦ ∑ j : Fin N, c j * (H j r * W r * h r) := by
      ext r
      simp only [g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, integral_finsetSum _ hint]
    have hsum_D : (∑ j : Fin N, ∫ r, c j * (H j r * W r * h r) ∂(radialMeasure n R)) =
        (∑ j : Fin N, c j • D j) h := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, hD,
        integral_const_mul]
    rw [hsum_D, hc, zero_apply]
  have hae_g : g =ᵐ[radialMeasure n R] 0 :=
    ae_eq_zero_of_integral_mul_eq_zero_Lp Fact.out hg_mem hg_zero
  have hae_sum : (fun r ↦ ∑ j : Fin N, c j * H j r) =ᵐ[radialMeasure n R] 0 := by
    filter_upwards [hae_g, hW_ne] with r hr hWr
    exact (mul_eq_zero.mp hr).resolve_right hWr
  exact eq_zero_of_stepJump_ae_eq_zero hT_mono hT_mem hH_left hH_right hab hae_sum

end LpOrthogonality

/-! ### 3. Algebraic Inversion of the Pointwise `p`-Power Duality Map -/

section PhiPInversion

/-- Algebraic inversion of `A ^ (1 - p) * phiP p x = B` (`1 < p`, `0 < A`):
`x = A * phiP (conjugateExp p) B`. -/
theorem eq_smul_phiP_of_phiP_eq {p A x B : ℝ} (hp : 1 < p) (hA : 0 < A)
    (h : A ^ (1 - p) * phiP p x = B) :
    x = A * phiP (conjugateExp p) B := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hexp0 : (p - 1) + (1 - p) = 0 := by ring
  have hphi : phiP p x = A ^ (p - 1) * B := by
    calc phiP p x = (A ^ (p - 1) * A ^ (1 - p)) * phiP p x := by
          rw [← Real.rpow_add hA, hexp0, Real.rpow_zero, one_mul]
      _ = A ^ (p - 1) * (A ^ (1 - p) * phiP p x) := by ring
      _ = A ^ (p - 1) * B := by rw [h]
  have hinv := congrArg (phiP (conjugateExp p)) hphi
  rw [phiP_conjugateExp_phiP hp, phiP_mul,
    phiP_of_nonneg (one_lt_conjugateExp hp) (Real.rpow_nonneg hA.le _),
    ← Real.rpow_mul hA.le] at hinv
  have hexp : (p - 1) * (conjugateExp p - 1) = 1 := by
    rw [conjugateExp_def]
    field_simp [hp1]
    ring
  rwa [hexp, Real.rpow_one] at hinv

/-- Sign-modulus inversion of `A ^ (1 - p) * phiP p x = B` (`1 < p`, `0 < A`):
`x = A * Real.sign B * |B| ^ (conjugateExp p - 1)`. -/
theorem eq_smul_rpow_of_phiP_eq {p A x B : ℝ} (hp : 1 < p) (hA : 0 < A)
    (h : A ^ (1 - p) * phiP p x = B) :
    x = A * Real.sign B * |B| ^ (conjugateExp p - 1) := by
  rw [eq_smul_phiP_of_phiP_eq hp hA h, phiP_eq_sign_mul (one_lt_conjugateExp hp) B, mul_assoc]

/-- Product-with-square simplification of `phiP (conjugateExp p) (c * E ^ 2)` (`1 < p`). -/
theorem phiP_conjugateExp_mul_sq {p c E : ℝ} (hp : 1 < p) :
    phiP (conjugateExp p) (c * E ^ 2) =
      Real.sign c * |c| ^ (conjugateExp p - 1) * |E| ^ (2 * conjugateExp p - 2) := by
  have hq : 1 < conjugateExp p := one_lt_conjugateExp hp
  rw [phiP_mul, phiP_eq_sign_mul hq c, phiP_of_nonneg hq (sq_nonneg E),
    show E ^ 2 = |E| ^ (2 : ℝ) by rw [← sq_abs, Real.rpow_two], ← Real.rpow_mul (abs_nonneg E),
    mul_sub, mul_one, mul_assoc]

/-- Euler--Lagrange representation inversion: if `1 < p`, `0 < A`, and
`A ^ (1 - p) * phiP p x = c * E ^ 2`, then
`x = A * Real.sign c * |c| ^ (conjugateExp p - 1) * |E| ^ (2 * conjugateExp p - 2)`. -/
theorem eq_smul_rpow_mul_sq_of_phiP_eq {p A x c E : ℝ} (hp : 1 < p) (hA : 0 < A)
    (h : A ^ (1 - p) * phiP p x = c * E ^ 2) :
    x = A * Real.sign c * |c| ^ (conjugateExp p - 1) * |E| ^ (2 * conjugateExp p - 2) := by
  rw [eq_smul_phiP_of_phiP_eq hp hA h, phiP_conjugateExp_mul_sq hp]
  ring

end PhiPInversion

/-! ### 4. Intended-Domain Non-Vacuity Check on `L³_w(0, 1)` -/

section IntendedDomainCheck

private lemma radialMeasure_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < (radialMeasure 3 1).real (Ioo a b) := by
  refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
  have hae := ae_radialMeasure_iff.mp (measure_eq_zero_iff_ae_notMem.mp h0)
  have hsub : Ioo a b ⊆ {r : ℝ | ¬ (r ∈ Ioo 0 1 → r ∉ Ioo a b)} := fun r hr h ↦
    h ⟨lt_of_le_of_lt ha hr.1, hr.2.trans_le hb⟩ hr
  have hvol0 : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have hvol_pos : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, hab]
  exact hvol_pos hvol0

/-- Intended-domain non-vacuity witness on the infinite-dimensional space
`Lp ℝ 3 (radialMeasure 3 1)`: an explicit quadratic functional minimized under a surjective
rank-`2` linear constraint satisfies `lagrange_multiplier_rule` with exact multipliers `(1, 1)`.
-/
theorem exists_radialLp3_lagrange_witness :
    let μ := radialMeasure 3 1
    let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ FiniteDimensional ℝ (Lp ℝ 3 μ) ∧
      ∃ (f : Lp ℝ 3 μ → (Fin 2 → ℝ)) (Df : Lp ℝ 3 μ →L[ℝ] (Fin 2 → ℝ))
        (J : Lp ℝ 3 μ → ℝ) (x₀ : Lp ℝ 3 μ) (DJ : Lp ℝ 3 μ →L[ℝ] ℝ),
        Function.Surjective Df ∧
        (∀ x : Lp ℝ 3 μ, f x = f x₀ → J x₀ ≤ J x) ∧
        HasFDerivAt J DJ x₀ ∧ ContDiffAt ℝ 1 f x₀ ∧ HasFDerivAt f Df x₀ ∧
        ∃ c : Fin 2 → ℝ, (∀ h : Lp ℝ 3 μ, DJ h = ∑ j : Fin 2, c j * Df h j) ∧
          c 0 = 1 ∧ c 1 = 1 := by
  let μ := radialMeasure 3 1
  let _ : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let A₀ : Set ℝ := Ioo 0 (1 / 2)
  let A₁ : Set ℝ := Ioo (1 / 2) 1
  have hA₀_pos : 0 < μ.real A₀ := radialMeasure_Ioo_pos le_rfl (by norm_num) (by norm_num)
  have hA₁_pos : 0 < μ.real A₁ := radialMeasure_Ioo_pos (by norm_num) (by norm_num) le_rfl
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun r hr₀ hr₁ ↦ by linarith [hr₀.2, hr₁.1]
  let toL2 : Lp ℝ 3 μ →L[ℝ] Lp ℝ 2 μ :=
    LinearMap.mkContinuous
      { toFun := fun q ↦ ((Lp.memLp q).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).toLp q
        map_add' := fun q₁ q₂ ↦ by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (Lp.coeFn_add q₁ q₂)
        map_smul' := fun r q ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (Lp.coeFn_smul r q) }
      ((μ Set.univ ^ (1 / (2 : ℝ) - 1 / (3 : ℝ))).toReal)
      fun q ↦ by
        change ‖((Lp.memLp q).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).toLp q‖ ≤ _
        rw [Lp.norm_toLp, Lp.norm_def]
        have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (by norm_num : (2 : ℝ≥0∞) ≤ 3) (Lp.aestronglyMeasurable q)
        simp only [ENNReal.toReal_ofNat] at hle
        rw [← ENNReal.toReal_mul, mul_comm]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top q)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ))) hle
  let e₀ : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ A₀) (1 : ℝ)
  let e₁ : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_Ioo (measure_ne_top μ A₁) (1 : ℝ)
  let ψ₀ : Lp ℝ 3 μ := indicatorConstLp 3 measurableSet_Ioo (measure_ne_top μ A₀) (1 : ℝ)
  let ψ₁ : Lp ℝ 3 μ := indicatorConstLp 3 measurableSet_Ioo (measure_ne_top μ A₁) (1 : ℝ)
  have htoL2_ψ₀ : toL2 ψ₀ = e₀ := Lp.ext <|
    ((Lp.memLp ψ₀).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).coeFn_toLp.trans <|
      indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm
  have htoL2_ψ₁ : toL2 ψ₁ = e₁ := Lp.ext <|
    ((Lp.memLp ψ₁).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).coeFn_toLp.trans <|
      indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm
  let L₀ : Lp ℝ 3 μ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) e₀).comp toL2
  let L₁ : Lp ℝ 3 μ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) e₁).comp toL2
  let Df : Lp ℝ 3 μ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![L₀, L₁]
  have hL₀_ψ₀ : L₀ ψ₀ = μ.real A₀ := by
    simp only [L₀, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      htoL2_ψ₀, e₀]
    rw [MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
      measurableSet_Ioo, Set.inter_self]
  have hL₀_ψ₁ : L₀ ψ₁ = 0 := by
    simp only [L₀, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      htoL2_ψ₁, e₀, e₁]
    rw [MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
      measurableSet_Ioo, hdisj.inter_eq, measureReal_empty]
  have hL₁_ψ₀ : L₁ ψ₀ = 0 := by
    simp only [L₁, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      htoL2_ψ₀, e₀, e₁]
    rw [MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
      measurableSet_Ioo, hdisj.symm.inter_eq, measureReal_empty]
  have hL₁_ψ₁ : L₁ ψ₁ = μ.real A₁ := by
    simp only [L₁, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      htoL2_ψ₁, e₁]
    rw [MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
      measurableSet_Ioo, Set.inter_self]
  have hsurj : Function.Surjective Df := fun y ↦ by
    refine ⟨(y 0 / μ.real A₀) • ψ₀ + (y 1 / μ.real A₁) • ψ₁, ?_⟩
    ext j
    fin_cases j
    · simp [Df, hL₀_ψ₀, hL₀_ψ₁, div_mul_cancel₀ _ hA₀_pos.ne']
    · simp [Df, hL₁_ψ₀, hL₁_ψ₁, div_mul_cancel₀ _ hA₁_pos.ne']
  let x₀ : Lp ℝ 3 μ := ψ₀ + ψ₁
  let J : Lp ℝ 3 μ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖toL2 x‖ ^ 2
  let DJ : Lp ℝ 3 μ →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (toL2 x₀)).comp toL2
  have hDJ_eq : ∀ h : Lp ℝ 3 μ, DJ h = L₀ h + L₁ h := fun h ↦ by
    simp only [DJ, L₀, L₁, x₀, map_add, htoL2_ψ₀, htoL2_ψ₁, ContinuousLinearMap.comp_apply,
      add_apply, InnerProductSpace.toDual_apply_apply]
  have hJ_deriv : HasFDerivAt J DJ x₀ := by
    have hsq : HasFDerivAt (fun y : Lp ℝ 2 μ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) (toL2 x₀)) (toL2 x₀) := by
      refine ((hasStrictFDerivAt_norm_sq (toL2 x₀)).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [InnerProductSpace.toDual_apply_apply]
    exact hsq.comp x₀ toL2.hasFDerivAt
  have hmin : ∀ x : Lp ℝ 3 μ, Df x = Df x₀ → J x₀ ≤ J x := fun x hx ↦ by
    have hL₀_eq : L₀ x = L₀ x₀ := congrFun hx 0
    have hL₁_eq : L₁ x = L₁ x₀ := congrFun hx 1
    have horth : ⟪toL2 x₀, toL2 x - toL2 x₀⟫_ℝ = 0 := by
      rw [← map_sub toL2]
      have h1 : DJ (x - x₀) = 0 := by
        rw [hDJ_eq, map_sub, map_sub, hL₀_eq, hL₁_eq, sub_self, sub_self, add_zero]
      simpa [DJ] using h1
    have hpyth : ‖toL2 x‖ ^ 2 = ‖toL2 x₀‖ ^ 2 + ‖toL2 x - toL2 x₀‖ ^ 2 := by
      have hsum : toL2 x = toL2 x₀ + (toL2 x - toL2 x₀) := by abel
      conv_lhs => rw [hsum]
      rw [norm_add_sq_real, horth]
      ring
    dsimp only [J]
    nlinarith [sq_nonneg ‖toL2 x - toL2 x₀‖]
  obtain ⟨c, hc⟩ := lagrange_multiplier_rule ⟨Set.univ, Filter.univ_mem, fun x _ ↦ hmin x⟩
    hJ_deriv Df.contDiff.contDiffAt Df.hasFDerivAt hsurj
  have hc0 : c 0 = 1 := by
    have h0 := hc ψ₀
    rw [hDJ_eq, hL₀_ψ₀, hL₁_ψ₀, add_zero] at h0
    simp only [Df, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, hL₀_ψ₀, hL₁_ψ₀, mul_zero, add_zero] at h0
    exact (mul_left_injective₀ hA₀_pos.ne') (by linarith)
  have hc1 : c 1 = 1 := by
    have h1 := hc ψ₁
    rw [hDJ_eq, hL₀_ψ₁, hL₁_ψ₁, zero_add] at h1
    simp only [Df, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, hL₀_ψ₁, hL₁_ψ₁, mul_zero, zero_add] at h1
    exact (mul_left_injective₀ hA₁_pos.ne') (by linarith)
  exact ⟨radialLp_not_finiteDimensional zero_lt_one, Df, Df, J, x₀, DJ, hsurj, hmin, hJ_deriv,
    Df.contDiff.contDiffAt, Df.hasFDerivAt, c, hc, hc0, hc1⟩

end IntendedDomainCheck

end Papers.arxiv_2609_16481

end
