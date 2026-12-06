module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.SpectralTheoryEigen

import TauCeti.Analysis.Fredholm.FiniteRank
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Point Spectrum, Full Spectrum, and Isolated Hydrodynamic Eigenvalue of $\mathcal{L}_k$

Rank-1 Sherman--Morrison characterization of $\rho(\mathcal{L}_k)$ and
$\sigma_{\mathrm{p}}(\mathcal{L}_k)$ for $k \neq 0$, positivity-free lower-half-plane imaginary
part bound $\mathrm{Im}\,Z(\zeta) < 0$, full spectrum decomposition $\sigma(\mathcal{L}_k)$ in
both the subcritical ($\|k\| < k_c(\tau)$) and supercritical ($k_c(\tau) \le \|k\|$) regimes,
geometric simplicity and Fredholm index $0$ of $\lambda(\|k\|, \tau)$, and isolation of the
hydrodynamic eigenvalue $\lambda(\|k\|, \tau)$ in `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.im_plasmaDispersion_neg_of_im_neg`:
  $\mathrm{Im}\,Z(\zeta) < 0$ for $\mathrm{Im}\,\zeta < 0$.
* `Papers.arxiv_2601_15259.inner_maxwellianVelLp_resolvent_bgkTransportOp`:
  $\tau^{-1}\langle \phi, R(z, T_k)\phi\rangle_{H_d} = (\mathrm{i}\tau\|k\|)^{-1} Z(\zeta(z))$.
* `Papers.arxiv_2601_15259.mem_resolventSet_bgkOp_iff_plasmaDispersion`,
  `Papers.arxiv_2601_15259.mem_resolventSet_bgkOp_iff`,
  `Papers.arxiv_2601_15259.mem_pointSpectrum_bgkOp_iff`,
  `Papers.arxiv_2601_15259.spectrum_bgkOp_of_lt_criticalWaveNumber`,
  `Papers.arxiv_2601_15259.spectrum_bgkOp_of_criticalWaveNumber_le`: exact resolvent set,
  point spectrum, and full spectrum classification of $\mathcal{L}_k$ ($k \neq 0$, $\tau > 0$).
* `Papers.arxiv_2601_15259.ker_shiftLinearMap_bgkOp_eigenvalue_eq_span`,
  `Papers.arxiv_2601_15259.finrank_ker_shiftLinearMap_bgkOp_eigenvalue_eq_one`,
  `Papers.arxiv_2601_15259.isFredholmShift_bgkOp_eigenvalue`,
  `Papers.arxiv_2601_15259.fredholmIndex_bgkOp_eigenvalue`,
  `Papers.arxiv_2601_15259.exists_ball_subset_resolventSet_bgkEigenvalue`: simplicity, Fredholm
  index $0$, and isolation of $\lambda(\|k\|, \tau)$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.1
  (`\label{kcrit}`, lines 305--358).

## Formalization Notes

* None in this module (the weighted $H_d = L^2(\mathbb{R}^d, \phi^{-1}\,dv)$ space is recorded in
  `SpectralTheoryOperator.lean`).
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2601_15259

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)

/-- Strictly negative imaginary part $\mathrm{Im}\,Z(\zeta) < 0$ in the lower half-plane
$\mathrm{Im}\,\zeta < 0$. -/
theorem im_plasmaDispersion_neg_of_im_neg {ζ : ℂ} (hζ : ζ.im < 0) :
    (plasmaDispersion ζ).im < 0 := by
  rw [plasmaDispersion_eq_integral hζ.ne, plasmaDispersionIntegral_apply]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)
  have hint := integrable_cexp_neg_half_sq_div hζ.ne
  have him_int : (∫ v : ℝ, (Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).im =
      ∫ v : ℝ, ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).im :=
    (Complex.imCLM.integral_comp_comm hint).symm
  rw [show (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) = (c : ℂ) by simp [c],
    Complex.im_ofReal_mul, him_int]
  refine mul_neg_of_pos_of_neg hc ?_
  let h : ℝ → ℝ := fun v ↦ -((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).im
  have hh_eq : ∀ v : ℝ, h v =
      Real.exp (-v ^ 2 / 2) * (-ζ.im) / ((v - ζ.re) ^ 2 + ζ.im ^ 2) := fun v ↦ by
    dsimp only [h]
    rw [div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
    ring
  have hh_int : Integrable h := (Complex.imCLM.integrable_comp hint).neg
  have him_sq : 0 < ζ.im ^ 2 := sq_pos_of_ne_zero hζ.ne
  have hh_cont : Continuous h := by
    rw [show h = fun v ↦ Real.exp (-v ^ 2 / 2) * (-ζ.im) / ((v - ζ.re) ^ 2 + ζ.im ^ 2) from
      funext hh_eq]
    refine ((Real.continuous_exp.comp (by fun_prop)).mul continuous_const).div (by fun_prop)
      fun v ↦ by linarith [sq_nonneg (v - ζ.re), him_sq]
  have hneg_im : 0 ≤ -ζ.im := (neg_pos.mpr hζ).le
  have hh_nn : ∀ v : ℝ, 0 ≤ h v := fun v ↦ by rw [hh_eq]; positivity
  have hh0 : h 0 ≠ 0 := by
    rw [hh_eq 0]
    have hden0 : 0 < (0 - ζ.re) ^ 2 + ζ.im ^ 2 := by linarith [sq_nonneg (0 - ζ.re), him_sq]
    exact ne_of_gt (div_pos (mul_pos (Real.exp_pos _) (neg_pos.mpr hζ)) hden0)
  have hh_pos : 0 < ∫ v : ℝ, h v :=
    integral_pos_of_integrable_nonneg_ne_zero hh_cont hh_int hh_nn hh0
  have hneg : (∫ v : ℝ, h v) = -∫ v : ℝ, ((Real.exp (-v ^ 2 / 2) : ℂ) / ((v : ℂ) - ζ)).im :=
    integral_neg _
  linarith

/-- Matrix element $\tau^{-1} \langle \phi, R(z, T_k)\phi\rangle_{H_d} =
(\mathrm{i}\tau\|k\|)^{-1} Z(\zeta(z))$ for $k \neq 0$, $\tau > 0$, $\mathrm{Re}\,z \neq
-\tau^{-1}$. -/
theorem inner_maxwellianVelLp_resolvent_bgkTransportOp {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) {z : ℂ} (hz : z.re ≠ -τ⁻¹) :
    (τ : ℂ)⁻¹ * ⟪maxwellianVelLp d, (bgkTransportOp d τ k).resolvent z (maxwellianVelLp d)⟫_ℂ =
      (Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ))⁻¹ *
        plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) := by
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let ζ : ℂ := bgkZetaCoord ‖ξ‖ τ z
  have hζ_im : ζ.im ≠ 0 := by
    dsimp only [ζ]
    rw [bgkZetaCoord_im]
    refine div_ne_zero (fun h0 ↦ hz ?_) (mul_pos hτ hr).ne'
    have h1 : τ * (z.re + τ⁻¹) = 0 := by
      calc τ * (z.re + τ⁻¹) = τ * z.re + 1 := by field_simp [hτ.ne']
        _ = 0 := h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hτ.ne')
  let g : ℝ → ℂ := fun s ↦ ((τ : ℂ) * z + 1 + Complex.I * (τ : ℂ) * (s : ℂ))⁻¹
  have hg_slice : ∀ w : ℝ, (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w) =
      (Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ))⁻¹ *
        ((Real.exp (-w ^ 2 / 2) : ℂ) / ((w : ℂ) - ζ)) := by
    intro w
    have hden : (τ : ℂ) * z + 1 + Complex.I * (τ : ℂ) * ((‖ξ‖ * w : ℝ) : ℂ) =
        Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) * ((w : ℂ) - ζ) := by
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have hrc : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      dsimp only [ζ]
      rw [bgkZetaCoord_apply]
      push_cast
      field_simp [hτc, hrc]
      ring_nf
      rw [Complex.I_sq]
      ring
    dsimp only [g]
    rw [show -(w ^ 2 / 2) = -w ^ 2 / 2 by ring, hden, mul_inv, div_eq_mul_inv]
    ring
  have hg_int : Integrable (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w)) := by
    simp_rw [hg_slice]
    exact (integrable_cexp_neg_half_sq_div hζ_im).const_mul _
  have hae_vol : (fun v : VelSpace d ↦
      (τ : ℂ)⁻¹ * ⇑((bgkTransportOp d τ k).resolvent z (maxwellianVelLp d)) v) =ᵐ[volume]
      fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) * g ⟪ξ, v⟫_ℝ := by
    have hR := (resolvent_bgkTransportOp_apply_ae τ k hz (maxwellianVelLp d)).filter_mono
      (volume_absolutelyContinuous_maxwellianWeightedVelMeasure d).ae_le
    filter_upwards [hR, coeFn_maxwellianVelLp_volume d] with v hv hm
    rw [hv, hm]
    dsimp only [g]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
    have hmul : (τ : ℂ) * (z + (τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) =
        (τ : ℂ) * z + 1 + Complex.I * (τ : ℂ) * (⟪ξ, v⟫_ℝ : ℂ) := by
      field_simp [hτc]
    change (τ : ℂ)⁻¹ * ((z + (τ : ℂ)⁻¹ + Complex.I * (⟪ξ, v⟫_ℝ : ℂ))⁻¹ *
        (standardMaxwellian d v : ℂ)) =
      (standardMaxwellian d v : ℂ) * ((τ : ℂ) * z + 1 + Complex.I * (τ : ℂ) * (⟪ξ, v⟫_ℝ : ℂ))⁻¹
    rw [← hmul, mul_inv]
    ring
  rw [← velMassDensity_eq_inner_maxwellianVelLp, ← velMassDensity_const_mul, velMassDensity_def,
    integral_congr_ae hae_vol, integral_standardMaxwellian_comp_inner hξ hg_int]
  simp_rw [hg_slice]
  rw [integral_const_mul, mul_left_comm, ← plasmaDispersionIntegral_apply,
    ← plasmaDispersion_eq_integral hζ_im]

/-- Dispersion-equation characterization of `(bgkOp d τ k).resolventSet` ($k \neq 0$,
$\tau > 0$). -/
theorem mem_resolventSet_bgkOp_iff_plasmaDispersion {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (z : ℂ) :
    z ∈ (bgkOp d τ k).resolventSet ↔
      z.re ≠ -τ⁻¹ ∧
        plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) ≠
          Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ) := by
  by_cases hre : z.re = -τ⁻¹
  · constructor
    · intro hz
      have hspec : z ∈ (bgkOp d τ k).essentialSpectrum := by
        rw [essentialSpectrum_bgkOp_of_ne_zero hτ hk]; exact hre
      exact absurd hz ((LinearPMap.mem_spectrum_iff _ _).mp
        (LinearPMap.essentialSpectrum_subset_spectrum _ hspec))
    · intro h; exact absurd hre h.1
  · have hzT : z ∈ (bgkTransportOp d τ k).resolventSet :=
      mem_resolventSet_bgkTransportOp_of_re_ne τ k hre
    let R_T := (bgkTransportOp d τ k).resolvent z
    let B : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d := (τ : ℂ)⁻¹ • maxwellianProj d
    let ℓ : ℂ := (τ : ℂ)⁻¹ * ⟪maxwellianVelLp d, R_T (maxwellianVelLp d)⟫_ℂ
    have hξ : intModeToEuclid k ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
    have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr hξ
    have hIτr : Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hτ hr).ne')
    have hℓ_eq : ℓ = (Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ))⁻¹ *
        plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) :=
      inner_maxwellianVelLp_resolvent_bgkTransportOp hτ hk hre
    have h1_ℓ : 1 - ℓ ≠ 0 ↔ plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) ≠
        Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ) := by
      rw [hℓ_eq, sub_ne_zero, ne_comm]
      have heq : (Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ))⁻¹ *
            plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) = 1 ↔
          plasmaDispersion (bgkZetaCoord ‖intModeToEuclid k‖ τ z) =
            Complex.I * ((τ * ‖intModeToEuclid k‖ : ℝ) : ℂ) := by
        rw [inv_mul_eq_iff_eq_mul₀ hIτr, mul_one]
      exact not_congr heq
    have hBR_apply : ∀ f : MaxwellianVelHilbert d,
        (B * R_T) f = ((τ : ℂ)⁻¹ * ⟪maxwellianVelLp d, R_T f⟫_ℂ) • maxwellianVelLp d := by
      intro f
      dsimp only [B]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
        maxwellianProj_apply, smul_smul]
    have hBR_phi : (B * R_T) (maxwellianVelLp d) = ℓ • maxwellianVelLp d := hBR_apply _
    have hBR_sq : (B * R_T) * (B * R_T) = ℓ • (B * R_T) := by
      ext1 f
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply]
      nth_rw 1 [hBR_apply f]
      rw [map_smul, hBR_phi, hBR_apply f, smul_smul, smul_smul, mul_comm]
    have hBR_sq_apply : ∀ f : MaxwellianVelHilbert d,
        (B * R_T) ((B * R_T) f) = ℓ • (B * R_T) f := fun f ↦ by
      have h := DFunLike.congr_fun hBR_sq f
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    simp only [hre, ne_eq, not_false_eq_true, true_and, ← h1_ℓ]
    constructor
    · intro hzL hsub0
      have hℓ1 : ℓ = 1 := (sub_eq_zero.mp hsub0).symm
      let w : MaxwellianVelHilbert d := R_T (maxwellianVelLp d)
      have hw_domT : w ∈ (bgkTransportOp d τ k).domain :=
        LinearPMap.resolvent_mem_domain hzT (maxwellianVelLp d)
      have hw_domL : w ∈ (bgkOp d τ k).domain :=
        (bgkOp_domain_eq d τ k).symm ▸ (bgkTransportOp_domain_eq d τ k ▸ hw_domT)
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hss := LinearPMap.smul_sub_apply_resolvent hzT (maxwellianVelLp d)
        have hsub : (⟨w, hw_domT⟩ : (bgkTransportOp d τ k).domain) = 0 := Subtype.ext hw0
        change z • w - bgkTransportOp d τ k ⟨w, hw_domT⟩ = maxwellianVelLp d at hss
        rw [hsub, (bgkTransportOp d τ k).map_zero, hw0, smul_zero, sub_zero] at hss
        exact maxwellianVelLp_ne_zero d hss.symm
      have heq_op : ∀ {A C : MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d} (hAC : A = C)
          (y : A.domain), A y = C ⟨y.1, hAC ▸ y.2⟩ := by
        rintro A _ rfl ⟨y, hy⟩; rfl
      have hBw : B w = maxwellianVelLp d := by
        have h1 : B w = ℓ • maxwellianVelLp d := hBR_phi
        rw [h1, hℓ1, one_smul]
      have hLw : bgkOp d τ k ⟨w, hw_domL⟩ = z • w := by
        rw [heq_op (bgkOp_def d τ k) ⟨w, hw_domL⟩, LinearPMap.vadd_apply]
        have h_coe : ∀ hx, bgkTransportOp d τ k ⟨w, hx⟩ = bgkTransportOp d τ k ⟨w, hw_domT⟩ :=
          fun _ ↦ rfl
        have hTw := LinearPMap.apply_resolvent hzT (maxwellianVelLp d)
        change bgkTransportOp d τ k ⟨w, hw_domT⟩ = z • w - maxwellianVelLp d at hTw
        change B w + bgkTransportOp d τ k ⟨w, _⟩ = z • w
        rw [h_coe, hTw, hBw]
        abel
      have h0 : (⟨w, hw_domL⟩ : (bgkOp d τ k).domain) = 0 :=
        LinearPMap.eq_zero_of_apply_eq_smul hzL ⟨w, hw_domL⟩ hLw
      exact hw_ne (congrArg Subtype.val h0)
    · intro hsub_ne
      let V : MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d := 1 + (1 - ℓ)⁻¹ • (B * R_T)
      have hcoeff : (1 - ℓ)⁻¹ - 1 - (1 - ℓ)⁻¹ * ℓ = 0 := by field_simp [hsub_ne]; ring
      have hright : (1 - B * R_T) * V = 1 := by
        ext1 f
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        simp only [V, sub_apply, add_apply, smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, map_add, map_smul, hBR_sq_apply]
        trans f + ((1 - ℓ)⁻¹ - 1 - (1 - ℓ)⁻¹ * ℓ) • (B * R_T) f
        · module
        · rw [hcoeff, zero_smul, add_zero]
      have hleft : V * (1 - B * R_T) = 1 := by
        ext1 f
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        simp only [V, sub_apply, add_apply, smul_apply, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_apply, map_sub, hBR_sq_apply]
        trans f + ((1 - ℓ)⁻¹ - 1 - (1 - ℓ)⁻¹ * ℓ) • (B * R_T) f
        · module
        · rw [hcoeff, zero_smul, add_zero]
      have hunit : IsUnit (1 - B * R_T) := ⟨⟨1 - B * R_T, V, hright, hleft⟩, rfl⟩
      rw [bgkOp_def]
      exact (ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent B hzT
        hunit).mem_resolventSet

/-- **Exact resolvent-set characterization of $\mathcal{L}_k$** ($k \neq 0$, $\tau > 0$):
$z \in \rho(\mathcal{L}_k) \iff \mathrm{Re}\,z \neq -\tau^{-1}$ and (when $\|k\| < k_c(\tau)$)
$z \neq \lambda(\|k\|, \tau)$. -/
theorem mem_resolventSet_bgkOp_iff {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (z : ℂ) :
    z ∈ (bgkOp d τ k).resolventSet ↔
      z.re ≠ -τ⁻¹ ∧
        (‖intModeToEuclid k‖ < criticalWaveNumber τ →
          z ≠ (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)) := by
  rw [mem_resolventSet_bgkOp_iff_plasmaDispersion hτ hk]
  let ξ : VelSpace d := intModeToEuclid k
  have hξ : ξ ≠ 0 := mt intModeToEuclid_eq_zero_iff.mp hk
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hβ : 0 < τ * ‖ξ‖ := mul_pos hτ hr
  refine and_congr_right fun hre ↦ ?_
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · have him_neg : (bgkZetaCoord ‖ξ‖ τ z).im < 0 := by
      rw [bgkZetaCoord_im]
      exact div_neg_of_neg_of_pos (by
        calc τ * z.re + 1 = τ * (z.re + τ⁻¹) := by field_simp [hτ.ne']
          _ < 0 := mul_neg_of_pos_of_neg hτ (by linarith)) hβ
    have hZ_ne : plasmaDispersion (bgkZetaCoord ‖ξ‖ τ z) ≠ Complex.I * ((τ * ‖ξ‖ : ℝ) : ℂ) := by
      intro heq
      have him := congrArg Complex.im heq
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
        Complex.ofReal_re, one_mul, zero_add] at him
      linarith [im_plasmaDispersion_neg_of_im_neg him_neg]
    refine iff_of_true hZ_ne fun hkc hz_eq ↦ ?_
    have hbd := (bgkEigenvalue_mem_Ioo hτ hr hkc).1
    have : z.re = bgkEigenvalue ‖ξ‖ τ := by rw [hz_eq, Complex.ofReal_re]
    linarith
  · have him_pos : 0 < (bgkZetaCoord ‖ξ‖ τ z).im := by
      rw [bgkZetaCoord_im]
      exact div_pos (by
        calc 0 < τ * (z.re + τ⁻¹) := mul_pos hτ (by linarith)
          _ = τ * z.re + 1 := by field_simp [hτ.ne']) hβ
    rw [← not_and, not_iff_not, plasmaDispersion_eq_I_mul_iff_of_im_pos hβ him_pos]
    constructor
    · rintro ⟨hlt_crit, hζ_eq⟩
      refine ⟨(lt_criticalWaveNumber_iff hτ).mpr hlt_crit, ?_⟩
      calc z = bgkSCoord ‖ξ‖ τ (bgkZetaCoord ‖ξ‖ τ z) :=
            (bgkSCoord_bgkZetaCoord hr.ne' hτ.ne' z).symm
        _ = bgkSCoord ‖ξ‖ τ (plasmaDispersionRoot (τ * ‖ξ‖)) := by rw [hζ_eq]
        _ = (bgkEigenvalue ‖ξ‖ τ : ℂ) := bgkSCoord_plasmaDispersionRoot ‖ξ‖ hτ.ne'
    · intro ⟨hkc, hz_eq⟩
      refine ⟨(lt_criticalWaveNumber_iff hτ).mp hkc, ?_⟩
      rw [hz_eq, bgkZetaCoord_bgkEigenvalue hr.ne' hτ.ne']

/-- **Point spectrum of $\mathcal{L}_k$** ($k \neq 0$, $\tau > 0$):
$\sigma_{\mathrm{p}}(\mathcal{L}_k)$ equals $\{\lambda(\|k\|, \tau)\}$ when
$\|k\| < k_c(\tau)$ and $\emptyset$ when $k_c(\tau) \le \|k\|$. -/
theorem mem_pointSpectrum_bgkOp_iff {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (z : ℂ) :
    z ∈ (bgkOp d τ k).pointSpectrum ↔
      ‖intModeToEuclid k‖ < criticalWaveNumber τ ∧
        z = (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) := by
  constructor
  · intro hz_pt
    have hre : z.re ≠ -τ⁻¹ := fun hre ↦ not_mem_pointSpectrum_bgkOp_of_re_eq hτ hk hre hz_pt
    have hnot_res : z ∉ (bgkOp d τ k).resolventSet := fun hres ↦ by
      rw [LinearPMap.mem_pointSpectrum_iff] at hz_pt
      obtain ⟨f, hf0, hLf⟩ := hz_pt
      exact hf0 (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hres f hLf))
    rw [mem_resolventSet_bgkOp_iff hτ hk] at hnot_res
    push Not at hnot_res
    exact hnot_res hre
  · rintro ⟨hkc, rfl⟩
    rw [LinearPMap.mem_pointSpectrum_iff]
    exact ⟨⟨bgkEigenfunctionLp hτ hk hkc, mem_domain_bgkEigenfunctionLp hτ hk hkc⟩,
      bgkEigenfunctionLp_ne_zero hτ hk hkc, bgkOp_bgkEigenfunctionLp hτ hk hkc⟩

/-- **Full spectrum of $\mathcal{L}_k$ in the subcritical regime** ($\|k\| < k_c(\tau)$):
$\sigma(\mathcal{L}_k) = \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\} \cup
\{\lambda(\|k\|, \tau)\}$. -/
theorem spectrum_bgkOp_of_lt_criticalWaveNumber {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    (bgkOp d τ k).spectrum =
      {z : ℂ | z.re = -τ⁻¹} ∪ {(bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)} := by
  ext z
  rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_bgkOp_iff hτ hk]
  simp only [hkc, forall_const, not_and, not_not, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  tauto

/-- **Full spectrum of $\mathcal{L}_k$ in the supercritical regime** ($k_c(\tau) \le \|k\|$,
including non-hydrodynamic modes with empty point spectrum):
$\sigma(\mathcal{L}_k) = \{z \in \mathbb{C} : \mathrm{Re}\,z = -\tau^{-1}\}$. -/
theorem spectrum_bgkOp_of_criticalWaveNumber_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : criticalWaveNumber τ ≤ ‖intModeToEuclid k‖) :
    (bgkOp d τ k).spectrum = {z : ℂ | z.re = -τ⁻¹} := by
  ext z
  rw [LinearPMap.mem_spectrum_iff, mem_resolventSet_bgkOp_iff hτ hk]
  simp [not_lt.mpr hkc]

/-- Exact 1-dimensional eigenspace characterization at $\lambda(\|k\|, \tau)$:
$\ker(\lambda(\|k\|, \tau) I - \mathcal{L}_k) = \mathbb{C}\,\hat{e}(k, \cdot)$. -/
theorem ker_shiftLinearMap_bgkOp_eigenvalue_eq_span {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    LinearMap.ker ((bgkOp d τ k).shiftLinearMap
        (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)) =
      Submodule.span ℂ
        {⟨bgkEigenfunctionLp hτ hk hkc, mem_domain_bgkEigenfunctionLp hτ hk hkc⟩} := by
  let lam0 : ℂ := (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)
  let e : (bgkOp d τ k).domain :=
    ⟨bgkEigenfunctionLp hτ hk hkc, mem_domain_bgkEigenfunctionLp hτ hk hkc⟩
  have he_ker : e ∈ LinearMap.ker ((bgkOp d τ k).shiftLinearMap lam0) := by
    rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, bgkOp_bgkEigenfunctionLp hτ hk hkc,
      sub_self]
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker, LinearPMap.shiftLinearMap_apply, sub_eq_zero] at hf
    let c : ℂ := velMassDensity (f : VelSpace d → ℂ)
    let g : (bgkOp d τ k).domain := f - c • e
    have hg_eig : bgkOp d τ k g = lam0 • (g : MaxwellianVelHilbert d) := by
      change (bgkOp d τ k).toFun (f - c • e) =
        lam0 • ((f - c • e : (bgkOp d τ k).domain) : MaxwellianVelHilbert d)
      rw [LinearMap.map_sub, LinearMap.map_smul]
      change bgkOp d τ k f - c • bgkOp d τ k e =
        lam0 • ((f - c • e : (bgkOp d τ k).domain) : MaxwellianVelHilbert d)
      rw [← hf, bgkOp_bgkEigenfunctionLp hτ hk hkc, Submodule.coe_sub, Submodule.coe_smul,
        smul_sub, smul_comm c lam0]
    have hg_inner : ⟪maxwellianVelLp d, (g : MaxwellianVelHilbert d)⟫_ℂ = 0 := by
      have h1 : (g : MaxwellianVelHilbert d) =
          (f : MaxwellianVelHilbert d) - c • bgkEigenfunctionLp hτ hk hkc := rfl
      rw [h1, inner_sub_right, inner_smul_right, ← velMassDensity_eq_inner_maxwellianVelLp,
        ← velMassDensity_eq_inner_maxwellianVelLp, velMassDensity_bgkEigenfunctionLp hτ hk hkc,
        mul_one]
      exact sub_self c
    have heq_op : ∀ {A C : MaxwellianVelHilbert d →ₗ.[ℂ] MaxwellianVelHilbert d} (hAC : A = C)
        (y : A.domain), A y = C ⟨y.1, hAC ▸ y.2⟩ := by
      rintro A _ rfl ⟨y, hy⟩; rfl
    have hgT : (g : MaxwellianVelHilbert d) ∈ (bgkTransportOp d τ k).domain := by
      rw [bgkTransportOp_domain_eq, ← bgkOp_domain_eq]; exact g.2
    have hTg : bgkTransportOp d τ k ⟨(g : MaxwellianVelHilbert d), hgT⟩ =
        lam0 • (g : MaxwellianVelHilbert d) := by
      rw [heq_op (bgkOp_def d τ k) g, LinearPMap.vadd_apply] at hg_eig
      have hBg0 : (((τ : ℂ)⁻¹ • maxwellianProj d :
          MaxwellianVelHilbert d →L[ℂ] MaxwellianVelHilbert d).toLinearMap)
            (g : MaxwellianVelHilbert d) = 0 := by
        change ((τ : ℂ)⁻¹ • maxwellianProj d) (g : MaxwellianVelHilbert d) = 0
        rw [smul_apply, maxwellianProj_apply, hg_inner, zero_smul, smul_zero]
      have h_coe : ∀ hx, bgkTransportOp d τ k ⟨(g : MaxwellianVelHilbert d), hx⟩ =
          bgkTransportOp d τ k ⟨(g : MaxwellianVelHilbert d), hgT⟩ := fun _ ↦ rfl
      rw [hBg0, zero_add] at hg_eig
      exact (h_coe _).symm.trans hg_eig
    have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk)
    have hlam_re : lam0.re ≠ -τ⁻¹ := by
      have hlt := (bgkEigenvalue_mem_Ioo hτ hr hkc).1
      change bgkEigenvalue ‖intModeToEuclid k‖ τ ≠ -τ⁻¹
      exact hlt.ne'
    have hlam_res : lam0 ∈ (bgkTransportOp d τ k).resolventSet :=
      mem_resolventSet_bgkTransportOp_of_re_ne τ k hlam_re
    have hg0 : (g : MaxwellianVelHilbert d) = 0 :=
      congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hlam_res ⟨_, hgT⟩ hTg)
    have hfe : f = c • e := sub_eq_zero.mp (Subtype.ext hg0)
    rw [hfe]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact he_ker

/-- Geometric simplicity: $\dim \ker(\lambda(\|k\|, \tau) I - \mathcal{L}_k) = 1$. -/
theorem finrank_ker_shiftLinearMap_bgkOp_eigenvalue_eq_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    Module.finrank ℂ (LinearMap.ker ((bgkOp d τ k).shiftLinearMap
        (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ))) = 1 := by
  rw [ker_shiftLinearMap_bgkOp_eigenvalue_eq_span hτ hk hkc]
  exact finrank_span_singleton (fun h0 ↦ bgkEigenfunctionLp_ne_zero hτ hk hkc
    (congrArg Subtype.val h0))

/-- $\lambda(\|k\|, \tau) I - \mathcal{L}_k$ is a Fredholm shift when $\|k\| < k_c(\tau)$. -/
theorem isFredholmShift_bgkOp_eigenvalue {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    (bgkOp d τ k).IsFredholmShift (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) := by
  have hnot : (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) ∉ (bgkOp d τ k).essentialSpectrum := by
    rw [essentialSpectrum_bgkOp_of_ne_zero hτ hk]
    have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk)
    have hlt := (bgkEigenvalue_mem_Ioo hτ hr hkc).1
    simp [hlt.ne']
  rwa [LinearPMap.mem_essentialSpectrum_iff, not_not] at hnot

/-- Fredholm index zero: $\mathrm{ind}(\lambda(\|k\|, \tau) I - \mathcal{L}_k) = 0$. -/
theorem fredholmIndex_bgkOp_eigenvalue {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {k : Fin d → ℤ}
    (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    (bgkOp d τ k).fredholmIndex (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) = 0 := by
  let lam0 : ℂ := (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)
  have h1L : (1 : ℂ) ∈ (bgkOp d τ k).resolventSet := one_mem_resolventSet_bgkOp hτ k
  have h1T : (1 : ℂ) ∈ (bgkTransportOp d τ k).resolventSet :=
    mem_resolventSet_bgkTransportOp_of_re_ne τ k
      (by rw [Complex.one_re]; linarith [inv_pos.mpr hτ])
  have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk)
  have hlamT : lam0 ∈ (bgkTransportOp d τ k).resolventSet :=
    mem_resolventSet_bgkTransportOp_of_re_ne τ k (by
      change bgkEigenvalue ‖intModeToEuclid k‖ τ ≠ -τ⁻¹
      exact (bgkEigenvalue_mem_Ioo hτ hr hkc).1.ne')
  let M_T := (lam0 - 1) • (bgkTransportOp d τ k).resolvent 1 +
    ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d)
  let M_L := (lam0 - 1) • (bgkOp d τ k).resolvent 1 +
    ContinuousLinearMap.id ℂ (MaxwellianVelHilbert d)
  have hM_T_unit : IsUnit M_T := by
    have hu := (TauCeti.LinearPMap.mem_resolventSet_iff_isUnit_one_sub_smul_resolvent h1T).mp
      hlamT
    have heq : 1 - (1 - lam0) • (bgkTransportOp d τ k).resolvent 1 = M_T := by
      dsimp only [M_T]
      rw [ContinuousLinearMap.one_def, ← neg_sub lam0 1, neg_smul, sub_eq_add_neg, neg_neg,
        add_comm]
    rwa [heq] at hu
  have hdiff_fin : LinearMap.HasFiniteRange (M_L - M_T).toLinearMap := by
    have heq : M_L - M_T = (lam0 - 1) •
        ((bgkOp d τ k).resolvent 1 - (bgkTransportOp d τ k).resolvent 1) := by
      dsimp only [M_L, M_T]; module
    rw [heq, ContinuousLinearMap.toLinearMap_smul]
    exact (hasFiniteRange_resolvent_bgkOp_sub_bgkTransportOp hτ k).smul (lam0 - 1)
  have hM_L_weyl : M_L.IsWeyl := by
    have heq : M_L = M_T + (M_L - M_T) := by abel
    rw [heq]
    exact hM_T_unit.isWeyl.add_hasFiniteRange hdiff_fin
  rw [LinearPMap.fredholmIndex_eq_index_normalizedShift h1L lam0]
  exact hM_L_weyl.index_eq_zero

/-- **Isolation of $\lambda(\|k\|, \tau)$**: there exists an open ball centered at
$\lambda(\|k\|, \tau)$ (explicitly of radius $\lambda(\|k\|, \tau) + \tau^{-1} > 0$) whose
punctured neighborhood lies inside $\rho(\mathcal{L}_k)$. -/
theorem exists_ball_subset_resolventSet_bgkEigenvalue {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {k : Fin d → ℤ} (hk : k ≠ 0) (hkc : ‖intModeToEuclid k‖ < criticalWaveNumber τ) :
    ∃ r > 0,
      Metric.ball (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ) r \
          {(bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)} ⊆
        (bgkOp d τ k).resolventSet := by
  have hr : 0 < ‖intModeToEuclid k‖ := norm_pos_iff.mpr (mt intModeToEuclid_eq_zero_iff.mp hk)
  have hlt := (bgkEigenvalue_mem_Ioo hτ hr hkc).1
  refine ⟨bgkEigenvalue ‖intModeToEuclid k‖ τ + τ⁻¹, by linarith, fun z ⟨hz_ball, hz_ne⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz_ball
  have hre_abs : |z.re - bgkEigenvalue ‖intModeToEuclid k‖ τ| <
      bgkEigenvalue ‖intModeToEuclid k‖ τ + τ⁻¹ := by
    calc |z.re - bgkEigenvalue ‖intModeToEuclid k‖ τ|
        = |(z - (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)).re| := by simp
      _ ≤ ‖z - (bgkEigenvalue ‖intModeToEuclid k‖ τ : ℂ)‖ := Complex.abs_re_le_norm _
      _ < bgkEigenvalue ‖intModeToEuclid k‖ τ + τ⁻¹ := hz_ball
  have hre_gt : -τ⁻¹ < z.re := by linarith [(abs_lt.mp hre_abs).1]
  rw [mem_resolventSet_bgkOp_iff hτ hk]
  exact ⟨hre_gt.ne', fun _ ↦ by simpa using hz_ne⟩

end Papers.arxiv_2601_15259
end
end
