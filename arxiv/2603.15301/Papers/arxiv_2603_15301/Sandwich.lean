/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz Siedentop, "On Csanyi's and Arias'
   Functional for Ground States Energy of Multi-Particle Fermion Systems: Asymptotics",
   arXiv:2603.15301 (v1), https://arxiv.org/abs/2603.15301. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_15301.Defs

/-!
# Sandwiching of the Csányi–Arias Functional Between Müller and Hartree–Fock

This module formalizes the scalar Cauchy–Schwarz lemma, the Fefferman–de la
Llave ball-localized exchange inequality, and Theorem 1
(`\label{Energie-ca}` / `\label{eq:ungleichung}`) of Siedentop (`arXiv:2603.15301v1`), proving
that on admissible fermionic one-body density matrices $\gamma \in \mathfrak{Q}$,
$$\mathcal{E}^{\mathrm{M}}(\gamma) \le \mathcal{E}^{\mathrm{CA}}(\gamma)
  \le \mathcal{E}^{\mathrm{HF}}(\gamma)$$
both for the non-relativistic atomic functional and for arbitrary dispersion and external potential
$(T, V)$, together with uniform semiboundedness, ground state energy sandwiching
$E_{\mathrm{M}}(q, Z) \le E_{\mathrm{CA}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$, and the vacuum base
case $E_{\mathrm{CA}}(q, 0) = 0$.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2603_15301.scalar_ca_ineq`:
  $\lambda\mu + \sqrt{\lambda(1-\lambda)\mu(1-\mu)} \le \sqrt{\lambda\mu}$ for
  $\lambda, \mu \in [0, 1]$.
* `Papers.arxiv_2603_15301.exchangeEnergyENorm_add_posSqrt_comp_one_sub_le`,
  `Papers.arxiv_2603_15301.exchangeEnergy_add_posSqrt_comp_one_sub_le_of_ne_top`,
  `Papers.arxiv_2603_15301.exchangeEnergy_add_posSqrt_comp_one_sub_le`:
  $X[\gamma] + X[\sqrt{\gamma(1-\gamma)}] \le X[\sqrt{\gamma}]$.
* `Papers.arxiv_2603_15301.csanyiAriasEnergy_le_hartreeFockEnergy`,
  `Papers.arxiv_2603_15301.mullerEnergy_le_csanyiAriasEnergy`,
  `Papers.arxiv_2603_15301.csanyiAriasEnergy_sandwich`:
  atomic sandwich inequalities $\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le
  \mathcal{E}_Z^{\mathrm{CA}}(\gamma) \le \mathcal{E}_Z^{\mathrm{HF}}(\gamma)$
  (`\label{Energie-ca}` / `\label{eq:ungleichung}`).
* `Papers.arxiv_2603_15301.generalCsanyiAriasEnergy_le_generalHartreeFockEnergy`,
  `Papers.arxiv_2603_15301.generalMullerEnergy_le_generalCsanyiAriasEnergy`,
  `Papers.arxiv_2603_15301.generalCsanyiAriasEnergy_sandwich`,
  `Papers.arxiv_2603_15301.generalCsanyiAriasEnergy_sandwich_of_admissible`:
  general $(T, V)$ sandwich inequalities (`ca.tex:103-105`).
* `Papers.arxiv_2603_15301.csanyiAriasEnergy_ge_of_isParticleBoundedDensityMatrix`,
  `Papers.arxiv_2603_15301.bddBelow_csanyiAriasEnergy_image`,
  `Papers.arxiv_2603_15301.mullerGroundStateEnergy_le_csanyiAriasGroundStateEnergy`,
  `Papers.arxiv_2603_15301.csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy`,
  `Papers.arxiv_2603_15301.csanyiAriasGroundStateEnergy_sandwich`,
  `Papers.arxiv_2603_15301.csanyiAriasGroundStateEnergy_nonpos`,
  `Papers.arxiv_2603_15301.csanyiAriasGroundStateEnergy_zero`:
  ground state bounds and vacuum base case.

## Source correspondence

Corresponds to `ca.tex` (`arXiv:2603.15301v1`):
* `ca.tex:171-184` — `scalar_ca_ineq`.
* `ca.tex:207-246`
  — `exchangeEnergyENorm_add_posSqrt_comp_one_sub_le`, `csanyiAriasEnergy_sandwich`, and
  `generalCsanyiAriasEnergy_sandwich`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15301

open ContinuousLinearMap Filter InnerProductSpace LiebThirring MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Scalar Cauchy–Schwarz Inequality -/

section ScalarLemma

/-- For $\lambda, \mu \in [0, 1]$,
$$\lambda\mu + \sqrt{\lambda(1 - \lambda)\mu(1 - \mu)} \le \sqrt{\lambda\mu}.$$ -/
theorem scalar_ca_ineq {lam mu : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    lam * mu + Real.sqrt (lam * (1 - lam) * mu * (1 - mu)) ≤ Real.sqrt (lam * mu) := by
  let a : ℝ := lam
  let b : ℝ := mu
  let c : ℝ := Real.sqrt (lam * (1 - lam))
  let d : ℝ := Real.sqrt (mu * (1 - mu))
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h1mu : 0 ≤ 1 - mu := sub_nonneg.mpr hmu1
  have hcs : (a * b + c * d) ^ 2 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  have hac : a ^ 2 + c ^ 2 = lam := by
    dsimp only [a, c]
    rw [Real.sq_sqrt (mul_nonneg hlam0 h1lam)]
    ring
  have hbd : b ^ 2 + d ^ 2 = mu := by
    dsimp only [b, d]
    rw [Real.sq_sqrt (mul_nonneg hmu0 h1mu)]
    ring
  rw [hac, hbd] at hcs
  have hcd : c * d = Real.sqrt (lam * (1 - lam) * mu * (1 - mu)) := by
    dsimp only [c, d]
    rw [← Real.sqrt_mul (mul_nonneg hlam0 h1lam)]
    congr 1; ring
  rw [← hcd]
  exact Real.le_sqrt_of_sq_le (by simpa only [a, b] using hcs)

private lemma scalar_ca_ineq_factored {lam mu : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    lam * mu + Real.sqrt (lam * (1 - lam)) * Real.sqrt (mu * (1 - mu)) ≤
      Real.sqrt lam * Real.sqrt mu := by
  have h := scalar_ca_ineq hlam0 hlam1 hmu0 hmu1
  rw [Real.sqrt_mul hlam0 mu,
    show lam * (1 - lam) * mu * (1 - mu) = (lam * (1 - lam)) * (mu * (1 - mu)) by ring,
    Real.sqrt_mul (mul_nonneg hlam0 (sub_nonneg.mpr hlam1))] at h
  exact h

end ScalarLemma

/-! ### 2. Ball-Localized Exchange Inequality -/

section ExchangeInequality

private lemma measurable_ballIndicator_weighted {q : ℕ}
    (A : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    ∃ w : SpinSpace (EuclideanSpace ℝ (Fin 3)) q ×
        SpinSpace (EuclideanSpace ℝ (Fin 3)) q → ℝ,
      Measurable w ∧ (∀ p, 0 ≤ w p) ∧
        ((fun p ↦ ‖hilbertSchmidtKernel A p‖ ^ 2) =ᵐ[(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
          (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)] w) ∧
        Measurable (fun r : ℝ ↦ ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p,
            ENNReal.ofReal (ballIndicator r z p.1.1 * w p * ballIndicator r z p.2.1)
            ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
              (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) ∧
        (∀ r : ℝ, Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ ∫⁻ p,
          ENNReal.ofReal (ballIndicator r z p.1.1 * w p * ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q))) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Γq := SpinSpace R3 q
  let ν := (spinMeasure R3 q).prod (spinMeasure R3 q)
  let K := hilbertSchmidtKernel A
  have hK_aem : AEMeasurable (fun p ↦ ‖K p‖ ^ 2) ν :=
    ((Lp.aestronglyMeasurable K).norm.pow 2).aemeasurable
  let w : Γq × Γq → ℝ := fun p ↦ max 0 (hK_aem.mk (fun p ↦ ‖K p‖ ^ 2) p)
  have hw_meas : Measurable w := measurable_const.max hK_aem.measurable_mk
  have hw_nn : ∀ p, 0 ≤ w p := fun _ ↦ le_max_left _ _
  have hw_ae : (fun p ↦ ‖K p‖ ^ 2) =ᵐ[ν] w := by
    filter_upwards [hK_aem.ae_eq_mk] with p hp
    dsimp only [w]
    rw [← hp, max_eq_right (sq_nonneg _)]
  have hm_rzp : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦
      ENNReal.ofReal
        (ballIndicator q0.1 q0.2.1 q0.2.2.1.1 * w q0.2.2 *
          ballIndicator q0.1 q0.2.1 q0.2.2.2.1)) := by
    have hb1 : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦ ballIndicator q0.1 q0.2.1 q0.2.2.1.1) :=
      measurable_ballIndicator_uncurry.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst.fst))
    have hb2 : Measurable (fun q0 : ℝ × R3 × (Γq × Γq) ↦ ballIndicator q0.1 q0.2.1 q0.2.2.2.1) :=
      measurable_ballIndicator_uncurry.comp
        (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd.fst))
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hb1.mul (hw_meas.comp measurable_snd.snd)).mul hb2)
  have hm_z (r : ℝ) : Measurable (fun z : R3 ↦ ∫⁻ p,
      ENNReal.ofReal (ballIndicator r z p.1.1 * w p * ballIndicator r z p.2.1) ∂ν) :=
    Measurable.lintegral_prod_right'
      (hm_rzp.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hm_rz : Measurable (fun rz : ℝ × R3 ↦ ∫⁻ p,
      ENNReal.ofReal (ballIndicator rz.1 rz.2 p.1.1 * w p * ballIndicator rz.1 rz.2 p.2.1) ∂ν) :=
    Measurable.lintegral_prod_right'
      (hm_rzp.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hm_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (1 / r ^ 5) *
      ∫⁻ z : R3, ∫⁻ p,
        ENNReal.ofReal (ballIndicator r z p.1.1 * w p * ballIndicator r z p.2.1) ∂ν) :=
    (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div (measurable_id.pow_const 5))).mul
      (Measurable.lintegral_prod_right' hm_rz)
  exact ⟨w, hw_meas, hw_nn, hw_ae, hm_r, hm_z⟩

/-- **Ball-localized exchange inequality** (`\label{eq:aequiungleichung}`, extended-real form):
for every positive trace-class fermionic contraction $0 \le \gamma \le 1$,
$$X[\gamma] + X[\sqrt{\gamma(1 - \gamma)}] \le X[\sqrt{\gamma}].$$ -/
theorem exchangeEnergyENorm_add_posSqrt_comp_one_sub_le {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    exchangeEnergyENorm γ + exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt ≤
      exchangeEnergyENorm γ.posSqrt := by
  let μq := spinMeasure (EuclideanSpace ℝ (Fin 3)) q
  let ν := μq.prod μq
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, _, hξ_orth, _, _, hξ_eig, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hlam_le1 (n : ℕ) : lam n ≤ 1 := eigenvalue_le_one_of_le_one hγ_le hξ_norm hξ_eig n
  have hA₁ : γ.IsHilbertSchmidt := isHilbertSchmidt_of_nonneg_traceClass hγ_pos hγ_tr
  have hA₂ : (γ ∘L (1 - γ)).posSqrt.IsHilbertSchmidt :=
    isHilbertSchmidt_posSqrt_comp_one_sub hγ_pos hγ_le hγ_tr
  have hA₃ : γ.posSqrt.IsHilbertSchmidt := isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr
  have hsum₁ := hasSum_spectral_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad
  have hsum₂ := hasSum_posSqrt_mul_one_sub_apply hγ_pos hγ_le hlam_nn hξ_norm hξ_orth hquad
  have hsum₃ := hasSum_posSqrt_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad
  have hball_le (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
      (∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ p‖ ^ 2 * ballIndicator r z p.2.1) ∂ν) +
        (∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel (γ ∘L (1 - γ)).posSqrt p‖ ^ 2 *
            ballIndicator r z p.2.1) ∂ν) ≤
        ∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ.posSqrt p‖ ^ 2 *
            ballIndicator r z p.2.1) ∂ν := by
    rw [lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hA₁ hlam_nn hξ_norm hξ_orth
        hsum₁ r z,
      lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hA₂
        (fun n ↦ Real.sqrt_nonneg _)
        (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth hsum₂ r z,
      lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hA₃
        (fun n ↦ Real.sqrt_nonneg _)
        (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth hsum₃ r z]
    rw [← tsum_add]
    refine tsum_le_tsum fun m ↦ ?_
    rw [← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    let M := ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2
    have hM_nn : 0 ≤ M := sq_nonneg _
    have h1_nn : 0 ≤ lam m * lam n * M := mul_nonneg (mul_nonneg (hlam_nn m) (hlam_nn n)) hM_nn
    have h2_nn : 0 ≤ Real.sqrt (lam m * (1 - lam m)) * Real.sqrt (lam n * (1 - lam n)) * M :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM_nn
    rw [← ENNReal.ofReal_add h1_nn h2_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsc := scalar_ca_ineq_factored (hlam_nn m) (hlam_le1 m) (hlam_nn n) (hlam_le1 n)
    have hmul := mul_le_mul_of_nonneg_right hsc hM_nn
    linarith
  obtain ⟨w₁, _, _, hw₁_ae, hm₁_r, hm₁_z⟩ := measurable_ballIndicator_weighted γ
  obtain ⟨w₂, _, _, hw₂_ae, hm₂_r, hm₂_z⟩ :=
    measurable_ballIndicator_weighted (γ ∘L (1 - γ)).posSqrt
  have hball_eq₁ (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
      (∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ p‖ ^ 2 *
            ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) =
        ∫⁻ p, ENNReal.ofReal (ballIndicator r z p.1.1 * w₁ p * ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
    lintegral_congr_ae (hw₁_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  have hball_eq₂ (r : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
      (∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel (γ ∘L (1 - γ)).posSqrt p‖ ^ 2 *
            ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) =
        ∫⁻ p, ENNReal.ofReal (ballIndicator r z p.1.1 * w₂ p * ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) :=
    lintegral_congr_ae (hw₂_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  have hz_int (r : ℝ) :
      (∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ p‖ ^ 2 *
            ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) +
        (∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel (γ ∘L (1 - γ)).posSqrt p‖ ^ 2 *
            ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) ≤
        ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p, ENNReal.ofReal
          (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ.posSqrt p‖ ^ 2 *
            ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    simp_rw [hball_eq₁ r, hball_eq₂ r]
    rw [← lintegral_add_left (hm₁_z r)]
    refine lintegral_mono fun z ↦ ?_
    rw [← hball_eq₁ r z, ← hball_eq₂ r z]
    exact hball_le r z
  have hr_w₁ (r : ℝ) :
      (ENNReal.ofReal (1 / r ^ 5) * ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p,
        ENNReal.ofReal (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ p‖ ^ 2 *
          ballIndicator r z p.2.1)
        ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
          (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) =
        ENNReal.ofReal (1 / r ^ 5) * ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p,
          ENNReal.ofReal (ballIndicator r z p.1.1 * w₁ p * ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    congr 1; exact lintegral_congr fun z ↦ hball_eq₁ r z
  have hr_w₂ (r : ℝ) :
      (ENNReal.ofReal (1 / r ^ 5) * ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p,
        ENNReal.ofReal (ballIndicator r z p.1.1 *
          ‖hilbertSchmidtKernel (γ ∘L (1 - γ)).posSqrt p‖ ^ 2 *
          ballIndicator r z p.2.1)
        ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
          (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) =
        ENNReal.ofReal (1 / r ^ 5) * ∫⁻ z : EuclideanSpace ℝ (Fin 3), ∫⁻ p,
          ENNReal.ofReal (ballIndicator r z p.1.1 * w₂ p * ballIndicator r z p.2.1)
          ∂(spinMeasure (EuclideanSpace ℝ (Fin 3)) q).prod
            (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) := by
    congr 1; exact lintegral_congr fun z ↦ hball_eq₂ r z
  rw [exchangeEnergyENorm_eq_ballIndicator_lintegral γ,
    exchangeEnergyENorm_eq_ballIndicator_lintegral (γ ∘L (1 - γ)).posSqrt,
    exchangeEnergyENorm_eq_ballIndicator_lintegral γ.posSqrt, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simp_rw [hr_w₁, hr_w₂]
  rw [← lintegral_add_left hm₁_r]
  refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun r _ ↦ ?_)
  rw [← hr_w₁ r, ← hr_w₂ r, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hz_int r) zero_le

/-- Real-valued ball-localized exchange inequality under explicit
trace-class and finite-exchange assumptions on `0 ≤ γ ≤ 1`. -/
theorem exchangeEnergy_add_posSqrt_comp_one_sub_le_of_ne_top {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_ex : exchangeEnergyENorm γ.posSqrt ≠ ∞) :
    exchangeEnergy γ + exchangeEnergy (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergy γ.posSqrt := by
  have hle := exchangeEnergyENorm_add_posSqrt_comp_one_sub_le hγ_pos hγ_le hγ_tr
  have h₁ : exchangeEnergyENorm γ ≠ ∞ :=
    ((le_self_add.trans hle).trans_lt hγ_ex.lt_top).ne
  have h₂ : exchangeEnergyENorm (γ ∘L (1 - γ)).posSqrt ≠ ∞ :=
    ((le_add_self.trans hle).trans_lt hγ_ex.lt_top).ne
  rw [exchangeEnergy_def, exchangeEnergy_def, exchangeEnergy_def, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono hγ_ex hle

/-- Real-valued ball-localized exchange inequality for admissible
fermionic one-body density matrices `γ ∈ 𝔔`. -/
theorem exchangeEnergy_add_posSqrt_comp_one_sub_le {q : ℕ}
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    exchangeEnergy γ + exchangeEnergy (γ ∘L (1 - γ)).posSqrt ≤ exchangeEnergy γ.posSqrt := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  exact exchangeEnergy_add_posSqrt_comp_one_sub_le_of_ne_top hγ_pos hγ_le hγ_tr
    (exchangeEnergyENorm_posSqrt_ne_top hγ)

end ExchangeInequality

/-! ### 3. Theorem 1: Sandwiching of Csányi–Arias Between Müller and Hartree–Fock -/

section SandwichTheorems

/-- Upper bound of Theorem 1 (`\label{Energie-ca}` / `\label{eq:ungleichung}`): for every
operator `γ`, $\mathcal{E}_Z^{\mathrm{CA}}(\gamma) \le \mathcal{E}_Z^{\mathrm{HF}}(\gamma)$. -/
theorem csanyiAriasEnergy_le_hartreeFockEnergy {q : ℕ} (Z : ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    csanyiAriasEnergy Z γ ≤ hartreeFockEnergy Z γ := by
  rw [csanyiAriasEnergy_def]
  linarith [exchangeEnergy_nonneg (γ ∘L (1 - γ)).posSqrt]

/-- Lower bound of Theorem 1 (`\label{Energie-ca}` / `\label{eq:ungleichung}`): for every
admissible density matrix `γ ∈ 𝔔`,
$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le \mathcal{E}_Z^{\mathrm{CA}}(\gamma)$. -/
theorem mullerEnergy_le_csanyiAriasEnergy {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    mullerEnergy Z γ ≤ csanyiAriasEnergy Z γ := by
  rw [mullerEnergy_def, csanyiAriasEnergy_eq_expansion]
  linarith [exchangeEnergy_add_posSqrt_comp_one_sub_le hγ]

/-- **Theorem 1** (`\label{Energie-ca}` / `\label{eq:ungleichung}`): for every admissible
fermionic one-body density matrix `γ ∈ 𝔔`,
$$\mathcal{E}_Z^{\mathrm{M}}(\gamma) \le \mathcal{E}_Z^{\mathrm{CA}}(\gamma)
  \le \mathcal{E}_Z^{\mathrm{HF}}(\gamma).$$ -/
theorem csanyiAriasEnergy_sandwich {q : ℕ} (Z : ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    mullerEnergy Z γ ≤ csanyiAriasEnergy Z γ ∧ csanyiAriasEnergy Z γ ≤ hartreeFockEnergy Z γ :=
  ⟨mullerEnergy_le_csanyiAriasEnergy Z hγ, csanyiAriasEnergy_le_hartreeFockEnergy Z γ⟩

/-- General upper bound (`ca.tex:103-105`): for any dispersion `T : ℝ³ → ℝ`, external potential
`V : ℝ³ → ℝ`, and operator `γ`,
$\mathcal{E}_{T,V}^{\mathrm{CA}}(\gamma) \le \mathcal{E}_{T,V}^{\mathrm{HF}}(\gamma)$. -/
theorem generalCsanyiAriasEnergy_le_generalHartreeFockEnergy {q : ℕ}
    (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)) :
    generalCsanyiAriasEnergy T V γ ≤ generalHartreeFockEnergy T V γ := by
  rw [generalCsanyiAriasEnergy_def]
  linarith [exchangeEnergy_nonneg (γ ∘L (1 - γ)).posSqrt]

/-- General lower bound (`ca.tex:103-105`): for arbitrary `(T, V)` and any trace-class fermionic
contraction `0 ≤ γ ≤ 1` with finite `exchangeEnergyENorm γ.posSqrt`,
$\mathcal{E}_{T,V}^{\mathrm{M}}(\gamma) \le \mathcal{E}_{T,V}^{\mathrm{CA}}(\gamma)$. -/
theorem generalMullerEnergy_le_generalCsanyiAriasEnergy {q : ℕ}
    (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_ex : exchangeEnergyENorm γ.posSqrt ≠ ∞) :
    generalMullerEnergy T V γ ≤ generalCsanyiAriasEnergy T V γ := by
  rw [generalMullerEnergy_def, generalCsanyiAriasEnergy_def, generalHartreeFockEnergy_def]
  linarith [exchangeEnergy_add_posSqrt_comp_one_sub_le_of_ne_top hγ_pos hγ_le hγ_tr hγ_ex]

/-- General sandwich theorem (`ca.tex:103-105`): for arbitrary `(T, V)` and any trace-class
fermionic contraction `0 ≤ γ ≤ 1` with finite `exchangeEnergyENorm γ.posSqrt`,
$\mathcal{E}_{T,V}^{\mathrm{M}}(\gamma) \le \mathcal{E}_{T,V}^{\mathrm{CA}}(\gamma)
\le \mathcal{E}_{T,V}^{\mathrm{HF}}(\gamma)$. -/
theorem generalCsanyiAriasEnergy_sandwich {q : ℕ}
    (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_ex : exchangeEnergyENorm γ.posSqrt ≠ ∞) :
    generalMullerEnergy T V γ ≤ generalCsanyiAriasEnergy T V γ ∧
      generalCsanyiAriasEnergy T V γ ≤ generalHartreeFockEnergy T V γ :=
  ⟨generalMullerEnergy_le_generalCsanyiAriasEnergy T V hγ_pos hγ_le hγ_tr hγ_ex,
    generalCsanyiAriasEnergy_le_generalHartreeFockEnergy T V γ⟩

/-- General `(T, V)` sandwich theorem specialized to `IsAdmissibleDensityMatrix γ`. -/
theorem generalCsanyiAriasEnergy_sandwich_of_admissible {q : ℕ}
    (T V : EuclideanSpace ℝ (Fin 3) → ℝ)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsAdmissibleDensityMatrix γ) :
    generalMullerEnergy T V γ ≤ generalCsanyiAriasEnergy T V γ ∧
      generalCsanyiAriasEnergy T V γ ≤ generalHartreeFockEnergy T V γ := by
  obtain ⟨hγ_pos, hγ_le, hγ_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ).mp hγ
  exact generalCsanyiAriasEnergy_sandwich T V hγ_pos hγ_le hγ_tr
    (exchangeEnergyENorm_posSqrt_ne_top hγ)

end SandwichTheorems

/-! ### 4. Semiboundedness, Ground-State Sandwiching, and Vacuum Base Case -/

section GroundStateEnergy

/-- Uniform semiboundedness of the Csányi–Arias functional on `𝔔_N`: for `Z ≥ 0` and
`γ ∈ 𝔔_N`, `-(4 * Z ^ 2 + 2) * N ≤ csanyiAriasEnergy Z γ`. -/
theorem csanyiAriasEnergy_ge_of_isParticleBoundedDensityMatrix {q : ℕ} {Z N : ℝ} (hZ : 0 ≤ Z)
    {γ : Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q) →L[ℂ]
      Lp ℂ 2 (spinMeasure (EuclideanSpace ℝ (Fin 3)) q)}
    (hγ : IsParticleBoundedDensityMatrix N γ) :
    -(4 * Z ^ 2 + 2) * N ≤ csanyiAriasEnergy Z γ :=
  (mullerEnergy_ge_of_isParticleBoundedDensityMatrix hZ hγ).trans
    (mullerEnergy_le_csanyiAriasEnergy Z ((isParticleBoundedDensityMatrix_iff N γ).mp hγ).1)

/-- Boundedness below of the Csányi–Arias energy image over `𝔔_N` for `Z ≥ 0`. -/
theorem bddBelow_csanyiAriasEnergy_image (q : ℕ) {Z N : ℝ} (hZ : 0 ≤ Z) :
    BddBelow (csanyiAriasEnergy (q := q) Z '' {γ | IsParticleBoundedDensityMatrix N γ}) := by
  refine ⟨-(4 * Z ^ 2 + 2) * N, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact csanyiAriasEnergy_ge_of_isParticleBoundedDensityMatrix hZ hγ

/-- Lower ground state bound: `mullerGroundStateEnergy q Z ≤ csanyiAriasGroundStateEnergy q Z`. -/
theorem mullerGroundStateEnergy_le_csanyiAriasGroundStateEnergy (q Z : ℕ) :
    mullerGroundStateEnergy q Z ≤ csanyiAriasGroundStateEnergy q Z := by
  rw [mullerGroundStateEnergy_def, csanyiAriasGroundStateEnergy_def]
  refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
    csanyiAriasEnergy_zero_op _⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact (csInf_le (bddBelow_mullerEnergy_image q (Nat.cast_nonneg Z)) ⟨γ, hγ, rfl⟩).trans
    (mullerEnergy_le_csanyiAriasEnergy _ ((isParticleBoundedDensityMatrix_iff _ γ).mp hγ).1)

/-- Upper ground state bound:
`csanyiAriasGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z`. -/
theorem csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy (q Z : ℕ) :
    csanyiAriasGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z := by
  rw [csanyiAriasGroundStateEnergy_def, hartreeFockGroundStateEnergy_def]
  refine le_csInf ⟨0, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z),
    hartreeFockEnergy_zero_op _⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact (csInf_le (bddBelow_csanyiAriasEnergy_image q (Nat.cast_nonneg Z)) ⟨γ, hγ, rfl⟩).trans
    (csanyiAriasEnergy_le_hartreeFockEnergy _ γ)

/-- Ground state sandwich inequality:
`mullerGroundStateEnergy q Z ≤ csanyiAriasGroundStateEnergy q Z ≤`
`hartreeFockGroundStateEnergy q Z`. -/
theorem csanyiAriasGroundStateEnergy_sandwich (q Z : ℕ) :
    mullerGroundStateEnergy q Z ≤ csanyiAriasGroundStateEnergy q Z ∧
      csanyiAriasGroundStateEnergy q Z ≤ hartreeFockGroundStateEnergy q Z :=
  ⟨mullerGroundStateEnergy_le_csanyiAriasGroundStateEnergy q Z,
    csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z⟩

/-- The neutral Csányi–Arias ground state energy is nonpositive (`≤ 0`). -/
theorem csanyiAriasGroundStateEnergy_nonpos (q Z : ℕ) :
    csanyiAriasGroundStateEnergy q Z ≤ 0 :=
  (csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy q Z).trans
    (hartreeFockGroundStateEnergy_nonpos q Z)

/-- At nuclear charge `Z = 0`, the neutral Csányi–Arias ground state energy vanishes for every spin
multiplicity `q : ℕ`. -/
@[simp]
theorem csanyiAriasGroundStateEnergy_zero (q : ℕ) :
    csanyiAriasGroundStateEnergy q 0 = 0 := by
  have h1 := mullerGroundStateEnergy_le_csanyiAriasGroundStateEnergy q 0
  have h2 := csanyiAriasGroundStateEnergy_le_hartreeFockGroundStateEnergy q 0
  rw [mullerGroundStateEnergy_zero] at h1
  rw [hartreeFockGroundStateEnergy_zero] at h2
  linarith

end GroundStateEnergy

end Papers.arxiv_2603_15301

end
