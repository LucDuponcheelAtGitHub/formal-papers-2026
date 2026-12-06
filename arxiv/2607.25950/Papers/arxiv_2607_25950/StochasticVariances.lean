module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christopher W. Curtis and David M. Bortz,
"Weak-form Extended Dynamic Mode Decomposition", arXiv:2607.25950 (v1),
https://arxiv.org/abs/2607.25950. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25950.StochasticLinearSystems

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic WEDMD Matrix Expectations, Covariances, and Rescaled Variances

This module formalizes the stochastic WEDMD matrix moment and variance analysis from Section 2.3
(ll. 363–376) of Christopher W. Curtis and David M. Bortz, *Weak-form Extended Dynamic Mode
Decomposition* (`arXiv:2607.25950v1`):

1. **Additive decomposition of the stochastic WEDMD matrices (l. 363)**: splits the real
   continuous-time matrices $\mathbf{G}(\omega)$ and $\mathbf{D}(\omega)$ for the linear SDE
   $d\mathbf{y} = \mathbf{A}\mathbf{y}\,dt + \mathbf{C}\,d\mathbf{W}_t$ into their deterministic
   ODE parts plus zero-mean fluctuation integrals.
2. **Expectation, covariance, and variance formulas on $[0, t_f]^2$**: proves joint `(t, ω)`
   integrability via a uniform second-moment bound on $[0, t_f]$, applies Fubini's theorem to show
   $\mathbb{E}[\mathbf{G}_{kn}] = \mathbf{G}^{\mathrm{det}}_{kn}$ and
   $\mathbb{E}[\mathbf{D}_{kn}] = \mathbf{D}^{\mathrm{det}}_{kn}$, and establishes exact
   cross-covariances and variances for arbitrary continuous / $C^1$ test functions.
3. **Rescaled $[-1, 1]^2$ variance formulas and row-sum trace identities (ll. 367, 375)**: proves
   the exact rescaled formulas for polynomial bump test functions $\psi_k(t) =
   \tilde{\psi}_p(2(t - c_k)/r)$, together with the row-summed trace identities
   $\sum_{n=1}^d \mathrm{Var}(\mathbf{G}_{kn})$ and $\sum_{n=1}^d \mathrm{Var}(\mathbf{D}_{kn})$.

The full-rank Wiener-space counterexamples refuting the printed formulas on `main.tex` ll. 367 and
375 and the Section 3.1 discrete additive Gaussian noise variances live in
`Papers.arxiv_2607_25950.StochasticNoiseAnalysis`.

## Main declarations

- `wedmdGramMatrix_sdeLinearFlow_eq_add`, `wedmdDerivMatrix_sdeLinearFlow_eq_add`.
- `integral_wedmdGramMatrix_sdeLinearFlow`, `integral_wedmdDerivMatrix_sdeLinearFlow`.
- `covariance_wedmdGramMatrix_sdeLinearFlow`, `variance_wedmdGramMatrix_sdeLinearFlow`,
  `covariance_wedmdDerivMatrix_sdeLinearFlow`, `variance_wedmdDerivMatrix_sdeLinearFlow`.
- `variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
  `sum_variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
  `variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`,
  `sum_variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.25950v1`):
- Section 2.3, additive decomposition of $\mathbf{G}$ (l. 363):
  `wedmdGramMatrix_sdeLinearFlow_eq_add`, `wedmdDerivMatrix_sdeLinearFlow_eq_add`.
- Section 2.3, rescaled variance formulas for $\mathbf{G}_{kn}$ and $\mathbf{D}_{kn}$
  (ll. 367, 375): `variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
  `variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`,
  `sum_variance_wedmdGramMatrix_testFunc_sdeLinearFlow`,
  `sum_variance_wedmdDerivMatrix_testFunc_sdeLinearFlow`.

## Formalization Notes

- In `arXiv:2607.25950v1`, Section 2.3 (p. 7, l. 367), the displayed formula for
  $\mathrm{Var}(\mathbf{G}_{kn})$ has four discrepancies: (i) the factor is $r^2/4$ rather than
  $r^2$, (ii) the integration domain is $[-1, 1]^2$ rather than $[0, 1]^2$, (iii) both time
  arguments use the row center $c_k$ rather than $c_k$ and $c_n$, and (iv) for a single matrix
  entry $\mathbf{G}_{kn}$, the integrand uses the $(n, n)$ entry covariance
  $\mathbb{E}[\tilde{y}_n(t_1)\tilde{y}_n(t_2)]$ rather than the trace
  $\mathbb{E}[\tilde{\mathbf{y}}(t_1)^T \tilde{\mathbf{y}}(t_2)]$ (which equals the row-summed
  variance $\sum_{n=1}^d \mathrm{Var}(\mathbf{G}_{kn})$).
- In `arXiv:2607.25950v1`, Section 2.3 (p. 7, l. 375), the displayed formula for
  $\mathrm{Var}(\mathbf{D}_{kn})$ has the analogous discrepancies (iii) and (iv): both time
  arguments use $c_k$, and the single-entry integrand is
  $\mathbb{E}[\tilde{y}_n(t_1)\tilde{y}_n(t_2)]$ while the trace integrand yields
  $\sum_{n=1}^d \mathrm{Var}(\mathbf{D}_{kn})$.
  Counterexamples refuting both printed formulas are proved in
  `Papers.arxiv_2607_25950.StochasticNoiseAnalysis`.
-/

public section

namespace Papers.arxiv_2607_25950

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Additive Decomposition of Stochastic WEDMD Matrices -/

section AdditiveDecomposition

/-- **Additive decomposition of the stochastic WEDMD Gram matrix (`main.tex` Eq. l. 363)**:
$\mathbf{G}(\omega) = \mathbf{G}^{\mathrm{det}} + \mathbf{G}^{\mathrm{fluct}}(\omega)$ for
canonical coordinate observables on the linear SDE flow. -/
theorem wedmdGramMatrix_sdeLinearFlow_eq_add {d m : ℕ} {κ Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) {tf : ℝ} (htf : 0 ≤ tf)
    {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContinuousOn (ψ k) (Icc 0 tf)) (ω : Ω) :
    wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) =
      wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) +
        wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFluct A C W x t ω) := by
  ext k n
  simp only [Matrix.add_apply, wedmdGramMatrix_apply_real, canonicalCoordDict_real_apply]
  have hdet_cont : ContinuousOn (fun t ↦ ψ k t * linearSystemFlow A t x n) (Icc 0 tf) :=
    (hψ k).mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) n).comp
      (continuous_linearSystemFlow A x)).continuousOn
  have hfluct_cont : ContinuousOn (fun t ↦ ψ k t * sdeLinearFluct A C W x t ω n) (Icc 0 tf) :=
    (hψ k).mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) n).comp
      (continuous_sdeLinearFluct A C hW_cont x ω)).continuousOn
  rw [← intervalIntegral.integral_add (hdet_cont.intervalIntegrable_of_Icc htf)
    (hfluct_cont.intervalIntegrable_of_Icc htf)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsplit : sdeLinearFlow A C W x t ω n =
      linearSystemFlow A t x n + sdeLinearFluct A C W x t ω n := by
    simp [sdeLinearFluct_apply]
  rw [hsplit, mul_add]

/-- **Additive decomposition of the stochastic WEDMD derivative matrix**:
$\mathbf{D}(\omega) = \mathbf{D}^{\mathrm{det}} + \mathbf{D}^{\mathrm{fluct}}(\omega)$ for
canonical coordinate observables on the linear SDE flow. -/
theorem wedmdDerivMatrix_sdeLinearFlow_eq_add {d m : ℕ} {κ Ω : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin m) ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)} (hW_cont : ∀ ω, Continuous (fun s ↦ W s ω))
    (x : EuclideanSpace ℝ (Fin d)) {tf : ℝ} (htf : 0 ≤ tf)
    {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ 1 (ψ k)) (ω : Ω) :
    wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) =
      wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) +
        wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFluct A C W x t ω) := by
  ext k n
  simp only [Matrix.add_apply, wedmdDerivMatrix_apply_real, canonicalCoordDict_real_apply]
  have hdet_cont : ContinuousOn (fun t ↦ deriv (ψ k) t * linearSystemFlow A t x n) (Icc 0 tf) :=
    (hψ k).continuous_deriv_one.continuousOn.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) n).comp
        (continuous_linearSystemFlow A x)).continuousOn
  have hfluct_cont :
      ContinuousOn (fun t ↦ deriv (ψ k) t * sdeLinearFluct A C W x t ω n) (Icc 0 tf) :=
    (hψ k).continuous_deriv_one.continuousOn.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) n).comp
        (continuous_sdeLinearFluct A C hW_cont x ω)).continuousOn
  rw [← intervalIntegral.integral_add (hdet_cont.intervalIntegrable_of_Icc htf)
    (hfluct_cont.intervalIntegrable_of_Icc htf)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsplit : sdeLinearFlow A C W x t ω n =
      linearSystemFlow A t x n + sdeLinearFluct A C W x t ω n := by
    simp [sdeLinearFluct_apply]
  rw [hsplit, mul_add]

end AdditiveDecomposition

/-! ### 2. Joint Integrability, Expectation, Covariance, and Variance via Fubini -/

section FubiniMoments

private lemma continuous_sdeCovIntegrand {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i j : Fin d) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦
      (NormedSpace.exp ((p.1 - p.2.2) • A) * C * Cᵀ *
        NormedSpace.exp ((p.2.1 - p.2.2) • Aᵀ)) i j) := by
  have hexp_entry : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d),
      Continuous (fun s : ℝ ↦ (NormedSpace.exp (s • B)) a b) := fun B a b ↦ by
    let eb : EuclideanSpace ℝ (Fin d) := toLp 2 (Pi.single b (1 : ℝ))
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp
      (continuous_linearSystemFlow B eb)
    have hfun : ((fun f : EuclideanSpace ℝ (Fin d) ↦ f.ofLp a) ∘
        fun s : ℝ ↦ linearSystemFlow B s eb) =
        fun s : ℝ ↦ (NormedSpace.exp (s • B)) a b := by
      ext s; simp [eb, linearSystemFlow_apply, Matrix.mulVec, dotProduct]
    rwa [hfun] at hc
  have hexp_mat : ∀ (B : Matrix (Fin d) (Fin d) ℝ),
      Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) := fun B ↦
    continuous_pi fun a ↦ continuous_pi fun b ↦ hexp_entry B a b
  have hmul : ∀ {l r q : ℕ} {M : ℝ × ℝ × ℝ → Matrix (Fin l) (Fin r) ℝ}
      {N : ℝ × ℝ × ℝ → Matrix (Fin r) (Fin q) ℝ},
      Continuous M → Continuous N → Continuous (fun p ↦ M p * N p) :=
    fun {l r q M N} hM hN ↦
      continuous_pi fun a ↦ continuous_pi fun b ↦ by
        have hs : Continuous (fun p ↦ ∑ c : Fin r, M p a c * N p c b) :=
          continuous_finsetSum Finset.univ fun c _ ↦
            (hM.matrix_elem a c).mul (hN.matrix_elem c b)
        simpa only [Matrix.mul_apply] using hs
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ NormedSpace.exp ((p.1 - p.2.2) • A)) :=
    (hexp_mat A).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ NormedSpace.exp ((p.2.1 - p.2.2) • Aᵀ)) :=
    (hexp_mat Aᵀ).comp ((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd))
  exact (hmul (hmul (hmul h1 continuous_const) continuous_const) h2).matrix_elem i j

private lemma sdeLinearFluct_coord_second_moment_bound {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) (i : Fin d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 tf,
      ∫ ω, (sdeLinearFluct A C W x t ω i) ^ 2 ∂P ≤ M := by
  let f : ℝ × ℝ × ℝ → ℝ := fun p ↦
    |(NormedSpace.exp ((p.1 - p.2.2) • A) * C * Cᵀ *
      NormedSpace.exp ((p.2.1 - p.2.2) • Aᵀ)) i i|
  have hf_cont : Continuous f := (continuous_sdeCovIntegrand A C i i).abs
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 tf ×ˢ (Icc 0 tf ×ˢ Icc 0 tf)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max 0 B * tf, mul_nonneg (le_max_left 0 B) htf, fun t ht ↦ ?_⟩
  have hsq : (fun ω ↦ (sdeLinearFluct A C W x t ω i) ^ 2) =
      fun ω ↦ sdeLinearFluct A C W x t ω i * sdeLinearFluct A C W x t ω i :=
    funext fun _ ↦ sq _
  rw [hsq, integral_sdeLinearFluct_coord_mul hW A C x ht.1 ht.1 i i, min_self]
  have hbd : ∀ s ∈ uIoc (0 : ℝ) t,
      ‖(NormedSpace.exp ((t - s) • A) * C * Cᵀ * NormedSpace.exp ((t - s) • Aᵀ)) i i‖ ≤
        max 0 B := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have hmem : (t, (t, s)) ∈ K := ⟨ht, ht, hs.1.le, hs.2.trans ht.2⟩
    have h1 := hB (t, (t, s)) hmem
    simpa only [f, Real.norm_eq_abs, abs_abs] using h1.trans (le_max_right 0 B)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hle1 : (∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • A) * C * Cᵀ * NormedSpace.exp ((t - s) • Aᵀ)) i i) ≤
      max 0 B * |t - 0| :=
    (le_abs_self _).trans hnorm
  rw [sub_zero, abs_of_nonneg ht.1] at hle1
  exact hle1.trans (mul_le_mul_of_nonneg_left ht.2 (le_max_left 0 B))

private lemma integrable_uncurry_weight_mul_fluct {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 tf)) (i : Fin d) :
    Integrable (Function.uncurry fun t ω ↦ φ t * sdeLinearFluct A C W x t ω i)
      ((volume.restrict (uIoc 0 tf)).prod P) := by
  have := hW.isProbabilityMeasure
  let μ0 : Measure ℝ := volume.restrict (uIoc 0 tf)
  have hfin : IsFiniteMeasure μ0 := by dsimp [μ0]; rw [uIoc_of_le htf]; infer_instance
  let F : ℝ × Ω → ℝ := fun p ↦ φ p.1 * sdeLinearFluct A C W x (max 0 p.1) p.2 i
  have hfst : ∀ᵐ t ∂μ0, t ∈ Ioc 0 tf := by
    dsimp [μ0]; rw [uIoc_of_le htf]; exact ae_restrict_mem measurableSet_Ioc
  have hF_eq : Function.uncurry (fun t ω ↦ φ t * sdeLinearFluct A C W x t ω i) =ᵐ[
      μ0.prod P] F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfst] with p hp
    simp only [Function.uncurry, F, max_eq_right hp.1.le]
  have hφ_aem : AEStronglyMeasurable (fun p : ℝ × Ω ↦ φ p.1) (μ0.prod P) := by
    have hφ_m : AEStronglyMeasurable φ μ0 := by
      dsimp [μ0]; rw [uIoc_of_le htf]
      exact (hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hφ_m.comp_fst
  have hfluct_m : Measurable (fun p : ℝ × Ω ↦ sdeLinearFluct A C W x (max 0 p.1) p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      (measurable_uncurry_sdeLinearFluct_nonneg hW A C x)
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun t ω ↦ φ t * sdeLinearFluct A C W x t ω i) (μ0.prod P) :=
    (hφ_aem.mul hfluct_m.aestronglyMeasurable).congr hF_eq.symm
  rw [integrable_prod_iff hmeas]
  obtain ⟨M, _, hM⟩ := sdeLinearFluct_coord_second_moment_bound hW A C x htf i
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine ⟨?_, ?_⟩
  · filter_upwards [hfst] with t ht
    exact ((memLp_sdeLinearFluct_coord hW A C x ht.1.le i).integrable one_le_two).const_mul (φ t)
  · have hnorm_meas : AEStronglyMeasurable
        (fun t ↦ ∫ ω, ‖φ t * sdeLinearFluct A C W x t ω i‖ ∂P) μ0 :=
      hmeas.norm.integral_prod_right'
    have hbd : ∀ᵐ t ∂μ0,
        ‖∫ ω, ‖φ t * sdeLinearFluct A C W x t ω i‖ ∂P‖ ≤ max 0 Bφ * (M + 1) := by
      filter_upwards [hfst] with t ht
      have ht_Icc : t ∈ Icc 0 tf := Ioc_subset_Icc_self ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_abs : Integrable (fun ω ↦ |sdeLinearFluct A C W x t ω i|) P :=
        ((memLp_sdeLinearFluct_coord hW A C x ht.1.le i).integrable one_le_two).abs
      have hint_sq : Integrable (fun ω ↦ (sdeLinearFluct A C W x t ω i) ^ 2 + 1) P :=
        ((memLp_sdeLinearFluct_coord hW A C x ht.1.le i).integrable_sq).add (integrable_const 1)
      have hle_sq : ∫ ω, |sdeLinearFluct A C W x t ω i| ∂P ≤ M + 1 := by
        have h1 : ∫ ω, |sdeLinearFluct A C W x t ω i| ∂P ≤
            ∫ ω, ((sdeLinearFluct A C W x t ω i) ^ 2 + 1) ∂P :=
          integral_mono hint_abs hint_sq fun ω ↦ by
            nlinarith [sq_nonneg (|sdeLinearFluct A C W x t ω i| - 1),
              sq_abs (sdeLinearFluct A C W x t ω i)]
        rw [integral_add ((memLp_sdeLinearFluct_coord hW A C x ht.1.le i).integrable_sq)
          (integrable_const 1), integral_const, probReal_univ, one_smul] at h1
        exact h1.trans (by linarith [hM t ht_Icc])
      have hfactor : ∫ ω, ‖φ t * sdeLinearFluct A C W x t ω i‖ ∂P =
          |φ t| * ∫ ω, |sdeLinearFluct A C W x t ω i| ∂P := by
        simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
      rw [hfactor]
      have hφ_bd : |φ t| ≤ max 0 Bφ := by
        simpa only [Real.norm_eq_abs] using (hBφ t ht_Icc).trans (le_max_right 0 Bφ)
      exact mul_le_mul hφ_bd hle_sq (integral_nonneg fun _ ↦ abs_nonneg _) (le_max_left 0 Bφ)
    exact (integrable_const (μ := μ0) (max 0 Bφ * (M + 1))).mono' hnorm_meas hbd

private lemma integral_abs_mul_fluct_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {t₁ t₂ M₁ M₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (i j : Fin d)
    (hM1 : ∫ ω, (sdeLinearFluct A C W x t₁ ω i) ^ 2 ∂P ≤ M₁)
    (hM2 : ∫ ω, (sdeLinearFluct A C W x t₂ ω j) ^ 2 ∂P ≤ M₂) :
    ∫ ω, |sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j| ∂P ≤ (M₁ + M₂) / 2 := by
  have hint_abs : Integrable (fun ω ↦
      |sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j|) P :=
    ((memLp_sdeLinearFluct_coord hW A C x ht₁ i).integrable_mul
      (memLp_sdeLinearFluct_coord hW A C x ht₂ j)).abs
  have hint_amgm : Integrable (fun ω ↦
      ((sdeLinearFluct A C W x t₁ ω i) ^ 2 + (sdeLinearFluct A C W x t₂ ω j) ^ 2) / 2) P :=
    (((memLp_sdeLinearFluct_coord hW A C x ht₁ i).integrable_sq).add
      ((memLp_sdeLinearFluct_coord hW A C x ht₂ j).integrable_sq)).div_const 2
  have h1 : ∫ ω, |sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j| ∂P ≤
      ∫ ω, ((sdeLinearFluct A C W x t₁ ω i) ^ 2 + (sdeLinearFluct A C W x t₂ ω j) ^ 2) / 2 ∂P :=
    integral_mono hint_abs hint_amgm fun ω ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|sdeLinearFluct A C W x t₁ ω i| - |sdeLinearFluct A C W x t₂ ω j|),
        sq_abs (sdeLinearFluct A C W x t₁ ω i), sq_abs (sdeLinearFluct A C W x t₂ ω j)]
  rw [integral_div, integral_add
    ((memLp_sdeLinearFluct_coord hW A C x ht₁ i).integrable_sq)
    ((memLp_sdeLinearFluct_coord hW A C x ht₂ j).integrable_sq)] at h1
  linarith

private lemma aestronglyMeasurable_uncurry_weight_prod_fluct {d m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 tf)) (hφ₂ : ContinuousOn φ₂ (Icc 0 tf)) (i j : Fin d) :
    AEStronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) ↦
      φ₁ p.1 * φ₂ p.2 * (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j))
      (((volume.restrict (uIoc 0 tf)).prod (volume.restrict (uIoc 0 tf))).prod P) := by
  have := hW.isProbabilityMeasure
  let μ0 : Measure ℝ := volume.restrict (uIoc 0 tf)
  have hfin0 : IsFiniteMeasure μ0 := by dsimp [μ0]; rw [uIoc_of_le htf]; infer_instance
  let μt : Measure (ℝ × ℝ) := μ0.prod μ0
  have hmem0 : ∀ᵐ t ∂μ0, t ∈ Ioc 0 tf := by
    dsimp [μ0]; rw [uIoc_of_le htf]; exact ae_restrict_mem measurableSet_Ioc
  have hmem_t : ∀ᵐ p : ℝ × ℝ ∂μt, p.1 ∈ Ioc 0 tf ∧ p.2 ∈ Ioc 0 tf :=
    (Measure.quasiMeasurePreserving_fst.ae hmem0).and
      (Measure.quasiMeasurePreserving_snd.ae hmem0)
  let Φ : (ℝ × ℝ) × Ω → ℝ := fun q ↦ φ₁ q.1.1 * φ₂ q.1.2
  let Ψ : (ℝ × ℝ) × Ω → ℝ := fun q ↦
    sdeLinearFluct A C W x (max 0 q.1.1) q.2 i * sdeLinearFluct A C W x (max 0 q.1.2) q.2 j
  have hF_eq : (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) ↦
      φ₁ p.1 * φ₂ p.2 * (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j)) =ᵐ[
      μt.prod P] fun q ↦ Φ q * Ψ q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem_t] with q hq
    simp only [Function.uncurry, Φ, Ψ, max_eq_right hq.1.1.le, max_eq_right hq.2.1.le]
  have hφ1_m : AEStronglyMeasurable φ₁ μ0 := by
    dsimp [μ0]; rw [uIoc_of_le htf]
    exact (hφ₁.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hφ2_m : AEStronglyMeasurable φ₂ μ0 := by
    dsimp [μ0]; rw [uIoc_of_le htf]
    exact (hφ₂.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hΦ_m : AEStronglyMeasurable Φ (μt.prod P) := by
    change AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2) q.1)
      (μt.prod P)
    exact (hφ1_m.comp_fst.mul hφ2_m.comp_snd).comp_fst
  have hΨ_m : Measurable Ψ := by
    have hbase : ∀ k : Fin d,
        Measurable (fun p : ℝ × Ω ↦ sdeLinearFluct A C W x (max 0 p.1) p.2 k) := fun k ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp
        (measurable_uncurry_sdeLinearFluct_nonneg hW A C x)
    have hcomp1 : ∀ {G : ℝ → Ω → ℝ}, Measurable (fun p : ℝ × Ω ↦ G p.1 p.2) →
        Measurable (fun q : (ℝ × ℝ) × Ω ↦ G q.1.1 q.2) := fun hG ↦
      hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hcomp2 : ∀ {G : ℝ → Ω → ℝ}, Measurable (fun p : ℝ × Ω ↦ G p.1 p.2) →
        Measurable (fun q : (ℝ × ℝ) × Ω ↦ G q.1.2 q.2) := fun hG ↦
      hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hcomp1 (G := fun t ω ↦ sdeLinearFluct A C W x (max 0 t) ω i) (hbase i)).mul
      (hcomp2 (G := fun t ω ↦ sdeLinearFluct A C W x (max 0 t) ω j) (hbase j))
  exact (hΦ_m.mul hΨ_m.aestronglyMeasurable).congr hF_eq.symm

private lemma integrable_uncurry_weight_prod_fluct {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 tf)) (hφ₂ : ContinuousOn φ₂ (Icc 0 tf)) (i j : Fin d) :
    Integrable (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) ↦
      φ₁ p.1 * φ₂ p.2 * (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j))
      (((volume.restrict (uIoc 0 tf)).prod (volume.restrict (uIoc 0 tf))).prod P) := by
  have := hW.isProbabilityMeasure
  let μ0 : Measure ℝ := volume.restrict (uIoc 0 tf)
  have hfin0 : IsFiniteMeasure μ0 := by dsimp [μ0]; rw [uIoc_of_le htf]; infer_instance
  let μt : Measure (ℝ × ℝ) := μ0.prod μ0
  have hmem0 : ∀ᵐ t ∂μ0, t ∈ Ioc 0 tf := by
    dsimp [μ0]; rw [uIoc_of_le htf]; exact ae_restrict_mem measurableSet_Ioc
  have hmem_t : ∀ᵐ p : ℝ × ℝ ∂μt, p.1 ∈ Ioc 0 tf ∧ p.2 ∈ Ioc 0 tf :=
    (Measure.quasiMeasurePreserving_fst.ae hmem0).and
      (Measure.quasiMeasurePreserving_snd.ae hmem0)
  have hmeas := aestronglyMeasurable_uncurry_weight_prod_fluct hW A C x htf hφ₁ hφ₂ i j
  rw [integrable_prod_iff hmeas]
  obtain ⟨M₁, _, hM1⟩ := sdeLinearFluct_coord_second_moment_bound hW A C x htf i
  obtain ⟨M₂, _, hM2⟩ := sdeLinearFluct_coord_second_moment_bound hW A C x htf j
  obtain ⟨B₁, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₁
  obtain ⟨B₂, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ₂
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem_t] with p hp
    exact ((memLp_sdeLinearFluct_coord hW A C x hp.1.1.le i).integrable_mul
      (memLp_sdeLinearFluct_coord hW A C x hp.2.1.le j)).const_mul (φ₁ p.1 * φ₂ p.2)
  · have hnorm_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        ∫ ω, ‖φ₁ p.1 * φ₂ p.2 *
          (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j)‖ ∂P) μt :=
      hmeas.norm.integral_prod_right'
    have hbd : ∀ᵐ p : ℝ × ℝ ∂μt,
        ‖∫ ω, ‖φ₁ p.1 * φ₂ p.2 *
          (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j)‖ ∂P‖ ≤
          max 0 B₁ * max 0 B₂ * ((M₁ + M₂) / 2) := by
      filter_upwards [hmem_t] with p hp
      have hp1 : p.1 ∈ Icc 0 tf := Ioc_subset_Icc_self hp.1
      have hp2 : p.2 ∈ Icc 0 tf := Ioc_subset_Icc_self hp.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hfactor : ∫ ω, ‖φ₁ p.1 * φ₂ p.2 *
          (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j)‖ ∂P =
          |φ₁ p.1| * |φ₂ p.2| *
            ∫ ω, |sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j| ∂P := by
        simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
      rw [hfactor]
      have h1 : |φ₁ p.1| ≤ max 0 B₁ := by
        simpa only [Real.norm_eq_abs] using (hB1 p.1 hp1).trans (le_max_right 0 B₁)
      have h2 : |φ₂ p.2| ≤ max 0 B₂ := by
        simpa only [Real.norm_eq_abs] using (hB2 p.2 hp2).trans (le_max_right 0 B₂)
      have hle_prod := integral_abs_mul_fluct_le hW A C x hp.1.1.le hp.2.1.le i j
        (hM1 p.1 hp1) (hM2 p.2 hp2)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_max_left 0 B₁)) hle_prod
        (integral_nonneg fun _ ↦ abs_nonneg _) (mul_nonneg (le_max_left 0 B₁) (le_max_left 0 B₂))
    exact (integrable_const (μ := μt) (max 0 B₁ * max 0 B₂ * ((M₁ + M₂) / 2))).mono'
      hnorm_meas hbd

private lemma memLp_integral_weight_fluct {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 tf)) (i : Fin d) :
    MemLp (fun ω ↦ ∫ t in (0 : ℝ)..tf, φ t * sdeLinearFluct A C W x t ω i) 2 P := by
  have := hW.isProbabilityMeasure
  let μ0 : Measure ℝ := volume.restrict (uIoc 0 tf)
  have hint1 := integrable_uncurry_weight_mul_fluct hW A C x htf hφ i
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ∫ t in (0 : ℝ)..tf, φ t * sdeLinearFluct A C W x t ω i) P := by
    have hswap : AEStronglyMeasurable
        (fun ω ↦ ∫ t, φ t * sdeLinearFluct A C W x t ω i ∂μ0) P :=
      hint1.aestronglyMeasurable.prod_swap.integral_prod_right'
    have hfun : (fun ω ↦ ∫ t, φ t * sdeLinearFluct A C W x t ω i ∂μ0) =
        fun ω ↦ ∫ t in (0 : ℝ)..tf, φ t * sdeLinearFluct A C W x t ω i := by
      ext ω
      dsimp [μ0]
      rw [uIoc_of_le htf, ← intervalIntegral.integral_of_le htf]
    rwa [hfun] at hswap
  have hint2 := integrable_uncurry_weight_prod_fluct hW A C x htf hφ hφ i i
  have hsq_int : Integrable (fun ω ↦
      (∫ t in (0 : ℝ)..tf, φ t * sdeLinearFluct A C W x t ω i) ^ 2) P := by
    have hprod_int : Integrable (fun ω ↦
        ∫ p : ℝ × ℝ, φ p.1 * φ p.2 *
          (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω i) ∂(μ0.prod μ0)) P :=
      hint2.swap.integral_prod_left
    refine hprod_int.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hprod_eq : (∫ p : ℝ × ℝ, φ p.1 * φ p.2 *
        (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω i) ∂(μ0.prod μ0)) =
        ∫ p : ℝ × ℝ, (φ p.1 * sdeLinearFluct A C W x p.1 ω i) *
          (φ p.2 * sdeLinearFluct A C W x p.2 ω i) ∂(μ0.prod μ0) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    rw [hprod_eq, integral_prod_mul (μ := μ0) (ν := μ0)
      (f := fun t ↦ φ t * sdeLinearFluct A C W x t ω i)
      (g := fun t ↦ φ t * sdeLinearFluct A C W x t ω i), ← sq]
    dsimp [μ0]
    rw [uIoc_of_le htf, ← intervalIntegral.integral_of_le htf]
  exact (memLp_two_iff_integrable_sq hmeas).mpr hsq_int

private lemma integral_weight_fluct_eq_zero {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 tf)) (i : Fin d) :
    ∫ ω, (∫ t in (0 : ℝ)..tf, φ t * sdeLinearFluct A C W x t ω i) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  rw [← intervalIntegral_integral_swap (integrable_uncurry_weight_mul_fluct hW A C x htf hφ i)]
  have hcongr : EqOn (fun t ↦ ∫ ω, φ t * sdeLinearFluct A C W x t ω i ∂P) (fun _ ↦ 0)
      (uIcc 0 tf) := by
    intro t ht
    rw [uIcc_of_le htf] at ht
    dsimp only
    rw [integral_const_mul, integral_sdeLinearFluct_coord_eq_zero hW A C x ht.1 i, mul_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

private lemma integral_weight_fluct_mul_eq {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContinuousOn φ₁ (Icc 0 tf)) (hφ₂ : ContinuousOn φ₂ (Icc 0 tf)) (i j : Fin d) :
    ∫ ω, (∫ t₁ in (0 : ℝ)..tf, φ₁ t₁ * sdeLinearFluct A C W x t₁ ω i) *
        (∫ t₂ in (0 : ℝ)..tf, φ₂ t₂ * sdeLinearFluct A C W x t₂ ω j) ∂P =
      ∫ t₁ in (0 : ℝ)..tf, ∫ t₂ in (0 : ℝ)..tf,
        φ₁ t₁ * φ₂ t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j ∂P := by
  have := hW.isProbabilityMeasure
  let μ0 : Measure ℝ := volume.restrict (uIoc 0 tf)
  have hint_prod := integrable_uncurry_weight_prod_fluct hW A C x htf hφ₁ hφ₂ i j
  have hrewrite : ∀ ω : Ω,
      (∫ t₁ in (0 : ℝ)..tf, φ₁ t₁ * sdeLinearFluct A C W x t₁ ω i) *
        (∫ t₂ in (0 : ℝ)..tf, φ₂ t₂ * sdeLinearFluct A C W x t₂ ω j) =
        ∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 *
          (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j) ∂(μ0.prod μ0) := by
    intro ω
    have hprod_eq : (∫ p : ℝ × ℝ, φ₁ p.1 * φ₂ p.2 *
        (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j) ∂(μ0.prod μ0)) =
        ∫ p : ℝ × ℝ, (φ₁ p.1 * sdeLinearFluct A C W x p.1 ω i) *
          (φ₂ p.2 * sdeLinearFluct A C W x p.2 ω j) ∂(μ0.prod μ0) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    rw [hprod_eq, integral_prod_mul (μ := μ0) (ν := μ0)
      (f := fun t₁ ↦ φ₁ t₁ * sdeLinearFluct A C W x t₁ ω i)
      (g := fun t₂ ↦ φ₂ t₂ * sdeLinearFluct A C W x t₂ ω j)]
    dsimp [μ0]
    rw [uIoc_of_le htf, ← intervalIntegral.integral_of_le htf,
      ← intervalIntegral.integral_of_le htf]
  simp_rw [hrewrite]
  rw [← integral_integral_swap hint_prod]
  have hint_p : Integrable (fun p : ℝ × ℝ ↦ ∫ ω, φ₁ p.1 * φ₂ p.2 *
      (sdeLinearFluct A C W x p.1 ω i * sdeLinearFluct A C W x p.2 ω j) ∂P) (μ0.prod μ0) :=
    hint_prod.integral_prod_left
  rw [integral_prod _ hint_p]
  simp_rw [integral_const_mul]
  dsimp [μ0]
  rw [uIoc_of_le htf, ← intervalIntegral.integral_of_le htf]
  refine intervalIntegral.integral_congr fun t₁ _ ↦ ?_
  rw [← intervalIntegral.integral_of_le htf]

/-- **Unbiased expectation of `wedmdGramMatrix`** for the linear additive-noise SDE:
$\mathbb{E}[\mathbf{G}_{kn}] = \mathbf{G}^{\mathrm{det}}_{kn}$. -/
theorem integral_wedmdGramMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContinuousOn (ψ k) (Icc 0 tf))
    (k : κ) (n : Fin d) :
    ∫ ω, wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) k n ∂P =
      wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n := by
  have := hW.isProbabilityMeasure
  have hsplit : ∀ ω, wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n =
      wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n +
        ∫ t in (0 : ℝ)..tf, ψ k t * sdeLinearFluct A C W x t ω n := fun ω ↦ by
    have h := congrFun (congrFun
      (wedmdGramMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k) n
    simpa only [Matrix.add_apply, wedmdGramMatrix_apply_real, canonicalCoordDict_real_apply] using h
  simp_rw [hsplit]
  rw [integral_add (integrable_const _)
    ((memLp_integral_weight_fluct hW A C x htf (hψ k) n).integrable one_le_two),
    integral_const, probReal_univ, one_smul,
    integral_weight_fluct_eq_zero hW A C x htf (hψ k) n, add_zero]

/-- **Unbiased expectation of `wedmdDerivMatrix`** for the linear additive-noise SDE:
$\mathbb{E}[\mathbf{D}_{kn}] = \mathbf{D}^{\mathrm{det}}_{kn}$. -/
theorem integral_wedmdDerivMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ 1 (ψ k))
    (k : κ) (n : Fin d) :
    ∫ ω, wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) k n ∂P =
      wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n := by
  have := hW.isProbabilityMeasure
  have hsplit : ∀ ω, wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n =
      wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n +
        ∫ t in (0 : ℝ)..tf, deriv (ψ k) t * sdeLinearFluct A C W x t ω n := fun ω ↦ by
    have h := congrFun (congrFun
      (wedmdDerivMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k) n
    simpa only [Matrix.add_apply, wedmdDerivMatrix_apply_real,
      canonicalCoordDict_real_apply] using h
  simp_rw [hsplit]
  rw [integral_add (integrable_const _)
    ((memLp_integral_weight_fluct hW A C x htf
      (hψ k).continuous_deriv_one.continuousOn n).integrable one_le_two),
    integral_const, probReal_univ, one_smul,
    integral_weight_fluct_eq_zero hW A C x htf (hψ k).continuous_deriv_one.continuousOn n, add_zero]

/-- **Exact cross-covariance of entries of `wedmdGramMatrix`** for the linear SDE:
$\mathrm{Cov}(\mathbf{G}_{k_1 n_1}, \mathbf{G}_{k_2 n_2}) =
\int_0^{t_f}\!\int_0^{t_f} \psi_{k_1}(t_1)\psi_{k_2}(t_2)\,
\mathbb{E}[\tilde{y}_{n_1}(t_1)\tilde{y}_{n_2}(t_2)]\,dt_2\,dt_1$. -/
theorem covariance_wedmdGramMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContinuousOn (ψ k) (Icc 0 tf))
    (k₁ k₂ : κ) (n₁ n₂ : Fin d) :
    cov[fun ω ↦ wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k₁ n₁,
      fun ω ↦ wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k₂ n₂; P] =
      ∫ t₁ in (0 : ℝ)..tf, ∫ t₂ in (0 : ℝ)..tf,
        ψ k₁ t₁ * ψ k₂ t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n₁ * sdeLinearFluct A C W x t₂ ω n₂ ∂P := by
  have := hW.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..tf, ψ k₁ t * sdeLinearFluct A C W x t ω n₁
  let X₂ : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..tf, ψ k₂ t * sdeLinearFluct A C W x t ω n₂
  have h1 : ∀ ω, wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k₁ n₁ -
      ∫ ω', wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω') k₁ n₁ ∂P = X₁ ω := fun ω ↦ by
    rw [integral_wedmdGramMatrix_sdeLinearFlow hW A C x htf hψ k₁ n₁]
    have h := congrFun (congrFun
      (wedmdGramMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k₁) n₁
    rw [h, Matrix.add_apply, add_sub_cancel_left]
    simp only [wedmdGramMatrix_apply_real, canonicalCoordDict_real_apply, X₁]
  have h2 : ∀ ω, wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k₂ n₂ -
      ∫ ω', wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω') k₂ n₂ ∂P = X₂ ω := fun ω ↦ by
    rw [integral_wedmdGramMatrix_sdeLinearFlow hW A C x htf hψ k₂ n₂]
    have h := congrFun (congrFun
      (wedmdGramMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k₂) n₂
    rw [h, Matrix.add_apply, add_sub_cancel_left]
    simp only [wedmdGramMatrix_apply_real, canonicalCoordDict_real_apply, X₂]
  simp only [covariance, h1, h2]
  exact integral_weight_fluct_mul_eq hW A C x htf (hψ k₁) (hψ k₂) n₁ n₂

/-- **Exact variance of `wedmdGramMatrix` entry $(k, n)$** on $[0, t_f]^2$. -/
theorem variance_wedmdGramMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContinuousOn (ψ k) (Icc 0 tf))
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k n; P] =
      ∫ t₁ in (0 : ℝ)..tf, ∫ t₂ in (0 : ℝ)..tf,
        ψ k t₁ * ψ k t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P := by
  have := hW.isProbabilityMeasure
  have hsplit : (fun ω ↦ wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n) = fun ω ↦
      wedmdGramMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n +
        ∫ t in (0 : ℝ)..tf, ψ k t * sdeLinearFluct A C W x t ω n := funext fun ω ↦ by
    have h := congrFun (congrFun
      (wedmdGramMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k) n
    simpa only [Matrix.add_apply, wedmdGramMatrix_apply_real, canonicalCoordDict_real_apply] using h
  have hmem : MemLp (fun ω ↦ wedmdGramMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n) 2 P := by
    rw [hsplit]
    exact (memLp_const _).add (memLp_integral_weight_fluct hW A C x htf (hψ k) n)
  rw [← covariance_self hmem.aemeasurable]
  exact covariance_wedmdGramMatrix_sdeLinearFlow hW A C x htf hψ k k n n

/-- **Exact cross-covariance of entries of `wedmdDerivMatrix`** for the linear SDE:
$\mathrm{Cov}(\mathbf{D}_{k_1 n_1}, \mathbf{D}_{k_2 n_2}) =
\int_0^{t_f}\!\int_0^{t_f} \dot{\psi}_{k_1}(t_1)\dot{\psi}_{k_2}(t_2)\,
\mathbb{E}[\tilde{y}_{n_1}(t_1)\tilde{y}_{n_2}(t_2)]\,dt_2\,dt_1$. -/
theorem covariance_wedmdDerivMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ 1 (ψ k))
    (k₁ k₂ : κ) (n₁ n₂ : Fin d) :
    cov[fun ω ↦ wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k₁ n₁,
      fun ω ↦ wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k₂ n₂; P] =
      ∫ t₁ in (0 : ℝ)..tf, ∫ t₂ in (0 : ℝ)..tf,
        deriv (ψ k₁) t₁ * deriv (ψ k₂) t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n₁ * sdeLinearFluct A C W x t₂ ω n₂ ∂P := by
  have := hW.isProbabilityMeasure
  let X₁ : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..tf, deriv (ψ k₁) t * sdeLinearFluct A C W x t ω n₁
  let X₂ : Ω → ℝ := fun ω ↦ ∫ t in (0 : ℝ)..tf, deriv (ψ k₂) t * sdeLinearFluct A C W x t ω n₂
  have h1 : ∀ ω, wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k₁ n₁ -
      ∫ ω', wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω') k₁ n₁ ∂P = X₁ ω := fun ω ↦ by
    rw [integral_wedmdDerivMatrix_sdeLinearFlow hW A C x htf hψ k₁ n₁]
    have h := congrFun (congrFun
      (wedmdDerivMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k₁) n₁
    rw [h, Matrix.add_apply, add_sub_cancel_left]
    simp only [wedmdDerivMatrix_apply_real, canonicalCoordDict_real_apply, X₁]
  have h2 : ∀ ω, wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k₂ n₂ -
      ∫ ω', wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω') k₂ n₂ ∂P = X₂ ω := fun ω ↦ by
    rw [integral_wedmdDerivMatrix_sdeLinearFlow hW A C x htf hψ k₂ n₂]
    have h := congrFun (congrFun
      (wedmdDerivMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k₂) n₂
    rw [h, Matrix.add_apply, add_sub_cancel_left]
    simp only [wedmdDerivMatrix_apply_real, canonicalCoordDict_real_apply, X₂]
  simp only [covariance, h1, h2]
  exact integral_weight_fluct_mul_eq hW A C x htf (hψ k₁).continuous_deriv_one.continuousOn
    (hψ k₂).continuous_deriv_one.continuousOn n₁ n₂

/-- **Exact variance of `wedmdDerivMatrix` entry $(k, n)$** on $[0, t_f]^2$. -/
theorem variance_wedmdDerivMatrix_sdeLinearFlow {d m : ℕ} {κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {ψ : κ → ℝ → ℝ} (hψ : ∀ k, ContDiff ℝ 1 (ψ k))
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k n; P] =
      ∫ t₁ in (0 : ℝ)..tf, ∫ t₂ in (0 : ℝ)..tf,
        deriv (ψ k) t₁ * deriv (ψ k) t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P := by
  have := hW.isProbabilityMeasure
  have hsplit : (fun ω ↦ wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n) = fun ω ↦
      wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ) (fun t ↦ linearSystemFlow A t x) k n +
        ∫ t in (0 : ℝ)..tf, deriv (ψ k) t * sdeLinearFluct A C W x t ω n := funext fun ω ↦ by
    have h := congrFun (congrFun
      (wedmdDerivMatrix_sdeLinearFlow_eq_add A C hW.continuous_path x htf hψ ω) k) n
    simpa only [Matrix.add_apply, wedmdDerivMatrix_apply_real,
      canonicalCoordDict_real_apply] using h
  have hmem : MemLp (fun ω ↦ wedmdDerivMatrix tf ψ (canonicalCoordDict ℝ)
      (fun t ↦ sdeLinearFlow A C W x t ω) k n) 2 P := by
    rw [hsplit]
    exact (memLp_const _).add
      (memLp_integral_weight_fluct hW A C x htf (hψ k).continuous_deriv_one.continuousOn n)
  rw [← covariance_self hmem.aemeasurable]
  exact covariance_wedmdDerivMatrix_sdeLinearFlow hW A C x htf hψ k k n n

end FubiniMoments

/-! ### 3. Rescaled $[-1, 1]^2$ Variance Identities and Row-Sum Trace Formulas -/

section RescaledVariances

private lemma continuousOn_sdeCov_param_aux {tf : ℝ} (htf : 0 ≤ tf)
    {g : ℝ × ℝ → ℝ → ℝ} (hg_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ g q.1 q.2)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..min p.1 p.2, g p s) (Icc 0 tf ×ˢ Icc 0 tf) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Metric.continuous_iff.mpr fun p₀ ε hε ↦ ?_
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc 0 tf ×ˢ Icc 0 tf) ×ˢ Icc 0 tf
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  have hB' : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have htf' : 0 < tf + 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn) (ε / (2 * (tf + 1)))
    (by positivity)
  refine ⟨min δ₁ (ε / (2 * max 1 B)), lt_min hδ₁_pos (by positivity), fun p hp ↦ ?_⟩
  have hp_mem : (p : ℝ × ℝ) ∈ Icc 0 tf ×ˢ Icc 0 tf := p.2
  have hp0_mem : (p₀ : ℝ × ℝ) ∈ Icc 0 tf ×ˢ Icc 0 tf := p₀.2
  have hdist_coe : dist (p : ℝ × ℝ) (p₀ : ℝ × ℝ) < min δ₁ (ε / (2 * max 1 B)) := hp
  have hdist_lt1 : dist (p : ℝ × ℝ) (p₀ : ℝ × ℝ) < δ₁ := lt_of_lt_of_le hdist_coe (min_le_left _ _)
  have hdist_lt2 : dist (p : ℝ × ℝ) (p₀ : ℝ × ℝ) < ε / (2 * max 1 B) :=
    lt_of_lt_of_le hdist_coe (min_le_right _ _)
  let m₁ := min p.1.1 p.1.2
  let m₀ := min p₀.1.1 p₀.1.2
  have hm1_nonneg : 0 ≤ m₁ := le_min hp_mem.1.1 hp_mem.2.1
  have hm0_nonneg : 0 ≤ m₀ := le_min hp0_mem.1.1 hp0_mem.2.1
  have hm1_le : m₁ ≤ tf := (min_le_left _ _).trans hp_mem.1.2
  have hm0_le : m₀ ≤ tf := (min_le_left _ _).trans hp0_mem.1.2
  have hcont_p : Continuous (g p.1) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hcont_p0 : Continuous (g p₀.1) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hint_diff : (∫ s in (0 : ℝ)..m₁, g p.1 s) - (∫ s in (0 : ℝ)..m₀, g p₀.1 s) =
      (∫ s in (0 : ℝ)..m₀, (g p.1 s - g p₀.1 s)) + (∫ s in m₀..m₁, g p.1 s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_p.intervalIntegrable 0 m₀) (hcont_p.intervalIntegrable m₀ m₁),
      intervalIntegral.integral_sub (hcont_p.intervalIntegrable 0 m₀)
        (hcont_p0.intervalIntegrable 0 m₀)]
    ring
  change |(∫ s in (0 : ℝ)..m₁, g p.1 s) - (∫ s in (0 : ℝ)..m₀, g p₀.1 s)| < ε
  rw [hint_diff]
  have hpart1 : |∫ s in (0 : ℝ)..m₀, (g p.1 s - g p₀.1 s)| ≤
      (ε / (2 * (tf + 1))) * tf := by
    have hbd : ∀ s ∈ uIoc 0 m₀, ‖g p.1 s - g p₀.1 s‖ ≤ ε / (2 * (tf + 1)) := fun s hs ↦ by
      rw [uIoc_of_le hm0_nonneg] at hs
      have hs_Icc : s ∈ Icc 0 tf := ⟨hs.1.le, hs.2.trans hm0_le⟩
      have hdist_q : dist (p.1, s) (p₀.1, s) < δ₁ := by
        simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdist_lt1
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hδ₁ (p.1, s) ⟨hp_mem, hs_Icc⟩ (p₀.1, s) ⟨hp0_mem, hs_Icc⟩ hdist_q).le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm0_nonneg] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left hm0_le (by positivity))
  have hpart2 : |∫ s in m₀..m₁, g p.1 s| < ε / 2 := by
    have hbd : ∀ s ∈ uIoc m₀ m₁, ‖g p.1 s‖ ≤ max 1 B := fun s hs ↦ by
      have hmem := Ioc_subset_Icc_self hs
      have hs_Icc : s ∈ Icc 0 tf :=
        ⟨(le_min hm0_nonneg hm1_nonneg).trans hmem.1, hmem.2.trans (max_le hm0_le hm1_le)⟩
      exact (hB (p.1, s) ⟨hp_mem, hs_Icc⟩).trans (le_max_right 1 B)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at hn
    have hmin_diff : |m₁ - m₀| ≤ dist p.1 p₀.1 := by
      have h1 : |p.1.1 - p₀.1.1| ≤ dist p.1 p₀.1 := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
      have h2 : |p.1.2 - p₀.1.2| ≤ dist p.1 p₀.1 := by
        rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
      rw [abs_le] at h1 h2 ⊢
      have hlow : m₀ - dist p.1 p₀.1 ≤ m₁ :=
        le_min (by linarith [min_le_left p₀.1.1 p₀.1.2])
          (by linarith [min_le_right p₀.1.1 p₀.1.2])
      have hhigh : m₁ - dist p.1 p₀.1 ≤ m₀ :=
        le_min (by linarith [min_le_left p.1.1 p.1.2])
          (by linarith [min_le_right p.1.1 p.1.2])
      exact ⟨by linarith, by linarith⟩
    have hlt : max 1 B * |m₁ - m₀| < max 1 B * (ε / (2 * max 1 B)) :=
      mul_lt_mul_of_pos_left (hmin_diff.trans_lt hdist_lt2) hB'
    rw [show max 1 B * (ε / (2 * max 1 B)) = ε / 2 by field_simp] at hlt
    exact hn.trans_lt hlt
  have h1_lt : (ε / (2 * (tf + 1))) * tf < ε / 2 := by
    have hfrac : tf / (tf + 1) < 1 := (div_lt_one htf').mpr (by linarith)
    calc (ε / (2 * (tf + 1))) * tf = (ε / 2) * (tf / (tf + 1)) := by field_simp
      _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hfrac (by positivity)
      _ = ε / 2 := mul_one _
  calc |(∫ s in (0 : ℝ)..m₀, (g p.1 s - g p₀.1 s)) + ∫ s in m₀..m₁, g p.1 s|
      ≤ |∫ s in (0 : ℝ)..m₀, (g p.1 s - g p₀.1 s)| + |∫ s in m₀..m₁, g p.1 s| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hpart1.trans_lt h1_lt) hpart2
    _ = ε := add_halves ε

private lemma continuousOn_sdeCov_param {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (i j : Fin d) {tf : ℝ} (htf : 0 ≤ tf) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..min p.1 p.2,
        (NormedSpace.exp ((p.1 - s) • A) * C * Cᵀ * NormedSpace.exp ((p.2 - s) • Aᵀ)) i j)
      (Icc 0 tf ×ˢ Icc 0 tf) := by
  have hcomp : ∀ {G : ℝ → ℝ → ℝ → ℝ},
      Continuous (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) →
      Continuous (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) := fun hG ↦
    hG.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hg_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      (NormedSpace.exp ((q.1.1 - q.2) • A) * C * Cᵀ *
        NormedSpace.exp ((q.1.2 - q.2) • Aᵀ)) i j) :=
    hcomp (G := fun t₁ t₂ s ↦
      (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((t₂ - s) • Aᵀ)) i j)
      (continuous_sdeCovIntegrand A C i j)
  exact continuousOn_sdeCov_param_aux (g := fun p s ↦
    (NormedSpace.exp ((p.1 - s) • A) * C * Cᵀ * NormedSpace.exp ((p.2 - s) • Aᵀ)) i j) htf hg_cont

/-- Continuity on `[0, tf]` of `t₂ ↦ E[ỹ_i(t₁) ỹ_j(t₂)]` for fixed `t₁ ∈ [0, tf]`. -/
lemma continuousOn_sdeCov_right {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 tf) (i j : Fin d) :
    ContinuousOn (fun t₂ ↦
      ∫ ω, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x t₂ ω j ∂P) (Icc 0 tf) := by
  have hc := (continuousOn_sdeCov_param A C i j htf).comp
    (continuousOn_const.prodMk continuousOn_id) (fun t₂ ht₂ ↦ ⟨ht₁, ht₂⟩)
  refine hc.congr fun t₂ ht₂ ↦ ?_
  exact integral_sdeLinearFluct_coord_mul hW A C x ht₁.1 ht₂.1 i j

/-- Continuity on `[0, tf]` of the weighted covariance integral
`t₁ ↦ ∫ τ in a..b, w τ * E[ỹ_i(t₁) ỹ_j(g τ)]`. -/
lemma continuousOn_sdeCov_outer {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {tf : ℝ} (htf : 0 ≤ tf) {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b))
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc a b)) (hg_maps : MapsTo g (Icc a b) (Icc 0 tf))
    (i j : Fin d) :
    ContinuousOn (fun t₁ ↦ ∫ τ in a..b, w τ *
      ∫ ω, sdeLinearFluct A C W x t₁ ω i * sdeLinearFluct A C W x (g τ) ω j ∂P) (Icc 0 tf) := by
  let K : ℝ → ℝ → ℝ := fun t₁ τ ↦ w τ *
    ∫ s in (0 : ℝ)..min t₁ (g τ),
      (NormedSpace.exp ((t₁ - s) • A) * C * Cᵀ * NormedSpace.exp ((g τ - s) • Aᵀ)) i j
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc 0 tf ×ˢ Icc a b) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2) (Icc 0 tf ×ˢ Icc a b) :=
      hw.comp continuousOn_snd (fun p hp ↦ hp.2)
    have h2_arg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, g p.2)) (Icc 0 tf ×ˢ Icc a b) :=
      continuousOn_fst.prodMk (hg_cont.comp continuousOn_snd (fun p hp ↦ hp.2))
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
        ∫ s in (0 : ℝ)..min p.1 (g p.2),
          (NormedSpace.exp ((p.1 - s) • A) * C * Cᵀ * NormedSpace.exp ((g p.2 - s) • Aᵀ)) i j)
        (Icc 0 tf ×ˢ Icc a b) :=
      (continuousOn_sdeCov_param A C i j htf).comp h2_arg (fun p hp ↦ ⟨hp.1, hg_maps hp.2⟩)
    exact h1.mul h2
  have hcont_Kint : ContinuousOn (fun t₁ ↦ ∫ τ in a..b, K t₁ τ) (Icc 0 tf) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
    have hba' : 0 < (b - a) + 1 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont)
      (ε / ((b - a) + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hct : ContinuousOn (K t.1) (Icc a b) :=
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨t.2, hτ⟩
    have hct0 : ContinuousOn (K t₀.1) (Icc a b) :=
      hK_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨t₀.2, hτ⟩
    change |(∫ τ in a..b, K t.1 τ) - (∫ τ in a..b, K t₀.1 τ)| < ε
    rw [← intervalIntegral.integral_sub (hct.intervalIntegrable_of_Icc hab)
      (hct0.intervalIntegrable_of_Icc hab)]
    have hbd : ∀ τ ∈ uIoc a b, ‖K t.1 τ - K t₀.1 τ‖ ≤ ε / ((b - a) + 1) := fun τ hτ ↦ by
      rw [uIoc_of_le hab] at hτ
      have hτ_Icc : τ ∈ Icc a b := Ioc_subset_Icc_self hτ
      have hdist_coe : dist (t : ℝ) (t₀ : ℝ) < δ := ht
      have hdist : dist (t.1, τ) (t₀.1, τ) < δ := by
        simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hdist_coe
      simpa only [Real.dist_eq, Real.norm_eq_abs] using
        (hδ (t.1, τ) ⟨t.2, hτ_Icc⟩ (t₀.1, τ) ⟨t₀.2, hτ_Icc⟩ hdist).le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hn
    calc |∫ τ in a..b, (K t.1 τ - K t₀.1 τ)|
        ≤ ε / ((b - a) + 1) * (b - a) := hn
      _ = ε * ((b - a) / ((b - a) + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hba').mpr (by linarith)) hε
      _ = ε := mul_one ε
  refine hcont_Kint.congr fun t₁ ht₁ ↦ ?_
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hab] at hτ
  dsimp only [K]
  rw [integral_sdeLinearFluct_coord_mul hW A C x ht₁.1 (hg_maps hτ).1 i j]

/-- **Rescaled $[-1, 1]^2$ variance formula for `wedmdGramMatrix` (corrected `main.tex` l. 367)**:
for bump test functions $\psi_k(t) = \tilde{\psi}_p(2(t - c_k)/r)$ with support inside $[0, t_f]$,
$$\mathrm{Var}(\mathbf{G}_{kn}) = \frac{r^2}{4} \int_{-1}^{1}\!\int_{-1}^{1}
  \tilde{\psi}_p(\tau_1)\,\tilde{\psi}_p(\tau_2)\,
  \mathbb{E}\!\left[\tilde{y}_n(c_k + \tfrac{r}{2}\tau_1)\,
  \tilde{y}_n(c_k + \tfrac{r}{2}\tau_2)\right] d\tau_2\,d\tau_1.$$ -/
theorem variance_wedmdGramMatrix_testFunc_sdeLinearFlow {d m : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {p r tf : ℝ} (hp : 0 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    {c : κ → ℝ} (hc_lo : ∀ k, r / 2 ≤ c k) (hc_hi : ∀ k, c k ≤ tf - r / 2)
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdGramMatrix tf (fun j ↦ wedmdTestFunc p r (c j)) (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k n; P] =
      (r ^ 2 / 4) * ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
        wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P := by
  have hψ_cont : ∀ j, ContinuousOn (wedmdTestFunc p r (c j)) (Icc 0 tf) := fun j ↦
    (continuous_wedmdTestFunc hp r hr (c j)).continuousOn
  rw [variance_wedmdGramMatrix_sdeLinearFlow hW A C x htf hψ_cont k n]
  have hinner : ∀ t₁ ∈ uIcc 0 tf,
      (∫ t₂ in (0 : ℝ)..tf, wedmdTestFunc p r (c k) t₁ * wedmdTestFunc p r (c k) t₂ *
        ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P) =
      (wedmdTestFunc p r (c k) t₁) • ((r / 2) * ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₂ *
        ∫ ω, sdeLinearFluct A C W x t₁ ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) := by
    intro t₁ ht₁
    rw [uIcc_of_le htf] at ht₁
    have hpull : (∫ t₂ in (0 : ℝ)..tf, wedmdTestFunc p r (c k) t₁ * wedmdTestFunc p r (c k) t₂ *
        ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P) =
        wedmdTestFunc p r (c k) t₁ * ∫ t₂ in (0 : ℝ)..tf, (wedmdTestFunc p r (c k) t₂) •
          ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
      simp only [smul_eq_mul, mul_assoc]
    rw [hpull, integral_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k)
      (continuousOn_sdeCov_right hW A C x htf ht₁ n n)]
    simp only [smul_eq_mul]
  rw [intervalIntegral.integral_congr hinner]
  have hg_maps : MapsTo (fun τ : ℝ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1) (Icc 0 tf) := fun τ hτ ↦
    ⟨by nlinarith [hc_lo k, hτ.1], by nlinarith [hc_hi k, hτ.2]⟩
  have houter_cont : ContinuousOn (fun t₁ ↦ (r / 2) * ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₂ *
      ∫ ω, sdeLinearFluct A C W x t₁ ω n *
        sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) (Icc 0 tf) :=
    continuousOn_const.mul (continuousOn_sdeCov_outer hW A C x htf (by norm_num : (-1 : ℝ) ≤ 1)
      (wedmdRefBump p) (continuous_wedmdRefBump hp).continuousOn
      (fun τ ↦ c k + r / 2 * τ) (by fun_prop) hg_maps n n)
  rw [integral_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k) houter_cont]
  simp only [smul_eq_mul]
  have hpull2 : ∫ τ₁ in (-1 : ℝ)..1, wedmdRefBump p τ₁ *
      ((r / 2) * ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) =
      (r / 2) * ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
        wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ₁ _ ↦ ?_
    rw [← mul_assoc, mul_comm (wedmdRefBump p τ₁) (r / 2), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring
  rw [hpull2]
  ring

/-- **Row-summed trace variance formula for `wedmdGramMatrix`**: summing
$\mathrm{Var}(\mathbf{G}_{kn})$ over all state coordinates $n \in \mathrm{Fin}\,d$ yields the
trace covariance integrand $\mathbb{E}[\tilde{\mathbf{y}}(c_k + \frac{r}{2}\tau_1)^T
\tilde{\mathbf{y}}(c_k + \frac{r}{2}\tau_2)]$. -/
theorem sum_variance_wedmdGramMatrix_testFunc_sdeLinearFlow {d m : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {p r tf : ℝ} (hp : 0 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    {c : κ → ℝ} (hc_lo : ∀ k, r / 2 ≤ c k) (hc_hi : ∀ k, c k ≤ tf - r / 2)
    (k : κ) :
    (∑ n : Fin d, Var[fun ω ↦ wedmdGramMatrix tf (fun j ↦ wedmdTestFunc p r (c j))
        (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) k n; P]) =
      (r ^ 2 / 4) * ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
        wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
          ∫ ω, dotProduct (sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω)
            (sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω) ∂P := by
  simp_rw [variance_wedmdGramMatrix_testFunc_sdeLinearFlow hW A C x hp hr htf hc_lo hc_hi k]
  rw [← Finset.mul_sum]
  congr 1
  have hg_maps : MapsTo (fun τ : ℝ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1) (Icc 0 tf) := fun τ hτ ↦
    ⟨by nlinarith [hc_lo k, hτ.1], by nlinarith [hc_hi k, hτ.2]⟩
  have houter_int : ∀ n ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable (fun τ₁ ↦
      ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) volume (-1) 1 := by
    intro n _
    have hrew : (fun τ₁ ↦ ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) =
        fun τ₁ ↦ wedmdRefBump p τ₁ * ∫ τ₂ in (-1 : ℝ)..1, wedmdRefBump p τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P := by
      ext τ₁; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring
    rw [hrew]
    have hc := (continuous_wedmdRefBump hp).continuousOn.mul
      ((continuousOn_sdeCov_outer hW A C x htf (by norm_num : (-1 : ℝ) ≤ 1)
        (wedmdRefBump p) (continuous_wedmdRefBump hp).continuousOn
        (fun τ ↦ c k + r / 2 * τ) (by fun_prop) hg_maps n n).comp
        (by fun_prop : ContinuousOn (fun τ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1)) hg_maps)
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finsetSum houter_int]
  refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₁
  have hinner_int : ∀ n ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable (fun τ₂ ↦
      wedmdRefBump p τ₁ * wedmdRefBump p τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) volume (-1) 1 := by
    intro n _
    have h1 : ContinuousOn (fun τ₂ ↦ wedmdRefBump p τ₁ * wedmdRefBump p τ₂) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (continuous_wedmdRefBump hp).continuousOn
    have h2 : ContinuousOn (fun τ₂ ↦
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) (Icc (-1 : ℝ) 1) :=
      (continuousOn_sdeCov_right hW A C x htf (hg_maps hτ₁) n n).comp
        (by fun_prop : ContinuousOn (fun τ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1)) hg_maps
    exact (h1.mul h2).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finsetSum hinner_int]
  refine intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₂
  rw [← Finset.mul_sum]
  congr 1
  have hint_n : ∀ n ∈ (Finset.univ : Finset (Fin d)), Integrable (fun ω ↦
      sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
        sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n) P := fun n _ ↦
    (memLp_sdeLinearFluct_coord hW A C x (hg_maps hτ₁).1 n).integrable_mul
      (memLp_sdeLinearFluct_coord hW A C x (hg_maps hτ₂).1 n)
  rw [← integral_finsetSum Finset.univ hint_n]
  rfl

/-- **Rescaled $[-1, 1]^2$ variance formula for `wedmdDerivMatrix` (corrected `main.tex` l. 375)**:
for $C^1$ bump test functions ($p > 1$) with support inside $[0, t_f]$,
$$\mathrm{Var}(\mathbf{D}_{kn}) = \int_{-1}^{1}\!\int_{-1}^{1}
  \dot{\tilde{\psi}}_p(\tau_1)\,\dot{\tilde{\psi}}_p(\tau_2)\,
  \mathbb{E}\!\left[\tilde{y}_n(c_k + \tfrac{r}{2}\tau_1)\,
  \tilde{y}_n(c_k + \tfrac{r}{2}\tau_2)\right] d\tau_2\,d\tau_1.$$ -/
theorem variance_wedmdDerivMatrix_testFunc_sdeLinearFlow {d m : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {p r tf : ℝ} (hp : 1 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    {c : κ → ℝ} (hc_lo : ∀ k, r / 2 ≤ c k) (hc_hi : ∀ k, c k ≤ tf - r / 2)
    (k : κ) (n : Fin d) :
    Var[fun ω ↦ wedmdDerivMatrix tf (fun j ↦ wedmdTestFunc p r (c j)) (canonicalCoordDict ℝ)
        (fun t ↦ sdeLinearFlow A C W x t ω) k n; P] =
      ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
        deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P := by
  have hψ_cd : ∀ j, ContDiff ℝ 1 (wedmdTestFunc p r (c j)) := fun j ↦
    contDiff_one_wedmdTestFunc hp r hr (c j)
  rw [variance_wedmdDerivMatrix_sdeLinearFlow hW A C x htf hψ_cd k n]
  have hinner : ∀ t₁ ∈ uIcc 0 tf,
      (∫ t₂ in (0 : ℝ)..tf,
        deriv (wedmdTestFunc p r (c k)) t₁ * deriv (wedmdTestFunc p r (c k)) t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P) =
      (deriv (wedmdTestFunc p r (c k)) t₁) • (∫ τ₂ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ₂ *
        ∫ ω, sdeLinearFluct A C W x t₁ ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) := by
    intro t₁ ht₁
    rw [uIcc_of_le htf] at ht₁
    have hpull : (∫ t₂ in (0 : ℝ)..tf,
        deriv (wedmdTestFunc p r (c k)) t₁ * deriv (wedmdTestFunc p r (c k)) t₂ *
          ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P) =
        deriv (wedmdTestFunc p r (c k)) t₁ *
          ∫ t₂ in (0 : ℝ)..tf, (deriv (wedmdTestFunc p r (c k)) t₂) •
            ∫ ω, sdeLinearFluct A C W x t₁ ω n * sdeLinearFluct A C W x t₂ ω n ∂P := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
      simp only [smul_eq_mul, mul_assoc]
    rw [hpull, integral_deriv_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k)
      (continuousOn_sdeCov_right hW A C x htf ht₁ n n)]
    simp only [smul_eq_mul]
  rw [intervalIntegral.integral_congr hinner]
  have hg_maps : MapsTo (fun τ : ℝ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1) (Icc 0 tf) := fun τ hτ ↦
    ⟨by nlinarith [hc_lo k, hτ.1], by nlinarith [hc_hi k, hτ.2]⟩
  have houter_cont : ContinuousOn (fun t₁ ↦ ∫ τ₂ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ₂ *
      ∫ ω, sdeLinearFluct A C W x t₁ ω n *
        sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) (Icc 0 tf) :=
    continuousOn_sdeCov_outer hW A C x htf (by norm_num : (-1 : ℝ) ≤ 1)
      (deriv (wedmdRefBump p)) (contDiff_one_wedmdRefBump hp).continuous_deriv_one.continuousOn
      (fun τ ↦ c k + r / 2 * τ) (by fun_prop) hg_maps n n
  rw [integral_deriv_wedmdTestFunc_smul_eq hp hr (hc_lo k) (hc_hi k) houter_cont]
  refine intervalIntegral.integral_congr fun τ₁ _ ↦ ?_
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring

/-- **Row-summed trace variance formula for `wedmdDerivMatrix`**: summing
$\mathrm{Var}(\mathbf{D}_{kn})$ over all state coordinates $n \in \mathrm{Fin}\,d$ yields the
trace covariance integrand $\mathbb{E}[\tilde{\mathbf{y}}(c_k + \frac{r}{2}\tau_1)^T
\tilde{\mathbf{y}}(c_k + \frac{r}{2}\tau_2)]$. -/
theorem sum_variance_wedmdDerivMatrix_testFunc_sdeLinearFlow {d m : ℕ} {κ Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin m)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin d))
    {p r tf : ℝ} (hp : 1 < p) (hr : 0 < r) (htf : 0 ≤ tf)
    {c : κ → ℝ} (hc_lo : ∀ k, r / 2 ≤ c k) (hc_hi : ∀ k, c k ≤ tf - r / 2)
    (k : κ) :
    (∑ n : Fin d, Var[fun ω ↦ wedmdDerivMatrix tf (fun j ↦ wedmdTestFunc p r (c j))
        (canonicalCoordDict ℝ) (fun t ↦ sdeLinearFlow A C W x t ω) k n; P]) =
      ∫ τ₁ in (-1 : ℝ)..1, ∫ τ₂ in (-1 : ℝ)..1,
        deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂ *
          ∫ ω, dotProduct (sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω)
            (sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω) ∂P := by
  simp_rw [variance_wedmdDerivMatrix_testFunc_sdeLinearFlow hW A C x hp hr htf hc_lo hc_hi k]
  have hg_maps : MapsTo (fun τ : ℝ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1) (Icc 0 tf) := fun τ hτ ↦
    ⟨by nlinarith [hc_lo k, hτ.1], by nlinarith [hc_hi k, hτ.2]⟩
  have houter_int : ∀ n ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable (fun τ₁ ↦
      ∫ τ₂ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) volume (-1) 1 := by
    intro n _
    have hrew : (fun τ₁ ↦ ∫ τ₂ in (-1 : ℝ)..1,
        deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) =
        fun τ₁ ↦ deriv (wedmdRefBump p) τ₁ * ∫ τ₂ in (-1 : ℝ)..1, deriv (wedmdRefBump p) τ₂ *
          ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
            sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P := by
      ext τ₁; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ₂ _ ↦ by ring
    rw [hrew]
    have hc := (contDiff_one_wedmdRefBump hp).continuous_deriv_one.continuousOn.mul
      ((continuousOn_sdeCov_outer hW A C x htf (by norm_num : (-1 : ℝ) ≤ 1)
        (deriv (wedmdRefBump p)) (contDiff_one_wedmdRefBump hp).continuous_deriv_one.continuousOn
        (fun τ ↦ c k + r / 2 * τ) (by fun_prop) hg_maps n n).comp
        (by fun_prop : ContinuousOn (fun τ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1)) hg_maps)
    exact hc.intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finsetSum houter_int]
  refine intervalIntegral.integral_congr fun τ₁ hτ₁ ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₁
  have hinner_int : ∀ n ∈ (Finset.univ : Finset (Fin d)), IntervalIntegrable (fun τ₂ ↦
      deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂ *
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) volume (-1) 1 := by
    intro n _
    have h1 : ContinuousOn (fun τ₂ ↦
        deriv (wedmdRefBump p) τ₁ * deriv (wedmdRefBump p) τ₂) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.mul (contDiff_one_wedmdRefBump hp).continuous_deriv_one.continuousOn
    have h2 : ContinuousOn (fun τ₂ ↦
        ∫ ω, sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
          sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n ∂P) (Icc (-1 : ℝ) 1) :=
      (continuousOn_sdeCov_right hW A C x htf (hg_maps hτ₁) n n).comp
        (by fun_prop : ContinuousOn (fun τ ↦ c k + r / 2 * τ) (Icc (-1 : ℝ) 1)) hg_maps
    exact (h1.mul h2).intervalIntegrable_of_Icc (by norm_num)
  rw [← intervalIntegral.integral_finsetSum hinner_int]
  refine intervalIntegral.integral_congr fun τ₂ hτ₂ ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ₂
  rw [← Finset.mul_sum]
  congr 1
  have hint_n : ∀ n ∈ (Finset.univ : Finset (Fin d)), Integrable (fun ω ↦
      sdeLinearFluct A C W x (c k + r / 2 * τ₁) ω n *
        sdeLinearFluct A C W x (c k + r / 2 * τ₂) ω n) P := fun n _ ↦
    (memLp_sdeLinearFluct_coord hW A C x (hg_maps hτ₁).1 n).integrable_mul
      (memLp_sdeLinearFluct_coord hW A C x (hg_maps hτ₂).1 n)
  rw [← integral_finsetSum Finset.univ hint_n]
  rfl

end RescaledVariances

end Papers.arxiv_2607_25950
