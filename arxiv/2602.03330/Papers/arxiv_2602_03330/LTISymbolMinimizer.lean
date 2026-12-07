module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.LTISpectral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# LTI Frequency-Domain Symbol Minimization and Plancherel Residual Bridge
Formalizes the frequency-domain symbol minimizer characterization of Example 3.3 (`ex:LTI`,
`SIMA__11_.tex`) in `arXiv:2602.03330v2` under standard Lean axioms:
1. **Pointwise spectral quadratic cost and pseudoinverse minimizer** (`spectralCost`,
   `IsSpectralSymbolMinimizer`, `spectralPseudoinverseSymbol`,
   `spectralAdjointPseudoinverseSymbol`, `spectralSymbol_isMinimizer_iff_ae_normalEq`,
   `spectralSymbol_isMinimizer_iff_ae_adjointNormalEq`,
   `exists_isSpectralSymbolMinimizer_iff_memLp_pseudoinverse`,
   `spectralSymbol_minNorm_eq_pseudoinverse`,
   `spectralSymbol_adjoint_minNorm_eq_pseudoinverse`,
   `spectralSymbol_unique_iff_ae_ne_zero`,
   `filtered_spectralSymbol_minNorm_eq_pseudoinverse`,
   `filtered_spectralSymbol_adjoint_minNorm_eq_pseudoinverse`).
   For a direct convolution filter $T u = k \star u$ with frequency symbol $\tau_T = \widehat{k}$,
   the normal equation $T K_A^{XX} = K_A^{YX}$ gives $\tau_T = (S_{XX})^\dagger S_{YX}$
   (`spectralPseudoinverseSymbol`). Taking adjoints yields $K_A^{XX} T^* = K_A^{XY}$
   (`SIMA__11_.tex` lines 1265–1283), where $T^* u = k^\vee \star u$ ($k^\vee(t) = k(-t)$) has
   the conjugate symbol $\tau_{T^*} = \overline{\tau_T} = (S_{XX})^\dagger S_{XY}$ with
   $S_{XY} = \overline{S_{YX}}$ (`spectralAdjointPseudoinverseSymbol`).
2. **Plancherel residual-energy bridge** (`fullLinePredResidual`, `memLp_two_fullLinePredResidual`,
   `integral_fullLinePredResidual_sq_eq_spectralCost`, `scalarFourier_adjointKernel_eq_conj`).
3. **Cross-spectrum conjugation witness** (`expImpulse`, `integrable_expImpulse`,
   `memLp_two_expImpulse`, `scalarFourier_expImpulse`, `exists_ltiKernelYX_conjugate_ne`). See
   `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_03330
open ComplexConjugate Filter MeasureTheory Set Topology TopologicalSpace
open scoped Convolution ComplexOrder ENNReal InnerProduct InnerProductSpace Matrix lp

/-! ### Part 1: Pointwise spectral quadratic cost and pseudoinverse minimizer -/
section SymbolMinimization

/-- Frequency-domain quadratic reconstruction cost
$R_{\mathrm{spec}}(\tau) = (2\pi)^{-1} \int_{\mathbb{R}} \bigl(S_{YY}(\omega) -
2\,\mathrm{Re}(\overline{S_{YX}(\omega)}\,\tau(\omega)) + S_{XX}(\omega)|\tau(\omega)|^2\bigr)
\,d\omega$. -/
def spectralCost (S_YY : ℝ → ℝ) (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ)
    (τ : Lp (α := ℝ) ℂ 2 volume) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ω : ℝ, (S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ ω) + S_XX ω * ‖τ ω‖ ^ 2)

theorem spectralCost_def (S_YY : ℝ → ℝ) (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ)
    (τ : Lp (α := ℝ) ℂ 2 volume) :
    spectralCost S_YY S_YX S_XX τ = (2 * Real.pi)⁻¹ *
      ∫ ω : ℝ, (S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ ω) + S_XX ω * ‖τ ω‖ ^ 2) := by
  rfl

/-- Minimizer predicate for `spectralCost S_YY S_YX S_XX` over `τ ∈ L²(ℝ; ℂ)`. -/
def IsSpectralSymbolMinimizer (S_YY : ℝ → ℝ) (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ)
    (τ₀ : Lp (α := ℝ) ℂ 2 volume) : Prop :=
  ∀ τ : Lp (α := ℝ) ℂ 2 volume,
    spectralCost S_YY S_YX S_XX τ₀ ≤ spectralCost S_YY S_YX S_XX τ

@[simp] theorem isSpectralSymbolMinimizer_iff (S_YY : ℝ → ℝ) (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ)
    (τ₀ : Lp (α := ℝ) ℂ 2 volume) :
    IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ↔
      ∀ τ : Lp (α := ℝ) ℂ 2 volume,
        spectralCost S_YY S_YX S_XX τ₀ ≤ spectralCost S_YY S_YX S_XX τ := by
  rfl

/-- Pointwise Moore–Penrose direct-filter spectral symbol
$\tau_T^\dagger(\omega) = S_{YX}(\omega) / S_{XX}(\omega)$ when $S_{XX}(\omega) \neq 0$, and
$0$ when $S_{XX}(\omega) = 0$ (for the direct filter $T u = k \star u$ satisfying
$T K_A^{XX} = K_A^{YX}$; see `spectralAdjointPseudoinverseSymbol` for the conjugate symbol of
$T^*$ satisfying $K_A^{XX} T^* = K_A^{XY}$). -/
def spectralPseudoinverseSymbol (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) (ω : ℝ) : ℂ :=
  if S_XX ω = 0 then 0 else S_YX ω / (S_XX ω : ℂ)

theorem spectralPseudoinverseSymbol_def (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) :
    spectralPseudoinverseSymbol S_YX S_XX =
      fun ω ↦ if S_XX ω = 0 then 0 else S_YX ω / (S_XX ω : ℂ) := by
  rfl

@[simp] theorem spectralPseudoinverseSymbol_apply (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) (ω : ℝ) :
    spectralPseudoinverseSymbol S_YX S_XX ω =
      if S_XX ω = 0 then 0 else S_YX ω / (S_XX ω : ℂ) := by
  rfl

private lemma aestronglyMeasurable_spectralPseudoinverse {S_YX : ℝ → ℂ} {S_XX : ℝ → ℝ}
    (hYX_meas : AEStronglyMeasurable S_YX volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume) :
    AEStronglyMeasurable (spectralPseudoinverseSymbol S_YX S_XX) volume := by
  have hm : AEStronglyMeasurable (fun ω ↦ S_YX ω * (S_XX ω : ℂ)⁻¹) volume :=
    hYX_meas.mul ((measurable_inv.comp Complex.continuous_ofReal.measurable).comp_aemeasurable
      hXX_meas.aemeasurable).aestronglyMeasurable
  refine hm.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [spectralPseudoinverseSymbol]
  split_ifs with h0
  · simp [h0]
  · exact (div_eq_mul_inv _ _).symm

private lemma integrable_conj_mul_re {S_YX : ℝ → ℂ} (hYX_mem : MemLp S_YX 2 volume)
    (τ : Lp (α := ℝ) ℂ 2 volume) :
    Integrable (fun ω : ℝ ↦ RCLike.re (conj (S_YX ω) * τ ω)) volume := by
  have hconj : MemLp (fun ω : ℝ ↦ conj (S_YX ω)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hYX_mem
  exact Complex.reCLM.integrable_comp (hconj.integrable_mul (Lp.memLp τ))

private lemma integrable_mul_norm_sq {S_XX : ℝ → ℝ}
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    {C : ℝ} (hXX_bdd : ∀ ω : ℝ, ‖S_XX ω‖ ≤ C) (τ : Lp (α := ℝ) ℂ 2 volume) :
    Integrable (fun ω : ℝ ↦ S_XX ω * ‖τ ω‖ ^ 2) volume := by
  have hC : 0 ≤ C := (norm_nonneg (S_XX 0)).trans (hXX_bdd 0)
  have hsq : Integrable (fun ω : ℝ ↦ ‖τ ω‖ ^ 2) volume := (Lp.memLp τ).norm.integrable_sq
  have hasm : AEStronglyMeasurable (fun ω : ℝ ↦ S_XX ω * ‖τ ω‖ ^ 2) volume :=
    hXX_meas.mul ((Lp.aestronglyMeasurable τ).norm.pow 2)
  refine Integrable.mono' (hsq.const_mul C) hasm (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hXX_bdd ω) (sq_nonneg _)

private lemma integrable_spectralCost_integrand {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    {C : ℝ} (hXX_bdd : ∀ ω : ℝ, ‖S_XX ω‖ ≤ C) (τ : Lp (α := ℝ) ℂ 2 volume) :
    Integrable (fun ω : ℝ ↦
      S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ ω) + S_XX ω * ‖τ ω‖ ^ 2) volume :=
  (hYY_int.sub ((integrable_conj_mul_re hYX_mem τ).const_mul 2)).add
    (integrable_mul_norm_sq hXX_meas hXX_bdd τ)

private lemma memLp_spectral_residual {S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYX_mem : MemLp S_YX 2 volume) (hXX_meas : AEStronglyMeasurable S_XX volume)
    {C : ℝ} (hXX_bdd : ∀ ω : ℝ, ‖S_XX ω‖ ≤ C) (τ₀ : Lp (α := ℝ) ℂ 2 volume) :
    MemLp (fun ω : ℝ ↦ (S_XX ω : ℂ) * τ₀ ω - S_YX ω) 2 volume := by
  have hC : 0 ≤ C := (norm_nonneg (S_XX 0)).trans (hXX_bdd 0)
  have hasm : AEStronglyMeasurable (fun ω : ℝ ↦ (S_XX ω : ℂ) * τ₀ ω) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hXX_meas).mul
      (Lp.aestronglyMeasurable τ₀)
  have h1 : MemLp (fun ω : ℝ ↦ (S_XX ω : ℂ) * τ₀ ω) 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
    refine Integrable.mono' (((Lp.memLp τ₀).norm.integrable_sq).const_mul (C ^ 2))
      (hasm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
    have hsq : ‖S_XX ω‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hXX_bdd ω) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  exact h1.sub hYX_mem

private lemma spectralCost_perturbation_diff {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    {C : ℝ} (hXX_bdd : ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (τ₀ δ : Lp (α := ℝ) ℂ 2 volume) (ε : ℝ) :
    spectralCost S_YY S_YX S_XX (τ₀ + (ε : ℂ) • δ) - spectralCost S_YY S_YX S_XX τ₀ =
      (2 * Real.pi)⁻¹ *
        (ε ^ 2 * (∫ ω : ℝ, S_XX ω * ‖δ ω‖ ^ 2) +
          2 * ε * ∫ ω : ℝ, RCLike.re (conj ((S_XX ω : ℂ) * τ₀ ω - S_YX ω) * δ ω)) := by
  let τ₁ := τ₀ + (ε : ℂ) • δ
  have hτ₁_ae : (τ₁ : ℝ → ℂ) =ᵐ[volume] fun ω ↦ τ₀ ω + (ε : ℂ) * δ ω := by
    filter_upwards [Lp.coeFn_add τ₀ ((ε : ℂ) • δ), Lp.coeFn_smul (ε : ℂ) δ] with ω hadd hsm
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  have hi1 := integrable_spectralCost_integrand hYY_int hYX_mem hXX_meas hXX_bdd τ₁
  have hi0 := integrable_spectralCost_integrand hYY_int hYX_mem hXX_meas hXX_bdd τ₀
  have hi_a := integrable_mul_norm_sq hXX_meas hXX_bdd δ
  have hi_b : Integrable (fun ω : ℝ ↦ RCLike.re (conj ((S_XX ω : ℂ) * τ₀ ω - S_YX ω) * δ ω))
      volume := by
    have hres := memLp_spectral_residual hYX_mem hXX_meas hXX_bdd τ₀
    exact integrable_conj_mul_re hres δ
  rw [spectralCost_def, spectralCost_def, ← mul_sub, ← integral_sub hi1 hi0]
  congr 1
  have hpt :
      (fun ω : ℝ ↦
        (S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ₁ ω) + S_XX ω * ‖τ₁ ω‖ ^ 2) -
          (S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ₀ ω) + S_XX ω * ‖τ₀ ω‖ ^ 2)) =ᵐ[volume]
        fun ω : ℝ ↦
          ε ^ 2 * (S_XX ω * ‖δ ω‖ ^ 2) +
            2 * ε * RCLike.re (conj ((S_XX ω : ℂ) * τ₀ ω - S_YX ω) * δ ω) := by
    filter_upwards [hτ₁_ae] with ω hω
    rw [hω]
    simp only [RCLike.re_eq_complex_re, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [integral_congr_ae hpt, integral_add (hi_a.const_mul _) (hi_b.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma spectralCost_normalEq_diff {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    {C : ℝ} (hXX_bdd : ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    {τ₀ : Lp (α := ℝ) ℂ 2 volume}
    (hnorm : ∀ᵐ ω ∂volume, (S_XX ω : ℂ) * τ₀ ω = S_YX ω)
    (τ : Lp (α := ℝ) ℂ 2 volume) :
    spectralCost S_YY S_YX S_XX τ - spectralCost S_YY S_YX S_XX τ₀ =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, S_XX ω * ‖τ ω - τ₀ ω‖ ^ 2 := by
  have hi := integrable_spectralCost_integrand hYY_int hYX_mem hXX_meas hXX_bdd τ
  have hi0 := integrable_spectralCost_integrand hYY_int hYX_mem hXX_meas hXX_bdd τ₀
  rw [spectralCost_def, spectralCost_def, ← mul_sub, ← integral_sub hi hi0]
  congr 1
  refine integral_congr_ae (hnorm.mono fun ω hω ↦ ?_)
  have hre : (S_YX ω).re = S_XX ω * (τ₀ ω).re := by
    simpa [Complex.mul_re] using congrArg Complex.re hω.symm
  have him : (S_YX ω).im = S_XX ω * (τ₀ ω).im := by
    simpa [Complex.mul_im] using congrArg Complex.im hω.symm
  simp only [RCLike.re_eq_complex_re, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, hre, him]
  ring

/-- **Pointwise frequency-domain normal-equation equivalence** (Example 3.3 of `SIMA__11_.tex`,
`arXiv:2602.03330v2`):
$\tau_0 \in L^2(\mathbb{R}; \mathbb{C})$ minimizes `spectralCost S_YY S_YX S_XX` if and only if
$S_{XX}(\omega)\,\tau_0(\omega) = S_{YX}(\omega)$ for Lebesgue-a.e. $\omega \in \mathbb{R}$. -/
theorem spectralSymbol_isMinimizer_iff_ae_normalEq {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    (τ₀ : Lp (α := ℝ) ℂ 2 volume) :
    IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ↔
      ∀ᵐ ω ∂volume, (S_XX ω : ℂ) * τ₀ ω = S_YX ω := by
  obtain ⟨C, hC⟩ := hXX_bdd
  refine ⟨fun hmin ↦ ?_, fun hnorm τ ↦ ?_⟩
  · let g : ℝ → ℂ := fun ω ↦ (S_XX ω : ℂ) * τ₀ ω - S_YX ω
    have hg_mem : MemLp g 2 volume := memLp_spectral_residual hYX_mem hXX_meas hC τ₀
    let δ : Lp (α := ℝ) ℂ 2 volume := hg_mem.toLp g
    let a : ℝ := ∫ ω : ℝ, S_XX ω * ‖δ ω‖ ^ 2
    let b : ℝ := ∫ ω : ℝ, RCLike.re (conj (g ω) * δ ω)
    have ha : 0 ≤ a :=
      integral_nonneg_of_ae (hXX_nonneg.mono fun ω hω ↦ mul_nonneg hω (sq_nonneg _))
    have hquad (ε : ℝ) : 0 ≤ ε ^ 2 * a + 2 * ε * b := by
      have hdiff := spectralCost_perturbation_diff hYY_int hYX_mem hXX_meas hC τ₀ δ ε
      have hle : 0 ≤ spectralCost S_YY S_YX S_XX (τ₀ + (ε : ℂ) • δ) -
          spectralCost S_YY S_YX S_XX τ₀ := sub_nonneg.mpr (hmin _)
      rw [hdiff] at hle
      exact nonneg_of_mul_nonneg_right hle (by positivity)
    have hb0 : b = 0 := by
      have hε := hquad (-b / (a + 1))
      have hrewrite :
          (-b / (a + 1)) ^ 2 * a + 2 * (-b / (a + 1)) * b =
            -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
        have hpos : a + 1 ≠ 0 := by linarith
        field_simp [hpos]; ring
      rw [hrewrite] at hε
      have hden : 0 < (a + 1) ^ 2 := by positivity
      have hnum : -(b ^ 2 * (a + 2)) ≥ 0 := by
        have h := mul_nonneg hε hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at h
      have hb_sq : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
      exact sq_eq_zero_iff.mp (le_antisymm hb_sq (sq_nonneg _))
    have hnorm_sq : (∫ ω : ℝ, ‖g ω‖ ^ 2) = 0 := by
      rw [← hb0]
      refine integral_congr_ae (hg_mem.coeFn_toLp.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω, RCLike.re_eq_complex_re, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hae_sq : (fun ω : ℝ ↦ ‖g ω‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hg_mem.norm.integrable_sq).mp hnorm_sq
    exact hae_sq.mono fun ω hω ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  · rw [← sub_nonneg, spectralCost_normalEq_diff hYY_int hYX_mem hXX_meas hC hnorm τ]
    refine mul_nonneg (by positivity) ?_
    refine integral_nonneg_of_ae ?_
    filter_upwards [hXX_nonneg, Lp.coeFn_sub τ τ₀] with ω hω hsub
    exact mul_nonneg hω (sq_nonneg _)

/-- **Normal-equation solvability equivalence**: a finite-energy symbol minimizer exists in
$L^2(\mathbb{R}; \mathbb{C})$ if and only if the pointwise pseudoinverse symbol
`spectralPseudoinverseSymbol S_YX S_XX` belongs to $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem exists_isSpectralSymbolMinimizer_iff_memLp_pseudoinverse
    {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    (hcompat : ∀ᵐ ω ∂volume, S_XX ω = 0 → S_YX ω = 0) :
    (∃ τ : Lp (α := ℝ) ℂ 2 volume, IsSpectralSymbolMinimizer S_YY S_YX S_XX τ) ↔
      MemLp (spectralPseudoinverseSymbol S_YX S_XX) 2 volume := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hnorm := (spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd
      hXX_nonneg τ).mp hτ
    have hasm := aestronglyMeasurable_spectralPseudoinverse hYX_mem.aestronglyMeasurable hXX_meas
    refine (Lp.memLp τ).norm.mono' hasm (hnorm.mono fun ω hω ↦ ?_)
    dsimp only [spectralPseudoinverseSymbol]
    split_ifs with h0
    · simp [norm_nonneg]
    · have hc : (S_XX ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      rw [← hω, mul_div_cancel_left₀ _ hc]
  · refine ⟨hmem.toLp (spectralPseudoinverseSymbol S_YX S_XX), ?_⟩
    rw [spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd hXX_nonneg]
    filter_upwards [hmem.coeFn_toLp, hcompat] with ω hω hc
    rw [hω, spectralPseudoinverseSymbol_apply]
    split_ifs with h0
    · simp [h0, hc h0]
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)

/-- **Pointwise Moore–Penrose direct-filter minimum-norm minimizer** (Example 3.3 of
`SIMA__11_.tex`, `arXiv:2602.03330v2`):
when `spectralPseudoinverseSymbol S_YX S_XX ∈ L²(ℝ; ℂ)`, it is the unique minimum-norm minimizer
of `spectralCost S_YY S_YX S_XX` (giving the direct-filter symbol $\tau_T = S_{YX}/S_{XX}$; see
`spectralSymbol_adjoint_minNorm_eq_pseudoinverse` for the conjugate symbol
$\tau_{T^*} = S_{XY}/S_{XX}$ of $T^*$). -/
theorem spectralSymbol_minNorm_eq_pseudoinverse {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    (hcompat : ∀ᵐ ω ∂volume, S_XX ω = 0 → S_YX ω = 0)
    (hmem : MemLp (spectralPseudoinverseSymbol S_YX S_XX) 2 volume) :
    ∃! τ₀ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ∧
        (∀ τ : Lp (α := ℝ) ℂ 2 volume,
          IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖) ∧
        (τ₀ : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX := by
  let τ₀ : Lp (α := ℝ) ℂ 2 volume := hmem.toLp (spectralPseudoinverseSymbol S_YX S_XX)
  have hnorm0 : ∀ᵐ ω ∂volume, (S_XX ω : ℂ) * τ₀ ω = S_YX ω := by
    filter_upwards [hmem.coeFn_toLp, hcompat] with ω hω hc
    rw [hω, spectralPseudoinverseSymbol_apply]
    split_ifs with h0
    · simp [h0, hc h0]
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)
  have hmin0 : IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ :=
    (spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd hXX_nonneg
      τ₀).mpr hnorm0
  have hle_pt (τ : Lp (α := ℝ) ℂ 2 volume)
      (hτ : IsSpectralSymbolMinimizer S_YY S_YX S_XX τ) :
      ∀ᵐ ω ∂volume, ‖τ₀ ω‖ ≤ ‖τ ω‖ := by
    have hnorm := (spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd
      hXX_nonneg τ).mp hτ
    filter_upwards [hmem.coeFn_toLp, hnorm] with ω hω heq
    rw [hω, spectralPseudoinverseSymbol_apply]
    split_ifs with h0
    · simp [norm_nonneg]
    · have hc : (S_XX ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      rw [← heq, mul_div_cancel_left₀ _ hc]
  have hle_norm (τ : Lp (α := ℝ) ℂ 2 volume)
      (hτ : IsSpectralSymbolMinimizer S_YY S_YX S_XX τ) : ‖τ₀‖ ≤ ‖τ‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top τ) ?_
    exact eLpNorm_mono_ae (Lp.aestronglyMeasurable τ₀) (hle_pt τ hτ)
  refine ⟨τ₀, ⟨hmin0, hle_norm, hmem.coeFn_toLp⟩, fun τ ⟨_, _, hae⟩ ↦ ?_⟩
  exact Lp.ext (hae.trans hmem.coeFn_toLp.symm)

/-- **Spectral uniqueness criterion** (Example 3.3 of `SIMA__11_.tex`, `arXiv:2602.03330v2`):
given a minimizer $\tau_0$,
uniqueness of minimizers in $L^2(\mathbb{R}; \mathbb{C})$ holds if and only if
$S_{XX}(\omega) \neq 0$ for Lebesgue-a.e. $\omega \in \mathbb{R}$. -/
theorem spectralSymbol_unique_iff_ae_ne_zero {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    {τ₀ : Lp (α := ℝ) ℂ 2 volume}
    (hmin : IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀) :
    (∀ τ : Lp (α := ℝ) ℂ 2 volume, IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → τ = τ₀) ↔
      ∀ᵐ ω ∂volume, S_XX ω ≠ 0 := by
  have hnorm0 := (spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd
    hXX_nonneg τ₀).mp hmin
  refine ⟨fun huniq ↦ ?_, fun hnz τ hτ ↦ ?_⟩
  · let S_XX₀ := hXX_meas.mk S_XX
    have hS₀_m : Measurable S_XX₀ := hXX_meas.stronglyMeasurable_mk.measurable
    have hS₀_ae : S_XX =ᵐ[volume] S_XX₀ := hXX_meas.ae_eq_mk
    by_contra hnot
    have hnot₀ : ¬ (∀ᵐ ω ∂volume, S_XX₀ ω ≠ 0) := fun h ↦
      hnot (h.and hS₀_ae |>.mono fun ω ⟨h1, h2⟩ ↦ by rwa [h2])
    let Z : Set ℝ := {ω : ℝ | S_XX₀ ω = 0}
    have hZ_m : MeasurableSet Z := (measurableSet_singleton 0).preimage hS₀_m
    have hZ_pos : volume Z ≠ 0 := by
      intro hz0; exact hnot₀ (ae_iff.mpr (by simpa [Z] using hz0))
    have hUnion : Z = ⋃ n : ℕ, Z ∩ Icc (-(n : ℝ)) (n : ℝ) := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      refine ⟨fun h ↦ ?_, fun ⟨n, h, _⟩ ↦ h⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |ω|
      refine ⟨n, h, ?_, ?_⟩
      · exact neg_le.mp ((neg_le_abs ω).trans hn |>.trans' (by linarith [abs_nonneg ω]))
      · exact (le_abs_self ω).trans hn
    have hex_n : ∃ n : ℕ, volume (Z ∩ Icc (-(n : ℝ)) (n : ℝ)) ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hZ_pos
      rw [hUnion, measure_iUnion_null_iff]
      exact h_all
    obtain ⟨n, hn_pos⟩ := hex_n
    let F : Set ℝ := Z ∩ Icc (-(n : ℝ)) (n : ℝ)
    have hF_m : MeasurableSet F := hZ_m.inter measurableSet_Icc
    have hF_lt : volume F < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top
    have hδ_mem : MemLp (F.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
      memLp_indicator_const 2 hF_m.nullMeasurableSet (1 : ℂ) (Or.inr hF_lt.ne)
    let δ : Lp (α := ℝ) ℂ 2 volume := hδ_mem.toLp (F.indicator fun _ ↦ (1 : ℂ))
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have h0' : hδ_mem.toLp (F.indicator fun _ ↦ (1 : ℂ)) = 0 := h0
      have hae0 : (F.indicator fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume] 0 :=
        hδ_mem.coeFn_toLp.symm.trans (by rw [h0']; exact Lp.coeFn_zero ℂ 2 _)
      have hsub : F ⊆ {ω : ℝ | (F.indicator fun _ : ℝ ↦ (1 : ℂ)) ω ≠ 0} := fun ω hω ↦ by
        simp [hω]
      exact hn_pos (measure_mono_null hsub (ae_iff.mp hae0))
    have hadd_min : IsSpectralSymbolMinimizer S_YY S_YX S_XX (τ₀ + δ) := by
      rw [spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd hXX_nonneg]
      filter_upwards [hnorm0, hS₀_ae, Lp.coeFn_add τ₀ δ, hδ_mem.coeFn_toLp] with
        ω hω0 hSω hadd hδω
      rw [hadd, Pi.add_apply, mul_add, hω0, hδω]
      by_cases hFω : ω ∈ F
      · have hZω : S_XX₀ ω = 0 := hFω.1
        rw [hSω, hZω, Complex.ofReal_zero, zero_mul, add_zero]
      · simp [hFω]
    have heq := huniq (τ₀ + δ) hadd_min
    exact hδ_ne (add_left_cancel (heq.trans (add_zero τ₀).symm))
  · have hnorm := (spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd
      hXX_nonneg τ).mp hτ
    refine Lp.ext ?_
    filter_upwards [hnorm, hnorm0, hnz] with ω h1 h2 h0
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0) (h1.trans h2.symm)

/-- Specialization of the frequency-domain Moore–Penrose symbol minimizer and uniqueness
characterization to `filteredWSSProcess Z h hh φ hφ`. -/
theorem filtered_spectralSymbol_minNorm_eq_pseudoinverse {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (Z : WSSProcess Ω μ 2) {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume)
    (hmem : MemLp (spectralPseudoinverseSymbol (scalarFourier (ltiKernelYX Z.K h φ))
      (fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re)) 2 volume) :
    let S_YY := fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re
    let S_YX := scalarFourier (ltiKernelYX Z.K h φ)
    let S_XX := fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re
    ∃! τ₀ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ∧
        (∀ τ : Lp (α := ℝ) ℂ 2 volume,
          IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖) ∧
        (τ₀ : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX ∧
        ((∀ τ : Lp (α := ℝ) ℂ 2 volume,
          IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → τ = τ₀) ↔
          ∀ᵐ ω ∂volume, S_XX ω ≠ 0) := by
  intro S_YY S_YX S_XX
  have hint := integrable_filtered_spectralYX Z hh hφ
  have hmem₂ := memLp_two_filtered_spectralYX Z hh hφ
  have hXX_meas : AEStronglyMeasurable S_XX volume := hint.2.2.aestronglyMeasurable
  have hXX_nn : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω :=
    Eventually.of_forall fun ω ↦ (filtered_spectral_nonneg_and_im_zero Z hh hφ ω).1
  have hcompat : ∀ᵐ ω ∂volume, S_XX ω = 0 → S_YX ω = 0 :=
    Eventually.of_forall fun ω h0 ↦ filtered_spectral_compat Z hh hφ ω h0
  obtain ⟨τ₀, ⟨hmin0, hnorm0, hae0⟩, huniq⟩ :=
    spectralSymbol_minNorm_eq_pseudoinverse hint.1 hmem₂.1 hXX_meas hmem₂.2 hXX_nn hcompat hmem
  have hu := spectralSymbol_unique_iff_ae_ne_zero hint.1 hmem₂.1 hXX_meas hmem₂.2 hXX_nn hmin0
  exact ⟨τ₀, ⟨hmin0, hnorm0, hae0, hu⟩, fun τ ⟨h1, h2, h3, _⟩ ↦ huniq τ ⟨h1, h2, h3⟩⟩

/-- Pointwise Moore–Penrose **adjoint-filter** spectral symbol
$\tau_{T^*}^\dagger(\omega) = S_{XY}(\omega) / S_{XX}(\omega) =
\overline{S_{YX}(\omega)} / S_{XX}(\omega)$ when $S_{XX}(\omega) \neq 0$, and $0$ when
$S_{XX}(\omega) = 0$. For a real convolution filter $T u = k \star u$ with symbol
$\tau_T = \widehat{k}$, the adjoint filter $T^* u = k^\vee \star u$ ($k^\vee(t) = k(-t)$) has
symbol $\tau_{T^*}(\omega) = \overline{\tau_T(\omega)}$ solving $K_A^{XX} T^* = K_A^{XY}$
(`SIMA__11_.tex` lines 1265–1283). -/
def spectralAdjointPseudoinverseSymbol (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) (ω : ℝ) : ℂ :=
  if S_XX ω = 0 then 0 else conj (S_YX ω) / (S_XX ω : ℂ)

theorem spectralAdjointPseudoinverseSymbol_def (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) :
    spectralAdjointPseudoinverseSymbol S_YX S_XX =
      fun ω ↦ if S_XX ω = 0 then 0 else conj (S_YX ω) / (S_XX ω : ℂ) := by
  rfl

@[simp] theorem spectralAdjointPseudoinverseSymbol_apply
    (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) (ω : ℝ) :
    spectralAdjointPseudoinverseSymbol S_YX S_XX ω =
      if S_XX ω = 0 then 0 else conj (S_YX ω) / (S_XX ω : ℂ) := by
  rfl

theorem spectralAdjointPseudoinverseSymbol_eq_conj
    (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) (ω : ℝ) :
    spectralAdjointPseudoinverseSymbol S_YX S_XX ω =
      conj (spectralPseudoinverseSymbol S_YX S_XX ω) := by
  dsimp only [spectralAdjointPseudoinverseSymbol, spectralPseudoinverseSymbol]
  split_ifs with h0
  · simp
  · rw [map_div₀, Complex.conj_ofReal]

theorem spectralAdjointPseudoinverseSymbol_eq_pseudoinverse_conj
    (S_YX : ℝ → ℂ) (S_XX : ℝ → ℝ) :
    spectralAdjointPseudoinverseSymbol S_YX S_XX =
      spectralPseudoinverseSymbol (fun ω ↦ conj (S_YX ω)) S_XX := by
  ext ω
  rw [spectralAdjointPseudoinverseSymbol_apply, spectralPseudoinverseSymbol_apply]

/-- **Adjoint normal-equation equivalence** (`SIMA__11_.tex` lines 1265–1274):
$\tau_0 \in L^2(\mathbb{R}; \mathbb{C})$ minimizes `spectralCost S_YY S_YX S_XX` if and only if
its adjoint symbol $\tau_{T^*}(\omega) := \overline{\tau_0(\omega)}$ satisfies
$S_{XX}(\omega)\,\tau_{T^*}(\omega) = S_{XY}(\omega) = \overline{S_{YX}(\omega)}$ a.e. -/
theorem spectralSymbol_isMinimizer_iff_ae_adjointNormalEq {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    (τ₀ : Lp (α := ℝ) ℂ 2 volume) :
    IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ↔
      ∀ᵐ ω ∂volume, (S_XX ω : ℂ) * conj (τ₀ ω) = conj (S_YX ω) := by
  rw [spectralSymbol_isMinimizer_iff_ae_normalEq hYY_int hYX_mem hXX_meas hXX_bdd hXX_nonneg τ₀]
  refine ⟨fun h ↦ h.mono fun ω hω ↦ ?_, fun h ↦ h.mono fun ω hω ↦ ?_⟩
  · calc (S_XX ω : ℂ) * conj (τ₀ ω)
        = conj (S_XX ω : ℂ) * conj (τ₀ ω) := by rw [Complex.conj_ofReal]
      _ = conj ((S_XX ω : ℂ) * τ₀ ω) := (map_mul _ _ _).symm
      _ = conj (S_YX ω) := by rw [hω]
  · have h' := congrArg conj hω
    simpa [map_mul, Complex.conj_ofReal, Complex.conj_conj] using h'

/-- **Adjoint-filter Moore–Penrose symbol characterization** (`SIMA__11_.tex` lines 1277–1283):
when `spectralPseudoinverseSymbol S_YX S_XX ∈ L²(ℝ; ℂ)`, the unique minimum-norm minimizer
$\tau_0$ has adjoint symbol $\overline{\tau_0(\omega)} = (S_{XX}(\omega))^\dagger S_{XY}(\omega)$
almost everywhere, where $S_{XY}(\omega) = \overline{S_{YX}(\omega)}$. -/
theorem spectralSymbol_adjoint_minNorm_eq_pseudoinverse {S_YY S_XX : ℝ → ℝ} {S_YX : ℝ → ℂ}
    (hYY_int : Integrable S_YY volume) (hYX_mem : MemLp S_YX 2 volume)
    (hXX_meas : AEStronglyMeasurable S_XX volume)
    (hXX_bdd : ∃ C : ℝ, ∀ ω : ℝ, ‖S_XX ω‖ ≤ C)
    (hXX_nonneg : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω)
    (hcompat : ∀ᵐ ω ∂volume, S_XX ω = 0 → S_YX ω = 0)
    (hmem : MemLp (spectralPseudoinverseSymbol S_YX S_XX) 2 volume) :
    ∃! τ₀ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ∧
        (∀ τ : Lp (α := ℝ) ℂ 2 volume,
          IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖) ∧
        (fun ω ↦ conj (τ₀ ω)) =ᵐ[volume] spectralAdjointPseudoinverseSymbol S_YX S_XX := by
  obtain ⟨τ₀, ⟨hmin0, hnorm0, hae0⟩, huniq⟩ :=
    spectralSymbol_minNorm_eq_pseudoinverse hYY_int hYX_mem hXX_meas hXX_bdd hXX_nonneg hcompat hmem
  have hconj0 : (fun ω ↦ conj (τ₀ ω)) =ᵐ[volume]
      spectralAdjointPseudoinverseSymbol S_YX S_XX :=
    hae0.mono fun ω hω ↦ by
      dsimp only
      rw [hω, spectralAdjointPseudoinverseSymbol_eq_conj]
  refine ⟨τ₀, ⟨hmin0, hnorm0, hconj0⟩, fun τ ⟨h1, h2, h3⟩ ↦ ?_⟩
  have hae : (τ : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX :=
    h3.mono fun ω hω ↦ by
      dsimp only at hω
      have hω' := congrArg conj hω
      rwa [Complex.conj_conj, spectralAdjointPseudoinverseSymbol_eq_conj,
        Complex.conj_conj] at hω'
  exact huniq τ ⟨h1, h2, hae⟩

/-- Specialization of the adjoint-filter Moore–Penrose symbol characterization to
`filteredWSSProcess Z h hh φ hφ`, identifying the off-diagonal cross-spectral density
$\widehat{K}_A^{XY}(\omega) = [\widehat{K}^{\mathrm{filt}}(\omega)]_{1, 0} =
\overline{\widehat{K}_A^{YX}(\omega)}$ directly in $\tau_{T^*}(\omega) =
(\widehat{K}_A^{XX}(\omega))^\dagger \widehat{K}_A^{XY}(\omega)$ (`SIMA__11_.tex` line 1282).
-/
theorem filtered_spectralSymbol_adjoint_minNorm_eq_pseudoinverse
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Z : WSSProcess Ω μ 2) {h φ : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume)
    (hmem : MemLp (spectralPseudoinverseSymbol (scalarFourier (ltiKernelYX Z.K h φ))
      (fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re)) 2 volume) :
    let S_YY := fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re
    let S_YX := scalarFourier (ltiKernelYX Z.K h φ)
    let S_XY := fun ω ↦ matrixFourierTransform (filteredWSSProcess Z h hh φ hφ).K ω 1 0
    let S_XX := fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re
    ∃! τ₀ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ∧
        (∀ τ : Lp (α := ℝ) ℂ 2 volume,
          IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖) ∧
        (fun ω ↦ conj (τ₀ ω)) =ᵐ[volume] spectralPseudoinverseSymbol S_XY S_XX := by
  intro S_YY S_YX S_XY S_XX
  have hint := integrable_filtered_spectralYX Z hh hφ
  have hmem₂ := memLp_two_filtered_spectralYX Z hh hφ
  have hXX_meas : AEStronglyMeasurable S_XX volume := hint.2.2.aestronglyMeasurable
  have hXX_nn : ∀ᵐ ω ∂volume, 0 ≤ S_XX ω :=
    Eventually.of_forall fun ω ↦ (filtered_spectral_nonneg_and_im_zero Z hh hφ ω).1
  have hcompat : ∀ᵐ ω ∂volume, S_XX ω = 0 → S_YX ω = 0 :=
    Eventually.of_forall fun ω h0 ↦ filtered_spectral_compat Z hh hφ ω h0
  have hS_XY : S_XY = fun ω ↦ conj (scalarFourier (ltiKernelYX Z.K h φ) ω) := by
    ext ω
    change matrixFourierTransform (filteredWSSProcess Z h hh φ hφ).K ω 1 0 = conj (S_YX ω)
    rw [filteredWSSProcess_matrixFourierTransform]
    rfl
  obtain ⟨τ₀, ⟨hmin0, hnorm0, hae0⟩, huniq⟩ :=
    spectralSymbol_adjoint_minNorm_eq_pseudoinverse
      hint.1 hmem₂.1 hXX_meas hmem₂.2 hXX_nn hcompat hmem
  rw [spectralAdjointPseudoinverseSymbol_eq_pseudoinverse_conj, ← hS_XY] at hae0
  refine ⟨τ₀, ⟨hmin0, hnorm0, hae0⟩, fun τ ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [hS_XY, ← spectralAdjointPseudoinverseSymbol_eq_pseudoinverse_conj] at h3
  exact huniq τ ⟨h1, h2, h3⟩

end SymbolMinimization

/-! ### Part 2: Plancherel residual-energy bridge for full-line stationary LTI filtering -/
section PlancherelResidualBridge
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Full-line LTI prediction residual at $t = 0$:
$(h \star Z_0)(0) - (k \star \phi \star Z_1)(0)$. -/
def fullLinePredResidual (Z : WSSProcess Ω μ 2) (h φ k : ℝ → ℝ) (ω : Ω) : ℝ :=
  (∫ u : ℝ, h u * Z.proc ω (-u) 0 ∂volume) -
    ∫ s : ℝ, k s * (∫ v : ℝ, φ v * Z.proc ω (-s - v) 1 ∂volume) ∂volume

theorem fullLinePredResidual_def (Z : WSSProcess Ω μ 2) (h φ k : ℝ → ℝ) :
    fullLinePredResidual Z h φ k = fun ω ↦
      (∫ u : ℝ, h u * Z.proc ω (-u) 0 ∂volume) -
        ∫ s : ℝ, k s * (∫ v : ℝ, φ v * Z.proc ω (-s - v) 1 ∂volume) ∂volume := by
  ext ω
  exact congrArg (fun p ↦ (∫ u : ℝ, h u * p ω (-u) 0 ∂volume) -
    ∫ s : ℝ, k s * (∫ v : ℝ, φ v * p ω (-s - v) 1 ∂volume) ∂volume) (rfl : Z.proc = Z.proc)

private lemma fullLinePredResidual_eq_filtered (Z : WSSProcess Ω μ 2) [IsFiniteMeasure μ]
    {h φ k : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume)
    (hk : Integrable k volume) (ω : Ω) :
    let Zf := filteredWSSProcess Z h hh φ hφ
    let Zfk := filteredWSSProcess Zf k hk k hk
    fullLinePredResidual Z h φ k ω = Zf.proc ω 0 0 - Zfk.proc ω 0 1 := by
  intro Zf Zfk
  dsimp only [fullLinePredResidual, Zf, Zfk]
  rw [filteredWSSProcess_proc_zero, filteredWSSProcess_proc_one]
  simp only [zero_sub, filteredWSSProcess_proc_one]

/-- Square-integrability `fullLinePredResidual Z h φ k ∈ L²(Ω, μ)` under $h, \phi, k \in L^1$. -/
theorem memLp_two_fullLinePredResidual [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ k : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume)
    (hk : Integrable k volume) :
    MemLp (fullLinePredResidual Z h φ k) 2 μ := by
  let Zf := filteredWSSProcess Z h hh φ hφ
  let Zfk := filteredWSSProcess Zf k hk k hk
  have heq : fullLinePredResidual Z h φ k = fun ω ↦ Zf.proc ω 0 0 - Zfk.proc ω 0 1 :=
    funext fun ω ↦ fullLinePredResidual_eq_filtered Z hh hφ hk ω
  rw [heq]
  exact (Zf.memLp_two 0 0).sub (Zfk.memLp_two 0 1)

private lemma cov_filtered_cross [IsFiniteMeasure μ] (Z : WSSProcess Ω μ 2)
    {h φ k : ℝ → ℝ} (hh : Integrable h volume) (hφ : Integrable φ volume)
    (hk : Integrable k volume) :
    let Zf := filteredWSSProcess Z h hh φ hφ
    let Zfk := filteredWSSProcess Zf k hk k hk
    ∫ ω : Ω, Zf.proc ω 0 0 * Zfk.proc ω 0 1 ∂μ =
      ∫ s : ℝ, k s * Zf.K s 0 1 ∂volume := by
  intro Zf Zfk
  let k₀ := hk.aestronglyMeasurable.mk k
  have hk₀_int : Integrable k₀ volume := hk.congr hk.aestronglyMeasurable.ae_eq_mk
  have hk₀_m : Measurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let F : Ω × ℝ → ℝ := fun q ↦ k₀ q.2 * (Zf.proc q.1 0 0 * Zf.proc q.1 (-q.2) 1)
  have hFm : Measurable F :=
    (hk₀_m.comp measurable_snd).mul
      (((Zf.jointly_measurable 0).comp (measurable_fst.prodMk measurable_const)).mul
        ((Zf.jointly_measurable 1).comp
          (measurable_fst.prodMk measurable_snd.neg)))
  have hF_fin : (∫⁻ q, ‖F q‖ₑ ∂(μ.prod volume)) < ⊤ := by
    have hle : ∀ q : Ω × ℝ,
        ‖F q‖ₑ ≤ ‖k₀ q.2‖ₑ * (‖Zf.proc q.1 0 0‖ₑ ^ 2 + ‖Zf.proc q.1 (-q.2) 1‖ₑ ^ 2) :=
      fun ⟨ω, s⟩ ↦ by
      dsimp only [F]; simp only [eNorm_mul]
      refine mul_le_mul' le_rfl ?_
      rcases le_total ‖Zf.proc ω 0 0‖ₑ ‖Zf.proc ω (-s) 1‖ₑ with h1 | h1
      · exact (mul_le_mul' h1 le_rfl).trans (by rw [← sq]; exact le_add_self)
      · exact (mul_le_mul' le_rfl h1).trans (by rw [← sq]; exact le_self_add)
    refine (lintegral_mono hle).trans_lt ?_
    have hgm : Measurable fun q : Ω × ℝ ↦
        ‖k₀ q.2‖ₑ * (‖Zf.proc q.1 0 0‖ₑ ^ 2 + ‖Zf.proc q.1 (-q.2) 1‖ₑ ^ 2) :=
      (hk₀_m.eNorm.comp measurable_snd).mul
        ((((Zf.jointly_measurable 0).comp
          (measurable_fst.prodMk measurable_const)).eNorm.pow_const 2).add
          (((Zf.jointly_measurable 1).comp
            (measurable_fst.prodMk measurable_snd.neg)).eNorm.pow_const 2))
    rw [lintegral_prod_symm _ hgm.aemeasurable]
    have hpt (r : ℝ) (j : Fin 2) :
        (∫⁻ ω, ‖Zf.proc ω r j‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (Zf.K 0 j j) := by
      rw [show (∫⁻ ω, ‖Zf.proc ω r j‖ₑ ^ 2 ∂μ) =
          ∫⁻ ω, ENNReal.ofReal ((Zf.proc ω r j) ^ 2) ∂μ from lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
        ← ofReal_integral_eq_lintegral_ofReal (Zf.memLp_two r j).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hcov := Zf.cov_eq r r j j
      rw [sub_self] at hcov
      simp only [sq, hcov]
    let D₀ : ℝ≥0∞ := ENNReal.ofReal (Zf.K 0 0 0) + ENNReal.ofReal (Zf.K 0 1 1)
    have hD₀ : D₀ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    have hinner (s : ℝ) :
        (∫⁻ ω, ‖k₀ s‖ₑ * (‖Zf.proc ω 0 0‖ₑ ^ 2 + ‖Zf.proc ω (-s) 1‖ₑ ^ 2) ∂μ) =
          ‖k₀ s‖ₑ * D₀ := by
      have hm0 : Measurable fun ω : Ω ↦ ‖Zf.proc ω 0 0‖ₑ ^ 2 :=
        ((Zf.jointly_measurable 0).comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2
      rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_add_left hm0, hpt, hpt]
    rw [show (∫⁻ s : ℝ, ∫⁻ ω : Ω,
          ‖k₀ s‖ₑ * (‖Zf.proc ω 0 0‖ₑ ^ 2 + ‖Zf.proc ω (-s) 1‖ₑ ^ 2) ∂μ ∂volume) =
        ∫⁻ s : ℝ, ‖k₀ s‖ₑ * D₀ ∂volume from lintegral_congr hinner,
      lintegral_mul_const _ hk₀_m.eNorm]
    exact ENNReal.mul_lt_top hk₀_int.hasFiniteIntegral hD₀
  have hF_int : Integrable F (μ.prod volume) := ⟨hFm.aestronglyMeasurable, hF_fin⟩
  have hL : (∫ q : Ω × ℝ, F q ∂(μ.prod volume)) =
      ∫ ω : Ω, Zf.proc ω 0 0 * Zfk.proc ω 0 1 ∂μ := by
    rw [integral_prod _ hF_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have hinner : (∫ s : ℝ, F (ω, s) ∂volume) =
        Zf.proc ω 0 0 * ∫ s : ℝ, k₀ s * Zf.proc ω (-s) 1 ∂volume := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [F]; ring
    have hmk : (∫ s : ℝ, k₀ s * Zf.proc ω (-s) 1 ∂volume) = Zfk.proc ω 0 1 := by
      dsimp only [Zfk]
      rw [filteredWSSProcess_proc_one]
      refine integral_congr_ae (hk.aestronglyMeasurable.ae_eq_mk.mono fun s hs ↦ ?_)
      dsimp only at hs ⊢; rw [zero_sub, hs]
    dsimp only; rw [hinner, hmk]
  have hR : (∫ q : Ω × ℝ, F q ∂(μ.prod volume)) =
      ∫ s : ℝ, k s * Zf.K s 0 1 ∂volume := by
    rw [integral_prod_symm _ hF_int]
    have hpt (s : ℝ) : (∫ ω : Ω, F (ω, s) ∂μ) = k₀ s * Zf.K s 0 1 := by
      dsimp only [F]
      rw [integral_const_mul, Zf.cov_eq 0 (-s) 0 1, zero_sub, neg_neg]
    simp_rw [hpt]
    exact integral_congr_ae (hk.aestronglyMeasurable.ae_eq_mk.mono fun s hs ↦ by
      dsimp only at hs ⊢; rw [hs])
  exact hL.symm.trans hR

/-- **Plancherel residual-energy bridge**: for any $h, \phi \in L^1(\mathbb{R})$ and
$k \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the mean-square full-line prediction residual
$\mathbb{E}[(Y^{\mathrm{filt}}(0) - (k \star X^{\mathrm{filt}})(0))^2]$ equals
`spectralCost S_YY S_YX S_XX (scalarFourier k)`. -/
theorem integral_fullLinePredResidual_sq_eq_spectralCost [IsFiniteMeasure μ]
    (Z : WSSProcess Ω μ 2) {h φ k : ℝ → ℝ} (hh : Integrable h volume)
    (hφ : Integrable φ volume) (hk₁ : Integrable k volume) (hk₂ : MemLp k 2 volume) :
    let S_YY := fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re
    let S_YX := scalarFourier (ltiKernelYX Z.K h φ)
    let S_XX := fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re
    let τk : Lp (α := ℝ) ℂ 2 volume :=
      (memLp_scalarFourier_two hk₁ hk₂).toLp (scalarFourier k)
    (∫ ω : Ω, (fullLinePredResidual Z h φ k ω) ^ 2 ∂μ) =
      spectralCost S_YY S_YX S_XX τk := by
  intro S_YY S_YX S_XX τk
  let Zf := filteredWSSProcess Z h hh φ hφ
  let Zfk := filteredWSSProcess Zf k hk₁ k hk₁
  have hmY := Zf.memLp_two 0 0
  have hmX := Zfk.memLp_two 0 1
  have heq : fullLinePredResidual Z h φ k = fun ω ↦ Zf.proc ω 0 0 - Zfk.proc ω 0 1 :=
    funext fun ω ↦ fullLinePredResidual_eq_filtered Z hh hφ hk₁ ω
  have hexpand :
      (∫ ω : Ω, (fullLinePredResidual Z h φ k ω) ^ 2 ∂μ) =
        (∫ ω : Ω, (Zf.proc ω 0 0) ^ 2 ∂μ) -
          2 * (∫ ω : Ω, Zf.proc ω 0 0 * Zfk.proc ω 0 1 ∂μ) +
          (∫ ω : Ω, (Zfk.proc ω 0 1) ^ 2 ∂μ) := by
    rw [heq]
    have hpt : (fun ω : Ω ↦ (Zf.proc ω 0 0 - Zfk.proc ω 0 1) ^ 2) =
        fun ω ↦ (Zf.proc ω 0 0) ^ 2 - 2 * (Zf.proc ω 0 0 * Zfk.proc ω 0 1) +
          (Zfk.proc ω 0 1) ^ 2 := funext fun ω ↦ by ring
    have hi_cross : Integrable (fun ω : Ω ↦ 2 * (Zf.proc ω 0 0 * Zfk.proc ω 0 1)) μ :=
      ((hmY.integrable_mul hmX).const_mul 2).congr (Eventually.of_forall fun _ ↦ rfl)
    have hi_sub : Integrable (fun ω : Ω ↦ (Zf.proc ω 0 0) ^ 2 -
        2 * (Zf.proc ω 0 0 * Zfk.proc ω 0 1)) μ := hmY.integrable_sq.sub hi_cross
    rw [hpt, integral_add hi_sub hmX.integrable_sq,
      integral_sub hmY.integrable_sq hi_cross, integral_const_mul]
  have hYY : (∫ ω : Ω, (Zf.proc ω 0 0) ^ 2 ∂μ) = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, S_YY ω := by
    have hcov : (∫ ω : Ω, (Zf.proc ω 0 0) ^ 2 ∂μ) = Zf.K 0 0 0 := by
      simpa only [sq, sub_self] using Zf.cov_eq 0 0 0 0
    have hinv := Zf.integral_exp_mul_matrixFourierTransform 0 0 0
    have hre := congrArg Complex.re hinv
    have hint_f : Integrable (fun ω : ℝ ↦ matrixFourierTransform Zf.K ω 0 0) volume :=
      Zf.integrable_matrixFourierTransform 0 0
    have hS_eq : S_YY = fun ω : ℝ ↦ (matrixFourierTransform Zf.K ω 0 0).re := by
      ext ω; rw [filteredWSSProcess_matrixFourierTransform]; rfl
    rw [hcov]
    have hre2 : (∫ ω : ℝ, (matrixFourierTransform Zf.K ω 0 0).re) =
        2 * Real.pi * Zf.K 0 0 0 := by
      have h0 : (fun ω : ℝ ↦
          Complex.exp ((Complex.ofReal ω * Complex.ofReal 0) * Complex.I) *
            matrixFourierTransform Zf.K ω 0 0) =
          fun ω ↦ matrixFourierTransform Zf.K ω 0 0 := funext fun ω ↦ by simp
      rw [h0] at hre
      have hcomm : (∫ ω : ℝ, (matrixFourierTransform Zf.K ω 0 0).re) =
          (∫ ω : ℝ, matrixFourierTransform Zf.K ω 0 0).re := by
        simp_rw [← Complex.reCLM_apply]
        exact Complex.reCLM.integral_comp_comm hint_f
      rw [hcomm, hre]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hS_eq, hre2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hXX : (∫ ω : Ω, (Zfk.proc ω 0 1) ^ 2 ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, S_XX ω * ‖τk ω‖ ^ 2 := by
    have hcov : (∫ ω : Ω, (Zfk.proc ω 0 1) ^ 2 ∂μ) = Zfk.K 0 1 1 := by
      simpa only [sq, sub_self] using Zfk.cov_eq 0 0 1 1
    have hinv := Zfk.integral_exp_mul_matrixFourierTransform 0 1 1
    have hint_fk : Integrable (fun ω : ℝ ↦ matrixFourierTransform Zfk.K ω 1 1) volume :=
      Zfk.integrable_matrixFourierTransform 1 1
    have hre := congrArg Complex.re hinv
    have h0 : (fun ω : ℝ ↦
        Complex.exp ((Complex.ofReal ω * Complex.ofReal 0) * Complex.I) *
          matrixFourierTransform Zfk.K ω 1 1) =
        fun ω ↦ matrixFourierTransform Zfk.K ω 1 1 := funext fun ω ↦ by simp
    rw [h0] at hre
    have hre2 : (∫ ω : ℝ, (matrixFourierTransform Zfk.K ω 1 1).re) =
        2 * Real.pi * Zfk.K 0 1 1 := by
      have hcomm : (∫ ω : ℝ, (matrixFourierTransform Zfk.K ω 1 1).re) =
          (∫ ω : ℝ, matrixFourierTransform Zfk.K ω 1 1).re := by
        simp_rw [← Complex.reCLM_apply]
        exact Complex.reCLM.integral_comp_comm hint_fk
      rw [hcomm, hre]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hmat_eq (ω : ℝ) :
        (matrixFourierTransform Zfk.K ω 1 1).re =
          S_XX ω * ‖scalarFourier k ω‖ ^ 2 := by
      have h11 : matrixFourierTransform Zfk.K ω 1 1 =
          scalarFourier (ltiKernelXX Zf.K k) ω := by
        rw [filteredWSSProcess_matrixFourierTransform]; rfl
      rw [h11, scalarFourier_ltiKernelXX Zf.integrable_K hk₁ ω]
      have hZf11 : matrixFourierTransform Zf.K ω 1 1 =
          scalarFourier (ltiKernelXX Z.K φ) ω := by
        rw [filteredWSSProcess_matrixFourierTransform]; rfl
      rw [hZf11]
      have him : (scalarFourier (ltiKernelXX Z.K φ) ω).im = 0 :=
        (filtered_spectral_nonneg_and_im_zero Z hh hφ ω).2.2.1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, S_XX]
      ring
    have h_ae : (fun ω : ℝ ↦ S_XX ω * ‖scalarFourier k ω‖ ^ 2) =ᵐ[volume]
        fun ω ↦ S_XX ω * ‖τk ω‖ ^ 2 := by
      filter_upwards [(memLp_scalarFourier_two hk₁ hk₂).coeFn_toLp] with ω hω
      rw [hω]
    rw [hcov, show Zfk.K 0 1 1 = (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ, (matrixFourierTransform Zfk.K ω 1 1).re by
      rw [hre2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]]
    congr 1
    rw [show (fun ω : ℝ ↦ (matrixFourierTransform Zfk.K ω 1 1).re) =
        fun ω ↦ S_XX ω * ‖scalarFourier k ω‖ ^ 2 from funext hmat_eq]
    exact integral_congr_ae h_ae
  have hYX : (∫ ω : Ω, Zf.proc ω 0 0 * Zfk.proc ω 0 1 ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, RCLike.re (conj (S_YX ω) * τk ω) := by
    rw [cov_filtered_cross Z hh hφ hk₁]
    have hS_YX_eq : S_YX = fun ω : ℝ ↦ matrixFourierTransform Zf.K ω 0 1 := by
      ext ω; rw [filteredWSSProcess_matrixFourierTransform]; rfl
    have hS_YX_int : Integrable S_YX volume := (integrable_filtered_spectralYX Z hh hφ).2.1
    let G : ℝ × ℝ → ℂ := fun q ↦
      (k q.1 : ℂ) * Complex.exp ((Complex.ofReal q.2 * Complex.ofReal q.1) * Complex.I) * S_YX q.2
    have hG_int : Integrable G (volume.prod volume) := by
      have hG_asm : AEStronglyMeasurable G (volume.prod volume) :=
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hk₁.aestronglyMeasurable.comp_fst)).mul
          ((Continuous.measurable (by fun_prop)).aestronglyMeasurable)).mul
          hS_YX_int.aestronglyMeasurable.comp_snd
      refine Integrable.mono' (hk₁.norm.mul_prod hS_YX_int.norm) hG_asm
        (Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_real,
        show Complex.exp ((Complex.ofReal ω * Complex.ofReal s) * Complex.I) =
          Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h_fub :
        (2 * Real.pi : ℂ) * ((∫ s : ℝ, k s * Zf.K s 0 1 ∂volume : ℝ) : ℂ) =
          ∫ ω : ℝ, conj (scalarFourier k ω) * S_YX ω := by
      have h1 : (2 * Real.pi : ℂ) * ((∫ s : ℝ, k s * Zf.K s 0 1 ∂volume : ℝ) : ℂ) =
          ∫ q : ℝ × ℝ, G q ∂(volume.prod volume) := by
        rw [integral_prod _ hG_int, ← integral_complex_ofReal, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        have hinner : (∫ ω : ℝ, G (s, ω) ∂volume) =
            (k s : ℂ) * ((2 * Real.pi : ℂ) * (Zf.K s 0 1 : ℂ)) := by
          dsimp only [G]
          simp_rw [mul_assoc (k s : ℂ)]
          rw [integral_const_mul]
          congr 1
          rw [hS_YX_eq]
          exact Zf.integral_exp_mul_matrixFourierTransform s 0 1
        dsimp only; rw [hinner, Complex.ofReal_mul]; ring
      have h2 : (∫ q : ℝ × ℝ, G q ∂(volume.prod volume)) =
          ∫ ω : ℝ, conj (scalarFourier k ω) * S_YX ω := by
        rw [integral_prod_symm _ hG_int]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        have hinner : (∫ s : ℝ, G (s, ω) ∂volume) = conj (scalarFourier k ω) * S_YX ω := by
          dsimp only [G]
          rw [integral_mul_const]
          congr 1
          rw [scalarFourier_apply, ← integral_conj]
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          dsimp only
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_comm (k s : ℂ)]
          congr 2
          simp [Complex.conj_ofReal, mul_comm]
        exact hinner
      exact h1.trans h2
    have hre := congrArg Complex.re h_fub
    have hint_cs : Integrable (fun ω : ℝ ↦ conj (scalarFourier k ω) * S_YX ω) volume :=
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_scalarFourier_two hk₁ hk₂)).integrable_mul
        (memLp_two_filtered_spectralYX Z hh hφ).1
    have hre_comm : (∫ ω : ℝ, (conj (scalarFourier k ω) * S_YX ω).re) =
        (∫ ω : ℝ, conj (scalarFourier k ω) * S_YX ω).re := by
      simp_rw [← Complex.reCLM_apply]
      exact Complex.reCLM.integral_comp_comm hint_cs
    have hlhs_re : ((2 * Real.pi : ℂ) *
        ((∫ s : ℝ, k s * Zf.K s 0 1 ∂volume : ℝ) : ℂ)).re =
        2 * Real.pi * ∫ s : ℝ, k s * Zf.K s 0 1 ∂volume := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hlhs_re, ← hre_comm] at hre
    have hconj_re : (∫ ω : ℝ, (conj (scalarFourier k ω) * S_YX ω).re) =
        ∫ ω : ℝ, RCLike.re (conj (S_YX ω) * τk ω) := by
      refine integral_congr_ae ((memLp_scalarFourier_two hk₁ hk₂).coeFn_toLp.mono fun ω hω ↦ ?_)
      dsimp only
      rw [hω, RCLike.re_eq_complex_re, ← Complex.conj_re (conj (scalarFourier k ω) * S_YX ω),
        map_mul, Complex.conj_conj, mul_comm]
    rw [← hconj_re, ← hre, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hint_all := integrable_filtered_spectralYX Z hh hφ
  have hmem_all := memLp_two_filtered_spectralYX Z hh hφ
  have hS_YY_int : Integrable S_YY volume := hint_all.1
  have hS_YX_τ : Integrable (fun ω : ℝ ↦ RCLike.re (conj (S_YX ω) * τk ω)) volume :=
    integrable_conj_mul_re hmem_all.1 τk
  have hS_XX_τ : Integrable (fun ω : ℝ ↦ S_XX ω * ‖τk ω‖ ^ 2) volume :=
    integrable_mul_norm_sq hint_all.2.2.aestronglyMeasurable hmem_all.2.choose_spec τk
  have hS_sub : Integrable (fun ω : ℝ ↦ S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τk ω)) volume :=
    hS_YY_int.sub (hS_YX_τ.const_mul 2)
  rw [hexpand, hYY, hYX, hXX, spectralCost_def]
  have hcomb : (∫ ω : ℝ, (S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τk ω) + S_XX ω * ‖τk ω‖ ^ 2)) =
      (∫ ω : ℝ, S_YY ω) - 2 * (∫ ω : ℝ, RCLike.re (conj (S_YX ω) * τk ω)) +
        (∫ ω : ℝ, S_XX ω * ‖τk ω‖ ^ 2) := by
    rw [integral_add hS_sub hS_XX_τ, integral_sub hS_YY_int (hS_YX_τ.const_mul 2),
      integral_const_mul]
  rw [hcomb]; ring

/-- Fourier symbol of the adjoint convolution kernel $k^\vee(t) := k(-t)$:
$\widehat{k^\vee}(\omega) = \overline{\widehat{k}(\omega)}$. In particular, if $T u = k \star u$
has direct transfer symbol $\tau_T = \widehat{k}$ matching `spectralPseudoinverseSymbol`, then
$T^* u = k^\vee \star u$ has adjoint transfer symbol $\tau_{T^*} = \widehat{k^\vee}$ matching
`spectralAdjointPseudoinverseSymbol`. -/
theorem scalarFourier_adjointKernel_eq_conj (k : ℝ → ℝ) (ω : ℝ) :
    scalarFourier (fun t ↦ k (-t)) ω = conj (scalarFourier k ω) := by
  rw [scalarFourier_comp_neg, scalarFourier_neg]

end PlancherelResidualBridge

/-! ### Part 3: Cross-spectrum conjugation witness (Example 3.3) -/
section SourceConjugationWitness

/-- Causal exponential impulse response $e^{-t}\,\mathbf{1}_{[0, \infty)}(t)$. -/
def expImpulse (t : ℝ) : ℝ :=
  (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-t)) t

theorem expImpulse_def :
    expImpulse = (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-t)) := by rfl

@[simp] theorem expImpulse_apply (t : ℝ) :
    expImpulse t = (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-t)) t := by rfl

/-- Lebesgue integrability of `expImpulse` on $\mathbb{R}$. -/
theorem integrable_expImpulse : Integrable expImpulse volume :=
  (integrable_indicator_iff measurableSet_Ici).mpr
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_neg_Ioi 0))

/-- Square-integrability `MemLp expImpulse 2 volume` on $\mathbb{R}$. -/
theorem memLp_two_expImpulse : MemLp expImpulse 2 volume := by
  have hasm : AEStronglyMeasurable expImpulse volume :=
    integrable_expImpulse.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hasm).mpr ?_
  have hsq : (fun t : ℝ ↦ (expImpulse t) ^ 2) =
      (Ici (0 : ℝ)).indicator (fun t ↦ Real.exp (-2 * t)) := by
    ext t; by_cases ht : t ∈ Ici (0 : ℝ) <;> simp [expImpulse, ht, ← Real.exp_nat_mul]
  rw [hsq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0

/-- Exact Fourier transform $\widehat{\mathrm{expImpulse}}(\omega) = (1 + i\omega)^{-1}$. -/
theorem scalarFourier_expImpulse (ω : ℝ) :
    scalarFourier expImpulse ω = (1 + Complex.I * (ω : ℂ))⁻¹ := by
  let a : ℂ := -(1 + Complex.I * (ω : ℂ))
  have ha_re : a.re < 0 := by simp [a]
  have ha_ne : a ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [a] at this
  let F : ℝ → ℂ := fun t ↦ a⁻¹ * Complex.exp (a * (t : ℂ))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (Complex.exp (a * (t : ℂ))) t := fun t _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) (a * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul a
    have hce := (Complex.hasDerivAt_exp (a * (t : ℂ))).comp t hd
    exact (hce.const_mul a⁻¹).congr_deriv (by
      rw [mul_one, mul_left_comm, mul_comm a⁻¹ a, mul_inv_cancel₀ ha_ne, mul_one])
  have hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Ioi 0) volume :=
    integrableOn_exp_mul_complex_Ioi ha_re 0
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun t : ℝ ↦ ‖F t‖) = fun t : ℝ ↦ ‖a⁻¹‖ * Real.exp (-t) := by
      ext t
      rw [norm_mul, Complex.norm_exp, show (a * (t : ℂ)).re = -t by simp [a]]
    rw [hnorm]
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖a⁻¹‖
  have hint_oi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htend
  have heq_f0 : 0 - F 0 = (1 + Complex.I * (ω : ℂ))⁻¹ := by
    dsimp [F, a]
    rw [mul_zero, Complex.exp_zero, mul_one, zero_sub, neg_inv, neg_neg]
  have hint_eq : scalarFourier expImpulse ω =
      ∫ t in Ioi (0 : ℝ), Complex.exp (a * (t : ℂ)) := by
    rw [scalarFourier_apply, show (fun t : ℝ ↦
        Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) * (expImpulse t : ℂ)) =
        (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) from by
      ext t
      by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [expImpulse, indicator_of_mem ht, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; simp only [a]; push_cast; ring
      · simp [expImpulse, ht],
      integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  rw [hint_eq, hint_oi, heq_f0]

private def expGaussDensity (ξ : ℝ) : ℝ := (√Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * ξ ^ 2)

private lemma expGaussDensity_pos (ξ : ℝ) : 0 < expGaussDensity ξ := by
  unfold expGaussDensity; positivity

private def expRademacherMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private lemma isProbabilityMeasure_expRademacher : IsProbabilityMeasure expRademacherMeasure := ⟨by
  simp only [expRademacherMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- Product probability measure $\pi^{-1/2} e^{-\xi^2} d\xi \otimes \mathrm{Rad}(1/2)$ on
$\mathbb{R} \times \mathrm{Bool}$ used for the exponential shot-noise WSS witness. -/
def expShotMeasure : Measure (ℝ × Bool) :=
  (volume.withDensity fun ξ ↦ ENNReal.ofReal (expGaussDensity ξ)).prod expRademacherMeasure

/-- `expShotMeasure` is a probability measure. -/
theorem isProbabilityMeasure_expShot : IsProbabilityMeasure expShotMeasure := by
  have : IsProbabilityMeasure (volume.withDensity fun ξ ↦ ENNReal.ofReal (expGaussDensity ξ)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; unfold expGaussDensity
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq
          zero_lt_one).const_mul (√Real.pi)⁻¹) (Eventually.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_gaussian 1, div_one, inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one]⟩
  have := isProbabilityMeasure_expRademacher
  dsimp only [expShotMeasure]; infer_instance

private lemma integrable_sq_expImpulse : Integrable (fun y : ℝ ↦ (expImpulse y) ^ 2) volume :=
  memLp_two_expImpulse.integrable_sq

private lemma measurable_expImpulse : Measurable expImpulse :=
  (Continuous.measurable (by fun_prop)).indicator measurableSet_Ici

private def expShotK (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    fun y ↦ expImpulse (-y)) τ

private lemma integrable_expShotKernel (i j : Fin 2) :
    Integrable (fun τ : ℝ ↦ expShotK τ i j) volume := by
  have hint := integrable_expImpulse.convolution_integrand (L := ContinuousLinearMap.lsmul ℝ ℝ)
    integrable_expImpulse.comp_neg
  have heq : (fun τ ↦ expShotK τ i j) = fun x ↦
      ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (expImpulse y) (expImpulse (-(x - y))) ∂volume := by
    ext x; rfl
  rw [heq]; exact hint.integral_prod_left

private def expShotProc (ω : ℝ × Bool) (t : ℝ) (_ : Fin 2) : ℝ :=
  (if ω.2 then (1 : ℝ) else -1) * (√(expGaussDensity ω.1))⁻¹ * expImpulse (t - ω.1)

private lemma expShot_meas_d : Measurable (fun ξ ↦ ENNReal.ofReal (expGaussDensity ξ)) :=
  (Continuous.measurable (by unfold expGaussDensity; fun_prop)).ennreal_ofReal

private lemma expShot_jointMeas (i : Fin 2) :
    Measurable (fun p : (ℝ × Bool) × ℝ ↦ expShotProc p.1 p.2 i) :=
  ((Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_fst))
    measurable_const measurable_const).mul ((Continuous.inv₀ (Continuous.sqrt
      (by unfold expGaussDensity; fun_prop)) fun ξ ↦ (Real.sqrt_pos.mpr
      (expGaussDensity_pos ξ)).ne').measurable.comp (measurable_fst.comp measurable_fst))).mul
    (measurable_expImpulse.comp (measurable_snd.sub (measurable_fst.comp measurable_fst)))

private lemma expShot_hb_prod (ξ s t : ℝ) (b : Bool) (i j : Fin 2) :
    expShotProc (ξ, b) s i * expShotProc (ξ, b) t j =
      (expGaussDensity ξ)⁻¹ * (expImpulse (s - ξ) * expImpulse (t - ξ)) := by
  have hsq : ((√(expGaussDensity ξ))⁻¹) ^ 2 = (expGaussDensity ξ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (expGaussDensity_pos ξ).le]
  cases b <;> simp only [expShotProc, ↓reduceIte, Bool.false_eq_true] <;>
    linear_combination expImpulse (s - ξ) * expImpulse (t - ξ) * hsq

private lemma expShot_memLp (t : ℝ) (i : Fin 2) :
    MemLp (fun ω ↦ expShotProc ω t i) 2 expShotMeasure := by
  have := isProbabilityMeasure_expShot
  have := isProbabilityMeasure_expRademacher
  refine (memLp_two_iff_integrable_sq
    ((expShot_jointMeas i).comp measurable_prodMk_right).aestronglyMeasurable).mpr ?_
  dsimp only [Function.comp_apply]
  have hf1 : Integrable (fun ξ : ℝ ↦ (expGaussDensity ξ)⁻¹ * (expImpulse (t - ξ)) ^ 2)
      (volume.withDensity fun ξ ↦ ENNReal.ofReal (expGaussDensity ξ)) := by
    rw [integrable_withDensity_iff expShot_meas_d
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_sq_expImpulse.comp_sub_left t).congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (expGaussDensity_pos ξ).le]
    field_simp [(expGaussDensity_pos ξ).ne']
  rw [show (fun ω : ℝ × Bool ↦ (expShotProc ω t i) ^ 2) = fun ω ↦
      ((expGaussDensity ω.1)⁻¹ * (expImpulse (t - ω.1)) ^ 2) * (1 : ℝ) from
    funext fun ⟨ξ, b⟩ ↦ by simp only [sq, mul_one]; exact expShot_hb_prod ξ t t b i i]
  exact hf1.mul_prod (integrable_const (μ := expRademacherMeasure) (1 : ℝ))

/-- Concrete 2-channel causal exponential shot-noise wide-sense stationary process with common
channel covariance
$K_{ij}(\tau) = (\mathrm{expImpulse} \star \mathrm{expImpulse}(-\cdot))(\tau)$. -/
def expShotWSSProcess : WSSProcess (ℝ × Bool) expShotMeasure 2 where
  proc := expShotProc
  K := expShotK
  jointly_measurable := expShot_jointMeas
  memLp_two := expShot_memLp
  mean_zero := fun t i ↦ by
    have := isProbabilityMeasure_expShot
    have := isProbabilityMeasure_expRademacher
    have hint : Integrable (fun ω ↦ expShotProc ω t i) expShotMeasure :=
      (expShot_memLp t i).integrable one_le_two
    dsimp only [expShotMeasure] at hint ⊢
    rw [integral_prod _ hint]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [expShotProc, expRademacherMeasure]
    rw [integral_smul_measure, integral_add_measure
      (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  cov_eq := fun s t i j ↦ by
    have := isProbabilityMeasure_expShot
    have := isProbabilityMeasure_expRademacher
    have hint : Integrable (fun ω ↦ expShotProc ω s i * expShotProc ω t j) expShotMeasure :=
      (expShot_memLp s i).integrable_mul (expShot_memLp t j)
    have hprod_eq : (fun ω : ℝ × Bool ↦ expShotProc ω s i * expShotProc ω t j) = fun ω ↦
        ((expGaussDensity ω.1)⁻¹ * (expImpulse (s - ω.1) * expImpulse (t - ω.1))) *
          ((fun _ : Bool ↦ (1 : ℝ)) ω.2) :=
      funext fun ⟨ξ, b⟩ ↦ by rw [mul_one]; exact expShot_hb_prod ξ s t b i j
    dsimp only [expShotMeasure] at hint ⊢
    rw [hprod_eq, integral_prod_mul (fun ξ ↦ (expGaussDensity ξ)⁻¹ *
        (expImpulse (s - ξ) * expImpulse (t - ξ))) (fun _ : Bool ↦ (1 : ℝ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one,
      integral_withDensity_eq_integral_toReal_smul expShot_meas_d (Eventually.of_forall fun _ ↦
        ENNReal.ofReal_lt_top)]
    rw [← integral_sub_left_eq_self (fun ξ ↦ (ENNReal.ofReal (expGaussDensity ξ)).toReal •
        ((expGaussDensity ξ)⁻¹ * (expImpulse (s - ξ) * expImpulse (t - ξ)))) volume s]
    have hlin : (fun y : ℝ ↦ (ENNReal.ofReal (expGaussDensity (s - y))).toReal •
        ((expGaussDensity (s - y))⁻¹ * (expImpulse (s - (s - y)) * expImpulse (t - (s - y))))) =
        fun y ↦ expImpulse y * expImpulse (-((s - t) - y)) := by
      ext y
      rw [ENNReal.toReal_ofReal (expGaussDensity_pos _).le, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (expGaussDensity_pos _).ne', one_mul,
        show s - (s - y) = y by ring, show t - (s - y) = -((s - t) - y) by ring]
    rw [hlin]
    rfl
  integrable_K := integrable_expShotKernel

private lemma expImpulse_fourier_mul_conj (ω : ℝ) :
    scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω) =
      (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [scalarFourier_expImpulse, map_inv₀, ← mul_inv, Complex.mul_conj,
    Complex.normSq_apply]
  have hre : (1 + Complex.I * (ω : ℂ)).re = 1 := by simp
  have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
  rw [hre, him, mul_one, ← sq]
  norm_cast

/-- Exact matrix spectral density $\widehat{K}(\omega)_{ij} = (1 + \omega^2)^{-1}$ of
`expShotWSSProcess`. -/
theorem expShotWSSProcess_matrixFourierTransform (ω : ℝ) (i j : Fin 2) :
    matrixFourierTransform expShotWSSProcess.K ω i j = (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [scalarFourier_matrixFourierTransform_entry]
  have hconv : scalarFourier (fun τ ↦ expShotWSSProcess.K τ i j) ω =
      scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω) := by
    have hkeq : (fun τ ↦ expShotWSSProcess.K τ i j) =
        expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ expImpulse (-y) := rfl
    rw [hkeq, scalarFourier_convolution integrable_expImpulse integrable_expImpulse.comp_neg,
      scalarFourier_comp_neg, scalarFourier_neg]
  rw [hconv, expImpulse_fourier_mul_conj]

/-- **Cross-Spectrum Conjugation Witness** (confirming that the direct-filter symbol of $T$ and
the adjoint-filter symbol of $T^*$ in Example 3.3 of `SIMA__11_.tex`, `arXiv:2602.03330v2`, are
genuinely distinct): there exist a probability space $(\Omega, \mu)$, a 2-channel `WSSProcess` `Z`,
and $h, \phi \in L^1(\mathbb{R})$ such that $\widehat{K}^{XX}(\omega) > 0$ for all
$\omega \in \mathbb{R}$, the direct-filter symbol $\widehat{K}^{YX} / \widehat{K}^{XX}$ (and
hence also the adjoint-filter symbol $\widehat{K}^{XY} / \widehat{K}^{XX}$) belongs to
$L^2(\mathbb{R}; \mathbb{C})$, yet $\overline{\widehat{K}^{YX}(\omega)} \neq
\widehat{K}^{YX}(\omega)$ for every $\omega \neq 0$ (so $\widehat{K}^{XY} / \widehat{K}^{XX} \neq
\widehat{K}^{YX} / \widehat{K}^{XX}$ a.e.). -/
theorem exists_ltiKernelYX_conjugate_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : WSSProcess Ω μ 2) (h φ : ℝ → ℝ) (_hh : Integrable h volume) (_hφ : Integrable φ volume),
      (∀ ω : ℝ, 0 < (scalarFourier (ltiKernelXX Z.K φ) ω).re) ∧
      (∀ ω : ℝ, ω ≠ 0 →
        conj (scalarFourier (ltiKernelYX Z.K h φ) ω) ≠ scalarFourier (ltiKernelYX Z.K h φ) ω) ∧
      (∀ᵐ ω ∂volume,
        ((scalarFourier (ltiKernelXX Z.K φ) ω).re : ℂ)⁻¹ *
            conj (scalarFourier (ltiKernelYX Z.K h φ) ω) ≠
          ((scalarFourier (ltiKernelXX Z.K φ) ω).re : ℂ)⁻¹ *
            scalarFourier (ltiKernelYX Z.K h φ) ω) ∧
      MemLp (spectralPseudoinverseSymbol (scalarFourier (ltiKernelYX Z.K h φ))
        (fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re)) 2 volume := by
  let h : ℝ → ℝ := expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse
  let φ : ℝ → ℝ := expImpulse
  have hh : Integrable h volume := by
    have hint := integrable_expImpulse.convolution_integrand (L := ContinuousLinearMap.lsmul ℝ ℝ)
      integrable_expImpulse
    have heq : h = fun x ↦ ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (expImpulse y)
        (expImpulse (x - y)) ∂volume := funext fun _ ↦ rfl
    rw [heq]; exact hint.integral_prod_left
  have hφ : Integrable φ volume := integrable_expImpulse
  have hS_XX_eq (ω : ℝ) :
      scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω = (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [scalarFourier_ltiKernelXX expShotWSSProcess.integrable_K hφ ω,
      expShotWSSProcess_matrixFourierTransform ω 1 1]
    have hmul : (((‖scalarFourier φ ω‖ ^ 2 : ℝ) : ℂ)) =
        scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω) := by
      dsimp only [φ]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, expImpulse_fourier_mul_conj]
    push_cast; ring
  have hS_YX_eq (ω : ℝ) :
      scalarFourier (ltiKernelYX expShotWSSProcess.K h φ) ω =
        (1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [scalarFourier_ltiKernelYX expShotWSSProcess.integrable_K hh hφ ω,
      expShotWSSProcess_matrixFourierTransform ω 0 1]
    have hH : scalarFourier h ω = scalarFourier expImpulse ω * scalarFourier expImpulse ω := by
      exact scalarFourier_convolution integrable_expImpulse integrable_expImpulse ω
    have hΦ : conj (scalarFourier φ ω) = conj (scalarFourier expImpulse ω) := rfl
    rw [hH, hΦ]
    calc (scalarFourier expImpulse ω * scalarFourier expImpulse ω) *
          conj (scalarFourier expImpulse ω) * (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ)
        = scalarFourier expImpulse ω *
            (scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω)) *
            (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by ring
      _ = (1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
          rw [expImpulse_fourier_mul_conj, scalarFourier_expImpulse]; push_cast; ring
  have hS_XX_pos (ω : ℝ) :
      0 < (scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re := by
    rw [hS_XX_eq ω, Complex.ofReal_re]
    positivity
  have hconj_ne (ω : ℝ) (hω : ω ≠ 0) :
      conj (scalarFourier (ltiKernelYX expShotWSSProcess.K h φ) ω) ≠
        scalarFourier (ltiKernelYX expShotWSSProcess.K h φ) ω := by
    rw [hS_YX_eq ω]
    intro heq
    have him := congrArg Complex.im heq
    rw [Complex.conj_im] at him
    have him0 : ((1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)).im = 0 := by
      linarith
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him0
    have hnz : (1 + ω ^ 2)⁻¹ ^ 2 ≠ (0 : ℝ) := by positivity
    have him1 : ((1 + Complex.I * (ω : ℂ))⁻¹).im = 0 := (mul_eq_zero.mp him0).resolve_right hnz
    have hcalc : ((1 + Complex.I * (ω : ℂ))⁻¹).im = -ω / (1 + ω ^ 2) := by
      rw [Complex.inv_im]
      simp [Complex.normSq_apply]; ring
    rw [hcalc] at him1
    have h1w : 1 + ω ^ 2 ≠ (0 : ℝ) := by positivity
    exact hω (neg_eq_zero.mp ((div_eq_zero_iff.mp him1).resolve_right h1w))
  have hae_ne : ∀ᵐ ω ∂volume,
      ((scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re : ℂ)⁻¹ *
          conj (scalarFourier (ltiKernelYX expShotWSSProcess.K h φ) ω) ≠
        ((scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re : ℂ)⁻¹ *
          scalarFourier (ltiKernelYX expShotWSSProcess.K h φ) ω := by
    have hae0 : ∀ᵐ ω : ℝ ∂volume, ω ≠ 0 := by
      rw [ae_iff]; simp
    refine hae0.mono fun ω hω hinv ↦ ?_
    have hpos : ((scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hS_XX_pos ω).ne'
    exact hconj_ne ω hω (mul_left_cancel₀ (inv_ne_zero hpos) hinv)
  have hmem_pinv : MemLp (spectralPseudoinverseSymbol
      (scalarFourier (ltiKernelYX expShotWSSProcess.K h φ))
      (fun ω ↦ (scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re)) 2 volume := by
    have hpinv_eq : spectralPseudoinverseSymbol
        (scalarFourier (ltiKernelYX expShotWSSProcess.K h φ))
        (fun ω ↦ (scalarFourier (ltiKernelXX expShotWSSProcess.K φ) ω).re) =
        scalarFourier expImpulse := by
      ext ω
      rw [spectralPseudoinverseSymbol_apply, ite_eq_right (hS_XX_pos ω).ne', hS_YX_eq ω,
        hS_XX_eq ω, Complex.ofReal_re, scalarFourier_expImpulse]
      have hnz : (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      rw [mul_div_cancel_right₀ _ hnz]
    rw [hpinv_eq]
    exact memLp_scalarFourier_two integrable_expImpulse memLp_two_expImpulse
  exact ⟨ℝ × Bool, inferInstance, expShotMeasure, isProbabilityMeasure_expShot,
    expShotWSSProcess, h, φ, hh, hφ, hS_XX_pos, hconj_ne, hae_ne, hmem_pinv⟩

end SourceConjugationWitness
end Papers.arxiv_2602_03330
end
