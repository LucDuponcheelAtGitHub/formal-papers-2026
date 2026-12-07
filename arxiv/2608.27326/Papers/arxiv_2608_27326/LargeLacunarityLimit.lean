module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_27326.CrystalFloquet

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_27326.TransferOperators
import TauCeti.Probability.Independence.InfinitePi

/-!
# Large Lacunarity Limit of Weierstrass Occupation Measures

Formalization of Appendix A (Theorem A.1 / `thm:largelim`, `CCrystals.tex:1002-1036`) of
Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under
standard Lean axioms.

## Main results

* `weierstrassOccupationProbMeasure`: occupation probability measure `(W_{μ,λ})_* dθ` on `ℝ`.
* `iidWeierstrassLimitLaw`: law of `∑' n, μ^n X_n` for i.i.d. `X_n ~ φ_* dθ` on `infinitePi`.
* `large_lacunarity_limit`: weak convergence `(W_{μ,λ})_* dθ → m_μ` as `λ → ∞`, identification with
  the i.i.d. random series law, and polynomial Fourier decay `|charFun m_μ ξ| ≤ C |ξ|^{-ρ}`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2608_27326

/-! ### 1. Occupation measure and i.i.d. random series law -/

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The Lebesgue probability measure on `[0, 1]`. -/
@[nolint defsWithUnderscore]
def unitIntervalProbMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem unitIntervalProbMeasure_def :
    unitIntervalProbMeasure = volume.restrict (Icc (0 : ℝ) 1) := by rfl

scoped instance instIsProbabilityMeasure_unitIntervalProbMeasure :
    IsProbabilityMeasure unitIntervalProbMeasure := by
  constructor
  rw [unitIntervalProbMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Pushforward probability measure `φ_* (Leb|_{[0,1]})` on `ℝ`. -/
@[nolint defsWithUnderscore]
def phaseLaw (φ : ℝ → ℝ) : Measure ℝ := unitIntervalProbMeasure.map φ

theorem phaseLaw_def (φ : ℝ → ℝ) : phaseLaw φ = unitIntervalProbMeasure.map φ := by rfl

lemma isProbabilityMeasure_phaseLaw {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IsProbabilityMeasure (phaseLaw φ) :=
  isProbabilityMeasure_map_of_aemeasurable hφ.aemeasurable

/-- The occupation probability measure `(W_{μ,λ})_* dθ` as a `ProbabilityMeasure ℝ`. -/
@[nolint defsWithUnderscore]
def weierstrassOccupationProbMeasure (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (lam : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨unitIntervalProbMeasure.map (weierstrassFun φ μ lam),
    isProbabilityMeasure_map_of_aemeasurable
      (weierstrassFun_continuous hφ_cont hφ_per
        (by rw [abs_of_pos hμ0]; exact hμ1) lam).aemeasurable⟩

theorem weierstrassOccupationProbMeasure_coe (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (lam : ℕ) :
    (weierstrassOccupationProbMeasure φ hφ_cont hφ_per hμ0 hμ1 lam : Measure ℝ) =
      unitIntervalProbMeasure.map (weierstrassFun φ μ lam) := by rfl

/-- The canonical product probability space `(ℕ → ℝ, ⊗_n φ_* dθ)` carrying i.i.d. copies of `φ`. -/
@[nolint defsWithUnderscore]
def iidPhaseProdMeasure (φ : ℝ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ phaseLaw φ)

theorem iidPhaseProdMeasure_def (φ : ℝ → ℝ) :
    iidPhaseProdMeasure φ = Measure.infinitePi (fun _ : ℕ ↦ phaseLaw φ) := by rfl

/-- The random series `ω ↦ ∑' n, μ ^ n * ω n` on `ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def randomWeierstrassSeries (μ : ℝ) (ω : ℕ → ℝ) : ℝ := ∑' n : ℕ, μ ^ n * ω n

theorem randomWeierstrassSeries_def (μ : ℝ) :
    randomWeierstrassSeries μ = fun ω : ℕ → ℝ ↦ ∑' n : ℕ, μ ^ n * ω n := by rfl

/-- The limiting probability measure `m_μ`: the law of `∑' n, μ^n X_n` for i.i.d. `X_n ~ φ_* dθ`. -/
@[nolint defsWithUnderscore]
def iidWeierstrassLimitLaw (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (μ : ℝ) :
    ProbabilityMeasure ℝ := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (phaseLaw φ) := fun _ ↦
    isProbabilityMeasure_phaseLaw hφ_cont
  have : IsProbabilityMeasure (iidPhaseProdMeasure φ) := by
    rw [iidPhaseProdMeasure_def]; infer_instance
  have hmeas : Measurable (randomWeierstrassSeries μ) := by
    unfold randomWeierstrassSeries
    exact Measurable.tsum fun n ↦ measurable_const.mul (measurable_pi_apply n)
  exact ⟨(iidPhaseProdMeasure φ).map (randomWeierstrassSeries μ),
    isProbabilityMeasure_map_of_aemeasurable hmeas.aemeasurable⟩

theorem iidWeierstrassLimitLaw_coe (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (μ : ℝ) :
    (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) =
      (iidPhaseProdMeasure φ).map (randomWeierstrassSeries μ) := by rfl

/-! ### 2. Characteristic function of the i.i.d. random series -/

private lemma charFun_unitInterval_map {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    charFun (unitIntervalProbMeasure.map f) t =
      ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * f θ : ℂ)) := by
  rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  rw [unitIntervalProbMeasure, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; ring

private lemma phaseLaw_support_bdd {φ : ℝ → ℝ} (hφ_cont : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(phaseLaw φ), |x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  rw [phaseLaw, ae_map_iff hφ_cont.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  rw [unitIntervalProbMeasure, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun θ hθ ↦ by
    exact (by simpa [Real.norm_eq_abs] using hM θ hθ : |φ θ| ≤ M).trans (le_max_left M 0)

private lemma charFun_iidWeierstrassLimitLaw_tendsto {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
        ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((t * μ ^ n : ℝ) * (φ θ : ℂ))))
      atTop (𝓝 (charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) t)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (phaseLaw φ) := fun _ ↦
    isProbabilityMeasure_phaseLaw hφ_cont
  let P : Measure (ℕ → ℝ) := iidPhaseProdMeasure φ
  have : IsProbabilityMeasure P := by
    dsimp only [P]; rw [iidPhaseProdMeasure_def]; infer_instance
  have hmeas_S : Measurable (randomWeierstrassSeries μ) := by
    unfold randomWeierstrassSeries
    exact Measurable.tsum fun n ↦ measurable_const.mul (measurable_pi_apply n)
  rw [iidWeierstrassLimitLaw_coe, charFun_apply_real,
    integral_map hmeas_S.aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
  obtain ⟨M, _hM0, hMae⟩ := phaseLaw_support_bdd hφ_cont
  have hae_all : ∀ᵐ ω ∂P, ∀ n : ℕ, |ω n| ≤ M := by
    rw [ae_all_iff]; intro n
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω n) = phaseLaw φ :=
      (@_root_.measurePreserving_eval_infinitePi ℕ (fun _ ↦ ℝ) _
        (fun _ : ℕ ↦ phaseLaw φ) (fun _ ↦ isProbabilityMeasure_phaseLaw hφ_cont) n).map_eq
    have h1 : ∀ᵐ x ∂(P.map (fun ω : ℕ → ℝ ↦ ω n)), |x| ≤ M := hmap ▸ hMae
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h1
  have hpart_eq' (N : ℕ) : (∏ n ∈ Finset.range N,
      ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((t * μ ^ n : ℝ) * (φ θ : ℂ)))) =
      ∫ ω, Complex.exp (((t * ∑ n ∈ Finset.range N, μ ^ n * ω n : ℝ) : ℂ) * Complex.I) ∂P := by
    have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ) ↦ ω n) P :=
      @TauCeti.Probability.iIndepFun_eval_infinitePi ℕ (fun _ ↦ ℝ) _
        (fun _ : ℕ ↦ phaseLaw φ) (fun _ ↦ isProbabilityMeasure_phaseLaw hφ_cont)
    have hcomp : iIndepFun (fun (i : Fin N) (ω : ℕ → ℝ) ↦
        Complex.exp (((t * (μ ^ (i : ℕ) * ω i) : ℝ) : ℂ) * Complex.I)) P :=
      (hind.precomp Fin.val_injective).comp
        (fun i x ↦ Complex.exp (((t * (μ ^ (i : ℕ) * x) : ℝ) : ℂ) * Complex.I))
        (fun _ ↦ by fun_prop)
    have hprod_int : (∫ ω, ∏ i : Fin N,
        Complex.exp (((t * (μ ^ (i : ℕ) * ω i) : ℝ) : ℂ) * Complex.I) ∂P) =
        ∏ i : Fin N, ∫ ω, Complex.exp (((t * (μ ^ (i : ℕ) * ω i) : ℝ) : ℂ) * Complex.I) ∂P :=
      hcomp.integral_fun_prod_eq_prod_integral fun i ↦
        (by fun_prop : Continuous fun ω : ℕ → ℝ ↦
          Complex.exp (((t * (μ ^ (i : ℕ) * ω i) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
    have hcongr : (∫ ω, Complex.exp (((t * ∑ n ∈ Finset.range N, μ ^ n * ω n : ℝ) : ℂ) *
        Complex.I) ∂P) = ∫ ω, ∏ i : Fin N,
          Complex.exp (((t * (μ ^ (i : ℕ) * ω i) : ℝ) : ℂ) * Complex.I) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Fin.prod_univ_eq_prod_range (fun n ↦ Complex.exp (((t * (μ ^ n * ω n) : ℝ) : ℂ) *
        Complex.I)), ← Complex.exp_sum, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_mul]; push_cast; rfl
    rw [hcongr, hprod_int, Fin.prod_univ_eq_prod_range
      (fun n ↦ ∫ ω, Complex.exp (((t * (μ ^ n * ω n) : ℝ) : ℂ) * Complex.I) ∂P)]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω n) = phaseLaw φ :=
      (@_root_.measurePreserving_eval_infinitePi ℕ (fun _ ↦ ℝ) _
        (fun _ : ℕ ↦ phaseLaw φ) (fun _ ↦ isProbabilityMeasure_phaseLaw hφ_cont) n).map_eq
    have h1 : (∫ ω, Complex.exp (((t * (μ ^ n * ω n) : ℝ) : ℂ) * Complex.I) ∂P) =
        ∫ x, Complex.exp (((t * (μ ^ n * x) : ℝ) : ℂ) * Complex.I) ∂(phaseLaw φ) := by
      rw [← hmap, integral_map (measurable_pi_apply n).aemeasurable (by fun_prop : Continuous fun
        x : ℝ ↦ Complex.exp (((t * (μ ^ n * x) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable]
    rw [h1, phaseLaw, integral_map hφ_cont.aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (((t * (μ ^ n * x) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable,
      unitIntervalProbMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_congr fun θ _ ↦ by congr 1; push_cast; ring
  simp_rw [hpart_eq']
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦ ?_)
    (integrable_const (1 : ℝ)) (fun N ↦ Eventually.of_forall fun ω ↦ ?_) ?_
  · exact (by fun_prop : Continuous fun ω : ℕ → ℝ ↦
      Complex.exp (((t * ∑ n ∈ Finset.range N, μ ^ n * ω n : ℝ) : ℂ) *
        Complex.I)).aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [hae_all] with ω hω
    have hsum : Summable (fun n : ℕ ↦ μ ^ n * ω n) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hμ0.le hμ1).mul_right M) fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hμ0.le n)]
        exact mul_le_mul_of_nonneg_left (hω n) (pow_nonneg hμ0.le n)
    have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, μ ^ n * ω n) atTop
        (𝓝 (randomWeierstrassSeries μ ω)) := hsum.hasSum.tendsto_sum_nat
    have hlim2 := ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).continuousAt.tendsto).comp hlim
    exact hlim2.congr fun N ↦ by dsimp only [Function.comp_apply]; congr 1; push_cast; rfl

/-! ### 3. Weak convergence as `λ → ∞` -/

private lemma charFun_weierstrass_recurrence {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ 1) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℕ}
    (hlam : 1 ≤ lam) (t : ℝ) :
    ‖charFun (weierstrassOccupationProbMeasure φ hφ_cont hφ_per hμ0 hμ1 lam : Measure ℝ) t -
        (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * φ θ : ℂ))) *
        charFun (weierstrassOccupationProbMeasure φ hφ_cont hφ_per hμ0 hμ1 lam : Measure ℝ)
          (μ * t)‖ ≤
      ∫ θ in (0 : ℝ)..1, ‖transferOp lam (fun x ↦ Complex.exp (Complex.I * (t * φ x : ℂ))) θ -
        ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (t * φ x : ℂ))‖ := by
  let W := weierstrassFun φ μ lam
  have hW_cont : Continuous W :=
    weierstrassFun_continuous hφ_cont hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam
  have hW_per : Function.Periodic W 1 := weierstrassFun_periodic hφ_per μ lam
  have hauto : ∀ θ, W θ = φ θ + μ * W ((lam : ℝ) * θ) :=
    weierstrassFun_autosimilar hφ_cont hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam
  rw [weierstrassOccupationProbMeasure_coe, charFun_unitInterval_map hW_cont t,
    charFun_unitInterval_map hW_cont (μ * t)]
  let F : ℂ := ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (t * φ x : ℂ))
  have hcont_tr :
      Continuous (transferOp lam (fun x ↦ Complex.exp (Complex.I * (t * φ x : ℂ)))) := by
    rw [transferOp_def]; simp_rw [invBranch_apply]; fun_prop
  have hsplit : (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ))) =
      ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((μ * t : ℝ) * (W θ : ℂ))) *
        transferOp lam (fun x ↦ Complex.exp (Complex.I * (t * φ x : ℂ))) θ := by
    have h1 : (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ))) =
        ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((μ * t : ℝ) * (W ((lam : ℝ) * θ) : ℂ))) *
          Complex.exp (Complex.I * (t * φ θ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hauto θ, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1]
    exact integral_mul_comp_mul_eq_integral_mul_transferOp lam hlam
      (h₁ := fun x ↦ Complex.exp (Complex.I * ((μ * t : ℝ) * (W x : ℂ))))
      (h₂ := fun x ↦ Complex.exp (Complex.I * (t * φ x : ℂ)))
      (fun x ↦ by dsimp only; rw [hW_per x]) (by fun_prop) (by fun_prop)
  have hsub : (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (t * W θ : ℂ))) -
      F * (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((μ * t : ℝ) * (W θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((μ * t : ℝ) * (W θ : ℂ))) *
        (transferOp lam (fun x ↦ Complex.exp (Complex.I * (t * φ x : ℂ))) θ - F) := by
    rw [hsplit, mul_comm F, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    · exact ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * ((μ * t : ℝ) * (W θ : ℂ)))).mul hcont_tr).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * ((μ * t : ℝ) * (W θ : ℂ))) * F).intervalIntegrable _ _
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_mul, show Complex.I * ((μ * t : ℝ) * (W θ : ℂ)) = ((μ * t * W θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma tendsto_transferOp_sub_integral_zero {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun lam : ℕ ↦ ∫ θ in (0 : ℝ)..1,
        ‖transferOp lam g θ - ∫ x in (0 : ℝ)..1, g x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N 1, fun lam hlam ↦ ?_⟩
  have hlam1 : 1 ≤ lam := (le_max_right N 1).trans hlam
  have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
  have hlam_inv : (lam : ℝ)⁻¹ < δ := by
    have h1 : 1 / δ < (lam : ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hlam)
    rw [inv_lt_iff_one_lt_mul₀ hlam_pos]
    rwa [div_lt_iff₀ hδ0, mul_comm] at h1
  have hpt (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
      ‖transferOp lam g θ - ∫ x in (0 : ℝ)..1, g x‖ ≤ ε / 2 := by
    have hsplit_int : (∫ x in (0 : ℝ)..1, g x) =
        ((lam : ℝ) : ℂ)⁻¹ * ∑ a : Fin lam, ∫ u in (0 : ℝ)..1, g (invBranch lam a u) := by
      have h1 := integral_iterTransferOp lam 1 hlam1 hg.continuousOn
      rw [iterTransferOp_one] at h1
      rw [← h1]; simp_rw [transferOp_apply]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum
          (f := fun a : Fin lam ↦ fun u : ℝ ↦ g (invBranch lam a u))
          fun a _ ↦ (hg.comp (by rw [invBranch_def]; fun_prop)).intervalIntegrable _ _]
    rw [transferOp_apply, hsplit_int, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_natCast]
    calc ((lam : ℝ))⁻¹ * ‖∑ a : Fin lam, (g (invBranch lam a θ) -
            ∫ u in (0 : ℝ)..1, g (invBranch lam a u))‖
        ≤ ((lam : ℝ))⁻¹ * ∑ a : Fin lam, ‖g (invBranch lam a θ) -
            ∫ u in (0 : ℝ)..1, g (invBranch lam a u)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((lam : ℝ))⁻¹ * ∑ _a : Fin lam, (ε / 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
          have hcont_g : Continuous (fun u : ℝ ↦ g (invBranch lam a u)) :=
            hg.comp (by rw [invBranch_def]; fun_prop)
          have hsub : g (invBranch lam a θ) - ∫ u in (0 : ℝ)..1, g (invBranch lam a u) =
              ∫ u in (0 : ℝ)..1, (g (invBranch lam a θ) - g (invBranch lam a u)) := by
            symm
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hcont_g.intervalIntegrable _ _),
              intervalIntegral.integral_const, sub_zero, one_smul]
          rw [hsub]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            fun u hu ↦ ?_).trans_eq (by simp)
          rw [uIoc_of_le zero_le_one] at hu
          have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
          have hd : dist (invBranch lam a θ) (invBranch lam a u) < δ := by
            rw [Real.dist_eq, invBranch_apply, invBranch_apply, ← sub_div, add_sub_add_left_eq_sub,
              abs_div, abs_of_pos hlam_pos]
            calc |θ - u| / (lam : ℝ) ≤ 1 / (lam : ℝ) := by
                  gcongr; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, huIcc.1, huIcc.2]
              _ = (lam : ℝ)⁻¹ := one_div _
              _ < δ := hlam_inv
          rw [← dist_eq_norm]
          exact (hδ _ (invBranch_mem_Icc lam (by omega) a hθ) _
            (invBranch_mem_Icc lam (by omega) a huIcc) hd).le
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hlam_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ ↦ norm_nonneg _)]
  have hcont_tr : Continuous (transferOp lam g) := by
    rw [transferOp_def]; simp_rw [invBranch_apply]; fun_prop
  have hle : (∫ θ in (0 : ℝ)..1, ‖transferOp lam g θ - ∫ x in (0 : ℝ)..1, g x‖) ≤ ε / 2 :=
    (intervalIntegral.integral_mono_on zero_le_one
      (((hcont_tr.sub continuous_const).norm).intervalIntegrable _ _)
      intervalIntegrable_const hpt).trans_eq (by simp)
  linarith

/-! ### 4. Polynomial decay of the limiting characteristic function -/

private lemma exists_nonvanishing_deriv_subinterval {φ : ℝ → ℝ} {a b : ℝ}
    (hanal : ∀ x ∈ Icc a b, AnalyticAt ℝ φ x)
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, φ x ≠ φ y) :
    ∃ a₁ b₁ : ℝ, a ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ b ∧ ∃ c > 0, ∀ x ∈ Icc a₁ b₁, c ≤ |deriv φ x| := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc
  have hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ φ z := fun z hz ↦ (hanal z hz).differentiableAt
  have hcont : ContinuousOn φ (Icc a b) := fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt
  have hderiv_ne : ∃ z₀ ∈ Ioo a b, deriv φ z₀ ≠ 0 := by
    rcases lt_or_gt_of_ne (show x ≠ y from fun h ↦ hxy (h ▸ rfl)) with hlt | hlt
    · obtain ⟨z₀, hz₀, hdz⟩ := exists_deriv_eq_slope φ hlt
        (hcont.mono (Icc_subset_Icc hx.1 hy.2))
        (fun z hz ↦ (hdiff z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).differentiableWithinAt)
      refine ⟨z₀, ⟨hx.1.trans_lt hz₀.1, hz₀.2.trans_le hy.2⟩, ?_⟩
      rw [hdz]; exact div_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hlt.ne')
    · obtain ⟨z₀, hz₀, hdz⟩ := exists_deriv_eq_slope φ hlt
        (hcont.mono (Icc_subset_Icc hy.1 hx.2))
        (fun z hz ↦ (hdiff z ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.2⟩).differentiableWithinAt)
      refine ⟨z₀, ⟨hy.1.trans_lt hz₀.1, hz₀.2.trans_le hx.2⟩, ?_⟩
      rw [hdz]; exact div_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hlt.ne')
  obtain ⟨z₀, hz₀, hdz₀⟩ := hderiv_ne
  have hcont_d : ContinuousAt (deriv φ) z₀ := (hanal z₀ ⟨hz₀.1.le, hz₀.2.le⟩).deriv.continuousAt
  have hc0 : 0 < |deriv φ z₀| / 2 := half_pos (abs_pos.mpr hdz₀)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont_d (|deriv φ z₀| / 2) hc0
  let r := min (δ / 2) (min (z₀ - a) (b - z₀) / 2)
  have hr0 : 0 < r :=
    lt_min (half_pos hδ0) (half_pos (lt_min (sub_pos.mpr hz₀.1) (sub_pos.mpr hz₀.2)))
  have hr_le : r ≤ min (z₀ - a) (b - z₀) / 2 := min_le_right _ _
  have hr_a : r ≤ (z₀ - a) / 2 :=
    hr_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
  have hr_b : r ≤ (b - z₀) / 2 :=
    hr_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
  refine ⟨z₀ - r, z₀ + r, by linarith, by linarith, by linarith,
    |deriv φ z₀| / 2, hc0, fun z hz ↦ ?_⟩
  have hdist : dist z z₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    have hrδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ0)
    constructor <;> linarith [hz.1, hz.2]
  have hnear := hδ hdist
  rw [Real.dist_eq] at hnear
  linarith [abs_sub_abs_le_abs_sub (deriv φ z₀) (deriv φ z),
    show |deriv φ z₀ - deriv φ z| = |deriv φ z - deriv φ z₀| from abs_sub_comm _ _]

private lemma osc_integral_subinterval_le {φ : ℝ → ℝ} {a₁ b₁ c : ℝ} (hab : a₁ < b₁) (hc : 0 < c)
    (hanal : ∀ x ∈ Icc a₁ b₁, AnalyticAt ℝ φ x) (hge : ∀ x ∈ Icc a₁ b₁, c ≤ |deriv φ x|) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, t ≠ 0 →
      ‖∫ θ in a₁..b₁, Complex.exp (Complex.I * (t * φ θ : ℂ))‖ ≤ K / |t| := by
  let dφ : ℝ → ℝ := deriv φ
  let ddφ : ℝ → ℝ := deriv (deriv φ)
  have hφ' : ContinuousOn dφ (Icc a₁ b₁) :=
    fun x hx ↦ (hanal x hx).deriv.continuousAt.continuousWithinAt
  have hφ'' : ContinuousOn ddφ (Icc a₁ b₁) :=
    fun x hx ↦ (hanal x hx).deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ''
  let K : ℝ := 2 / c + (b₁ - a₁) * (max M₂ 0 / c ^ 2) + 1
  refine ⟨K, by positivity, fun t ht ↦ ?_⟩
  let u : ℝ → ℂ := fun θ ↦ (Complex.I * (t : ℂ) * (dφ θ : ℂ))⁻¹
  let v : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (t * φ θ : ℂ))
  have hderiv_ne (θ : ℝ) (hθ : θ ∈ Icc a₁ b₁) : dφ θ ≠ 0 :=
    abs_pos.mp (hc.trans_le (hge θ hθ))
  have hv_deriv (θ : ℝ) (hθ : θ ∈ uIcc a₁ b₁) :
      HasDerivAt v (Complex.I * (t : ℂ) * (dφ θ : ℂ) * v θ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * ((t : ℂ) * (φ x : ℂ)))
        (Complex.I * ((t : ℂ) * (dφ θ : ℂ))) θ := by
      have hφd := (hanal θ (uIcc_of_le hab.le ▸ hθ)).differentiableAt.hasDerivAt
      exact ((hφd.ofReal_comp).const_mul (t : ℂ)).const_mul Complex.I
    simpa [v, mul_comm (Complex.exp _), mul_assoc] using h1.cexp
  have hu_deriv (θ : ℝ) (hθ : θ ∈ uIcc a₁ b₁) :
      HasDerivAt u (-((Complex.I * (t : ℂ) * (ddφ θ : ℂ)) /
        (Complex.I * (t : ℂ) * (dφ θ : ℂ)) ^ 2)) θ := by
    have hθ' : θ ∈ Icc a₁ b₁ := uIcc_of_le hab.le ▸ hθ
    have hdφ' := (hanal θ hθ').deriv.differentiableAt.hasDerivAt
    have hinv_real : HasDerivAt (fun x : ℝ ↦ (dφ x)⁻¹) (-(ddφ θ) / (dφ θ) ^ 2) θ :=
      hdφ'.inv (hderiv_ne θ hθ')
    have hinv_c : HasDerivAt (fun x : ℝ ↦ (Complex.I * (t : ℂ))⁻¹ * (((dφ x)⁻¹ : ℝ) : ℂ))
        ((Complex.I * (t : ℂ))⁻¹ * ((-(ddφ θ) / (dφ θ) ^ 2 : ℝ) : ℂ)) θ :=
      (hinv_real.ofReal_comp).const_mul (Complex.I * (t : ℂ))⁻¹
    have hu_eq : u = fun x : ℝ ↦ (Complex.I * (t : ℂ))⁻¹ * (((dφ x)⁻¹ : ℝ) : ℂ) := by
      funext x; dsimp only [u]; rw [mul_inv, Complex.ofReal_inv]
    have hval_eq : (Complex.I * (t : ℂ))⁻¹ * ((-(ddφ θ) / (dφ θ) ^ 2 : ℝ) : ℂ) =
        -((Complex.I * (t : ℂ) * (ddφ θ : ℂ)) / (Complex.I * (t : ℂ) * (dφ θ : ℂ)) ^ 2) := by
      have hIt : Complex.I * (t : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
      have hd0 : (dφ θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hderiv_ne θ hθ')
      push_cast; field_simp [hIt, hd0]
    rw [hu_eq, ← hval_eq]
    exact hinv_c
  have hcongr : (∫ θ in a₁..b₁, v θ) =
      ∫ θ in a₁..b₁, u θ * (Complex.I * (t : ℂ) * (dφ θ : ℂ) * v θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hθ' : θ ∈ Icc a₁ b₁ := uIcc_of_le hab.le ▸ hθ
    have hden_ne : Complex.I * (t : ℂ) * (dφ θ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht))
        (Complex.ofReal_ne_zero.mpr (hderiv_ne θ hθ'))
    simp only [u, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  have hu'_cont : ContinuousOn (fun θ ↦ -((Complex.I * (t : ℂ) * (ddφ θ : ℂ)) /
      (Complex.I * (t : ℂ) * (dφ θ : ℂ)) ^ 2)) (Icc a₁ b₁) := by
    refine ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'')).div
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ')).pow 2)
      fun θ hθ ↦ pow_ne_zero 2 (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr ht)) (Complex.ofReal_ne_zero.mpr (hderiv_ne θ hθ)))).neg
  have hv'_cont :
      ContinuousOn (fun θ ↦ Complex.I * (t : ℂ) * (dφ θ : ℂ) * v θ) (Icc a₁ b₁) := by
    have hφ_cont : ContinuousOn φ (Icc a₁ b₁) :=
      fun x hx ↦ (hanal x hx).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ')).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    (hu'_cont.intervalIntegrable_of_Icc hab.le) (hv'_cont.intervalIntegrable_of_Icc hab.le)
  rw [hcongr, hibp]
  have hv_norm (θ : ℝ) : ‖v θ‖ = 1 := by
    dsimp [v]; rw [show Complex.I * ((t : ℂ) * (φ θ : ℂ)) = ((t * φ θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hu_norm (θ : ℝ) (hθ : θ ∈ Icc a₁ b₁) : ‖u θ‖ ≤ 1 / (c * |t|) := by
    dsimp [u]; rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, one_div]
    exact inv_anti₀ (mul_pos hc (abs_pos.mpr ht))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hge θ hθ) (abs_nonneg t))
  have hterm_int : ‖∫ θ in a₁..b₁, (-((Complex.I * (t : ℂ) * (ddφ θ : ℂ)) /
      (Complex.I * (t : ℂ) * (dφ θ : ℂ)) ^ 2)) * v θ‖ ≤
      ((b₁ - a₁) * (max M₂ 0 / c ^ 2)) / |t| := by
    have hpt (θ : ℝ) (hθ : θ ∈ uIoc a₁ b₁) :
        ‖(-((Complex.I * (t : ℂ) * (ddφ θ : ℂ)) /
          (Complex.I * (t : ℂ) * (dφ θ : ℂ)) ^ 2)) * v θ‖ ≤
          (max M₂ 0 / c ^ 2) / |t| := by
      have hθ' : θ ∈ Icc a₁ b₁ := ⟨(uIoc_of_le hab.le ▸ hθ).1.le, (uIoc_of_le hab.le ▸ hθ).2⟩
      rw [norm_mul, hv_norm, mul_one, norm_neg, norm_div, norm_pow, norm_mul, norm_mul,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
      have hden_pos : 0 < |t| * c ^ 2 := mul_pos (abs_pos.mpr ht) (sq_pos_of_pos hc)
      calc |t| * |ddφ θ| / (|t| ^ 2 * |dφ θ| ^ 2)
          = |ddφ θ| / (|t| * |dφ θ| ^ 2) := by
            have ht0 : |t| ≠ 0 := abs_ne_zero.mpr ht
            field_simp [ht0]
        _ ≤ max M₂ 0 / (|t| * c ^ 2) :=
            div_le_div₀ (le_max_right _ _) ((hM₂ θ hθ').trans (le_max_left _ _)) hden_pos
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hge θ hθ') 2) (abs_nonneg t))
        _ = (max M₂ 0 / c ^ 2) / |t| := by rw [div_div, mul_comm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
    rw [abs_of_pos (sub_pos.mpr hab)]; ring
  calc ‖u b₁ * v b₁ - u a₁ * v a₁ - _‖
      ≤ ‖u b₁ * v b₁ - u a₁ * v a₁‖ + ‖∫ θ in a₁..b₁, _‖ := norm_sub_le _ _
    _ ≤ (‖u b₁ * v b₁‖ + ‖u a₁ * v a₁‖) + ((b₁ - a₁) * (max M₂ 0 / c ^ 2)) / |t| :=
        add_le_add (norm_sub_le _ _) hterm_int
    _ ≤ (1 / (c * |t|) + 1 / (c * |t|)) + ((b₁ - a₁) * (max M₂ 0 / c ^ 2)) / |t| := by
        rw [norm_mul, hv_norm, mul_one, norm_mul, hv_norm, mul_one]
        exact add_le_add (add_le_add (hu_norm b₁ ⟨hab.le, le_rfl⟩) (hu_norm a₁ ⟨le_rfl, hab.le⟩))
          le_rfl
    _ ≤ K / |t| := by
        have ht0 : 0 < |t| := abs_pos.mpr ht
        have hsum : (1 / (c * |t|) + 1 / (c * |t|)) + ((b₁ - a₁) * (max M₂ 0 / c ^ 2)) / |t| =
            (2 / c + (b₁ - a₁) * (max M₂ 0 / c ^ 2)) / |t| := by
          field_simp [hc.ne', ht0.ne']; ring
        rw [hsum]; dsimp [K]
        exact div_le_div_of_nonneg_right (by linarith) ht0.le

/-! ### 5. Theorem A.1 (`thm:largelim`) -/

/-- **Theorem A.1 (`thm:largelim`, `CCrystals.tex:1007-1036`)**: for `0 < μ < 1` and a continuous
`1`-periodic phase `φ` that is real-analytic and non-constant on some closed interval
`[a, b] ⊆ [0, 1]`, the Weierstrass occupation measures `(W_{μ,λ})_* dθ` converge weakly as
`λ → ∞` to the law `m_μ` of the i.i.d. random series `∑' n, μ^n X_n` (`X_n ~ φ_* dθ`), and `m_μ`
enjoys polynomial Fourier decay `|charFun m_μ ξ| ≤ C |ξ|^{-ρ}`. -/
theorem large_lacunarity_limit {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ 1) {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hanal : ∀ x ∈ Icc a b, AnalyticAt ℝ φ x)
    (hnc : ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, φ x ≠ φ y)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun lam : ℕ ↦ weierstrassOccupationProbMeasure φ hφ_cont hφ_per hμ0 hμ1 lam)
      atTop (𝓝 (iidWeierstrassLimitLaw φ hφ_cont μ)) ∧
      (∃ (ρ C T : ℝ), 0 < ρ ∧ 0 < C ∧ 1 ≤ T ∧ ∀ ξ : ℝ, T ≤ |ξ| →
        ‖charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) ξ‖ ≤ C * |ξ| ^ (-ρ)) := by
  let F : ℝ → ℂ := fun s ↦ ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (s * φ θ : ℂ))
  have hF_le (s : ℝ) : ‖F s‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦ by
      rw [show Complex.I * ((s : ℂ) * (φ θ : ℂ)) = ((s * φ θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]).trans_eq (by simp)
  constructor
  · refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hφ_cont.continuousOn
    let M₁ := max M 0
    have hφ_bd (x : ℝ) : |φ x| ≤ M₁ := by
      obtain ⟨y, hy, hyx⟩ := hφ_per.exists_mem_Ico₀ zero_lt_one x
      rw [hyx]
      exact (by simpa [Real.norm_eq_abs] using hM y ⟨hy.1, hy.2.le⟩ : |φ y| ≤ M).trans
        (le_max_left M 0)
    have hW_bd (lam : ℕ) (θ : ℝ) : |weierstrassFun φ μ lam θ| ≤ M₁ / (1 - μ) := by
      rw [weierstrassFun_apply]
      have hsum : Summable (fun j : ℕ ↦ μ ^ j * M₁) :=
        (summable_geometric_of_lt_one hμ0.le hμ1).mul_right M₁
      have hterm (j : ℕ) : ‖μ ^ j * φ ((lam ^ j : ℕ) * θ)‖ ≤ μ ^ j * M₁ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hμ0.le j)]
        exact mul_le_mul_of_nonneg_left (hφ_bd _) (pow_nonneg hμ0.le j)
      have hsum_norm : Summable (fun j : ℕ ↦ ‖μ ^ j * φ ((lam ^ j : ℕ) * θ)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum
      have h1 : ‖∑' j : ℕ, μ ^ j * φ ((lam ^ j : ℕ) * θ)‖ ≤ ∑' j : ℕ, μ ^ j * M₁ :=
        (norm_tsum_le_tsum_norm hsum_norm).trans (Summable.tsum_le_tsum hterm hsum_norm hsum)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans_eq ?_
      rw [tsum_mul_right, tsum_geometric_of_lt_one hμ0.le hμ1, div_eq_inv_mul, mul_comm]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hprod_lim :=
      Metric.tendsto_atTop.mp (charFun_iidWeierstrassLimitLaw_tendsto hφ_cont hμ0 hμ1 t)
        (ε / 3) (by positivity)
    obtain ⟨K₁, hK₁⟩ := hprod_lim
    have hpow_lim : Tendsto (fun K : ℕ ↦ |t| * μ ^ K * (M₁ / (1 - μ))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).const_mul |t|).mul_const
        (M₁ / (1 - μ))
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 3) (by positivity)
    let K := max K₁ K₂
    have hK_prod : dist (∏ n ∈ Finset.range K, F (t * μ ^ n))
        (charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) t) < ε / 3 :=
      hK₁ K (le_max_left K₁ K₂)
    have hK_tail : |t| * μ ^ K * (M₁ / (1 - μ)) < ε / 3 := by
      have h := hK₂ K (le_max_right K₁ K₂)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
        0 ≤ |t| * μ ^ K * (M₁ / (1 - μ)))] at h
    have herr_lim : Tendsto (fun lam : ℕ ↦ ∑ j ∈ Finset.range K, ∫ θ in (0 : ℝ)..1,
        ‖transferOp lam (fun x ↦ Complex.exp (Complex.I * ((t * μ ^ j : ℝ) * (φ x : ℂ)))) θ -
          F (t * μ ^ j)‖) atTop (𝓝 0) := by
      have hsum_tend : ∀ m : ℕ, Tendsto (fun lam : ℕ ↦ ∑ j ∈ Finset.range m, ∫ θ in (0 : ℝ)..1,
          ‖transferOp lam (fun x ↦ Complex.exp (Complex.I * ((t * μ ^ j : ℝ) * (φ x : ℂ)))) θ -
            F (t * μ ^ j)‖) atTop (𝓝 0) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          have hstep := tendsto_transferOp_sub_integral_zero
            (g := fun x : ℝ ↦ Complex.exp (Complex.I * ((t * μ ^ m : ℝ) * (φ x : ℂ))))
            (by fun_prop)
          simpa only [F, add_zero] using ih.add hstep
      exact hsum_tend K
    obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp herr_lim (ε / 3) (by positivity)
    refine ⟨max L₀ 1, fun lam hlam ↦ ?_⟩
    have hlam1 : 1 ≤ lam := (le_max_right L₀ 1).trans hlam
    let c := fun s : ℝ ↦
      charFun (weierstrassOccupationProbMeasure φ hφ_cont hφ_per hμ0 hμ1 lam : Measure ℝ) s
    have hiter (k : ℕ) : ‖c t - (∏ j ∈ Finset.range k, F (t * μ ^ j)) * c (t * μ ^ k)‖ ≤
        ∑ j ∈ Finset.range k, ∫ θ in (0 : ℝ)..1,
          ‖transferOp lam (fun x ↦ Complex.exp (Complex.I * ((t * μ ^ j : ℝ) * (φ x : ℂ)))) θ -
            F (t * μ ^ j)‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hstep := charFun_weierstrass_recurrence hφ_cont hφ_per hμ0 hμ1 hlam1 (t * μ ^ k)
        have hmu_eq : μ * (t * μ ^ k) = t * μ ^ (k + 1) := by rw [pow_succ]; ring
        rw [hmu_eq] at hstep
        have hprod_le : ‖∏ j ∈ Finset.range k, F (t * μ ^ j)‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hF_le _)
        calc ‖c t - (∏ j ∈ Finset.range k, F (t * μ ^ j)) * F (t * μ ^ k) * c (t * μ ^ (k + 1))‖
            = ‖(c t - (∏ j ∈ Finset.range k, F (t * μ ^ j)) * c (t * μ ^ k)) +
                (∏ j ∈ Finset.range k, F (t * μ ^ j)) *
                  (c (t * μ ^ k) - F (t * μ ^ k) * c (t * μ ^ (k + 1)))‖ := by congr 1; ring
          _ ≤ ‖c t - (∏ j ∈ Finset.range k, F (t * μ ^ j)) * c (t * μ ^ k)‖ +
                ‖(∏ j ∈ Finset.range k, F (t * μ ^ j)) *
                  (c (t * μ ^ k) - F (t * μ ^ k) * c (t * μ ^ (k + 1)))‖ := norm_add_le _ _
          _ ≤ (∑ j ∈ Finset.range k, _) + 1 * ∫ θ in (0 : ℝ)..1,
                ‖transferOp lam
                    (fun x ↦ Complex.exp (Complex.I * ((t * μ ^ k : ℝ) * (φ x : ℂ)))) θ -
                  F (t * μ ^ k)‖ := by
              rw [norm_mul]
              exact add_le_add ih (mul_le_mul hprod_le hstep (norm_nonneg _) zero_le_one)
          _ = _ := by rw [one_mul]
    have hcK_sub : ‖c (t * μ ^ K) - 1‖ ≤ |t| * μ ^ K * (M₁ / (1 - μ)) := by
      dsimp [c]; rw [weierstrassOccupationProbMeasure_coe, charFun_unitInterval_map
        (weierstrassFun_continuous hφ_cont hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam)]
      have hW_c : Continuous (weierstrassFun φ μ lam) :=
        weierstrassFun_continuous hφ_cont hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam
      have h1 : (∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * ((t * μ ^ K : ℝ) *
            (weierstrassFun φ μ lam θ : ℂ)))) - 1 =
          ∫ θ in (0 : ℝ)..1, (Complex.exp (Complex.I * ((t * μ ^ K : ℝ) *
            (weierstrassFun φ μ lam θ : ℂ))) - 1) := by
        symm
        rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * ((t * μ ^ K : ℝ) *
            (weierstrassFun φ μ lam θ : ℂ)))).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |t| * μ ^ K * (M₁ / (1 - μ)))
        fun θ _ ↦ ?_).trans_eq (by simp)
      have hcexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
        have h2 : Complex.exp (Complex.I * (x : ℂ)) - 1 =
            2 * Complex.I * Complex.exp ((x / 2 : ℝ) * Complex.I) * (Real.sin (x / 2) : ℂ) := by
          rw [show Complex.I * (x : ℂ) = ((2 * (x / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_two_mul,
            show Real.cos (2 * (x / 2)) = 1 - 2 * Real.sin (x / 2) ^ 2 by
              rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (x / 2)]]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [h2, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| :=
              mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
          _ = |x| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
      rw [show Complex.I * ((t * μ ^ K : ℝ) * (weierstrassFun φ μ lam θ : ℂ)) =
        Complex.I * ((t * μ ^ K * weierstrassFun φ μ lam θ : ℝ) : ℂ) by push_cast; ring]
      refine (hcexp (t * μ ^ K * weierstrassFun φ μ lam θ)).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hμ0.le K)]
      exact mul_le_mul_of_nonneg_left (hW_bd lam θ) (by positivity)
    have herr_lt : (∑ j ∈ Finset.range K, ∫ θ in (0 : ℝ)..1,
        ‖transferOp lam (fun x ↦ Complex.exp (Complex.I * ((t * μ ^ j : ℝ) * (φ x : ℂ)))) θ -
          F (t * μ ^ j)‖) < ε / 3 := by
      have h := hL₀ lam ((le_max_left L₀ 1).trans hlam)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)] at h
    have hprod_le : ‖∏ j ∈ Finset.range K, F (t * μ ^ j)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hF_le _)
    have htri : ‖c t - ∏ j ∈ Finset.range K, F (t * μ ^ j)‖ < 2 * ε / 3 := by
      calc ‖c t - ∏ j ∈ Finset.range K, F (t * μ ^ j)‖
          = ‖(c t - (∏ j ∈ Finset.range K, F (t * μ ^ j)) * c (t * μ ^ K)) +
              (∏ j ∈ Finset.range K, F (t * μ ^ j)) * (c (t * μ ^ K) - 1)‖ := by congr 1; ring
        _ ≤ ‖c t - (∏ j ∈ Finset.range K, F (t * μ ^ j)) * c (t * μ ^ K)‖ +
              ‖(∏ j ∈ Finset.range K, F (t * μ ^ j)) * (c (t * μ ^ K) - 1)‖ := norm_add_le _ _
        _ ≤ (∑ j ∈ Finset.range K, _) + 1 * ‖c (t * μ ^ K) - 1‖ := by
            rw [norm_mul]
            exact add_le_add (hiter K) (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
        _ < ε / 3 + ε / 3 := by rw [one_mul]; linarith
        _ = 2 * ε / 3 := by ring
    calc dist (c t) (charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) t)
        ≤ dist (c t) (∏ j ∈ Finset.range K, F (t * μ ^ j)) +
            dist (∏ j ∈ Finset.range K, F (t * μ ^ j))
              (charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) t) := dist_triangle _ _ _
      _ < 2 * ε / 3 + ε / 3 := add_lt_add (by rwa [dist_eq_norm]) hK_prod
      _ = ε := by ring
  · obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, c, hc, hge⟩ := exists_nonvanishing_deriv_subinterval hanal hnc
    obtain ⟨K, _hK0, hK⟩ := osc_integral_subinterval_le hab₁ hc
      (fun x hx ↦ hanal x ⟨ha₁.trans hx.1, hx.2.trans hb₁⟩) hge
    let δ := (b₁ - a₁) / 2
    have hδ0 : 0 < δ := half_pos (sub_pos.mpr hab₁)
    have hδ1 : δ < 1 := by dsimp [δ]; linarith [ha0, hb1]
    let T := max 1 (K / δ)
    have hT1 : 1 ≤ T := le_max_left _ _
    have hF_contr (s : ℝ) (hs : T ≤ |s|) : ‖F s‖ ≤ 1 - δ := by
      have hs0 : s ≠ 0 := abs_pos.mp (lt_of_lt_of_le (zero_lt_one.trans_le hT1) hs)
      have hint_cont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (s * φ θ : ℂ))) := by
        fun_prop
      have hsplit : F s = (∫ θ in (0 : ℝ)..a₁, Complex.exp (Complex.I * (s * φ θ : ℂ))) +
          (∫ θ in a₁..b₁, Complex.exp (Complex.I * (s * φ θ : ℂ))) +
          (∫ θ in b₁..1, Complex.exp (Complex.I * (s * φ θ : ℂ))) := by
        dsimp [F]
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable 0 a₁) (hint_cont.intervalIntegrable a₁ b₁),
          intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable 0 b₁) (hint_cont.intervalIntegrable b₁ 1)]
      have hnorm1 (θ : ℝ) : ‖Complex.exp (Complex.I * (s * φ θ : ℂ))‖ = 1 := by
        rw [show Complex.I * ((s : ℂ) * (φ θ : ℂ)) = ((s * φ θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hL : ‖∫ θ in (0 : ℝ)..a₁, Complex.exp (Complex.I * (s * φ θ : ℂ))‖ ≤ a₁ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          fun θ _ ↦ (hnorm1 θ).le).trans_eq ?_
        rw [one_mul, sub_zero, abs_of_nonneg (ha0.trans ha₁)]
      have hR : ‖∫ θ in b₁..1, Complex.exp (Complex.I * (s * φ θ : ℂ))‖ ≤ 1 - b₁ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          fun θ _ ↦ (hnorm1 θ).le).trans_eq ?_
        rw [one_mul, abs_of_nonneg (by linarith [hb₁, hb1])]
      have hM : ‖∫ θ in a₁..b₁, Complex.exp (Complex.I * (s * φ θ : ℂ))‖ ≤ δ := by
        refine (hK s hs0).trans ?_
        rw [div_le_iff₀ (abs_pos.mpr hs0)]
        have hKs : K / δ ≤ |s| := (le_max_right 1 (K / δ)).trans hs
        rw [div_le_iff₀ hδ0] at hKs; linarith
      calc ‖F s‖ ≤ ‖(∫ θ in (0 : ℝ)..a₁, _) + (∫ θ in a₁..b₁, _)‖ + ‖∫ θ in b₁..1, _‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ (‖∫ θ in (0 : ℝ)..a₁, _‖ + ‖∫ θ in a₁..b₁, _‖) + ‖∫ θ in b₁..1, _‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (a₁ + δ) + (1 - b₁) := add_le_add (add_le_add hL hM) hR
        _ = 1 - δ := by dsimp [δ]; ring
    let ρ : ℝ := -Real.log (1 - δ) / (-Real.log μ)
    have hlog_num : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    have hlog_den : 0 < -Real.log μ := neg_pos.mpr (Real.log_neg hμ0 hμ1)
    have hρ0 : 0 < ρ := div_pos hlog_num hlog_den
    refine ⟨ρ, (1 - δ)⁻¹ * T ^ ρ, T, hρ0, by positivity, hT1, fun ξ hξ ↦ ?_⟩
    have hξ0 : 0 < |ξ| := lt_of_lt_of_le (zero_lt_one.trans_le hT1) hξ
    let N : ℕ := Nat.floor (Real.log (|ξ| / T) / (-Real.log μ))
    have hdiv_ge : 1 ≤ |ξ| / T := (one_le_div (zero_lt_one.trans_le hT1)).mpr hξ
    have hlog_nn : 0 ≤ Real.log (|ξ| / T) / (-Real.log μ) :=
      div_nonneg (Real.log_nonneg hdiv_ge) hlog_den.le
    have hN_le : (N : ℝ) ≤ Real.log (|ξ| / T) / (-Real.log μ) := Nat.floor_le hlog_nn
    have hN_gt : Real.log (|ξ| / T) / (-Real.log μ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hchar_le : ‖charFun (iidWeierstrassLimitLaw φ hφ_cont μ : Measure ℝ) ξ‖ ≤
        (1 - δ) ^ N := by
      have hlim := (charFun_iidWeierstrassLimitLaw_tendsto hφ_cont hμ0 hμ1 ξ).norm
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      rw [norm_prod]
      have hsplit' : ∏ n ∈ Finset.range M, ‖F (ξ * μ ^ n)‖ ≤
          ∏ n ∈ Finset.range N, ‖F (ξ * μ ^ n)‖ := by
        have hsub : Finset.range N ⊆ Finset.range M := Finset.range_mono hM
        rw [← Finset.prod_sdiff hsub]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hF_le _))
      refine hsplit'.trans ?_
      calc ∏ n ∈ Finset.range N, ‖F (ξ * μ ^ n)‖
          ≤ ∏ _n ∈ Finset.range N, (1 - δ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ hF_contr _ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hμ0.le n)]
            have hn_le : (n : ℝ) ≤ Real.log (|ξ| / T) / (-Real.log μ) :=
              (by exact_mod_cast (Finset.mem_range.mp hn).le : (n : ℝ) ≤ N).trans hN_le
            have h1 : (n : ℝ) * (-Real.log μ) ≤ Real.log (|ξ| / T) :=
              (le_div_iff₀ hlog_den).mp hn_le
            have h2 : Real.exp ((n : ℝ) * Real.log μ) ≥ T / |ξ| := by
              rw [show (n : ℝ) * Real.log μ = -((n : ℝ) * (-Real.log μ)) by ring, Real.exp_neg,
                ← inv_div, ← Real.exp_log (div_pos hξ0 (zero_lt_one.trans_le hT1))]
              exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h1)
            have hpow : μ ^ n = Real.exp ((n : ℝ) * Real.log μ) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hμ0, mul_comm]
            rw [hpow]
            have h3 := mul_le_mul_of_nonneg_left h2 hξ0.le
            rwa [mul_div_cancel₀ _ hξ0.ne'] at h3
        _ = (1 - δ) ^ N := by rw [Finset.prod_const, Finset.card_range]
    refine hchar_le.trans ?_
    have hpow_le : (1 - δ) ^ ((N : ℝ) + 1) ≤ (|ξ| / T) ^ (-ρ) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < 1 - δ),
        Real.rpow_def_of_pos (div_pos hξ0 (zero_lt_one.trans_le hT1))]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Real.log (|ξ| / T) * (-ρ) =
          Real.log (1 - δ) * (Real.log (|ξ| / T) / (-Real.log μ)) := by
        dsimp [ρ]; field_simp [hlog_den.ne']
      rw [h1]
      exact mul_le_mul_of_nonpos_left hN_gt.le (Real.log_nonpos (by linarith) (by linarith))
    have h1δ_pos : 0 < 1 - δ := by linarith
    calc (1 - δ) ^ N = (1 - δ)⁻¹ * (1 - δ) ^ ((N : ℝ) + 1) := by
          rw [Real.rpow_add h1δ_pos, Real.rpow_natCast, Real.rpow_one]
          field_simp [h1δ_pos.ne']
      _ ≤ (1 - δ)⁻¹ * (|ξ| / T) ^ (-ρ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (1 - δ)⁻¹ * T ^ ρ * |ξ| ^ (-ρ) := by
          rw [Real.div_rpow hξ0.le (zero_lt_one.trans_le hT1).le,
            Real.rpow_neg (zero_lt_one.trans_le hT1).le, div_inv_eq_mul]; ring

end Papers.arxiv_2608_27326
