module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14695.RepresenterFactorization
public import Papers.arxiv_2610_14695.RepresenterSetup
public import Papers.arxiv_2610_14695.SieveGram

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Sieve Misspecification Error and Relevance-Free Bias

This module formalizes the sieve misspecification error and uniform `O(1)` bias bounds of
Section 5.5 (Proposition 5.1) and Appendix C.11 (Appendix Proposition C.1) of Michael Bücker's
"The price of a weak shadow variable: inference under nonignorable missingness as relevance
vanishes" (`arXiv:2610.14695v3`), building on `Papers.arxiv_2610_14695.SieveGram`:

- **Sieve approximation error**: `sieveApproxError` and exact residual identification
  `representerFn_sub_proj_eq_sieveApproxError`.
- **Uniform bias and `‖e‖_{L²} ≍ |ρ|⁻¹`**: `sieveApproxError_eq_and_bounds`, showing that
  `|E[(1 - R) e]| ≤ B` is uniformly `O(1)` in `ρ` while `‖e‖_{L²} ≍ |ρ|⁻¹`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter MeasureTheory ProbabilityTheory Real Set Matrix
open scoped Topology ProbabilityTheory ENNReal

section SieveMisspecification

/-- Sieve approximation error `e = (c_{j₀} / ρ) * (Z · k_{j₀} - P_ret(Z · k_{j₀}))` when the
sieve omits coordinate `Z · k_{j₀}` (Proposition 5.1, Appendix Proposition C.1). -/
noncomputable def sieveApproxError {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (c_j₀ : ℝ) (ω : Ω) : ℝ :=
  (c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
    dotProduct (projCoeff P ρ S ν b₀ k j₀) (retainedSieve ρ S ν b₀ k j₀ ω))

theorem sieveApproxError_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (c_j₀ : ℝ) :
    sieveApproxError P ρ S ν b₀ k j₀ c_j₀ = fun ω ↦
      (c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
        dotProduct (projCoeff P ρ S ν b₀ k j₀) (retainedSieve ρ S ν b₀ k j₀ ω)) := by rfl

@[simp, grind =]
theorem sieveApproxError_apply {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ℝ) (S ν : Ω → ℝ) (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ)
    (j₀ : Fin d₂) (c_j₀ : ℝ) (ω : Ω) :
    sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω =
      (c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
        dotProduct (projCoeff P ρ S ν b₀ k j₀) (retainedSieve ρ S ν b₀ k j₀ ω)) := by rfl

private lemma memLp_comp_pi_sm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {f : Ω → ι → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (i : ι) : MemLp (fun ω ↦ f ω i) p P :=
  hf.mono ((measurable_pi_apply i).comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ norm_le_pi_norm (f ω) i)

private lemma memLp_two_mul_four_sm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P :=
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    change (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  hf.mul hg

private lemma memLp_two_of_memLp_four_sm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

private lemma integral_sq_noise_mul_eq_sm {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {P : Measure Ω} {ν : Ω → ℝ} {g : Ω → γ} {h : γ → ℝ}
    (hν_indep : ν ⟂ᵢ[P] g) (hν_mem : MemLp ν 2 P) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hh_meas : Measurable h) (hhg_int : Integrable (fun ω ↦ h (g ω)) P) :
    Integrable (fun ω ↦ ν ω ^ 2 * h (g ω)) P ∧
      ∫ ω, ν ω ^ 2 * h (g ω) ∂P = ∫ ω, h (g ω) ∂P := by
  have hν_sq_int : Integrable (fun ω ↦ ν ω ^ 2) P :=
    (hν_mem.integrable_mul hν_mem).congr (Filter.Eventually.of_forall fun ω ↦ (pow_two (ν ω)).symm)
  have hind := hν_indep.comp (measurable_id.pow_const 2) hh_meas
  refine ⟨hind.integrable_mul hν_sq_int hhg_int, ?_⟩
  simpa [Function.comp_apply, hν_sq] using hind.integral_fun_mul_eq_mul_integral
    hν_sq_int.aestronglyMeasurable hhg_int.aestronglyMeasurable

private lemma integral_mul_relevanceParam_mul_sm {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} (ρ : ℝ) {S ν f k : Ω → ℝ} {g : Ω → γ}
    {h : γ → ℝ} (hν_indep : ν ⟂ᵢ[P] g) (hν_int : Integrable ν P)
    (hν_mean : ∫ ω, ν ω ∂P = 0) (hh_meas : Measurable h)
    (h_eq : ∀ ω, h (g ω) = f ω * k ω) (hfk_int : Integrable (fun ω ↦ f ω * k ω) P)
    (hfSk_int : Integrable (fun ω ↦ f ω * (S ω * k ω)) P) :
    Integrable (fun ω ↦ f ω * (relevanceParam ρ S ν ω * k ω)) P ∧
      ∫ ω, f ω * (relevanceParam ρ S ν ω * k ω) ∂P = ρ * ∫ ω, f ω * (S ω * k ω) ∂P := by
  obtain ⟨hν_int', hν_zero'⟩ := integral_relevanceNoise_mul_eq_zero hν_indep hν_int hν_mean
    hh_meas (by simpa only [h_eq] using hfk_int)
  simp only [h_eq] at hν_int' hν_zero'
  have hsplit : (fun ω ↦ f ω * (relevanceParam ρ S ν ω * k ω)) = fun ω ↦
      ρ * (f ω * (S ω * k ω)) + Real.sqrt (1 - ρ ^ 2) * (ν ω * (f ω * k ω)) := by
    ext ω; simp only [relevanceParam_apply]; ring
  refine ⟨by rw [hsplit]; exact (hfSk_int.const_mul ρ).add (hν_int'.const_mul _), ?_⟩
  rw [hsplit, integral_add (hfSk_int.const_mul ρ) (hν_int'.const_mul _),
    integral_const_mul, integral_const_mul, hν_zero', mul_zero, add_zero]

private lemma abs_dotProduct_le_norm_mul_norm_sm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hle : ∀ u : ι → ℝ, u ⬝ᵥ y ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 y‖ := fun u ↦ by
    simpa [dotProduct, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 y) (WithLp.toLp 2 u)
  have hneg := hle (-x); rw [WithLp.toLp_neg, norm_neg, neg_dotProduct] at hneg
  exact abs_le.mpr ⟨by linarith, hle x⟩

private lemma norm_toLp_sumElim_sq_sm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x₁ : ι₁ → ℝ) (x₂ : ι₂ → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x₁ x₂)‖ ^ 2 = ‖WithLp.toLp 2 x₁‖ ^ 2 + ‖WithLp.toLp 2 x₂‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

/-- Exact identification of the residual of the full representer `representerFn` off the retained
sieve span as `sieveApproxError` (Proposition 5.1, Appendix Proposition C.1). -/
theorem representerFn_sub_proj_eq_sieveApproxError {Ω κ B : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ} (hρ : ρ ≠ 0) {R S ν : Ω → ℝ}
    {a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ}
    {ψ : Ω → B → κ → ℝ} (β₀ : B) (j₀ : Fin d₂) (m : κ)
    (hM_eq : designMatrix P R a (relevanceSieve ρ S ν b₀ k) =
      tildeDesignMatrix P R a b₀ k S * relevanceScaleMatrix d₁ d₂ ρ)
    (hMt : IsUnit (tildeDesignMatrix P R a b₀ k S)) :
    let c_j₀ : ℝ :=
      ((tildeDesignMatrix P R a b₀ k S)⁻¹ * rhsMatrix P R a ψ β₀) (Sum.inr j₀) m
    let Θ := representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β₀
    let w_ret : RetainedIdx d₁ d₂ j₀ → ℝ := Sum.elim
      (fun i ↦ Θ (Sum.inl i) m + (c_j₀ / ρ) * projCoeff P ρ S ν b₀ k j₀ (Sum.inl i))
      (fun j ↦ Θ (Sum.inr j.1) m + (c_j₀ / ρ) * projCoeff P ρ S ν b₀ k j₀ (Sum.inr j))
    ∀ ω : Ω, representerFn P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ ω m -
      dotProduct w_ret (retainedSieve ρ S ν b₀ k j₀ ω) =
        sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω := by
  dsimp only; intro ω
  set c_j₀ : ℝ := ((tildeDesignMatrix P R a b₀ k S)⁻¹ * rhsMatrix P R a ψ β₀) (Sum.inr j₀) m
  let Θ := representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β₀
  have hΘ_eq := (representerCoeff_eq_inv_relevanceScaleMatrix_mul (ψ := ψ) hρ β₀ hM_eq hMt).2
  have hΘ_j₀ : Θ (Sum.inr j₀) m = c_j₀ / ρ := by
    change representerCoeff P R a (relevanceSieve ρ S ν b₀ k) ψ β₀ (Sum.inr j₀) m = _
    rw [hΘ_eq, inv_relevanceScaleMatrix d₁ d₂ hρ, Matrix.mul_assoc,
      relevanceScaleMatrix_mul_inr, div_eq_mul_inv, mul_comm]
  have hsum_split : ∑ j : Fin d₂, Θ (Sum.inr j) m * (relevanceParam ρ S ν ω * k ω j) =
      Θ (Sum.inr j₀) m * (relevanceParam ρ S ν ω * k ω j₀) +
        ∑ j : {j : Fin d₂ // j ≠ j₀}, Θ (Sum.inr j.1) m * (relevanceParam ρ S ν ω * k ω j.1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase j₀) (p := fun j ↦ j ≠ j₀) (fun j ↦ by simp)
      (fun j ↦ Θ (Sum.inr j) m * (relevanceParam ρ S ν ω * k ω j))
  change (Θᵀ *ᵥ relevanceSieve ρ S ν b₀ k ω) m -
    dotProduct (Sum.elim (fun i ↦ Θ (Sum.inl i) m + (c_j₀ / ρ) *
      projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)) (fun j ↦ Θ (Sum.inr j.1) m +
        (c_j₀ / ρ) * projCoeff P ρ S ν b₀ k j₀ (Sum.inr j))) (retainedSieve ρ S ν b₀ k j₀ ω) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    relevanceSieve_inl, relevanceSieve_inr, retainedSieve_inl, retainedSieve_inr,
    sieveApproxError_apply, Sum.elim_inl, Sum.elim_inr]
  rw [hsum_split, hΘ_j₀]
  simp only [add_mul, mul_sub, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

private noncomputable def sieveErrA {Ω : Type*} {d₁ d₂ : ℕ} (ρ : ℝ) (S : Ω → ℝ)
    (b₀ : Ω → Fin d₁ → ℝ) (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂)
    (w : RetainedIdx d₁ d₂ j₀ → ℝ) (ω : Ω) : ℝ :=
  ρ * (S ω * k ω j₀) - ∑ i : Fin d₁, w (Sum.inl i) * b₀ ω i -
    ρ * ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * (S ω * k ω j.1)

private noncomputable def sieveErrB {Ω : Type*} {d₁ d₂ : ℕ} (k : Ω → Fin d₂ → ℝ) (j₀ : Fin d₂)
    (w : RetainedIdx d₁ d₂ j₀ → ℝ) (ω : Ω) : ℝ :=
  k ω j₀ - ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * k ω j.1

private lemma memLp_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
  memLp_finsetSum s hf

private lemma memLp_sieveErrA {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    (ρ : ℝ) {S : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂)
    (w : RetainedIdx d₁ d₂ j₀ → ℝ) (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P)
    (hk_mem : MemLp k 4 P) : MemLp (sieveErrA ρ S b₀ k j₀ w) 2 P := by
  have hSk : ∀ j : Fin d₂, MemLp (fun ω ↦ S ω * k ω j) 2 P := fun j ↦
    memLp_two_mul_four_sm hS_mem (memLp_comp_pi_sm hk_mem j)
  have h1 : MemLp (fun ω ↦ ρ * (S ω * k ω j₀)) 2 P := (hSk j₀).const_mul ρ
  have h2 : MemLp (fun ω ↦ ∑ i : Fin d₁, w (Sum.inl i) * b₀ ω i) 2 P :=
    memLp_sum_fun fun i _ ↦ (memLp_comp_pi_sm hb₀_mem i).const_mul (w (Sum.inl i))
  have h3 : MemLp (fun ω ↦ ρ * ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * (S ω * k ω j.1))
      2 P := (memLp_sum_fun fun j _ ↦ (hSk j.1).const_mul (w (Sum.inr j))).const_mul ρ
  exact (h1.sub h2).sub h3

private lemma sieveApproxError_L2_exact {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    {S ν : Ω → ℝ} {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂) (c_j₀ : ℝ)
    (w : RetainedIdx d₁ d₂ j₀ → ℝ)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P) (hk_mem : MemLp k 4 P) :
    Integrable (fun ω ↦ ((c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
      dotProduct w (retainedSieve ρ S ν b₀ k j₀ ω))) ^ 2) P ∧
    Integrable (fun ω ↦ sieveErrA ρ S b₀ k j₀ w ω ^ 2) P ∧
    Integrable (fun ω ↦ sieveErrB k j₀ w ω ^ 2) P ∧
    ∫ ω, ((c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
        dotProduct w (retainedSieve ρ S ν b₀ k j₀ ω))) ^ 2 ∂P =
      (c_j₀ / ρ) ^ 2 * (∫ ω, sieveErrA ρ S b₀ k j₀ w ω ^ 2 ∂P +
        (1 - ρ ^ 2) * ∫ ω, sieveErrB k j₀ w ω ^ 2 ∂P) := by
  have hA_mem := memLp_sieveErrA ρ j₀ w hb₀_mem hS_mem hk_mem
  have hk₂ : ∀ j : Fin d₂, MemLp (fun ω ↦ k ω j) 2 P := fun j ↦
    memLp_two_of_memLp_four_sm (memLp_comp_pi_sm hk_mem j)
  have hB_mem : MemLp (sieveErrB k j₀ w) 2 P :=
    (hk₂ j₀).sub (memLp_sum_fun fun j _ ↦ (hk₂ j.1).const_mul (w (Sum.inr j)))
  have hAsq_int : Integrable (fun ω ↦ sieveErrA ρ S b₀ k j₀ w ω ^ 2) P :=
    (hA_mem.integrable_mul hA_mem).congr (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)
  have hBsq_int : Integrable (fun ω ↦ sieveErrB k j₀ w ω ^ 2) P :=
    (hB_mem.integrable_mul hB_mem).congr (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)
  let f_A : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) → ℝ := fun t ↦
    ρ * (t.2.1 * t.2.2 j₀) - ∑ i : Fin d₁, w (Sum.inl i) * t.1 i -
      ρ * ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * (t.2.1 * t.2.2 j.1)
  let f_B : (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) → ℝ := fun t ↦
    t.2.2 j₀ - ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * t.2.2 j.1
  have hfA_meas : Measurable f_A := by dsimp only [f_A]; fun_prop
  have hfB_meas : Measurable f_B := by dsimp only [f_B]; fun_prop
  obtain ⟨hνAB_int, hνAB_zero⟩ := integral_relevanceNoise_mul_eq_zero hν_indep
    (hν_mem.integrable one_le_two) hν_mean (hfA_meas.mul hfB_meas)
    ((hA_mem.integrable_mul hB_mem).congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  obtain ⟨hνBB_int, hνBB_eq⟩ := integral_sq_noise_mul_eq_sm hν_indep hν_mem hν_sq
    (hfB_meas.pow_const 2) (hBsq_int.congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  change Integrable (fun ω ↦ ν ω * (sieveErrA ρ S b₀ k j₀ w ω * sieveErrB k j₀ w ω)) P at hνAB_int
  change ∫ ω, ν ω * (sieveErrA ρ S b₀ k j₀ w ω * sieveErrB k j₀ w ω) ∂P = 0 at hνAB_zero
  change Integrable (fun ω ↦ ν ω ^ 2 * sieveErrB k j₀ w ω ^ 2) P at hνBB_int
  change ∫ ω, ν ω ^ 2 * sieveErrB k j₀ w ω ^ 2 ∂P = ∫ ω, sieveErrB k j₀ w ω ^ 2 ∂P at hνBB_eq
  have hsq_r : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt]; nlinarith [hρ.1, hρ.2]
  have hsplit_e : (fun ω ↦ ((c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
        dotProduct w (retainedSieve ρ S ν b₀ k j₀ ω))) ^ 2) =
      fun ω ↦ (c_j₀ / ρ) ^ 2 * (sieveErrA ρ S b₀ k j₀ w ω ^ 2 +
        (1 - ρ ^ 2) * (ν ω ^ 2 * sieveErrB k j₀ w ω ^ 2) +
        (2 * Real.sqrt (1 - ρ ^ 2)) *
          (ν ω * (sieveErrA ρ S b₀ k j₀ w ω * sieveErrB k j₀ w ω))) := by
    ext ω
    have hβsum : ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) *
          ((ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω) * k ω j.1) =
        ρ * ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * (S ω * k ω j.1) +
          Real.sqrt (1 - ρ ^ 2) * ν ω *
            ∑ j : {j : Fin d₂ // j ≠ j₀}, w (Sum.inr j) * k ω j.1 := by
      simp_rw [show ∀ j : {j : Fin d₂ // j ≠ j₀},
          w (Sum.inr j) * ((ρ * S ω + Real.sqrt (1 - ρ ^ 2) * ν ω) * k ω j.1) =
            ρ * (w (Sum.inr j) * (S ω * k ω j.1)) +
              Real.sqrt (1 - ρ ^ 2) * ν ω * (w (Sum.inr j) * k ω j.1) from fun _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hr : relevanceParam ρ S ν ω * k ω j₀ - dotProduct w (retainedSieve ρ S ν b₀ k j₀ ω) =
        sieveErrA ρ S b₀ k j₀ w ω + Real.sqrt (1 - ρ ^ 2) * ν ω * sieveErrB k j₀ w ω := by
      simp only [dotProduct, Fintype.sum_sum_type, retainedSieve_inl, retainedSieve_inr,
        relevanceParam_apply, sieveErrA, sieveErrB] at hβsum ⊢; rw [hβsum]; ring
    rw [hr]
    calc _ = (c_j₀ / ρ) ^ 2 * (sieveErrA ρ S b₀ k j₀ w ω ^ 2 +
            Real.sqrt (1 - ρ ^ 2) ^ 2 * (ν ω ^ 2 * sieveErrB k j₀ w ω ^ 2) +
            2 * Real.sqrt (1 - ρ ^ 2) *
              (ν ω * (sieveErrA ρ S b₀ k j₀ w ω * sieveErrB k j₀ w ω))) := by ring
      _ = _ := by rw [hsq_r]
  have h12_int : Integrable (fun ω ↦ sieveErrA ρ S b₀ k j₀ w ω ^ 2 +
      (1 - ρ ^ 2) * (ν ω ^ 2 * sieveErrB k j₀ w ω ^ 2)) P :=
    hAsq_int.add (hνBB_int.const_mul (1 - ρ ^ 2))
  refine ⟨by rw [hsplit_e]; exact (h12_int.add (hνAB_int.const_mul _)).const_mul _,
    hAsq_int, hBsq_int, ?_⟩
  rw [hsplit_e, integral_const_mul, integral_add h12_int (hνAB_int.const_mul _),
    integral_add hAsq_int (hνBB_int.const_mul _), integral_const_mul, integral_const_mul,
    hνAB_zero, hνBB_eq, mul_zero, add_zero]

/-- **Sieve bias is free of relevance while `‖e‖_{L²} ≍ |ρ|⁻¹`** (Proposition 5.1,
Appendix Proposition C.1): for all `ρ ∈ [-1, 1] \ {0}`, the missingness-weighted bias
`|E[(1 - R) e]| ≤ B` is uniformly `O(1)` in `ρ`, `‖e‖_{L²} ≤ c_hi / |ρ|`, and when `c_{j₀} ≠ 0`
and `|ρ| ≤ ρ₀ < 1`, `c_lo / |ρ| ≤ ‖e‖_{L²} ≤ c_hi / |ρ|`. -/
theorem sieveApproxError_eq_and_bounds {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hd₁ : 0 < d₁) {R S ν : Ω → ℝ}
    {b₀ : Ω → Fin d₁ → ℝ} {k : Ω → Fin d₂ → ℝ} (j₀ : Fin d₂) (c_j₀ : ℝ)
    (hν_indep : ν ⟂ᵢ[P] (fun ω ↦ (R ω, b₀ ω, S ω, k ω)))
    (hν_mem : MemLp ν 2 P) (hν_mean : ∫ ω, ν ω ∂P = 0) (hν_sq : ∫ ω, ν ω ^ 2 ∂P = 1)
    (hR_mem : MemLp R 2 P) (hb₀_mem : MemLp b₀ 2 P) (hS_mem : MemLp S 4 P)
    (hk_mem : MemLp k 4 P) (hGS : (retainedSignalGram P S b₀ k j₀).PosDef)
    (hGk : (noiseGram P k).PosDef) :
    (∃ B : ℝ, 0 < B ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, ρ ≠ 0 →
      |∫ ω, (1 - R ω) * sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ∂P| ≤ B) ∧
    (∃ c_hi : ℝ, 0 < c_hi ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, ρ ≠ 0 →
      Integrable (fun ω ↦ sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2) P ∧
      Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P) ≤ c_hi / |ρ|) ∧
    (c_j₀ ≠ 0 → ∀ {ρ₀ : ℝ}, 0 < ρ₀ → ρ₀ < 1 →
      ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧ ∀ ρ : ℝ, 0 < |ρ| → |ρ| ≤ ρ₀ →
        c_lo / |ρ| ≤ Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P) ∧
        Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P) ≤ c_hi / |ρ|) := by
  have hν_indep' : ν ⟂ᵢ[P] (fun ω ↦ (b₀ ω, S ω, k ω)) :=
    hν_indep.comp measurable_id measurable_snd
  have hGk_ret : (retainedNoiseGram P k j₀).PosDef := by
    rw [show retainedNoiseGram P k j₀ = (noiseGram P k).submatrix Subtype.val Subtype.val by
      ext i j; simp]
    exact hGk.submatrix Subtype.val_injective
  obtain ⟨C_proj, C_α, hC_proj_pos, hC_α_pos, hproj_bounds⟩ :=
    projCoeff_bound_and_nonZ_order hd₁ j₀ hν_indep' hν_mem hν_mean hν_sq
      hb₀_mem hS_mem hk_mem hGS hGk_ret
  have hproj : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ‖WithLp.toLp 2 (fun j : {j : Fin d₂ // j ≠ j₀} ↦
        projCoeff P ρ S ν b₀ k j₀ (Sum.inr j))‖ ≤ C_proj ∧
      ‖WithLp.toLp 2 (fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i))‖ ≤ C_α * |ρ| := fun ρ hρ ↦ by
    refine ⟨le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      (hproj_bounds ρ hρ).1, (hproj_bounds ρ hρ).2⟩
    rw [show projCoeff P ρ S ν b₀ k j₀ =
        Sum.elim (fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i))
          (fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)) from by
        ext p; rcases p with i | j <;> rfl, norm_toLp_sumElim_sq_sm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hSk : ∀ j : Fin d₂, MemLp (fun ω ↦ S ω * k ω j) 2 P := fun j ↦
    memLp_two_mul_four_sm hS_mem (memLp_comp_pi_sm hk_mem j)
  have hk₂ : ∀ j : Fin d₂, MemLp (fun ω ↦ k ω j) 2 P := fun j ↦
    memLp_two_of_memLp_four_sm (memLp_comp_pi_sm hk_mem j)
  have hsq_int : ∀ {f : Ω → ℝ}, MemLp f 2 P → Integrable (fun ω ↦ f ω ^ 2) P := fun hf ↦
    (hf.integrable_mul hf).congr (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)
  have h_bias : ∃ B : ℝ, 0 < B ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, ρ ≠ 0 →
      |∫ ω, (1 - R ω) * sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ∂P| ≤ B := by
    have h1R : MemLp (fun ω ↦ 1 - R ω) 2 P := (memLp_const (1 : ℝ)).sub hR_mem
    let m₁ : ℝ := ∫ ω, (1 - R ω) * (S ω * k ω j₀) ∂P
    let m_b : Fin d₁ → ℝ := fun i ↦ ∫ ω, (1 - R ω) * b₀ ω i ∂P
    let m_k : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ ∫ ω, (1 - R ω) * (S ω * k ω j.1) ∂P
    let B : ℝ := |c_j₀| * |m₁| + |c_j₀| * C_α * ‖WithLp.toLp 2 m_b‖ +
      |c_j₀| * C_proj * ‖WithLp.toLp 2 m_k‖ + 1
    refine ⟨B, by dsimp only [B]; positivity, fun ρ hρ hρ_ne ↦ ?_⟩
    obtain ⟨hβ_le, hα_le⟩ := hproj ρ hρ
    let α : Fin d₁ → ℝ := fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)
    let β : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)
    have hb_int (i : Fin d₁) : Integrable (fun ω ↦ (1 - R ω) * b₀ ω i) P :=
      h1R.integrable_mul (memLp_comp_pi_sm hb₀_mem i)
    have hZk (j : Fin d₂) := integral_mul_relevanceParam_mul_sm ρ hν_indep
      (hν_mem.integrable one_le_two) hν_mean
      (h := fun t : ℝ × (Fin d₁ → ℝ) × ℝ × (Fin d₂ → ℝ) ↦ (1 - t.1) * t.2.2.2 j)
      (by fun_prop) (fun _ ↦ rfl) (h1R.integrable_mul (hk₂ j))
      ((h1R.integrable_mul (hSk j)).congr (Filter.Eventually.of_forall fun _ ↦ rfl))
    change ∀ j : Fin d₂,
      Integrable (fun ω ↦ (1 - R ω) * (relevanceParam ρ S ν ω * k ω j)) P ∧
      ∫ ω, (1 - R ω) * (relevanceParam ρ S ν ω * k ω j) ∂P =
        ρ * ∫ ω, (1 - R ω) * (S ω * k ω j) ∂P at hZk
    have hsplit : (fun ω ↦ (1 - R ω) * sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω) = fun ω ↦
        (c_j₀ / ρ) * ((1 - R ω) * (relevanceParam ρ S ν ω * k ω j₀) -
          (∑ i : Fin d₁, α i * ((1 - R ω) * b₀ ω i) +
            ∑ j : {j : Fin d₂ // j ≠ j₀}, β j *
              ((1 - R ω) * (relevanceParam ρ S ν ω * k ω j.1)))) := by
      ext ω
      simp only [sieveApproxError_apply, dotProduct, Fintype.sum_sum_type, retainedSieve_inl,
        retainedSieve_inr]
      change (1 - R ω) * ((c_j₀ / ρ) * (relevanceParam ρ S ν ω * k ω j₀ -
        (∑ i, α i * b₀ ω i + ∑ j, β j * (relevanceParam ρ S ν ω * k ω j.1)))) = _
      simp_rw [show ∀ i : Fin d₁, α i * ((1 - R ω) * b₀ ω i) = (1 - R ω) * (α i * b₀ ω i) from
        fun _ ↦ by ring, show ∀ j : {j : Fin d₂ // j ≠ j₀},
        β j * ((1 - R ω) * (relevanceParam ρ S ν ω * k ω j.1)) =
          (1 - R ω) * (β j * (relevanceParam ρ S ν ω * k ω j.1)) from fun _ ↦ by ring,
        ← Finset.mul_sum]; ring
    have hi_b : Integrable (fun ω ↦ ∑ i : Fin d₁, α i * ((1 - R ω) * b₀ ω i)) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hb_int i).const_mul (α i)
    have hi_k : Integrable (fun ω ↦ ∑ j : {j : Fin d₂ // j ≠ j₀},
        β j * ((1 - R ω) * (relevanceParam ρ S ν ω * k ω j.1))) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hZk j.1).1.const_mul (β j)
    have hik : Integrable (fun ω ↦ (∑ i : Fin d₁, α i * ((1 - R ω) * b₀ ω i)) +
        ∑ j : {j : Fin d₂ // j ≠ j₀}, β j * ((1 - R ω) * (relevanceParam ρ S ν ω * k ω j.1))) P :=
      hi_b.add hi_k
    have heq_int : ∫ ω, (1 - R ω) * sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ∂P =
        c_j₀ * m₁ - (c_j₀ / ρ) * (α ⬝ᵥ m_b) - c_j₀ * (β ⬝ᵥ m_k) := by
      rw [hsplit, integral_const_mul, integral_sub (hZk j₀).1 hik, integral_add hi_b hi_k,
        integral_finsetSum _ (fun i _ ↦ (hb_int i).const_mul (α i)),
        integral_finsetSum _ (fun j _ ↦ (hZk j.1).1.const_mul (β j))]
      simp_rw [integral_const_mul, (hZk _).2]
      simp only [dotProduct, m₁, m_b, m_k]
      simp_rw [show ∀ j : {j : Fin d₂ // j ≠ j₀},
          β j * (ρ * ∫ ω, (1 - R ω) * (S ω * k ω j.1) ∂P) =
            ρ * (β j * ∫ ω, (1 - R ω) * (S ω * k ω j.1) ∂P) from fun _ ↦ by ring,
        ← Finset.mul_sum]
      field_simp [hρ_ne]; ring
    have ht2 : |(c_j₀ / ρ) * (α ⬝ᵥ m_b)| ≤ |c_j₀| * C_α * ‖WithLp.toLp 2 m_b‖ := by
      rw [abs_mul, abs_div]
      calc (|c_j₀| / |ρ|) * |α ⬝ᵥ m_b|
          ≤ (|c_j₀| / |ρ|) * (C_α * |ρ| * ‖WithLp.toLp 2 m_b‖) :=
            mul_le_mul_of_nonneg_left ((abs_dotProduct_le_norm_mul_norm_sm α m_b).trans
              (mul_le_mul_of_nonneg_right hα_le (norm_nonneg _))) (by positivity)
        _ = |c_j₀| * C_α * ‖WithLp.toLp 2 m_b‖ := by field_simp [abs_ne_zero.mpr hρ_ne]
    have ht3 : |c_j₀ * (β ⬝ᵥ m_k)| ≤ |c_j₀| * C_proj * ‖WithLp.toLp 2 m_k‖ :=
      (abs_mul c_j₀ _).le.trans ((mul_le_mul_of_nonneg_left ((abs_dotProduct_le_norm_mul_norm_sm β
        m_k).trans (mul_le_mul_of_nonneg_right hβ_le (norm_nonneg _))) (abs_nonneg _)).trans_eq
        (by ring))
    rw [heq_int]
    exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      (by dsimp [B]; linarith [abs_mul c_j₀ m₁, ht2, ht3])
  have h_ub : ∃ c_hi : ℝ, 0 < c_hi ∧ ∀ ρ ∈ Set.Icc (-1 : ℝ) 1, ρ ≠ 0 →
      Integrable (fun ω ↦ sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2) P ∧
      Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P) ≤ c_hi / |ρ| := by
    have hSk_sq : ∀ j, Integrable (fun ω ↦ (S ω * k ω j) ^ 2) P := fun j ↦ hsq_int (hSk j)
    have hb₀_sq : ∀ i, Integrable (fun ω ↦ b₀ ω i ^ 2) P := fun i ↦
      hsq_int (memLp_comp_pi_sm hb₀_mem i)
    have hk_sq : ∀ j, Integrable (fun ω ↦ k ω j ^ 2) P := fun j ↦ hsq_int (hk₂ j)
    let M_A : ℝ := 3 * (∫ ω, (S ω * k ω j₀) ^ 2 ∂P + C_α ^ 2 * ∑ i : Fin d₁, ∫ ω, b₀ ω i ^ 2 ∂P +
      C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, ∫ ω, (S ω * k ω j.1) ^ 2 ∂P)
    let M_B : ℝ := 2 * (∫ ω, k ω j₀ ^ 2 ∂P +
      C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, ∫ ω, k ω j.1 ^ 2 ∂P)
    refine ⟨|c_j₀| * Real.sqrt (M_A + M_B) + 1, by dsimp only [M_A, M_B]; positivity,
      fun ρ hρ _ ↦ ?_⟩
    obtain ⟨h_int, hAsq_int, hBsq_int, heq_int⟩ := sieveApproxError_L2_exact hρ j₀ c_j₀
      (projCoeff P ρ S ν b₀ k j₀) hν_indep' hν_mem hν_mean hν_sq hb₀_mem hS_mem hk_mem
    have heq_s : (fun ω ↦ sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2) = _ :=
      funext fun ω ↦ by rw [sieveApproxError_apply]
    refine ⟨by rw [heq_s]; exact h_int, ?_⟩
    obtain ⟨hβ_norm, hα_le⟩ := hproj ρ hρ
    let α : Fin d₁ → ℝ := fun i ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inl i)
    let β : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)
    have hρ_sq_le : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    have hα_sq_le : ∑ i : Fin d₁, α i ^ 2 ≤ C_α ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (hα_le.trans (mul_le_of_le_one_right hC_α_pos.le (abs_le.mpr hρ))) 2
      rw [EuclideanSpace.norm_sq_eq] at h1; simp_rw [Real.norm_eq_abs, sq_abs] at h1; exact h1
    have hβ_sq_le : ∑ j : {j : Fin d₂ // j ≠ j₀}, β j ^ 2 ≤ C_proj ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hβ_norm 2
      rw [EuclideanSpace.norm_sq_eq] at h1; simp_rw [Real.norm_eq_abs, sq_abs] at h1; exact h1
    have hA_pt : ∀ ω, sieveErrA ρ S b₀ k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ≤
        3 * (((S ω * k ω j₀) ^ 2 + C_α ^ 2 * ∑ i : Fin d₁, b₀ ω i ^ 2) +
          C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, (S ω * k ω j.1) ^ 2) := fun ω ↦ by
      have ht1 : (ρ * (S ω * k ω j₀)) ^ 2 ≤ (S ω * k ω j₀) ^ 2 :=
        (mul_pow _ _ _).trans_le (mul_le_of_le_one_left (sq_nonneg _) hρ_sq_le)
      have ht2 : (∑ i : Fin d₁, α i * b₀ ω i) ^ 2 ≤ C_α ^ 2 * ∑ i : Fin d₁, b₀ ω i ^ 2 :=
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ α (b₀ ω)).trans
          (mul_le_mul_of_nonneg_right hα_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have ht3 : (ρ * ∑ j : {j : Fin d₂ // j ≠ j₀}, β j * (S ω * k ω j.1)) ^ 2 ≤
          C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, (S ω * k ω j.1) ^ 2 :=
        (mul_pow _ _ _).trans_le ((mul_le_of_le_one_left (sq_nonneg _) hρ_sq_le).trans
          ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (fun j ↦ S ω * k ω j.1)).trans
            (mul_le_mul_of_nonneg_right hβ_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
      have h3 : ∀ x y z : ℝ, (x - y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z ↦ by
        nlinarith [sq_nonneg (x + y), sq_nonneg (y - z), sq_nonneg (z + x)]
      exact (h3 _ _ _).trans (by linarith)
    have hB_pt : ∀ ω, sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ≤
        2 * (k ω j₀ ^ 2 + C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, k ω j.1 ^ 2) := fun ω ↦ by
      have ht2 : (∑ j : {j : Fin d₂ // j ≠ j₀}, β j * k ω j.1) ^ 2 ≤
          C_proj ^ 2 * ∑ j : {j : Fin d₂ // j ≠ j₀}, k ω j.1 ^ 2 :=
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (fun j ↦ k ω j.1)).trans
          (mul_le_mul_of_nonneg_right hβ_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have h2 : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
        nlinarith [sq_nonneg (x + y)]
      exact (h2 _ _).trans (by linarith)
    have hb_sum : Integrable (fun ω ↦ C_α ^ 2 * ∑ i : Fin d₁, b₀ ω i ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hb₀_sq i).const_mul (C_α ^ 2)
    have hSk_sum : Integrable (fun ω ↦ C_proj ^ 2 *
        ∑ j : {j : Fin d₂ // j ≠ j₀}, (S ω * k ω j.1) ^ 2) P :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hSk_sq j.1).const_mul (C_proj ^ 2)
    have hk_sum : Integrable (fun ω ↦ C_proj ^ 2 *
        ∑ j : {j : Fin d₂ // j ≠ j₀}, k ω j.1 ^ 2) P :=
      (integrable_finsetSum Finset.univ fun j _ ↦ hk_sq j.1).const_mul (C_proj ^ 2)
    have hMA1 : Integrable (fun ω ↦ (S ω * k ω j₀) ^ 2 +
        C_α ^ 2 * ∑ i : Fin d₁, b₀ ω i ^ 2) P := (hSk_sq j₀).add hb_sum
    have hMA2 : Integrable (fun ω ↦ ((S ω * k ω j₀) ^ 2 +
        C_α ^ 2 * ∑ i : Fin d₁, b₀ ω i ^ 2) + C_proj ^ 2 *
        ∑ j : {j : Fin d₂ // j ≠ j₀}, (S ω * k ω j.1) ^ 2) P := hMA1.add hSk_sum
    have hMB1 : Integrable (fun ω ↦ k ω j₀ ^ 2 + C_proj ^ 2 *
        ∑ j : {j : Fin d₂ // j ≠ j₀}, k ω j.1 ^ 2) P := (hk_sq j₀).add hk_sum
    have hA_le : ∫ ω, sieveErrA ρ S b₀ k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ∂P ≤ M_A := by
      refine (integral_mono hAsq_int (hMA2.const_mul 3) hA_pt).trans_eq ?_
      rw [integral_const_mul, integral_add hMA1 hSk_sum, integral_add (hSk_sq j₀) hb_sum,
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hb₀_sq i,
        integral_finsetSum _ fun j _ ↦ hSk_sq j.1]
    have hB_le : ∫ ω, sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ∂P ≤ M_B := by
      refine (integral_mono hBsq_int (hMB1.const_mul 2) hB_pt).trans_eq ?_
      rw [integral_const_mul, integral_add (hk_sq j₀) hk_sum, integral_const_mul,
        integral_finsetSum _ fun j _ ↦ hk_sq j.1]
    have hint_ub : ∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P ≤
        (c_j₀ / ρ) ^ 2 * (M_A + M_B) := by
      rw [heq_s, heq_int]
      exact mul_le_mul_of_nonneg_left (add_le_add hA_le ((mul_le_of_le_one_left
        (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith [sq_nonneg ρ])).trans hB_le))
        (sq_nonneg _)
    calc Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P)
        ≤ Real.sqrt ((c_j₀ / ρ) ^ 2 * (M_A + M_B)) := Real.sqrt_le_sqrt hint_ub
      _ = (|c_j₀| * Real.sqrt (M_A + M_B)) / |ρ| := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div]; ring
      _ ≤ (|c_j₀| * Real.sqrt (M_A + M_B) + 1) / |ρ| :=
          div_le_div_of_nonneg_right (by linarith) (abs_nonneg ρ)
  obtain ⟨c_hi, hc_hi_pos, hL2_ub⟩ := h_ub
  refine ⟨h_bias, ⟨c_hi, hc_hi_pos, hL2_ub⟩, fun hcj₀ ρ₀ hρ₀_pos hρ₀_lt ↦ ?_⟩
  have : Nonempty (Fin d₂) := ⟨j₀⟩
  let μ_k : ℝ := hGk.isHermitian.minEigenvalue
  have hμ_k_pos : 0 < μ_k := hGk.minEigenvalue_pos
  let c_lo : ℝ := |c_j₀| * Real.sqrt ((1 - ρ₀ ^ 2) * μ_k)
  refine ⟨c_lo, c_hi, mul_pos (abs_pos.mpr hcj₀) (Real.sqrt_pos.mpr
    (mul_pos (by nlinarith) hμ_k_pos)), hc_hi_pos, fun ρ hρ_pos hρ_le ↦ ?_⟩
  have hρ_mem : ρ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hρ_le.trans hρ₀_lt.le)
  refine ⟨?_, (hL2_ub ρ hρ_mem (abs_pos.mp hρ_pos)).2⟩
  obtain ⟨_, _, _, heq_int⟩ := sieveApproxError_L2_exact hρ_mem j₀ c_j₀
    (projCoeff P ρ S ν b₀ k j₀) hν_indep' hν_mem hν_mean hν_sq hb₀_mem hS_mem hk_mem
  have heq_s : (fun ω ↦ sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2) = _ :=
    funext fun ω ↦ by rw [sieveApproxError_apply]
  let β : {j : Fin d₂ // j ≠ j₀} → ℝ := fun j ↦ projCoeff P ρ S ν b₀ k j₀ (Sum.inr j)
  let w_k : Fin d₂ → ℝ := fun j ↦ if h : j = j₀ then 1 else -β ⟨j, h⟩
  have hB_eq : ∀ ω, sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 =
      ∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂, (w_k j₁ * w_k j₂) * (k ω j₁ * k ω j₂) := fun ω ↦ by
    have hB_w : sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω = ∑ j : Fin d₂, w_k j * k ω j := by
      have hsub : ∑ j ∈ Finset.univ.erase j₀, w_k j * k ω j =
          ∑ j : {j : Fin d₂ // j ≠ j₀}, w_k j.1 * k ω j.1 :=
        Finset.sum_subtype (Finset.univ.erase j₀) (fun _ ↦ by simp) fun j ↦ w_k j * k ω j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        show w_k j₀ * k ω j₀ = k ω j₀ by simp [w_k], hsub]
      have hw : ∀ j : {j : Fin d₂ // j ≠ j₀}, w_k j.1 = -β j := fun j ↦ by simp [w_k, j.2]
      simp only [sieveErrB]; simp_rw [hw, neg_mul, Finset.sum_neg_distrib]; rfl
    rw [hB_w, pow_two, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hk_prod_int : ∀ j₁ j₂ : Fin d₂, Integrable (fun ω ↦ k ω j₁ * k ω j₂) P := fun j₁ j₂ ↦
    (hk₂ j₁).integrable_mul (hk₂ j₂)
  have hB_quad : ∫ ω, sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ∂P =
      w_k ⬝ᵥ noiseGram P k *ᵥ w_k := by
    simp_rw [hB_eq]
    rw [integral_finsetSum _ fun j₁ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ (hk_prod_int j₁ j₂).const_mul _]
    simp only [dotProduct, Matrix.mulVec, noiseGram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₂ _ ↦ (hk_prod_int j₁ j₂).const_mul _]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [integral_const_mul]; ring
  have hww_ge : 1 ≤ w_k ⬝ᵥ w_k := by
    simpa [dotProduct, w_k] using Finset.single_le_sum
      (f := fun j : Fin d₂ ↦ w_k j * w_k j) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀)
  have hB_ge : μ_k ≤ ∫ ω, sieveErrB k j₀ (projCoeff P ρ S ν b₀ k j₀) ω ^ 2 ∂P :=
    ((mul_one μ_k).symm.trans_le (mul_le_mul_of_nonneg_left hww_ge hμ_k_pos.le)).trans
      ((hGk.isHermitian.minEigenvalue_mul_dotProduct_le w_k).trans_eq hB_quad.symm)
  have h1_sub_ge : 1 - ρ₀ ^ 2 ≤ 1 - ρ ^ 2 := by
    have hsq_le : ρ ^ 2 ≤ ρ₀ ^ 2 := by
      rw [← sq_abs ρ, ← sq_abs ρ₀]
      exact pow_le_pow_left₀ (abs_nonneg ρ) (hρ_le.trans_eq (abs_of_pos hρ₀_pos).symm) 2
    linarith
  have hint_lb : (c_j₀ / ρ) ^ 2 * ((1 - ρ₀ ^ 2) * μ_k) ≤
      ∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P := by
    rw [heq_s, heq_int]
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right h1_sub_ge hμ_k_pos.le).trans
      (mul_le_mul_of_nonneg_left hB_ge (by nlinarith [hρ₀_lt]))).trans
        (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _))) (sq_nonneg _)
  calc c_lo / |ρ| = Real.sqrt ((c_j₀ / ρ) ^ 2 * ((1 - ρ₀ ^ 2) * μ_k)) := by
        dsimp [c_lo]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div]; ring
    _ ≤ Real.sqrt (∫ ω, sieveApproxError P ρ S ν b₀ k j₀ c_j₀ ω ^ 2 ∂P) :=
        Real.sqrt_le_sqrt hint_lb

end SieveMisspecification

end Papers.arxiv_2610_14695
