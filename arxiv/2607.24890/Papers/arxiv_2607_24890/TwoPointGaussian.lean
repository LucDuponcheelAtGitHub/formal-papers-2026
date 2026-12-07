module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Two-Point Gaussian Parameter Space Example

Formalization in Lean with standard axioms of Section 3.4 (Lecture 12, Example 1(d)) of
Paul W. Vos, *A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations

- `twoPointGaussian`, `twoPointLmvueOne`, `twoPointLmvueTwo`: i.i.d. $N(\theta, 1)^{\otimes n}$
  model on $\Theta = \{1, 2\}$ and its exact LMVUEs at $\theta = 1$ and $\theta = 2$.
- `isLmvueAt_twoPointLmvueOne`, `isLmvueAt_twoPointLmvueTwo`, `range_twoPointLmvueOne`,
  `range_twoPointLmvueOne_ne_univ`, `ae_eq_const_of_mem_likelihoodRatioSpan_one_and_two`,
  `no_umvue_twoPointGaussian`: proof that $t_1$ and $t_2$ are distinct LMVUEs, $t_1$ has range
  $(a_1, \infty) \subsetneq (-\infty, \infty)$, $W_1 \cap W_2$ collapses to constants, and no
  UMVUE exists on $\Theta = \{1, 2\}$.

## Source correspondence

Corresponds to `NewLookAtClassicalEstimation.tex`, Section 3.4.

## Formalization Notes

In Section 3.4 (`arXiv:2607.24890v2`, p. 9), the prose states that for
$X_1, \dots, X_n \stackrel{\mathrm{iid}}{\sim} N(\theta, 1)$ with $\Theta = \{1, 2\}$ and
$g(\theta) = \theta$, the LMVUE $t_1(x) = a_1 + b_1 e^{n\bar{X}}$ at $\theta = 1$ "ranges over
$(-\infty, \infty)$, with $b > 0$". Since $b_1 > 0$ and $\exp(n\bar{X}) > 0$ on $\mathbb{R}^n$, its
range is $(a_1, \infty)$ with $a_1 = 1 - 1/(e^n - 1) > 0$ (`range_twoPointLmvueOne`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_24890

/-! ### Section 3.4: Two-point Gaussian parameter space $\Theta = \{1, 2\}$ -/

section TwoPointGaussian

/-- Product distribution $P_\theta = N(\theta, 1)^{\otimes n}$ on `Fin n → ℝ`. -/
noncomputable def twoPointGaussian (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal θ 1

/-- Definitional unfolding of `twoPointGaussian`. -/
lemma twoPointGaussian_def (n : ℕ) (θ : ℝ) :
    twoPointGaussian n θ = Measure.pi fun _ : Fin n ↦ gaussianReal θ 1 := rfl

/-- `twoPointGaussian n θ` is a probability measure for every $n$ and $\theta$. -/
instance instIsProbabilityMeasureTwoPointGaussian (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (twoPointGaussian n θ) := by rw [twoPointGaussian_def]; infer_instance

private lemma gaussianReal_eq_withDensity_shift (δ θ : ℝ) :
    gaussianReal δ 1 = (gaussianReal θ 1).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp ((δ - θ) * y - (δ ^ 2 - θ ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero δ one_ne_zero, gaussianReal_of_var_ne_zero θ one_ne_zero,
    gaussianPDF_def, gaussianPDF_def,
    ← withDensity_mul volume (measurable_gaussianPDFReal θ 1).ennreal_ofReal (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg θ 1 y)]; congr 1
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Exact Radon--Nikodym density relating `twoPointGaussian n δ` and `twoPointGaussian n θ`. -/
theorem twoPointGaussian_eq_withDensity (n : ℕ) (δ θ : ℝ) :
    twoPointGaussian n δ =
      (twoPointGaussian n θ).withDensity (fun x : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp ((δ - θ) * (∑ i, x i) - n * (δ ^ 2 - θ ^ 2) / 2))) := by
  symm; refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let r : Fin n → ℝ → ℝ := fun i y ↦
    (s i).indicator (fun z ↦ Real.exp ((δ - θ) * z - (δ ^ 2 - θ ^ 2) / 2)) y
  have hr_nn : ∀ i y, 0 ≤ r i y := fun i y ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) y
  have hr_int : ∀ i, Integrable (r i) (gaussianReal θ 1) := fun _ ↦ by
    have hexp : (fun z : ℝ ↦ Real.exp ((δ - θ) * z - (δ ^ 2 - θ ^ 2) / 2)) =
        fun z ↦ Real.exp (-(δ ^ 2 - θ ^ 2) / 2) * Real.exp ((δ - θ) * z) := by
      ext z; rw [← Real.exp_add]; congr 1; ring
    exact (hexp ▸ (integrable_exp_mul_gaussianReal (δ - θ)).const_mul _).indicator (hs _)
  have hind_ofReal : (fun x : Fin n → ℝ ↦ (univ.pi s).indicator
      (fun z ↦ ENNReal.ofReal (Real.exp ((δ - θ) * (∑ i, z i) - n * (δ ^ 2 - θ ^ 2) / 2))) x) =
      fun x ↦ ENNReal.ofReal (∏ i, r i (x i)) := by
    ext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]; congr 1
      have hri : ∀ i, r i (x i) = Real.exp ((δ - θ) * x i - (δ ^ 2 - θ ^ 2) / 2) :=
        fun i ↦ indicator_of_mem (hx i (mem_univ i)) _
      simp_rw [hri, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx; rcases hx with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), hind_ofReal, twoPointGaussian_def,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hr_int)
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ hr_nn i (x i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hr_nn i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hr_int i) (ae_of_all _ (hr_nn i)),
    gaussianReal_eq_withDensity_shift δ θ, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact lintegral_congr fun y ↦ by by_cases hy : y ∈ s i <;> simp [r, hy]

/-- Mutual absolute continuity of `twoPointGaussian n δ` and `twoPointGaussian n θ`. -/
theorem twoPointGaussian_absolutelyContinuous (n : ℕ) (δ θ : ℝ) :
    twoPointGaussian n δ ≪ twoPointGaussian n θ := by
  rw [twoPointGaussian_eq_withDensity n δ θ]; exact withDensity_absolutelyContinuous _ _

/-- General formula for the likelihood ratio of `twoPointGaussian n` a.e. under $P_\theta$. -/
theorem likelihoodRatio_twoPointGaussian_ae (n : ℕ) (δ θ : ℝ) :
    likelihoodRatio (twoPointGaussian n) δ θ =ᵐ[twoPointGaussian n θ]
      fun x : Fin n → ℝ ↦ Real.exp ((δ - θ) * (∑ i, x i) - n * (δ ^ 2 - θ ^ 2) / 2) := by
  have hrn : (twoPointGaussian n δ).rnDeriv (twoPointGaussian n θ) =ᵐ[twoPointGaussian n θ]
      fun x : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp ((δ - θ) * (∑ i, x i) - n * (δ ^ 2 - θ ^ 2) / 2)) := by
    conv_lhs => rw [twoPointGaussian_eq_withDensity n δ θ]
    exact Measure.rnDeriv_withDensity (twoPointGaussian n θ) (by fun_prop)
  filter_upwards [hrn] with x hx
  rw [likelihoodRatio_apply, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Likelihood ratio $\Omega_{2,1}(x) = \exp(\sum_i x_i - 3n/2)$ a.e. under $P_1$. -/
theorem likelihoodRatio_twoPointGaussian_two_one (n : ℕ) :
    likelihoodRatio (twoPointGaussian n) 2 1 =ᵐ[twoPointGaussian n 1]
      fun x : Fin n → ℝ ↦ Real.exp ((∑ i, x i) - 3 * n / 2) :=
  (likelihoodRatio_twoPointGaussian_ae n 2 1).mono fun x hx ↦
    hx.trans (congrArg Real.exp (by ring))

/-- Likelihood ratio $\Omega_{1,2}(x) = \exp(-\sum_i x_i + 3n/2)$ a.e. under $P_2$. -/
theorem likelihoodRatio_twoPointGaussian_one_two (n : ℕ) :
    likelihoodRatio (twoPointGaussian n) 1 2 =ᵐ[twoPointGaussian n 2]
      fun x : Fin n → ℝ ↦ Real.exp (-(∑ i, x i) + 3 * n / 2) :=
  (likelihoodRatio_twoPointGaussian_ae n 1 2).mono fun x hx ↦
    hx.trans (congrArg Real.exp (by ring))

/-- Integrability of $\exp(c \sum_i x_i)$ under `twoPointGaussian n θ`. -/
theorem integrable_exp_mul_sum_twoPointGaussian (n : ℕ) (θ c : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i)) (twoPointGaussian n θ) := by
  have heq : (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i)) =
      fun x ↦ ∏ i : Fin n, Real.exp (c * x i) := by ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq, twoPointGaussian_def]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal c

/-- Square-integrability of $\exp(c \sum_i x_i)$ under `twoPointGaussian n θ`. -/
theorem memLp_exp_mul_sum_twoPointGaussian (n : ℕ) (θ c : ℝ) :
    MemLp (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i)) 2 (twoPointGaussian n θ) := by
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i)) := by fun_prop
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr ?_
  have hsq : (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i) ^ 2) =
      fun x ↦ Real.exp ((2 * c) * ∑ i, x i) := by ext x; rw [sq, ← Real.exp_add]; congr 1; ring
  exact hsq ▸ integrable_exp_mul_sum_twoPointGaussian n θ (2 * c)

/-- Moment-generating formula for $\sum_i x_i$ under `twoPointGaussian n θ`. -/
theorem integral_exp_mul_sum_twoPointGaussian (n : ℕ) (θ c : ℝ) :
    ∫ x : Fin n → ℝ, Real.exp (c * ∑ i, x i) ∂(twoPointGaussian n θ) =
      Real.exp (n * (θ * c + c ^ 2 / 2)) := by
  have heq : (fun x : Fin n → ℝ ↦ Real.exp (c * ∑ i, x i)) =
      fun x ↦ ∏ i : Fin n, Real.exp (c * x i) := by ext x; rw [Finset.mul_sum, Real.exp_sum]
  have h1d : ∫ y : ℝ, Real.exp (c * y) ∂(gaussianReal θ 1) = Real.exp (θ * c + c ^ 2 / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := θ) (v := 1)) c
  rw [heq, twoPointGaussian_def, integral_fintype_prod_eq_pow (fun y : ℝ ↦ Real.exp (c * y)),
    Fintype.card_fin, h1d, ← Real.exp_nat_mul]

/-- Every likelihood ratio $\Omega_{\delta,\theta}$ belongs to $L^2(P_\theta)$ for
`twoPointGaussian`. -/
theorem memLp_likelihoodRatio_twoPointGaussian (n : ℕ) (δ θ : ℝ) :
    MemLp (likelihoodRatio (twoPointGaussian n) δ θ) 2 (twoPointGaussian n θ) := by
  have hexp : (fun x : Fin n → ℝ ↦ Real.exp ((δ - θ) * (∑ i, x i) - n * (δ ^ 2 - θ ^ 2) / 2)) =
      fun x ↦ Real.exp (-(n * (δ ^ 2 - θ ^ 2) / 2)) * Real.exp ((δ - θ) * ∑ i, x i) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  exact (hexp ▸ (memLp_exp_mul_sum_twoPointGaussian n θ (δ - θ)).const_mul _).ae_eq
    (likelihoodRatio_twoPointGaussian_ae n δ θ).symm

/-- Slope coefficient $b_1 = 1 / (\exp(5n/2) - \exp(3n/2))$ of the LMVUE at $\theta = 1$. -/
noncomputable def twoPointLmvueOneB (n : ℕ) : ℝ :=
  1 / (Real.exp (5 * (n : ℝ) / 2) - Real.exp (3 * (n : ℝ) / 2))

/-- Intercept coefficient $a_1 = 1 - 1 / (\exp(n) - 1)$ of the LMVUE at $\theta = 1$. -/
noncomputable def twoPointLmvueOneA (n : ℕ) : ℝ :=
  1 - 1 / (Real.exp (n : ℝ) - 1)

/-- Exact LMVUE $t_1(x) = a_1 + b_1 \exp(\sum_i x_i)$ of $g(\theta) = \theta$ at $\theta = 1$. -/
noncomputable def twoPointLmvueOne (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  twoPointLmvueOneA n + twoPointLmvueOneB n * Real.exp (∑ i, x i)

/-- Definitional unfolding of `twoPointLmvueOne`. -/
lemma twoPointLmvueOne_def (n : ℕ) :
    twoPointLmvueOne n = fun x : Fin n → ℝ ↦
      twoPointLmvueOneA n + twoPointLmvueOneB n * Real.exp (∑ i, x i) := rfl

/-- Strictly positive slope $b_1 > 0$ of `twoPointLmvueOne` for $n \ge 1$. -/
theorem twoPointLmvueOneB_pos {n : ℕ} (hn : 1 ≤ n) : 0 < twoPointLmvueOneB n := by
  rw [twoPointLmvueOneB, one_div_pos, sub_pos, Real.exp_lt_exp]
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; linarith

/-- Strictly positive intercept $a_1 > 0$ of `twoPointLmvueOne` for $n \ge 1$. -/
theorem twoPointLmvueOneA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < twoPointLmvueOneA n := by
  have he1 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hen : Real.exp 1 ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hn)
  rw [twoPointLmvueOneA, sub_pos]; exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma integral_affine_exp_sum_twoPointGaussian (n : ℕ) (a b θ c : ℝ) :
    ∫ x : Fin n → ℝ, (a + b * Real.exp (c * ∑ i, x i)) ∂(twoPointGaussian n θ) =
      a + b * Real.exp (n * (θ * c + c ^ 2 / 2)) := by
  rw [integral_add (integrable_const _)
      ((integrable_exp_mul_sum_twoPointGaussian n θ c).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_exp_mul_sum_twoPointGaussian]

/-- `twoPointLmvueOne n` is an unbiased Bahadur estimate of $g(\theta) = \theta$ on $\{1, 2\}$. -/
theorem twoPointLmvueOne_mem_unbiasedEstimates {n : ℕ} (hn : 1 ≤ n) :
    twoPointLmvueOne n ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id := by
  have hrew : twoPointLmvueOne n = fun x : Fin n → ℝ ↦
      twoPointLmvueOneA n + twoPointLmvueOneB n * Real.exp (1 * ∑ i, x i) := by
    ext x; simp [twoPointLmvueOne]
  have h53 : Real.exp (5 * (n : ℝ) / 2) = Real.exp (3 * (n : ℝ) / 2) * Real.exp (n : ℝ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hen_ne : Real.exp (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr hn); linarith
  have he3_ne : Real.exp (3 * (n : ℝ) / 2) ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨⟨by unfold twoPointLmvueOne; fun_prop, fun θ _ ↦
    hrew ▸ (memLp_const _).add ((memLp_exp_mul_sum_twoPointGaussian n θ 1).const_mul _)⟩,
    fun θ hθ ↦ ?_⟩
  rcases hθ with rfl | rfl
  · rw [hrew, integral_affine_exp_sum_twoPointGaussian,
      show (n : ℝ) * (1 * 1 + 1 ^ 2 / 2) = 3 * (n : ℝ) / 2 by ring,
      twoPointLmvueOneA, twoPointLmvueOneB, h53,
      show Real.exp (3 * (n : ℝ) / 2) * Real.exp (n : ℝ) - Real.exp (3 * (n : ℝ) / 2) =
        Real.exp (3 * (n : ℝ) / 2) * (Real.exp (n : ℝ) - 1) by ring]
    dsimp only [id]; field_simp [hen_ne, he3_ne]; ring
  · rw [hrew, integral_affine_exp_sum_twoPointGaussian,
      show (n : ℝ) * (2 * 1 + 1 ^ 2 / 2) = 5 * (n : ℝ) / 2 by ring,
      twoPointLmvueOneA, twoPointLmvueOneB, h53,
      show Real.exp (3 * (n : ℝ) / 2) * Real.exp (n : ℝ) - Real.exp (3 * (n : ℝ) / 2) =
        Real.exp (3 * (n : ℝ) / 2) * (Real.exp (n : ℝ) - 1) by ring]
    dsimp only [id]; field_simp [hen_ne, he3_ne]; ring

/-- Exact description of $W_1$ on $\{1, 2\}$: `likelihoodRatioSpan` at $\theta = 1$ equals the
span of $1$ and $\exp(\sum_i x_i)$. -/
theorem likelihoodRatioSpan_twoPointGaussian_one (n : ℕ) :
    likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 1 =
      Submodule.span ℝ
        ({(memLp_const (μ := twoPointGaussian n 1) (1 : ℝ)).toLp (fun _ ↦ 1),
          (memLp_exp_mul_sum_twoPointGaussian n 1 1).toLp
            (fun x : Fin n → ℝ ↦ Real.exp (1 * ∑ i, x i))} :
          Set (Lp ℝ 2 (twoPointGaussian n 1))) := by
  classical
  have hcLp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 1) := memLp_const 1
  set u₀ : Lp ℝ 2 (twoPointGaussian n 1) := hcLp.toLp (fun _ ↦ 1)
  set u₁ : Lp ℝ 2 (twoPointGaussian n 1) :=
    (memLp_exp_mul_sum_twoPointGaussian n 1 1).toLp (fun x ↦ Real.exp (1 * ∑ i, x i))
  let F : Finset (Lp ℝ 2 (twoPointGaussian n 1)) := {u₀, u₁}
  have hF : (↑F : Set (Lp ℝ 2 (twoPointGaussian n 1))) = {u₀, u₁} := by simp [F]
  have hU_closed : IsClosed ((Submodule.span ℝ ({u₀, u₁} : Set _) :
      Submodule ℝ (Lp ℝ 2 (twoPointGaussian n 1))) : Set (Lp ℝ 2 (twoPointGaussian n 1))) := by
    rw [← hF]
    exact (Submodule.span ℝ (↑F : Set (Lp ℝ 2 (twoPointGaussian n
      1)))).isClosed_of_finiteDimensional
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hU_closed)
    (Submodule.span_le.mpr ?_)
  · rintro x ⟨δ, hδ, hx⟩
    rcases hδ with rfl | rfl
    · rw [Lp.ext (hx.trans ((likelihoodRatio_self_ae _ 1).trans hcLp.coeFn_toLp.symm))]
      exact Submodule.subset_span (mem_insert u₀ {u₁})
    · have hx_eq : x = Real.exp (-3 * (n : ℝ) / 2) • u₁ := by
        rw [Lp.ext_iff]
        filter_upwards [hx, likelihoodRatio_twoPointGaussian_two_one n,
          Lp.coeFn_smul (Real.exp (-3 * (n : ℝ) / 2)) u₁,
          (memLp_exp_mul_sum_twoPointGaussian n 1 1).coeFn_toLp] with z hz₁ hz₂ hz₃ hz₄
        rw [hz₁, hz₂, hz₃, Pi.smul_apply, hz₄, smul_eq_mul, ← Real.exp_add]; congr 1; ring
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem u₀ rfl))
  · rintro x (rfl | hx)
    · exact one_mem_likelihoodRatioSpan (Or.inl rfl)
    · rw [mem_singleton_iff.mp hx]
      have hΩ := toLp_likelihoodRatio_mem_likelihoodRatioSpan (Θ_sub := ({1, 2} : Set ℝ))
        (Or.inr rfl) (memLp_likelihoodRatio_twoPointGaussian n 2 1)
      have hu₁_eq : u₁ = Real.exp (3 * (n : ℝ) / 2) •
          (memLp_likelihoodRatio_twoPointGaussian n 2 1).toLp
            (likelihoodRatio (twoPointGaussian n) 2 1) := by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_exp_mul_sum_twoPointGaussian n 1 1).coeFn_toLp,
          Lp.coeFn_smul (Real.exp (3 * (n : ℝ) / 2))
            ((memLp_likelihoodRatio_twoPointGaussian n 2 1).toLp _),
          (memLp_likelihoodRatio_twoPointGaussian n 2 1).coeFn_toLp,
          likelihoodRatio_twoPointGaussian_two_one n] with z hz₁ hz₂ hz₃ hz₄
        rw [hz₁, hz₂, Pi.smul_apply, hz₃, hz₄, smul_eq_mul, ← Real.exp_add]; congr 1; ring
      change u₁ ∈ likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 1
      rw [hu₁_eq]; exact (likelihoodRatioSpan _ _ _).smul_mem _ hΩ

/-- `twoPointLmvueOne n` lies in $W_1$ and is the LMVUE of $g(\theta) = \theta$ at $\theta = 1$. -/
theorem isLmvueAt_twoPointLmvueOne {n : ℕ} (hn : 1 ≤ n) :
    IsLmvueAt (twoPointGaussian n) ({1, 2} : Set ℝ) id 1 (twoPointLmvueOne n) := by
  have hunb := twoPointLmvueOne_mem_unbiasedEstimates hn
  have hmem : (hunb.1.2 1 (Or.inl rfl)).toLp (twoPointLmvueOne n) ∈
      likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 1 := by
    rw [likelihoodRatioSpan_twoPointGaussian_one]
    have hcLp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 1) := memLp_const 1
    let u₀ : Lp ℝ 2 (twoPointGaussian n 1) := hcLp.toLp (fun _ ↦ 1)
    let u₁ : Lp ℝ 2 (twoPointGaussian n 1) :=
      (memLp_exp_mul_sum_twoPointGaussian n 1 1).toLp (fun x ↦ Real.exp (1 * ∑ i, x i))
    have heq : (hunb.1.2 1 (Or.inl rfl)).toLp (twoPointLmvueOne n) =
        twoPointLmvueOneA n • u₀ + twoPointLmvueOneB n • u₁ := by
      rw [Lp.ext_iff]
      filter_upwards [(hunb.1.2 1 (Or.inl rfl)).coeFn_toLp,
        Lp.coeFn_add (twoPointLmvueOneA n • u₀) (twoPointLmvueOneB n • u₁),
        Lp.coeFn_smul (twoPointLmvueOneA n) u₀, hcLp.coeFn_toLp,
        Lp.coeFn_smul (twoPointLmvueOneB n) u₁,
        (memLp_exp_mul_sum_twoPointGaussian n 1 1).coeFn_toLp]
        with x hx hadd hsm₀ hu₀ hsm₁ hu₁
      rw [hx, hadd, Pi.add_apply, hsm₀, Pi.smul_apply, hu₀, hsm₁, Pi.smul_apply, hu₁,
        twoPointLmvueOne, smul_eq_mul, mul_one, smul_eq_mul, one_mul]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert u₀ {u₁})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem u₀ rfl)))
  have hlm := (lmvue_iff_mem_likelihoodRatioSpan
    (fun _ _ ↦ inferInstance) (fun δ _ ↦ twoPointGaussian_absolutelyContinuous n δ 1)
    (fun δ _ ↦ memLp_likelihoodRatio_twoPointGaussian n δ 1) hunb.1 (Or.inl rfl)).mpr hmem
  exact ⟨hunb, fun f hf hf_unb ↦ hlm.2 f hf fun δ hδ ↦
    ⟨(hf_unb δ hδ).1, (hf_unb δ hδ).2.trans (hunb.2 δ hδ).symm⟩⟩

/-- The image of `twoPointLmvueOne n` ($n \ge 1$) is the open half-line $(a_1, \infty)$. -/
theorem range_twoPointLmvueOne {n : ℕ} (hn : 1 ≤ n) :
    range (twoPointLmvueOne n) = Ioi (twoPointLmvueOneA n) := by
  have hb : 0 < twoPointLmvueOneB n := twoPointLmvueOneB_pos hn
  ext y; simp only [mem_range, mem_Ioi]; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩; rw [twoPointLmvueOne]; linarith [mul_pos hb (Real.exp_pos (∑ i, x i))]
  · let i₀ : Fin n := ⟨0, hn⟩
    let s := Real.log ((y - twoPointLmvueOneA n) / twoPointLmvueOneB n)
    refine ⟨Function.update (0 : Fin n → ℝ) i₀ s, ?_⟩
    have hsum : (∑ i : Fin n, Function.update (0 : Fin n → ℝ) i₀ s i) = s := by
      simp [Finset.sum_update_of_mem (Finset.mem_univ i₀)]
    rw [twoPointLmvueOne, hsum, Real.exp_log (div_pos (sub_pos.mpr hy) hb),
      mul_div_cancel₀ _ hb.ne', add_sub_cancel]

/-- Refutation of the full-line range claim: `Set.range (twoPointLmvueOne n) ≠ Set.univ`. -/
theorem range_twoPointLmvueOne_ne_univ {n : ℕ} (hn : 1 ≤ n) :
    range (twoPointLmvueOne n) ≠ univ := by
  rw [range_twoPointLmvueOne hn]
  exact fun h ↦ lt_irrefl _ (h.symm ▸ mem_univ (twoPointLmvueOneA n))

/-- Slope coefficient $b_2 = 1 / (\exp(-3n/2) - \exp(-n/2))$ of the LMVUE at $\theta = 2$. -/
noncomputable def twoPointLmvueTwoB (n : ℕ) : ℝ :=
  1 / (Real.exp (-3 * (n : ℝ) / 2) - Real.exp (-(n : ℝ) / 2))

/-- Intercept coefficient $a_2 = 1 - b_2 \exp(-n/2)$ of the LMVUE at $\theta = 2$. -/
noncomputable def twoPointLmvueTwoA (n : ℕ) : ℝ :=
  1 - twoPointLmvueTwoB n * Real.exp (-(n : ℝ) / 2)

/-- Exact LMVUE $t_2(x) = a_2 + b_2 \exp(-\sum_i x_i)$ of $g(\theta) = \theta$ at $\theta = 2$. -/
noncomputable def twoPointLmvueTwo (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  twoPointLmvueTwoA n + twoPointLmvueTwoB n * Real.exp (-∑ i, x i)

/-- Definitional unfolding of `twoPointLmvueTwo`. -/
theorem twoPointLmvueTwo_def (n : ℕ) :
    twoPointLmvueTwo n = fun x : Fin n → ℝ ↦
      twoPointLmvueTwoA n + twoPointLmvueTwoB n * Real.exp (-∑ i, x i) := rfl

/-- Strictly negative slope $b_2 < 0$ of `twoPointLmvueTwo` for $n \ge 1$. -/
theorem twoPointLmvueTwoB_neg {n : ℕ} (hn : 1 ≤ n) : twoPointLmvueTwoB n < 0 := by
  rw [twoPointLmvueTwoB, one_div_neg, sub_neg, Real.exp_lt_exp]
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; linarith

/-- `twoPointLmvueTwo n` is an unbiased Bahadur estimate of $g(\theta) = \theta$ on $\{1, 2\}$. -/
theorem twoPointLmvueTwo_mem_unbiasedEstimates {n : ℕ} (hn : 1 ≤ n) :
    twoPointLmvueTwo n ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id := by
  have hrew : twoPointLmvueTwo n = fun x : Fin n → ℝ ↦
      twoPointLmvueTwoA n + twoPointLmvueTwoB n * Real.exp ((-1) * ∑ i, x i) := by
    ext x; simp [twoPointLmvueTwo]
  refine ⟨⟨by unfold twoPointLmvueTwo; fun_prop, fun θ _ ↦
    hrew ▸ (memLp_const _).add ((memLp_exp_mul_sum_twoPointGaussian n θ (-1)).const_mul _)⟩,
    fun θ hθ ↦ ?_⟩
  rcases hθ with rfl | rfl
  · rw [hrew, integral_affine_exp_sum_twoPointGaussian, twoPointLmvueTwoA,
      show (n : ℝ) * (1 * (-1) + (-1) ^ 2 / 2) = -(n : ℝ) / 2 by ring]; dsimp only [id]; ring
  · rw [hrew, integral_affine_exp_sum_twoPointGaussian, twoPointLmvueTwoA, twoPointLmvueTwoB]
    set E3 := Real.exp (-3 * (n : ℝ) / 2); set E1 := Real.exp (-(n : ℝ) / 2)
    have harg : Real.exp ((n : ℝ) * (2 * (-1) + (-1) ^ 2 / 2)) = E3 := by dsimp [E3]; congr 1; ring
    have hne : E3 - E1 ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne
    rw [harg]; dsimp only [id]; field_simp [hne]; ring

/-- Exact description of $W_2$ on $\{1, 2\}$: `likelihoodRatioSpan` at $\theta = 2$ equals the
span of $1$ and $\exp(-\sum_i x_i)$. -/
theorem likelihoodRatioSpan_twoPointGaussian_two (n : ℕ) :
    likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 2 =
      Submodule.span ℝ
        ({(memLp_const (μ := twoPointGaussian n 2) (1 : ℝ)).toLp (fun _ ↦ 1),
          (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).toLp
            (fun x : Fin n → ℝ ↦ Real.exp ((-1) * ∑ i, x i))} :
          Set (Lp ℝ 2 (twoPointGaussian n 2))) := by
  classical
  have hcLp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 2) := memLp_const 1
  set u₀ : Lp ℝ 2 (twoPointGaussian n 2) := hcLp.toLp (fun _ ↦ 1)
  set u₁ : Lp ℝ 2 (twoPointGaussian n 2) :=
    (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).toLp (fun x ↦ Real.exp ((-1) * ∑ i, x i))
  let F : Finset (Lp ℝ 2 (twoPointGaussian n 2)) := {u₀, u₁}
  have hF : (↑F : Set (Lp ℝ 2 (twoPointGaussian n 2))) = {u₀, u₁} := by simp [F]
  have hU_closed : IsClosed ((Submodule.span ℝ ({u₀, u₁} : Set _) :
      Submodule ℝ (Lp ℝ 2 (twoPointGaussian n 2))) : Set (Lp ℝ 2 (twoPointGaussian n 2))) := by
    rw [← hF]
    exact (Submodule.span ℝ (↑F : Set (Lp ℝ 2 (twoPointGaussian n
      2)))).isClosed_of_finiteDimensional
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hU_closed)
    (Submodule.span_le.mpr ?_)
  · rintro x ⟨δ, hδ, hx⟩
    rcases hδ with rfl | rfl
    · have hx_eq : x = Real.exp (3 * (n : ℝ) / 2) • u₁ := by
        rw [Lp.ext_iff]
        filter_upwards [hx, likelihoodRatio_twoPointGaussian_one_two n,
          Lp.coeFn_smul (Real.exp (3 * (n : ℝ) / 2)) u₁,
          (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).coeFn_toLp] with z hz₁ hz₂ hz₃ hz₄
        rw [hz₁, hz₂, hz₃, Pi.smul_apply, hz₄, smul_eq_mul, ← Real.exp_add]; congr 1; ring
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem u₀ rfl))
    · rw [Lp.ext (hx.trans ((likelihoodRatio_self_ae _ 2).trans hcLp.coeFn_toLp.symm))]
      exact Submodule.subset_span (mem_insert u₀ {u₁})
  · rintro x (rfl | hx)
    · exact one_mem_likelihoodRatioSpan (Or.inr rfl)
    · rw [mem_singleton_iff.mp hx]
      have hΩ := toLp_likelihoodRatio_mem_likelihoodRatioSpan (Θ_sub := ({1, 2} : Set ℝ))
        (Or.inl rfl) (memLp_likelihoodRatio_twoPointGaussian n 1 2)
      have hu₁_eq : u₁ = Real.exp (-3 * (n : ℝ) / 2) •
          (memLp_likelihoodRatio_twoPointGaussian n 1 2).toLp
            (likelihoodRatio (twoPointGaussian n) 1 2) := by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).coeFn_toLp,
          Lp.coeFn_smul (Real.exp (-3 * (n : ℝ) / 2))
            ((memLp_likelihoodRatio_twoPointGaussian n 1 2).toLp _),
          (memLp_likelihoodRatio_twoPointGaussian n 1 2).coeFn_toLp,
          likelihoodRatio_twoPointGaussian_one_two n] with z hz₁ hz₂ hz₃ hz₄
        rw [hz₁, hz₂, Pi.smul_apply, hz₃, hz₄, smul_eq_mul, ← Real.exp_add]; congr 1; ring
      change u₁ ∈ likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 2
      rw [hu₁_eq]; exact (likelihoodRatioSpan _ _ _).smul_mem _ hΩ

/-- `twoPointLmvueTwo n` lies in $W_2$ and is the LMVUE of $g(\theta) = \theta$ at $\theta = 2$. -/
theorem isLmvueAt_twoPointLmvueTwo {n : ℕ} (hn : 1 ≤ n) :
    IsLmvueAt (twoPointGaussian n) ({1, 2} : Set ℝ) id 2 (twoPointLmvueTwo n) := by
  have hunb := twoPointLmvueTwo_mem_unbiasedEstimates hn
  have hmem : (hunb.1.2 2 (Or.inr rfl)).toLp (twoPointLmvueTwo n) ∈
      likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 2 := by
    rw [likelihoodRatioSpan_twoPointGaussian_two]
    have hcLp : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 2) := memLp_const 1
    let u₀ : Lp ℝ 2 (twoPointGaussian n 2) := hcLp.toLp (fun _ ↦ 1)
    let u₁ : Lp ℝ 2 (twoPointGaussian n 2) :=
      (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).toLp (fun x ↦ Real.exp ((-1) * ∑ i, x i))
    have heq : (hunb.1.2 2 (Or.inr rfl)).toLp (twoPointLmvueTwo n) =
        twoPointLmvueTwoA n • u₀ + twoPointLmvueTwoB n • u₁ := by
      rw [Lp.ext_iff]
      filter_upwards [(hunb.1.2 2 (Or.inr rfl)).coeFn_toLp,
        Lp.coeFn_add (twoPointLmvueTwoA n • u₀) (twoPointLmvueTwoB n • u₁),
        Lp.coeFn_smul (twoPointLmvueTwoA n) u₀, hcLp.coeFn_toLp,
        Lp.coeFn_smul (twoPointLmvueTwoB n) u₁,
        (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).coeFn_toLp]
        with x hx hadd hsm₀ hu₀ hsm₁ hu₁
      rw [hx, hadd, Pi.add_apply, hsm₀, Pi.smul_apply, hu₀, hsm₁, Pi.smul_apply, hu₁,
        twoPointLmvueTwo, smul_eq_mul, mul_one, smul_eq_mul, neg_one_mul]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert u₀ {u₁})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem u₀ rfl)))
  have hlm := (lmvue_iff_mem_likelihoodRatioSpan
    (fun _ _ ↦ inferInstance) (fun δ _ ↦ twoPointGaussian_absolutelyContinuous n δ 2)
    (fun δ _ ↦ memLp_likelihoodRatio_twoPointGaussian n δ 2) hunb.1 (Or.inr rfl)).mpr hmem
  exact ⟨hunb, fun f hf hf_unb ↦ hlm.2 f hf fun δ hδ ↦
    ⟨(hf_unb δ hδ).1, (hf_unb δ hδ).2.trans (hunb.2 δ hδ).symm⟩⟩

private lemma isOpenPosMeasure_twoPointGaussian (n : ℕ) (θ : ℝ) :
    (twoPointGaussian n θ).IsOpenPosMeasure := by
  have h1 : (gaussianReal θ 1).IsOpenPosMeasure := by
    refine Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure ℝ)) fun s hs ↦ ?_
    rw [gaussianReal_of_var_ne_zero θ one_ne_zero, gaussianPDF_def,
      withDensity_apply_eq_zero' (measurable_gaussianPDFReal θ 1).ennreal_ofReal.aemeasurable] at hs
    refine measure_mono_null (fun x hx ↦ ?_) hs
    exact ⟨(ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos θ 1 x one_ne_zero)).ne', hx⟩
  rw [twoPointGaussian_def]
  have : ∀ _ : Fin n, (gaussianReal θ 1).IsOpenPosMeasure := fun _ ↦ h1; infer_instance

private lemma exp_pos_neg_sum_coeffs_zero {n : ℕ} (hn : 1 ≤ n) {a b c d : ℝ}
    (h : (fun x : Fin n → ℝ ↦ a + b * Real.exp (∑ i, x i)) =ᵐ[twoPointGaussian n 1]
      fun x ↦ c + d * Real.exp (-∑ i, x i)) :
    b = 0 ∧ d = 0 ∧ a = c := by
  have : (twoPointGaussian n 1).IsOpenPosMeasure := isOpenPosMeasure_twoPointGaussian n 1
  have hcont₁ : Continuous (fun x : Fin n → ℝ ↦ a + b * Real.exp (∑ i, x i)) := by fun_prop
  have hcont₂ : Continuous (fun x : Fin n → ℝ ↦ c + d * Real.exp (-∑ i, x i)) := by fun_prop
  have hpt : ∀ x : Fin n → ℝ, a + b * Real.exp (∑ i, x i) = c + d * Real.exp (-∑ i, x i) :=
    congr_fun ((hcont₁.ae_eq_iff_eq (twoPointGaussian n 1) hcont₂).mp h)
  let i₀ : Fin n := ⟨0, hn⟩; let vec (s : ℝ) : Fin n → ℝ := Function.update (0 : Fin n → ℝ) i₀ s
  have hsum (s : ℝ) : (∑ i : Fin n, vec s i) = s := by
    simp [vec, Finset.sum_update_of_mem (Finset.mem_univ i₀)]
  have h0 := hpt (vec 0); have h1 := hpt (vec 1); have hm1 := hpt (vec (-1))
  rw [hsum 0, Real.exp_zero, neg_zero, Real.exp_zero, mul_one, mul_one] at h0
  rw [hsum 1, Real.exp_neg] at h1; rw [hsum (-1), neg_neg, Real.exp_neg] at hm1
  set e := Real.exp 1
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < e := by linarith
  have he_inv_lt : e⁻¹ < 1 := inv_lt_one_of_one_lt₀ he_gt
  have hbd_add : b + d = 0 :=
    (mul_eq_zero.mp (show (b + d) * (e - e⁻¹) = 0 by linarith)).resolve_right (by linarith)
  have hsq : e + e⁻¹ - 2 = (e - 1) ^ 2 * e⁻¹ := by field_simp [he_pos.ne']; ring
  have hsum_pos : 0 < e + e⁻¹ - 2 :=
    hsq ▸ mul_pos (sq_pos_of_pos (by linarith)) (inv_pos.mpr he_pos)
  have hbd_sub : b - d = 0 :=
    (mul_eq_zero.mp (show (b - d) * (e + e⁻¹ - 2) = 0 by linarith)).resolve_right hsum_pos.ne'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The LMVUEs at $\theta = 1$ and $\theta = 2$ are not $P_1$-almost-everywhere equal. -/
theorem not_ae_eq_twoPointLmvueOne_twoPointLmvueTwo {n : ℕ} (hn : 1 ≤ n) :
    ¬ (twoPointLmvueOne n =ᵐ[twoPointGaussian n 1] twoPointLmvueTwo n) :=
  fun hae ↦ (twoPointLmvueOneB_pos hn).ne' (exp_pos_neg_sum_coeffs_zero hn hae).1

private lemma mem_span_pair_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {u₀ u₁ v : E} :
    v ∈ Submodule.span ℝ ({u₀, u₁} : Set E) ↔ ∃ a b : ℝ, v = a • u₀ + b • u₁ := by
  rw [Set.insert_eq, Submodule.span_union, Submodule.mem_sup]
  refine ⟨fun ⟨y, hy, z, hz, h⟩ ↦ ?_, fun ⟨a, b, h⟩ ↦
    ⟨a • u₀, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
      b • u₁, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, h.symm⟩⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hz with ⟨b, rfl⟩; exact ⟨a, b, h.symm⟩

/-- Collapse of $C = W_1 \cap W_2$ to constants: any Bahadur estimate $t$ on $\{1, 2\}$ whose
$L^2(P_1)$ and $L^2(P_2)$ classes lie in $W_1$ and $W_2$ is almost everywhere constant. -/
theorem ae_eq_const_of_mem_likelihoodRatioSpan_one_and_two {n : ℕ} (hn : 1 ≤ n)
    {t : (Fin n → ℝ) → ℝ}
    (ht : IsBahadurEstimate (twoPointGaussian n) ({1, 2} : Set ℝ) t)
    (h₁ : (ht.2 1 (Or.inl rfl)).toLp t ∈
      likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 1)
    (h₂ : (ht.2 2 (Or.inr rfl)).toLp t ∈
      likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 2) :
    ∃ a : ℝ, t =ᵐ[twoPointGaussian n 1] (fun _ ↦ a) ∧
      t =ᵐ[twoPointGaussian n 2] (fun _ ↦ a) := by
  rw [likelihoodRatioSpan_twoPointGaussian_one, mem_span_pair_iff] at h₁
  rw [likelihoodRatioSpan_twoPointGaussian_two, mem_span_pair_iff] at h₂
  rcases h₁ with ⟨a, b, hab⟩; rcases h₂ with ⟨c, d, hcd⟩
  have hc₁ : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 1) := memLp_const 1
  have hc₂ : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℝ)) 2 (twoPointGaussian n 2) := memLp_const 1
  have hae₁ : t =ᵐ[twoPointGaussian n 1] fun x ↦ a + b * Real.exp (∑ i, x i) := by
    filter_upwards [(ht.2 1 (Or.inl rfl)).coeFn_toLp.symm, Lp.ext_iff.mp hab,
      Lp.coeFn_add (a • hc₁.toLp (fun _ ↦ 1))
        (b • (memLp_exp_mul_sum_twoPointGaussian n 1 1).toLp _),
      Lp.coeFn_smul a (hc₁.toLp (fun _ ↦ 1)), hc₁.coeFn_toLp,
      Lp.coeFn_smul b ((memLp_exp_mul_sum_twoPointGaussian n 1 1).toLp _),
      (memLp_exp_mul_sum_twoPointGaussian n 1 1).coeFn_toLp]
      with x ht₁ hx hadd hsm₀ hu₀ hsm₁ hu₁
    exact ht₁.trans (hx.trans (by
      rw [hadd, Pi.add_apply, hsm₀, Pi.smul_apply, hu₀, hsm₁, Pi.smul_apply, hu₁,
        smul_eq_mul, mul_one, smul_eq_mul, one_mul]))
  have hae₂ : t =ᵐ[twoPointGaussian n 2] fun x ↦ c + d * Real.exp (-∑ i, x i) := by
    filter_upwards [(ht.2 2 (Or.inr rfl)).coeFn_toLp.symm, Lp.ext_iff.mp hcd,
      Lp.coeFn_add (c • hc₂.toLp (fun _ ↦ 1))
        (d • (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).toLp _),
      Lp.coeFn_smul c (hc₂.toLp (fun _ ↦ 1)), hc₂.coeFn_toLp,
      Lp.coeFn_smul d ((memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).toLp _),
      (memLp_exp_mul_sum_twoPointGaussian n 2 (-1)).coeFn_toLp]
      with x ht₂ hx hadd hsm₀ hu₀ hsm₁ hu₁
    exact ht₂.trans (hx.trans (by
      rw [hadd, Pi.add_apply, hsm₀, Pi.smul_apply, hu₀, hsm₁, Pi.smul_apply, hu₁,
        smul_eq_mul, mul_one, smul_eq_mul, neg_one_mul]))
  have hae₂₁ := (twoPointGaussian_absolutelyContinuous n 1 2).ae_le hae₂
  obtain ⟨rfl, rfl, rfl⟩ := exp_pos_neg_sum_coeffs_zero hn (hae₁.symm.trans hae₂₁)
  exact ⟨a, hae₁.mono fun _ hx ↦ by simpa using hx, hae₂.mono fun _ hx ↦ by simpa using hx⟩

/-- Nonexistence of a UMVUE for $g(\theta) = \theta$ on the two-point Gaussian model
$\Theta = \{1, 2\}$ ($n \ge 1$), even among unbiased Bahadur estimates $U_g$. -/
theorem no_umvue_twoPointGaussian {n : ℕ} (hn : 1 ≤ n) :
    (¬ ∃ t, IsUmvue (twoPointGaussian n) ({1, 2} : Set ℝ) id t) ∧
      (¬ ∃ t ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id,
        ∀ θ ∈ ({1, 2} : Set ℝ),
          ∀ t' ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id,
            variance t (twoPointGaussian n θ) ≤ variance t' (twoPointGaussian n θ)) := by
  have hno_ug : ¬ ∃ t ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id,
      ∀ θ ∈ ({1, 2} : Set ℝ),
        ∀ t' ∈ unbiasedEstimates (twoPointGaussian n) ({1, 2} : Set ℝ) id,
          variance t (twoPointGaussian n θ) ≤ variance t' (twoPointGaussian n θ) := by
    rintro ⟨t, ht, hmin⟩
    have ht₁ := twoPointLmvueOne_mem_unbiasedEstimates hn
    have ht₂ := twoPointLmvueTwo_mem_unbiasedEstimates hn
    have hlm₁ := isLmvueAt_twoPointLmvueOne hn; have hlm₂ := isLmvueAt_twoPointLmvueTwo hn
    have hmem₁ : (ht.1.2 1 (Or.inl rfl)).toLp t ∈
        likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 1 :=
      (lmvue_iff_mem_likelihoodRatioSpan (fun _ _ ↦ inferInstance)
        (fun δ _ ↦ twoPointGaussian_absolutelyContinuous n δ 1)
        (fun δ _ ↦ memLp_likelihoodRatio_twoPointGaussian n δ 1) ht.1 (Or.inl rfl)).mp
        ⟨⟨ht.1, fun _ _ ↦ rfl⟩, fun f hf hf_unb ↦ (hmin 1 (Or.inl rfl) _ ht₁).trans
          (hlm₁.2 f hf fun δ hδ ↦ ⟨(hf_unb δ hδ).1, (hf_unb δ hδ).2.trans (ht.2 δ hδ)⟩)⟩
    have hmem₂ : (ht.1.2 2 (Or.inr rfl)).toLp t ∈
        likelihoodRatioSpan (twoPointGaussian n) ({1, 2} : Set ℝ) 2 :=
      (lmvue_iff_mem_likelihoodRatioSpan (fun _ _ ↦ inferInstance)
        (fun δ _ ↦ twoPointGaussian_absolutelyContinuous n δ 2)
        (fun δ _ ↦ memLp_likelihoodRatio_twoPointGaussian n δ 2) ht.1 (Or.inr rfl)).mp
        ⟨⟨ht.1, fun _ _ ↦ rfl⟩, fun f hf hf_unb ↦ (hmin 2 (Or.inr rfl) _ ht₂).trans
          (hlm₂.2 f hf fun δ hδ ↦ ⟨(hf_unb δ hδ).1, (hf_unb δ hδ).2.trans (ht.2 δ hδ)⟩)⟩
    rcases ae_eq_const_of_mem_likelihoodRatioSpan_one_and_two hn ht.1 hmem₁ hmem₂ with
      ⟨a, ha₁, ha₂⟩
    have h1 : a = 1 := by
      have := ht.2 1 (Or.inl rfl)
      rwa [integral_congr_ae ha₁, integral_const, probReal_univ, one_smul] at this
    have h2 : a = 2 := by
      have := ht.2 2 (Or.inr rfl)
      rwa [integral_congr_ae ha₂, integral_const, probReal_univ, one_smul] at this
    linarith
  refine ⟨fun ⟨t, humvue⟩ ↦ hno_ug ⟨t, humvue.1, fun θ hθ t' ht' ↦ ?_⟩, hno_ug⟩
  exact (humvue.2 θ hθ).2 t' (ht'.1.2 θ hθ) fun δ hδ ↦ ⟨ht'.1.integrable hδ, ht'.2 δ hδ⟩

end TwoPointGaussian

end Papers.arxiv_2607_24890
