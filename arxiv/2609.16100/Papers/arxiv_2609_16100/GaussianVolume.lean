module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Combinatorics.Discrepancy.MartonTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Giannopoulos Partial Coloring Lemma

This module formalizes the Gaussian volume partial coloring ingredient from Section 2 of Nikhil
Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`),
under standard Lean axioms: for every $n \ge 1$ and every measurable, convex, origin-symmetric set
$K \subseteq \mathbb{R}^n$ with standard Gaussian measure $\gamma_n(K) \ge e^{-n/10}$, the dilate
$10 K$ contains a partial coloring $x \in \{-1, 0, 1\}^n$ with at least $n/4$ nonzero coordinates.
The proof combines the Gaussian density shift inequality
$\gamma_n(c + K) \ge e^{-\|c\|^2/2}\gamma_n(K)$ for origin-symmetric $K$ with Marton's
Hamming-diameter bound on $\{0, 1\}^n$.

## Main declarations

- `Papers.«arxiv-2609.16100».giannopoulos_partial_coloring`: Giannopoulos's partial coloring
  lemma for origin-symmetric convex sets of Gaussian measure at least $e^{-n/10}$.

## Source correspondence

Formalizes Section 2 (`\label{sec:general}`, equations `\eqref{eq1}`–`\eqref{eq2}` and footnote 2)
of Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*,
`arXiv:2609.16100`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_16100

private noncomputable def shiftVec (n : ℕ) (b : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if b i then (1 / 10 : ℝ) else -(1 / 10 : ℝ)

private lemma shiftVec_apply (n : ℕ) (b : Fin n → Bool) (i : Fin n) :
    shiftVec n b i = if b i then (1 / 10 : ℝ) else -(1 / 10 : ℝ) := rfl

private lemma shiftVec_norm_sq (n : ℕ) (b : Fin n → Bool) :
    ‖shiftVec n b‖ ^ 2 = (n : ℝ) / 100 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ i : Fin n, (shiftVec n b i) ^ 2 = (1 / 100 : ℝ) := fun i ↦ by
    rw [shiftVec_apply]
    cases b i <;> norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma gaussian_density_symm_add_le (n : ℕ) (c x : EuclideanSpace ℝ (Fin n)) :
    2 * Real.exp (-‖c‖ ^ 2 / 2) *
        ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) ≤
      (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖c + x‖ ^ 2 / 2) +
        (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖c + -x‖ ^ 2 / 2) := by
  have h1 : -‖c + x‖ ^ 2 / 2 = -‖c‖ ^ 2 / 2 + -‖x‖ ^ 2 / 2 + -⟪c, x⟫ := by
    rw [norm_add_sq_real]
    ring
  have h2 : -‖c + -x‖ ^ 2 / 2 = -‖c‖ ^ 2 / 2 + -‖x‖ ^ 2 / 2 + ⟪c, x⟫ := by
    rw [← sub_eq_add_neg, norm_sub_sq_real]
    ring
  have hexp1 : Real.exp (-‖c + x‖ ^ 2 / 2) =
      Real.exp (-‖c‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-⟪c, x⟫) := by
    rw [h1, Real.exp_add, Real.exp_add]
  have hexp2 : Real.exp (-‖c + -x‖ ^ 2 / 2) =
      Real.exp (-‖c‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) * Real.exp ⟪c, x⟫ := by
    rw [h2, Real.exp_add, Real.exp_add]
  have hcosh : 2 * (Real.exp (-‖c‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2)) ≤
      Real.exp (-‖c + x‖ ^ 2 / 2) + Real.exp (-‖c + -x‖ ^ 2 / 2) := by
    rw [hexp1, hexp2]
    have hc : (2 : ℝ) ≤ Real.exp ⟪c, x⟫ + Real.exp (-⟪c, x⟫) := by
      linarith [Real.add_one_le_exp ⟪c, x⟫, Real.add_one_le_exp (-⟪c, x⟫)]
    have hprod : 0 ≤ Real.exp (-‖c‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by positivity
    nlinarith
  have hpref : (0 : ℝ) ≤ (2 * π) ^ (-(n : ℝ) / 2) := by positivity
  calc
    2 * Real.exp (-‖c‖ ^ 2 / 2) * ((2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
      = (2 * π) ^ (-(n : ℝ) / 2) *
          (2 * (Real.exp (-‖c‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by ring
    _ ≤ (2 * π) ^ (-(n : ℝ) / 2) *
          (Real.exp (-‖c + x‖ ^ 2 / 2) + Real.exp (-‖c + -x‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hcosh hpref
    _ = (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖c + x‖ ^ 2 / 2) +
          (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖c + -x‖ ^ 2 / 2) := by ring

private lemma stdGaussian_real_image_add_ge (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_meas : MeasurableSet K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (c : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-‖c‖ ^ 2 / 2) * (stdGaussian (EuclideanSpace ℝ (Fin n))).real K ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real ((fun y ↦ c + y) '' K) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ρ : E → ℝ := fun x ↦ (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x ↦ by positivity
  have hρ_meas : Measurable ρ := by fun_prop
  have hγ : stdGaussian E = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
    simpa [E, ρ] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))
  let eAdd : E ≃ᵐ E := (Homeomorph.addLeft c).toMeasurableEquiv
  have heAdd_mp : MeasurePreserving eAdd volume volume :=
    measurePreserving_add_left (volume : Measure E) c
  have hKc_eq : (fun y ↦ c + y) '' K = eAdd '' K := rfl
  have hKc_meas : MeasurableSet ((fun y ↦ c + y) '' K) :=
    hKc_eq ▸ eAdd.measurableEmbedding.measurableSet_image.mpr hK_meas
  let eNeg : E ≃ᵐ E := (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toHomeomorph.toMeasurableEquiv
  have heNeg_mp : MeasurePreserving eNeg volume volume :=
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving
  have hK_neg : eNeg '' K = K := by
    ext x
    simp only [Set.mem_image, eNeg, Homeomorph.toMeasurableEquiv_coe,
      LinearIsometryEquiv.coe_toHomeomorph]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hK_symm y hy
    · intro hx
      exact ⟨-x, hK_symm x hx, neg_neg x⟩
  have h_pos : (stdGaussian E) ((fun y ↦ c + y) '' K) =
      ∫⁻ x in K, ENNReal.ofReal (ρ (c + x)) ∂volume := by
    rw [hγ, withDensity_apply _ hKc_meas, hKc_eq,
      ← heAdd_mp.setLIntegral_comp_emb eAdd.measurableEmbedding]
    rfl
  have h_neg : (stdGaussian E) ((fun y ↦ c + y) '' K) =
      ∫⁻ x in K, ENNReal.ofReal (ρ (c + -x)) ∂volume := by
    rw [h_pos]
    conv_lhs => rw [← hK_neg]
    rw [← heNeg_mp.setLIntegral_comp_emb eNeg.measurableEmbedding]
    rfl
  have h_sum : (stdGaussian E) ((fun y ↦ c + y) '' K) +
      (stdGaussian E) ((fun y ↦ c + y) '' K) =
      ∫⁻ x in K, ENNReal.ofReal (ρ (c + x) + ρ (c + -x)) ∂volume := by
    have hadd := lintegral_add_left' (μ := volume.restrict K)
      (f := fun x ↦ ENNReal.ofReal (ρ (c + x))) (g := fun x ↦ ENNReal.ofReal (ρ (c + -x)))
      ((ENNReal.measurable_ofReal.comp hρ_meas).comp (measurable_const_add c)).aemeasurable
    calc
      (stdGaussian E) ((fun y ↦ c + y) '' K) + (stdGaussian E) ((fun y ↦ c + y) '' K)
        = (∫⁻ x in K, ENNReal.ofReal (ρ (c + x)) ∂volume) +
            (∫⁻ x in K, ENNReal.ofReal (ρ (c + -x)) ∂volume) :=
            congr_arg₂ (· + ·) h_pos h_neg
      _ = ∫⁻ x in K, ENNReal.ofReal (ρ (c + x)) + ENNReal.ofReal (ρ (c + -x)) ∂volume :=
            hadd.symm
      _ = ∫⁻ x in K, ENNReal.ofReal (ρ (c + x) + ρ (c + -x)) ∂volume :=
            setLIntegral_congr_fun hK_meas fun x _ ↦
              (ENNReal.ofReal_add (hρ_nonneg _) (hρ_nonneg _)).symm
  have h_bound : 2 * ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)) * (stdGaussian E) K ≤
      (stdGaussian E) ((fun y ↦ c + y) '' K) + (stdGaussian E) ((fun y ↦ c + y) '' K) := by
    have hcmul := lintegral_const_mul (μ := volume.restrict K)
      (2 * ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)))
      (show Measurable fun x ↦ ENNReal.ofReal (ρ x) from ENNReal.measurable_ofReal.comp hρ_meas)
    rw [h_sum, hγ, withDensity_apply _ hK_meas, ← hcmul]
    refine setLIntegral_mono (ENNReal.measurable_ofReal.comp (by fun_prop)) fun x _ ↦ ?_
    rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [gaussian_density_symm_add_le n c x]
  have h_two : (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)) * (stdGaussian E) K) ≤
      (2 : ℝ≥0∞) * (stdGaussian E) ((fun y ↦ c + y) '' K) := by
    calc
      (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)) * (stdGaussian E) K)
        = 2 * ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)) * (stdGaussian E) K := by ring
      _ ≤ (stdGaussian E) ((fun y ↦ c + y) '' K) +
            (stdGaussian E) ((fun y ↦ c + y) '' K) := h_bound
      _ = (2 : ℝ≥0∞) * (stdGaussian E) ((fun y ↦ c + y) '' K) := (two_mul _).symm
  have h_enn : ENNReal.ofReal (Real.exp (-‖c‖ ^ 2 / 2)) * (stdGaussian E) K ≤
      (stdGaussian E) ((fun y ↦ c + y) '' K) :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h_two
  have h_real := ENNReal.toReal_mono (measure_ne_top (stdGaussian E) _) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h_real
  exact h_real

/-- **Giannopoulos's partial coloring lemma**: for every $n \ge 1$ and every measurable, convex,
origin-symmetric set $K \subseteq \mathbb{R}^n$ with standard Gaussian measure
$\gamma_n(K) \ge e^{-n/10}$, there exists $x \in 10 K$ with $x \in \{-1, 0, 1\}^n$ and at least
$n/4$ nonzero coordinates. -/
theorem giannopoulos_partial_coloring (n : ℕ) (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK_meas : MeasurableSet K)
    (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_vol : Real.exp (-(n : ℝ) / 10) ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real K) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      x ∈ (10 : ℝ) • K ∧
      (∀ i : Fin n, x i ∈ ({-1, 0, 1} : Set ℝ)) ∧
      (n : ℝ) / 4 ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let γ : Measure E := stdGaussian E
  let Kb : (Fin n → Bool) → Set E := fun b ↦ (fun y ↦ shiftVec n b + y) '' K
  have hKb_meas : ∀ b : Fin n → Bool, MeasurableSet (Kb b) := fun b ↦
    ((Homeomorph.addLeft (shiftVec n b)).measurableEmbedding.measurableSet_image).mpr hK_meas
  have hKb_vol : ∀ b : Fin n → Bool,
      ENNReal.ofReal (Real.exp (-(21 / 200 : ℝ) * (n : ℝ))) ≤ γ (Kb b) := by
    intro b
    have hshift := stdGaussian_real_image_add_ge n K hK_meas hK_symm (shiftVec n b)
    rw [shiftVec_norm_sq] at hshift
    have hexp_eq : Real.exp (-(21 / 200 : ℝ) * (n : ℝ)) =
        Real.exp (-((n : ℝ) / 100) / 2) * Real.exp (-(n : ℝ) / 10) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hreal_le : Real.exp (-(21 / 200 : ℝ) * (n : ℝ)) ≤ γ.real (Kb b) := by
      rw [hexp_eq]
      exact le_trans (mul_le_mul_of_nonneg_left hK_vol (Real.exp_pos _).le) hshift
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top γ (Kb b)))
  let f : (Fin n → Bool) → E → ℝ≥0∞ :=
    fun b y ↦ (Kb b).indicator (fun _ ↦ (1 : ℝ≥0∞)) y
  have hf_meas : ∀ b : Fin n → Bool, Measurable (f b) := fun b ↦
    measurable_const.indicator (hKb_meas b)
  have hf_lintegral : ∫⁻ y, (∑ b : Fin n → Bool, f b y) ∂γ = ∑ b : Fin n → Bool, γ (Kb b) := by
    rw [lintegral_finsetSum Finset.univ fun b _ ↦ hf_meas b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact lintegral_indicator_one (hKb_meas b)
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-(21 / 200 : ℝ) * (n : ℝ)))
  have hsum_le : c ≤ ∫⁻ y, (∑ b : Fin n → Bool, f b y) ∂γ := by
    rw [hf_lintegral]
    have hconst : c = ∑ _ : Fin n → Bool,
        ENNReal.ofReal (Real.exp (-(21 / 200 : ℝ) * (n : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      simp [c]
    rw [hconst]
    exact Finset.sum_le_sum fun b _ ↦ hKb_vol b
  have hsum_ne_top : ∫⁻ y, (∑ b : Fin n → Bool, f b y) ∂γ ≠ ⊤ := by
    rw [hf_lintegral]
    exact (ENNReal.sum_lt_top.mpr fun b _ ↦ measure_lt_top γ (Kb b)).ne
  have hy_exists : ∃ y : E, c ≤ ∑ b : Fin n → Bool, f b y := by
    by_contra! hlt
    have hae : (fun y ↦ ∑ b : Fin n → Bool, f b y) =ᵐ[γ] fun _ ↦ c := by
      refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun y ↦ (hlt y).le)
        hsum_ne_top aemeasurable_const ?_
      simpa using hsum_le
    obtain ⟨y, hy⟩ := hae.exists
    exact absurd hy (hlt y).ne
  obtain ⟨y, hy⟩ := hy_exists
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun b : Fin n → Bool ↦ y ∈ Kb b
  have hFy_eq : ∑ b : Fin n → Bool, f b y = (A.card : ℝ≥0∞) := by
    have hterm : ∀ b : Fin n → Bool,
        f b y = if b ∈ A then (1 : ℝ≥0∞) else 0 := fun b ↦ by
      by_cases hb : y ∈ Kb b
      · simp [f, A, hb]
      · simp [f, A, hb]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hA_card : (2 : ℝ) ^ n * Real.exp (-(21 / 200 : ℝ) * (n : ℝ)) ≤ (A.card : ℝ) := by
    have hle : c ≤ (A.card : ℝ≥0∞) := hFy_eq ▸ hy
    have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top A.card) hle
    rw [ENNReal.toReal_natCast] at hreal
    rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hA_ne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hA0
    rw [hA0, Finset.card_empty, Nat.cast_zero] at hA_card
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * Real.exp (-(21 / 200 : ℝ) * (n : ℝ)) := by positivity
    linarith
  obtain ⟨b₁, hb₁, b₂, hb₂, hdist⟩ := Discrepancy.exists_mem_hammingDist_ge_of_exp_le_card
    hA_ne (by norm_num : (0 : ℝ) ≤ 21 / 200) hA_card
  have hsqrt_le : √(2 * (21 / 200 : ℝ)) ≤ 3 / 4 := by
    have hsq : √((3 / 4 : ℝ) ^ 2) = 3 / 4 := Real.sqrt_sq (by norm_num)
    exact (Real.sqrt_le_sqrt (by norm_num : 2 * (21 / 200 : ℝ) ≤ (3 / 4) ^ 2)).trans_eq hsq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdist_ge : (n : ℝ) / 4 ≤ (hammingDist b₁ b₂ : ℝ) := by
    have hmul : (1 / 4 : ℝ) * (n : ℝ) ≤ (1 - √(2 * (21 / 200 : ℝ))) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    linarith
  refine ⟨(5 : ℝ) • (shiftVec n b₁ - shiftVec n b₂), ?_, ?_, ?_⟩
  · rw [Finset.mem_filter] at hb₁ hb₂
    obtain ⟨k₁, hk₁, hky₁⟩ := hb₁.2
    obtain ⟨k₂, hk₂, hky₂⟩ := hb₂.2
    have hk₁' : shiftVec n b₁ - y ∈ K := by
      have heq : shiftVec n b₁ - y = -k₁ := by
        rw [← hky₁, sub_add_cancel_left]
      rw [heq]
      exact hK_symm k₁ hk₁
    have hk₂' : y - shiftVec n b₂ ∈ K := by
      have heq : y - shiftVec n b₂ = k₂ := by
        rw [← hky₂, add_sub_cancel_left]
      rw [heq]
      exact hk₂
    have hmid : (1 / 2 : ℝ) • (shiftVec n b₁ - shiftVec n b₂) ∈ K := by
      have hconv := hK_conv hk₁' hk₂' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have heq : (1 / 2 : ℝ) • (shiftVec n b₁ - y) + (1 / 2 : ℝ) • (y - shiftVec n b₂) =
          (1 / 2 : ℝ) • (shiftVec n b₁ - shiftVec n b₂) := by
        rw [← smul_add, sub_add_sub_cancel]
      rwa [heq] at hconv
    refine ⟨(1 / 2 : ℝ) • (shiftVec n b₁ - shiftVec n b₂), hmid, ?_⟩
    dsimp only
    rw [smul_smul]
    norm_num
  · intro i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, shiftVec_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases b₁ i <;> cases b₂ i <;> norm_num
  · have hfilt : (Finset.univ.filter fun i : Fin n ↦
        ((5 : ℝ) • (shiftVec n b₁ - shiftVec n b₂)) i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ b₁ i ≠ b₂ i := by
      congr 1
      ext i
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, shiftVec_apply, ne_eq]
      cases b₁ i <;> cases b₂ i <;> norm_num
    rw [hfilt]
    exact hdist_ge

end Papers.arxiv_2609_16100
