module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.HadamardOnsager
public import Papers.arxiv_2604_25535.PathPolyApprox

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Measurability, Event Integrability, and Onsager Preparation for Polynomial AMP

Preparatory estimates for **Lemma 17** in `arXiv:2604.25535v2`:
matrix-level measurability and bounded-norm control for `ampXIter`, $L^2$ integrability of
normalized differences on the bounded spectral-norm event $\mathcal{E} = \{ \|W\| \le C_W \}$,
uniform $L^{2m}$ proximity between $q(z^l)$ and $q(\check{x}^l)$, and convergence to zero of the
centered Onsager row-sum term.

## Main declarations

- `Papers.arxiv_2604_25535.measurable_ampXIter`: matrix-level measurability of `ampXIter`.
- `Papers.arxiv_2604_25535.normN_ampXIter_le_on_event`: uniform deterministic bound
  `normN (ampXIter t h S M l) ≤ C_W + 2` when `spectralNorm M ≤ C_W`.
- `Papers.arxiv_2604_25535.integrable_normN_ampZIter_sq`,
  `Papers.arxiv_2604_25535.integrable_normN_poly_ampZIter_sq`,
  `Papers.arxiv_2604_25535.integrable_normN_z_sub_x_on_event`,
  `Papers.arxiv_2604_25535.integrable_normN_poly_z_sub_tanh_x_on_event`: $L^2$ integrability
  on $\mathcal{E}$.
- `Papers.arxiv_2604_25535.tendsto_sup_poly_ampZIter_sub_cxIter_pow`: uniform polynomial
  moment transfer $\sup_i \mathbb{E}[(q(z^l_i) - q(\check{x}^l_i))^{2m}] \to 0$.
- `Papers.arxiv_2604_25535.onsager_row_centered_tendsto_zero`: $L^2$ convergence of the centered
  Onsager row-sum term $\mathrm{diag}(t S (p'(z^{l+1}) - \mathbb{E} p'(\widecheck{X}^{l+1})))
  p(z^l)$ to zero.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3, Proof of
  Lemma 17 (Equation (26), `arxiv.tex`, lines 1941--1975).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Measurability, uniform norm bounds, and Gaussian $L^2$ helpers -/

private lemma measurable_matrix_apply_ar {n : ℕ} (i j : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

open scoped Matrix.Norms.L2Operator in
private lemma measurable_spectralNorm {n : ℕ} :
    Measurable (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have heq : (spectralNorm : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun M ↦ ‖M‖ :=
    funext spectralNorm_def
  rw [heq]
  exact continuous_norm.measurable

private lemma measurable_eventInd {n : ℕ} (C_W : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      if spectralNorm M ≤ C_W then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_Iic.preimage measurable_spectralNorm)
    measurable_const measurable_const

/-- Matrix-level measurability of `ampXIter t h S W l i`. -/
theorem measurable_ampXIter {n : ℕ} (t h : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (l : ℕ) (i : Fin n),
      Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ ampXIter t h S W l i) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
      intro i
      rcases l with _ | _ | l
      · rw [show (fun W : Matrix (Fin n) (Fin n) ℝ ↦ ampXIter t h S W 0 i) = fun _ ↦ 0 by
          ext W; simp]
        exact measurable_const
      · simp only [Nat.zero_add, ampXIter_one, Matrix.mulVec, dotProduct]
        exact measurable_finset_sum_fun _ fun r _ ↦
          (measurable_matrix_apply_ar i r).mul measurable_const
      · simp only [ampXIter_succ_succ, Pi.sub_apply, Matrix.mulVec_diagonal]
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        exact (measurable_finset_sum_fun _ fun r _ ↦ (measurable_matrix_apply_ar i r).mul
          ((measurable_skTanh h).comp (ih (l + 1) (by omega) r))).sub
          (measurable_const.mul ((measurable_skTanh h).comp (ih l (by omega) i)))

/-- If every entry of $v \in \mathbb{R}^n$ satisfies $|v_i| \le 1$, then $\|v\|_n \le 1$. -/
theorem normN_comp_abs_le_one {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    normN v ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normN_def]
  · refine (normN_le_sup_norm hn v).trans ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simpa [Real.norm_eq_abs] using hv i

/-- Uniform deterministic bound $\|x^l\|_n \le C_W + 2$ on the event $\|W\| \le C_W$ whenever
$t \ge 0$ and $t \lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert \le \log 2$. -/
theorem normN_ampXIter_le_on_event {n : ℕ} {t h C_W : ℝ} (ht : 0 ≤ t) (hCW : 0 ≤ C_W)
    {S M : Matrix (Fin n) (Fin n) ℝ} (hS_norm : t * rowSumNorm S ≤ Real.log 2)
    (hM : spectralNorm M ≤ C_W) (l : ℕ) :
    normN (ampXIter t h S M l) ≤ C_W + 2 := by
  rcases l with _ | _ | l
  · rw [ampXIter_zero, normN_zero]; linarith
  · rw [Nat.zero_add, ampXIter_one]
    have h1 := normN_mulVec_le_spectralNorm M (fun _ ↦ skTanh h 0)
    have h2 : normN (fun _ : Fin n ↦ skTanh h 0) ≤ 1 :=
      normN_comp_abs_le_one fun _ ↦ abs_skTanh_le_one h 0
    calc normN (M *ᵥ fun _ ↦ skTanh h 0)
        ≤ spectralNorm M * 1 := h1.trans (mul_le_mul_of_nonneg_left h2 (spectralNorm_nonneg M))
      _ ≤ C_W * 1 := mul_le_mul_of_nonneg_right hM zero_le_one
      _ ≤ C_W + 2 := by linarith
  · rw [ampXIter_succ_succ]
    have h1 := normN_sub_le (M *ᵥ (skTanh h ∘ ampXIter t h S M (l + 1)))
      (Matrix.diagonal (t • (S *ᵥ 1) - qIter t h S 0 (l + 2)) *ᵥ
        (skTanh h ∘ ampXIter t h S M l))
    have ht1 : normN (M *ᵥ (skTanh h ∘ ampXIter t h S M (l + 1))) ≤ C_W := by
      have hmul := normN_mulVec_le_spectralNorm M (skTanh h ∘ ampXIter t h S M (l + 1))
      have hv : normN (skTanh h ∘ ampXIter t h S M (l + 1)) ≤ 1 :=
        normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h _
      calc normN (M *ᵥ (skTanh h ∘ ampXIter t h S M (l + 1)))
          ≤ spectralNorm M * 1 := hmul.trans (mul_le_mul_of_nonneg_left hv (spectralNorm_nonneg M))
        _ ≤ C_W := by linarith
    have hq_le := norm_qIter_le_log_two ht h hS_norm (l + 2)
    have hd_norm : ‖t • (S *ᵥ 1) - qIter t h S 0 (l + 2)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hS1 : ‖t • (S *ᵥ (1 : Fin n → ℝ))‖ ≤ Real.log 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        have h1norm : ‖(1 : Fin n → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
        calc t * ‖S *ᵥ (1 : Fin n → ℝ)‖
            ≤ t * (rowSumNorm S * ‖(1 : Fin n → ℝ)‖) :=
              mul_le_mul_of_nonneg_left (norm_mulVec_le_rowSumNorm S 1) ht
          _ ≤ t * (rowSumNorm S * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1norm (rowSumNorm_nonneg S)) ht
          _ ≤ Real.log 2 := by linarith
      linarith [log_two_lt_one]
    have ht2 : normN (Matrix.diagonal (t • (S *ᵥ 1) - qIter t h S 0 (l + 2)) *ᵥ
        (skTanh h ∘ ampXIter t h S M l)) ≤ 2 := by
      have hv : normN (skTanh h ∘ ampXIter t h S M l) ≤ 1 :=
        normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h _
      calc normN (Matrix.diagonal (t • (S *ᵥ 1) - qIter t h S 0 (l + 2)) *ᵥ
              (skTanh h ∘ ampXIter t h S M l))
          ≤ ‖t • (S *ᵥ 1) - qIter t h S 0 (l + 2)‖ *
              normN (skTanh h ∘ ampXIter t h S M l) :=
            normN_diagonal_mulVec_le _ _
        _ ≤ 2 * 1 := mul_le_mul hd_norm hv (normN_nonneg _) zero_le_two
        _ = 2 := mul_one 2
    linarith

/-- Cauchy--Schwarz bound $|\mathbb{E}[\varphi(\xi)]| \le \sqrt{\mathbb{E}[\varphi(\xi)^2]}$ for
standard normal $\xi \sim \mathcal{N}(0, 1)$. -/
theorem abs_integral_gaussianReal_le_sqrt_integral_sq {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (gaussianReal 0 1))
    (hφ2 : Integrable (fun ξ ↦ φ ξ ^ 2) (gaussianReal 0 1)) :
    |∫ ξ, φ ξ ∂gaussianReal 0 1| ≤ Real.sqrt (∫ ξ, φ ξ ^ 2 ∂gaussianReal 0 1) := by
  obtain ⟨_, hcs⟩ := integrable_and_abs_integral_mul_le hφ
    (integrable_const (1 : ℝ)).aestronglyMeasurable hφ2 (integrable_const ((1 : ℝ) ^ 2))
  simpa using hcs

/-- Integrability of $\|z^l\|_n^2$ under `IsSKMatrixSeq`. -/
theorem integrable_normN_ampZIter_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (p : Polynomial ℝ) (l : ℕ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ normN (ampZIter p (W n ω) l) ^ 2) (P n) := by
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  obtain ⟨_, _, hbd⟩ := exists_integral_ampZIter_even_pow_le hC ht hW p l 1
  obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (ampZIter p (W n ω) l i) ^ 2) fun i _ ↦ by
      simpa only [mul_one] using (hbd n hn i).1
  have heq : (fun ω ↦ normN (ampZIter p (W n ω) l) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (ampZIter p (W n ω) l i) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]
  rw [heq]; exact hsum_int.const_mul _

/-- Integrability of $\|p(z^l)\|_n^2$ under `IsSKMatrixSeq`. -/
theorem integrable_normN_poly_ampZIter_sq
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (p : Polynomial ℝ) (l : ℕ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) l) ^ 2) (P n) := by
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  obtain ⟨_, _, hbd⟩ := integrable_poly_ampZIter_even_pow hC ht hW p p l 1
  obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (p.eval (ampZIter p (W n ω) l i)) ^ 2) fun i _ ↦ by
      simpa only [mul_one] using (hbd n hn i).1
  have heq : (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) l) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n ω) l i)) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
  rw [heq]; exact hsum_int.const_mul _

/-- Integrability of $\|z^l - x^l\|_n^2 \mathbf{1}_{\{\|W\| \le C_W\}}$ under `IsSKMatrixSeq`. -/
theorem integrable_normN_z_sub_x_on_event
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (hCW : 0 < C_W) (p : Polynomial ℝ)
    (l : ℕ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦
      normN (ampZIter p (W n ω) l - ampXIter t h (S n) (W n ω) l) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then 1 else 0)) (P n) := by
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hz_int := integrable_normN_ampZIter_sq hC ht.pos.le hW p l hn
  have hdom : Integrable (fun ω ↦
      2 * (normN (ampZIter p (W n ω) l) ^ 2 + (C_W + 2) ^ 2)) (P n) :=
    (hz_int.add (integrable_const _)).const_mul 2
  have hS_norm := (mul_rowSumNorm_lt_log_two hC.satisfiesAssK ht.toNonneg hn).le
  have hm_norm : ∀ g : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ,
      (∀ i, Measurable fun M ↦ g M i) → Measurable fun M ↦ normN (g M) ^ 2 := fun g hg ↦ by
    have heq : (fun M ↦ normN (g M) ^ 2) = fun M ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (g M i) ^ 2 := by
      ext M; rw [normN_sq hn, div_eq_inv_mul]
    rw [heq]; exact measurable_const.mul (measurable_finset_sum_fun Finset.univ fun i _ ↦
      (hg i).pow_const 2)
  have hm : AEStronglyMeasurable (fun ω ↦
      normN (ampZIter p (W n ω) l - ampXIter t h (S n) (W n ω) l) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0)) (P n) :=
    (((hm_norm (fun M i ↦ ampZIter p M l i - ampXIter t h (S n) M l i) fun i ↦
      (measurable_ampZIter p l i).sub (measurable_ampXIter t h (S n) l i)).mul
        (measurable_eventInd C_W)).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ normN (ampZIter p (W n ω) l - ampXIter t h (S n) (W n ω) l) ^ 2 *
      (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0) :=
    mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  split_ifs with hE
  · rw [mul_one]
    have hx := normN_ampXIter_le_on_event ht.pos.le hCW.le hS_norm hE l (h := h)
    have htri := normN_sub_le (ampZIter p (W n ω) l) (ampXIter t h (S n) (W n ω) l)
    have hsq : normN (ampZIter p (W n ω) l - ampXIter t h (S n) (W n ω) l) ^ 2 ≤
        (normN (ampZIter p (W n ω) l) + (C_W + 2)) ^ 2 :=
      pow_le_pow_left₀ (normN_nonneg _) (htri.trans (by linarith)) 2
    nlinarith [sq_nonneg (normN (ampZIter p (W n ω) l) - (C_W + 2))]
  · rw [mul_zero]; positivity

/-- Integrability of $\|p(z^l) - \mathrm{Tanh}(x^l)\|_n^2 \mathbf{1}_{\{\|W\| \le C_W\}}$ under
`IsSKMatrixSeq`. -/
theorem integrable_normN_poly_z_sub_tanh_x_on_event
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (p : Polynomial ℝ) (l : ℕ)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦
      normN (p.eval ∘ ampZIter p (W n ω) l - skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then 1 else 0)) (P n) := by
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hp_int := integrable_normN_poly_ampZIter_sq hC ht hW p l hn
  have hdom : Integrable (fun ω ↦ 2 * (normN (p.eval ∘ ampZIter p (W n ω) l) ^ 2 + 1)) (P n) :=
    (hp_int.add (integrable_const 1)).const_mul 2
  have hm_norm : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
      normN (p.eval ∘ ampZIter p M l - skTanh h ∘ ampXIter t h (S n) M l) ^ 2 := by
    have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦
          normN (p.eval ∘ ampZIter p M l - skTanh h ∘ ampXIter t h (S n) M l) ^ 2) =
        fun M ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (p.eval (ampZIter p M l i) - skTanh h (ampXIter t h (S n) M l i)) ^ 2 := by
      ext M; rw [normN_sq hn, div_eq_inv_mul]; rfl
    rw [heq]
    exact measurable_const.mul (measurable_finset_sum_fun Finset.univ fun i _ ↦
      ((p.continuous.measurable.comp (measurable_ampZIter p l i)).sub
        ((measurable_skTanh h).comp (measurable_ampXIter t h (S n) l i))).pow_const 2)
  have hm : AEStronglyMeasurable (fun ω ↦
      normN (p.eval ∘ ampZIter p (W n ω) l - skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0)) (P n) :=
    ((hm_norm.mul (measurable_eventInd C_W)).comp_aemeasurable
      hWn.aemeasurable).aestronglyMeasurable
  refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ normN (p.eval ∘ ampZIter p (W n ω) l -
      skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
      (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0) :=
    mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have htri := normN_sub_le (p.eval ∘ ampZIter p (W n ω) l)
    (skTanh h ∘ ampXIter t h (S n) (W n ω) l)
  have htanh : normN (skTanh h ∘ ampXIter t h (S n) (W n ω) l) ≤ 1 :=
    normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h _
  have hsq : normN (p.eval ∘ ampZIter p (W n ω) l -
      skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 ≤
      2 * (normN (p.eval ∘ ampZIter p (W n ω) l) ^ 2 + 1) := by
    have hle : normN (p.eval ∘ ampZIter p (W n ω) l -
        skTanh h ∘ ampXIter t h (S n) (W n ω) l) ≤
        normN (p.eval ∘ ampZIter p (W n ω) l) + 1 :=
      htri.trans (by linarith)
    have h1 := pow_le_pow_left₀ (normN_nonneg _) hle 2
    nlinarith [sq_nonneg (normN (p.eval ∘ ampZIter p (W n ω) l) - 1)]
  have hI : (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  exact (mul_le_of_le_one_right (sq_nonneg _) hI).trans hsq

/-! ### Uniform polynomial transfer between `ampZIter` and `cxIter` -/

/-- Elementary power inequality $(a + b)^m \le 2^m (a^m + b^m)$ for $a, b \ge 0$. -/
theorem two_pow_sum_le_ar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  rcases le_total a b with hle | hle
  · have hs : a + b ≤ 2 * b := by linarith
    calc (a + b) ^ m ≤ (2 * b) ^ m := pow_le_pow_left₀ (by positivity) hs m
      _ = 2 ^ m * b ^ m := mul_pow 2 b m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_of_nonneg_left (pow_nonneg ha m)
  · have hs : a + b ≤ 2 * a := by linarith
    calc (a + b) ^ m ≤ (2 * a) ^ m := pow_le_pow_left₀ (by positivity) hs m
      _ = 2 ^ m * a ^ m := mul_pow 2 a m
      _ ≤ 2 ^ m * (a ^ m + b ^ m) := by gcongr; exact le_add_of_nonneg_right (pow_nonneg hb m)

/-- Uniform $L^{2m}$ polynomial transfer $\sup_{i \in [n]}
\mathbb{E}[(q(z^l_i) - q(\check{x}^l_i))^{2m}] \to 0$. -/
theorem tendsto_sup_poly_ampZIter_sub_cxIter_pow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (p q : Polynomial ℝ) (l m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n ↦ ⨆ i : Fin n,
      ∫ ω, (q.eval (ampZIter p (W n ω) l i) - q.eval (cxIter p (W n ω) l ∅ i)) ^ (2 * m) ∂(P n))
      atTop (𝓝 0) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨_, Cq, hCq, a, _, hlip⟩ := isPseudoLipschitz_iff.mp (Polynomial.isPseudoLipschitz q)
  obtain ⟨Mz, hMz, hbd_z⟩ := exists_integral_abs_ampZIter_rpow_le hC ht hW p l
    (b := (4 * m * a : ℝ)) (by positivity)
  obtain ⟨Mx, hMx, hbd_x⟩ := exists_integral_abs_cxIter_rpow_le hK ht p l
    (b := (4 * m * a : ℝ)) (by positivity)
  obtain ⟨⟨C₁, hC₁, hbd₁⟩, ⟨C₂, hC₂, hbd₂⟩⟩ := prop_indep_amp hC ht hW p l (2 * m) (by omega)
  let M_V : ℝ := 3 ^ (4 * m) * (1 + Mz + Mx)
  let C_p : ℝ := Cq ^ (2 * m) * Real.sqrt (2 ^ (4 * m) * (C₁ + C₂)) * Real.sqrt M_V
  have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
  have hlim_rhs : Tendsto (fun n ↦ C_p * Real.sqrt (K n)⁻¹) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (K n)⁻¹) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hK_inv.sqrt
    simpa only [mul_zero] using hsqrt.const_mul C_p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ iSup_nonneg_of_finite fun _ ↦
      integral_nonneg fun _ ↦ (even_two_mul m).pow_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hWn := hW' n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hK_pos := hC.isSparsityScale.pos hn
  refine Real.iSup_le (fun i ↦ ?_) (by positivity)
  let U : Ω n → ℝ := fun ω ↦ (ampZIter p (W n ω) l i - cxIter p (W n ω) l ∅ i) ^ (2 * m)
  let V : Ω n → ℝ := fun ω ↦
    (1 + |ampZIter p (W n ω) l i| ^ a + |cxIter p (W n ω) l ∅ i| ^ a) ^ (2 * m)
  have hU_m : AEStronglyMeasurable U (P n) :=
    ((((measurable_ampZIter p l i).sub (measurable_cxIter p l ∅ i)).pow_const
      (2 * m)).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
  have hV_m : AEStronglyMeasurable V (P n) :=
    ((((measurable_const.add ((continuous_abs.pow a).measurable.comp
      (measurable_ampZIter p l i))).add ((continuous_abs.pow a).measurable.comp
      (measurable_cxIter p l ∅ i))).pow_const (2 * m)).comp_aemeasurable
      hWn.aemeasurable).aestronglyMeasurable
  obtain ⟨h1_int, h1_le⟩ := hbd₁ n hn i
  obtain ⟨h2_int, h2_le⟩ := hbd₂ n hn i
  have hU2_dom : Integrable (fun ω ↦ 2 ^ (4 * m) *
      ((cxIter p (W n ω) l ∅ i - czIter p (W n ω) l i) ^ (2 * (2 * m)) +
        (czIter p (W n ω) l i - ampZIter p (W n ω) l i) ^ (2 * (2 * m)))) (P n) :=
    (h1_int.add h2_int).const_mul _
  have hU2_pt : ∀ ω, U ω ^ 2 ≤ 2 ^ (4 * m) *
      ((cxIter p (W n ω) l ∅ i - czIter p (W n ω) l i) ^ (2 * (2 * m)) +
        (czIter p (W n ω) l i - ampZIter p (W n ω) l i) ^ (2 * (2 * m))) := fun ω ↦ by
    dsimp [U]
    rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
    have hpow_abs : ∀ z : ℝ, |z| ^ (4 * m) = z ^ (4 * m) := fun z ↦ by
      rw [show 4 * m = 2 * (2 * m) by ring, pow_mul |z|, pow_mul z, sq_abs]
    have hsub_eq : ampZIter p (W n ω) l i - cxIter p (W n ω) l ∅ i =
        -((cxIter p (W n ω) l ∅ i - czIter p (W n ω) l i) +
          (czIter p (W n ω) l i - ampZIter p (W n ω) l i)) := by ring
    have htri : |ampZIter p (W n ω) l i - cxIter p (W n ω) l ∅ i| ≤
        |cxIter p (W n ω) l ∅ i - czIter p (W n ω) l i| +
          |czIter p (W n ω) l i - ampZIter p (W n ω) l i| := by
      rw [hsub_eq, abs_neg]; exact abs_add_le _ _
    have h1 := pow_le_pow_left₀ (abs_nonneg _) htri (4 * m)
    have h2 := two_pow_sum_le_ar
      (abs_nonneg (cxIter p (W n ω) l ∅ i - czIter p (W n ω) l i))
      (abs_nonneg (czIter p (W n ω) l i - ampZIter p (W n ω) l i)) (4 * m)
    rw [hpow_abs] at h1
    rw [hpow_abs, hpow_abs] at h2
    rw [show 2 * (2 * m) = 4 * m by ring]
    exact h1.trans h2
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) (P n) :=
    hU2_dom.mono' (hU_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hU2_pt ω)
  obtain ⟨hz_int, hz_le⟩ := hbd_z n hn i
  obtain ⟨hx_int, hx_le⟩ := hbd_x n hn (P n) (W n) hWn ∅ i
  have hV2_dom : Integrable (fun ω ↦ 3 ^ (4 * m) *
      (1 + |ampZIter p (W n ω) l i| ^ (4 * m * a : ℝ) +
        |cxIter p (W n ω) l ∅ i| ^ (4 * m * a : ℝ))) (P n) :=
    (((integrable_const 1).fun_add hz_int).fun_add hx_int).const_mul _
  have hV2_pt : ∀ ω, V ω ^ 2 ≤ 3 ^ (4 * m) *
      (1 + |ampZIter p (W n ω) l i| ^ (4 * m * a : ℝ) +
        |cxIter p (W n ω) l ∅ i| ^ (4 * m * a : ℝ)) := fun ω ↦ by
    dsimp [V]; rw [← pow_mul, show 2 * m * 2 = 4 * m by ring]
    have htri := add_three_pow_le zero_le_one
      (pow_nonneg (abs_nonneg (ampZIter p (W n ω) l i)) a)
      (pow_nonneg (abs_nonneg (cxIter p (W n ω) l ∅ i)) a) (4 * m)
    have hp : ∀ z : ℝ, (|z| ^ a) ^ (4 * m) = |z| ^ (4 * m * a : ℝ) := fun z ↦ by
      rw [← pow_mul, ← Real.rpow_natCast |z| (a * (4 * m))]
      congr 1; push_cast; ring
    simpa [hp] using htri
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) (P n) :=
    hV2_dom.mono' (hV_m.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hV2_pt ω)
  obtain ⟨hUV_int, hUV_cs⟩ := integrable_and_abs_integral_mul_le hU_m hV_m hU2_int hV2_int
  have hpt : ∀ ω, (q.eval (ampZIter p (W n ω) l i) - q.eval (cxIter p (W n ω) l ∅ i)) ^ (2 * m) ≤
      Cq ^ (2 * m) * (U ω * V ω) := fun ω ↦ by
    have hpow : (q.eval (ampZIter p (W n ω) l i) - q.eval (cxIter p (W n ω) l ∅ i)) ^ (2 * m) =
        |q.eval (ampZIter p (W n ω) l i) - q.eval (cxIter p (W n ω) l ∅ i)| ^ (2 * m) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
    have hl := pow_le_pow_left₀ (abs_nonneg _)
      (hlip (ampZIter p (W n ω) l i) (cxIter p (W n ω) l ∅ i)) (2 * m)
    have hU_abs : |ampZIter p (W n ω) l i - cxIter p (W n ω) l ∅ i| ^ (2 * m) = U ω := by
      dsimp [U]; rw [pow_mul, sq_abs, ← pow_mul]
    rw [hpow]; rw [mul_pow, mul_pow, hU_abs] at hl
    exact hl.trans_eq (by dsimp [V]; ring)
  have hU2_le : ∫ ω, U ω ^ 2 ∂(P n) ≤ 2 ^ (4 * m) * (C₁ + C₂) * (K n)⁻¹ := by
    refine (integral_mono hU2_int hU2_dom hU2_pt).trans ?_
    rw [integral_const_mul, integral_add h1_int h2_int]
    calc 2 ^ (4 * m) * (∫ ω, (cxIter p (W n ω) l ∅ i -
            czIter p (W n ω) l i) ^ (2 * (2 * m)) ∂(P n) +
            ∫ ω, (czIter p (W n ω) l i - ampZIter p (W n ω) l i) ^ (2 * (2 * m)) ∂(P n))
        ≤ 2 ^ (4 * m) * (C₁ / K n + C₂ / K n) := by gcongr
      _ = 2 ^ (4 * m) * (C₁ + C₂) * (K n)⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have hV2_le : ∫ ω, V ω ^ 2 ∂(P n) ≤ M_V := by
    refine (integral_mono hV2_int hV2_dom hV2_pt).trans ?_
    rw [integral_const_mul, integral_add ((integrable_const 1).fun_add hz_int) hx_int,
      integral_add (integrable_const 1) hz_int, integral_const, probReal_univ, one_smul]
    dsimp [M_V]; gcongr
  calc ∫ ω, (q.eval (ampZIter p (W n ω) l i) - q.eval (cxIter p (W n ω) l ∅ i)) ^ (2 * m) ∂(P n)
      ≤ ∫ ω, Cq ^ (2 * m) * (U ω * V ω) ∂(P n) :=
        integral_mono (hUV_int.const_mul (Cq ^ (2 * m)) |>.mono'
          ((((q.continuous.measurable.comp (measurable_ampZIter p l i)).sub
            (q.continuous.measurable.comp (measurable_cxIter p l ∅ i))).pow_const
              (2 * m)).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg _)]
            exact hpt ω))
          (hUV_int.const_mul (Cq ^ (2 * m))) hpt
    _ = Cq ^ (2 * m) * ∫ ω, U ω * V ω ∂(P n) := integral_const_mul _ _
    _ ≤ Cq ^ (2 * m) * (Real.sqrt (∫ ω, U ω ^ 2 ∂(P n)) *
          Real.sqrt (∫ ω, V ω ^ 2 ∂(P n))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hUV_cs) (by positivity)
    _ ≤ Cq ^ (2 * m) * (Real.sqrt (2 ^ (4 * m) * (C₁ + C₂) * (K n)⁻¹) * Real.sqrt M_V) := by
        gcongr
    _ = C_p * Real.sqrt (K n)⁻¹ := by
        rw [Real.sqrt_mul (by positivity)]; dsimp [C_p]; ring

/-! ### Onsager row-sum centering bound -/

/-- Four-term Cauchy--Schwarz inequality $(a + b + c + d)^2 \le 4 (a^2 + b^2 + c^2 + d^2)$. -/
theorem four_mul_sum_sq_le {a b c d : ℝ} :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- Convergence to zero of the centered Onsager row-sum term
$\mathbb{E}\|\mathrm{diag}(t S (p'(z^{l+1}) - \mathbb{E} p'(\widecheck{X}^{l+1}))) p(z^l)\|_n^2$
(`arxiv.tex`, lines 1968--1975). -/
theorem onsager_row_centered_tendsto_zero
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (p : Polynomial ℝ) (l : ℕ) :
    Tendsto (fun n ↦ ∫ ω, normN (fun i : Fin n ↦
      t * (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
        ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1)) * p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n))
      atTop (𝓝 0) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  obtain ⟨Mp, hMp, hP4⟩ := integrable_poly_ampZIter_even_pow hC ht hW p p l 2
  have hzc :=
    tendsto_sup_poly_ampZIter_sub_cxIter_pow hC ht hW p p.derivative (l + 1) 2 (by norm_num)
  have hrow := tendsto_sup_row_weighted_cxIter_pl hK ht hW p 0 (l + 1)
    (Polynomial.isPseudoLipschitz p.derivative) (b := 4) (by norm_num)
  let δz : ℕ → ℝ := fun n ↦ ⨆ j : Fin n, ∫ ω, (p.derivative.eval (ampZIter p (W n ω) (l + 1) j) -
    p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ j)) ^ (2 * 2) ∂(P n)
  let δc : ℕ → ℝ := fun n ↦ ⨆ (B : {B : Finset (Fin n) // B.card ≤ 0}) (i : Fin n),
    ∫ ω, |∑ r : Fin n, S n i r * (p.derivative.eval (cxIter p (W n ω) (l + 1) B.1 r) -
      ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
        ∂gaussianReal 0 1)| ^ (4 : ℝ) ∂(P n)
  have hlim_rhs : Tendsto (fun n ↦
      t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 8 * (cRow S ^ 4 * δz n + δc n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((hzc.const_mul (cRow S ^ 4)).add hrow).const_mul 8
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using h1.sqrt
    simpa only [mul_zero] using hsqrt.const_mul (t ^ 2 * Real.sqrt Mp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hWn := hW' n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
  let μ : Fin n → ℝ := fun r ↦
    ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) ∂gaussianReal 0 1
  let A : Fin n → Ω n → ℝ := fun i ω ↦ ∑ r : Fin n, S n i r *
    (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
      p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r))
  let B : Fin n → Ω n → ℝ := fun i ω ↦ ∑ r : Fin n, S n i r *
    (p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r) - μ r)
  let D : Fin n → Ω n → ℝ := fun i ω ↦ ∑ r : Fin n, S n i r *
    (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)
  have hD_eq : ∀ i ω, D i ω = A i ω + B i ω := fun i ω ↦ by
    dsimp [D, A, B]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hcoord : ∀ i : Fin n, Integrable (fun ω ↦
      (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2) (P n) ∧
      ∫ ω, (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n) ≤
        t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n)) := fun i ↦ by
    have hrow_sum : ∑ r : Fin n, S n i r ≤ cRow S :=
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
    have hA_int_r : ∀ r : Fin n, Integrable (fun ω ↦
        (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4) (P n) := fun r ↦ by
      obtain ⟨_, _, hz4⟩ := integrable_poly_ampZIter_even_pow hC ht hW p p.derivative (l + 1) 2
      obtain ⟨_, _, hx4⟩ := exists_integral_pl_cxIter_le hK ht p
        ((Polynomial.isPseudoLipschitz p.derivative).pow 4) (l + 1)
      have hdom := ((hz4 n hn r).1.add (hx4 n hn (P n) (W n) hWn ∅ r).1.abs).const_mul (2 ^ 4)
      have hm : AEStronglyMeasurable (fun ω ↦
          (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
            p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4) (P n) :=
        ((((p.derivative.continuous.measurable.comp (measurable_ampZIter p (l + 1) r)).sub
          (p.derivative.continuous.measurable.comp
            (measurable_cxIter p (l + 1) ∅ r))).pow_const 4).comp_aemeasurable
              hWn.aemeasurable).aestronglyMeasurable
      refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
      have h4nn : 0 ≤ (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 := by
        have h : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
          have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
          rw [hx]; exact sq_nonneg _
        exact h _
      rw [Real.norm_eq_abs, abs_of_nonneg h4nn]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub
        (p.derivative.eval (ampZIter p (W n ω) (l + 1) r))
        (p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r))) 4
      have h2 := two_pow_sum_le_ar
        (abs_nonneg (p.derivative.eval (ampZIter p (W n ω) (l + 1) r)))
        (abs_nonneg (p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r))) 4
      have hp1 : |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)| ^ 4 =
          (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
            p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hp2 : |p.derivative.eval (ampZIter p (W n ω) (l + 1) r)| ^ 4 =
          p.derivative.eval (ampZIter p (W n ω) (l + 1) r) ^ (2 * 2) := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hp3 : |p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)| ^ 4 =
          |p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r) ^ 4| := by rw [abs_pow]
      rw [hp1] at h1; rw [hp2, hp3] at h2
      simpa only [Pi.add_apply] using h1.trans h2
    obtain ⟨hA_dom_int, hA_dom_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
      (f := fun r ω ↦ S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
        p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4)
      fun r _ ↦ (hA_int_r r).const_mul (S n i r)
    have hA_pt : ∀ ω, A i ω ^ 4 ≤ cRow S ^ 3 * ∑ r : Fin n, S n i r *
        (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 := fun ω ↦ by
      have hw := weighted_sum_pow_succ_le (Finset.univ : Finset (Fin n))
        (w := fun r ↦ S n i r)
        (u := fun r ↦ |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)|)
        (fun r _ ↦ hVP.nonneg i r) (fun _ _ ↦ abs_nonneg _) 3
      have h1 : A i ω ^ 4 ≤ (∑ r : Fin n, S n i r *
          |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
            p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)|) ^ (3 + 1) := by
        rw [show (3 + 1 : ℕ) = 4 by rfl, show A i ω ^ 4 = |A i ω| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
          rw [abs_mul, abs_of_nonneg (hVP.nonneg i r)])
      have h2 : (∑ r : Fin n, S n i r * |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)| ^ (3 + 1)) =
          ∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
            p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have h3 : 0 ≤ ∑ r : Fin n, S n i r *
          (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
            p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (hVP.nonneg i r) (by
          have h : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
            have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
            rw [hx]; exact sq_nonneg _
          exact h _)
      rw [h2] at hw
      exact h1.trans (hw.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun r _ ↦ hVP.nonneg i r) hrow_sum 3) h3))
    have hA_m : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p M (l + 1) r) -
          p.derivative.eval (cxIter p M (l + 1) ∅ r))) ^ 4 :=
      (measurable_finset_sum_fun Finset.univ fun r _ ↦ measurable_const.mul
        ((p.derivative.continuous.measurable.comp (measurable_ampZIter p (l + 1) r)).sub
          (p.derivative.continuous.measurable.comp
            (measurable_cxIter p (l + 1) ∅ r)))).pow_const 4
    have hA_int : Integrable (fun ω ↦ A i ω ^ 4) (P n) :=
      (hA_dom_int.const_mul (cRow S ^ 3)).mono'
        (hA_m.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have h : A i ω ^ 4 = (A i ω ^ 2) ^ 2 := by ring
          rw [Real.norm_eq_abs, abs_of_nonneg (h ▸ sq_nonneg _)]; exact hA_pt ω)
    have hA_le : ∫ ω, A i ω ^ 4 ∂(P n) ≤ cRow S ^ 4 * δz n := by
      refine (integral_mono hA_int (hA_dom_int.const_mul (cRow S ^ 3)) hA_pt).trans ?_
      rw [integral_const_mul, hA_dom_eq]
      calc cRow S ^ 3 * ∑ r : Fin n, ∫ ω, S n i r *
              (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
                p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ 4 ∂(P n)
          = cRow S ^ 3 * ∑ r : Fin n, S n i r *
              ∫ ω, (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
                p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r)) ^ (2 * 2) ∂(P n) := by
              congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
        _ ≤ cRow S ^ 3 * ∑ r : Fin n, S n i r * δz n :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
                mul_le_mul_of_nonneg_left
                  (le_ciSup (f := fun j : Fin n ↦ ∫ ω,
                    (p.derivative.eval (ampZIter p (W n ω) (l + 1) j) -
                      p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ j)) ^ (2 * 2) ∂(P n))
                    (Set.toFinite _).bddAbove r)
                  (hVP.nonneg i r)) (pow_nonneg hcRow 3)
        _ = cRow S ^ 3 * ((∑ r : Fin n, S n i r) * δz n) := by rw [← Finset.sum_mul]
        _ ≤ cRow S ^ 3 * (cRow S * δz n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow_sum
                (iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦
                  (even_two_mul 2).pow_nonneg _)) (pow_nonneg hcRow 3)
        _ = cRow S ^ 4 * δz n := by ring
    have hB_int : Integrable (fun ω ↦ B i ω ^ 4) (P n) := by
      have hrow_abs : ∑ r : Fin n, |S n i r| ≤ cRow S :=
        (Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (hVP.nonneg i r)).symm ▸ hrow_sum
      have h1 := ((exists_integral_weighted_cxIter_sub_even_pow_le hK ht p
        (Polynomial.isPseudoLipschitz p.derivative) (l + 1) 2 hcRow).choose_spec.2
        n hn (P n) (W n) hWn ∅ (S n i) hrow_abs).1
      simpa only [show 2 * 2 = 4 by rfl] using h1
    have hB_le : ∫ ω, B i ω ^ 4 ∂(P n) ≤ δc n := by
      have heq_rpow : (fun ω ↦ B i ω ^ 4) = fun ω ↦ |B i ω| ^ (4 : ℝ) := funext fun ω ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [heq_rpow]
      have hsub := le_ciSup (f := fun j : Fin n ↦ ∫ ω, |∑ r : Fin n, S n j r *
          (p.derivative.eval (cxIter p (W n ω) (l + 1) ∅ r) - μ r)| ^ (4 : ℝ) ∂(P n))
        (Set.toFinite _).bddAbove i
      exact hsub.trans (le_ciSup (f := fun B' : {B' : Finset (Fin n) // B'.card ≤ 0} ↦
        ⨆ j : Fin n, ∫ ω, |∑ r : Fin n, S n j r *
          (p.derivative.eval (cxIter p (W n ω) (l + 1) B'.1 r) - μ r)| ^ (4 : ℝ) ∂(P n))
        (Set.toFinite _).bddAbove (⟨∅, by simp⟩ : {B' : Finset (Fin n) // B'.card ≤ 0}))
    have hD_dom : Integrable (fun ω ↦ 8 * (A i ω ^ 4 + B i ω ^ 4)) (P n) :=
      (hA_int.add hB_int).const_mul 8
    have hD_pt : ∀ ω, D i ω ^ 4 ≤ 8 * (A i ω ^ 4 + B i ω ^ 4) := fun ω ↦ by
      rw [hD_eq i ω]
      have hab : (A i ω + B i ω) ^ 2 ≤ 2 * (A i ω ^ 2 + B i ω ^ 2) := by
        nlinarith [sq_nonneg (A i ω - B i ω)]
      have hsq := pow_le_pow_left₀ (sq_nonneg (A i ω + B i ω)) hab 2
      have h4 : ((A i ω + B i ω) ^ 2) ^ 2 = (A i ω + B i ω) ^ 4 := by ring
      rw [h4] at hsq
      nlinarith [sq_nonneg (A i ω ^ 2 - B i ω ^ 2), show A i ω ^ 4 = (A i ω ^ 2) ^ 2 by ring,
        show B i ω ^ 4 = (B i ω ^ 2) ^ 2 by ring]
    have hD_m0 : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
        (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p M (l + 1) r) - μ r)) ^ 4 :=
      (measurable_finset_sum_fun Finset.univ fun r _ ↦ measurable_const.mul
        ((p.derivative.continuous.measurable.comp (measurable_ampZIter p (l + 1) r)).sub
          measurable_const)).pow_const 4
    have hD_int : Integrable (fun ω ↦ D i ω ^ 4) (P n) :=
      hD_dom.mono' (hD_m0.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          have h : D i ω ^ 4 = (D i ω ^ 2) ^ 2 := by ring
          rw [Real.norm_eq_abs, abs_of_nonneg (h ▸ sq_nonneg _)]; exact hD_pt ω)
    have hD_le : ∫ ω, D i ω ^ 4 ∂(P n) ≤ 8 * (cRow S ^ 4 * δz n + δc n) :=
      (integral_mono hD_int hD_dom hD_pt).trans (by
        rw [integral_const_mul, integral_add hA_int hB_int]; linarith)
    have hD2_m : AEStronglyMeasurable (fun ω ↦ D i ω ^ 2) (P n) :=
      (((measurable_finset_sum_fun Finset.univ fun r _ ↦ measurable_const.mul
        ((p.derivative.continuous.measurable.comp (measurable_ampZIter p (l + 1) r)).sub
          measurable_const)).pow_const 2).comp_aemeasurable
        hWn.aemeasurable).aestronglyMeasurable
    have hP2_m : AEStronglyMeasurable (fun ω ↦ p.eval (ampZIter p (W n ω) l i) ^ 2) (P n) :=
      (((p.continuous.measurable.comp (measurable_ampZIter p l i)).pow_const 2).comp_aemeasurable
        hWn.aemeasurable).aestronglyMeasurable
    have hD4' : Integrable (fun ω ↦ (D i ω ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using hD_int
    have hP4' : Integrable (fun ω ↦ (p.eval (ampZIter p (W n ω) l i) ^ 2) ^ 2) (P n) := by
      simpa only [← pow_mul] using (hP4 n hn i).1
    obtain ⟨hprod, hcs⟩ := integrable_and_abs_integral_mul_le hD2_m hP2_m hD4' hP4'
    have heq_t : (fun ω ↦ (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2) =
        fun ω ↦ t ^ 2 * (D i ω ^ 2 * p.eval (ampZIter p (W n ω) l i) ^ 2) := funext fun ω ↦ by
      ring
    refine ⟨heq_t ▸ hprod.const_mul (t ^ 2), ?_⟩
    rw [heq_t, integral_const_mul]
    have h1_eq : (fun ω ↦ (D i ω ^ 2) ^ 2) = fun ω ↦ D i ω ^ 4 := funext fun ω ↦ by ring
    have h2_eq : (fun ω ↦ (p.eval (ampZIter p (W n ω) l i) ^ 2) ^ 2) =
        fun ω ↦ p.eval (ampZIter p (W n ω) l i) ^ (2 * 2) := funext fun ω ↦ by ring
    calc t ^ 2 * ∫ ω, D i ω ^ 2 * p.eval (ampZIter p (W n ω) l i) ^ 2 ∂(P n)
        ≤ t ^ 2 * |∫ ω, D i ω ^ 2 * p.eval (ampZIter p (W n ω) l i) ^ 2 ∂(P n)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ t ^ 2 * (Real.sqrt (∫ ω, (D i ω ^ 2) ^ 2 ∂(P n)) *
            Real.sqrt (∫ ω, (p.eval (ampZIter p (W n ω) l i) ^ 2) ^ 2 ∂(P n))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ t ^ 2 * (Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n)) * Real.sqrt Mp) := by
          rw [h1_eq, h2_eq]; gcongr; exact (hP4 n hn i).2
      _ = t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n)) := by ring
  obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
    (f := fun i ω ↦ (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2)
    fun i _ ↦ (hcoord i).1
  have heq_norm : (fun ω ↦ normN (fun i : Fin n ↦
        t * (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)) *
          p.eval (ampZIter p (W n ω) l i)) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2 := by
    ext ω; rw [normN_sq hn, div_eq_inv_mul]
  rw [heq_norm, integral_const_mul, hsum_eq]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, (t * D i ω * p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n,
          (t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hcoord i).2)
          (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * ((n : ℝ) *
          (t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = t ^ 2 * Real.sqrt Mp * Real.sqrt (8 * (cRow S ^ 4 * δz n + δc n)) := by
        field_simp [hn_pos.ne']

end Papers.arxiv_2604_25535
