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

public import Papers.arxiv_2604_25535.AmpOnsagerPrep

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Inductive Onsager Step for Polynomial AMP Approximation (Lemma 17)

Proves the one-step Onsager comparison bound `ampZIter_sub_ampXIter_succ_succ_step` needed for
the strong induction in **Lemma 17**, controlling
$\mathbb{E}[\|z^{l+2} - x^{l+2}\|_n^2 \mathbf{1}_{\{\|W\| \le C_W\}}]$ in terms of the two
previous polynomial-versus-$\mathrm{Tanh}$ steps $(l + 1)$ and $l$, the Hadamard-residual and
centered-row-sum Onsager remainders, and the polynomial approximation error $c$.

## Main declarations

- `Papers.arxiv_2604_25535.ampZIter_sub_ampXIter_succ_succ_step`: Onsager inductive step
  for $\|z^{l+2} - x^{l+2}\|_n^2 \mathbf{1}_{\{\|W\| \le C_W\}}$ (Equation (26)).

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3, Proof of
  Lemma 17 (Equation (26), `arxiv.tex`, lines 1938--2012).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-- One-step Onsager inequality for Lemma 17 (Equation (26)): given inductive
bounds `b₁` and `b₀` at steps `l + 1` and `l` on the bounded-norm event
`{spectralNorm (W n ω) ≤ C_W}` and Onsager remainder bounds `≤ ε₁ / 8`,
$\mathbb{E}[\|z^{l+2} - x^{l+2}\|_n^2 \mathbf{1}_{\mathcal{E}}] \le
2 C_W^2 b_1 + 32 b_0 + 8 (\sqrt{c} + 2\sqrt{10\sqrt{c}})^2 + 2 \varepsilon_1$. -/
theorem ampZIter_sub_ampXIter_succ_succ_step
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (hCW : 0 < C_W) (l : ℕ)
    {c : ℝ} (hc0 : 0 < c) (hc_small : Real.sqrt c ≤ (1 - Real.log 2) / 10)
    {p : Polynomial ℝ} (hp0 : p.eval 0 = skTanh h 0)
    (hp_val : ∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c)
    (hp_deriv : ∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
      ∫ ξ, (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c)
    {b₁ b₀ ε₁ : ℝ} {n : ℕ} (hn : 0 < n)
    (h1_n : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
        skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ b₁)
    (h0_n : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) l -
        skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ b₀)
    (ht1_n : ∫ ω, normN (fun i : Fin n ↦
        ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) i *
          p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n) ≤ ε₁ / 8)
    (ht2_n : ∫ ω, normN (fun i : Fin n ↦
        t * (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
          ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
            ∂gaussianReal 0 1)) * p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n) ≤ ε₁ / 8) :
    ∫ ω, normN (ampZIter p (W n ω) (l + 2) - ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 *
        (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤
      2 * C_W ^ 2 * b₁ + 32 * b₀ +
        8 * (Real.sqrt c + 2 * Real.sqrt (10 * Real.sqrt c)) ^ 2 + 2 * ε₁ := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  have hWn := hW' n hn
  have hPn : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  have hqcq := lemma_qcq hK ht h hc0 hc_small hp0
    (fun α hα ↦ hp_val α ⟨hα.1, hα.2.trans (Real.one_le_sqrt.mpr one_le_two)⟩) hn (l + 1)
  let η : ℝ := Real.sqrt c + 2 * Real.sqrt (10 * Real.sqrt c)
  let indE : Ω n → ℝ := fun ω ↦ if spectralNorm (W n ω) ≤ C_W then 1 else 0
  have hindE_nn : ∀ ω, 0 ≤ indE ω := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
  have hindE_le1 : ∀ ω, indE ω ≤ 1 := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
  let μ : Fin n → ℝ := fun r ↦
    ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) ∂gaussianReal 0 1
  let ν : Fin n → ℝ := fun r ↦
    ∫ x, skTanhDeriv h x ∂gaussianReal 0 (qIter t h (S n) 0 (l + 1) r).toNNReal
  let d₁ : Ω n → Fin n → ℝ := fun ω ↦
    (hadamardSq (W n ω) - t • S n) *ᵥ (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))
  let d₂ : Ω n → Fin n → ℝ := fun ω ↦
    t • (S n *ᵥ fun r ↦ p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)
  let d₃ : Fin n → ℝ := t • (S n *ᵥ μ)
  let d₄ : Fin n → ℝ := t • (S n *ᵥ ν)
  have hμ_le : ∀ r : Fin n, |μ r| ≤ 2 := fun r ↦ by
    have hq_le1 : cqIter t (S n) p (l + 1) r ≤ 1 :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (cqIter t (S n) p (l + 1)) r).trans
          hqcq.2.2.2.1)
    have hα : Real.sqrt (cqIter t (S n) p (l + 1) r) ∈ Set.Icc (0 : ℝ) (Real.sqrt 2) :=
      ⟨Real.sqrt_nonneg _,
        (Real.sqrt_le_one.mpr hq_le1).trans (Real.one_le_sqrt.mpr one_le_two)⟩
    have hdiff_m : AEStronglyMeasurable (fun ξ : ℝ ↦
        p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) :=
      ((p.derivative.continuous.sub (continuous_skTanhDeriv h)).comp
        (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
    have hdiff_int2 : Integrable (fun ξ : ℝ ↦
        (p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
          skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) ^ 2)
        (gaussianReal 0 1) := by
      simpa [zero_add] using
        (((Polynomial.isPseudoLipschitz p.derivative).sub
          (isPseudoLipschitz_skTanhDeriv h)).sq).integrable_comp_affine_gaussianReal
            0 (Real.sqrt (cqIter t (S n) p (l + 1) r)) 0 1
    have hdiff_int1 : Integrable (fun ξ : ℝ ↦
        p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) := by
      simpa [zero_add] using
        ((Polynomial.isPseudoLipschitz p.derivative).sub
          (isPseudoLipschitz_skTanhDeriv h)).integrable_comp_affine_gaussianReal
            0 (Real.sqrt (cqIter t (S n) p (l + 1) r)) 0 1
    have ht_int : Integrable (fun ξ : ℝ ↦
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) :=
      Integrable.of_bound ((measurable_skTanhDeriv h).comp
        (measurable_const_mul _)).aestronglyMeasurable 1
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]; exact abs_skTanhDeriv_le_one h _)
    have hp_int := hdiff_int1.add ht_int
    have hcs := (abs_integral_gaussianReal_le_sqrt_integral_sq hdiff_m hdiff_int2).trans
      (Real.sqrt_le_sqrt (hp_deriv _ hα))
    have hdiff_eq : μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
        ∂gaussianReal 0 1 =
        ∫ ξ, (p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
          skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) ∂gaussianReal 0 1 := by
      dsimp [μ]
      exact (integral_sub (hp_int.congr (Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
        ht_int).symm
    have ht_le : |∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
        ∂gaussianReal 0 1| ≤ 1 :=
      (abs_integral_le_integral_abs).trans ((integral_mono ht_int.abs (integrable_const 1)
        fun _ ↦ abs_skTanhDeriv_le_one h _).trans (by simp))
    have htri : |μ r| ≤ |μ r - ∫ ξ, skTanhDeriv h
        (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) ∂gaussianReal 0 1| +
        |∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1| := by
      simpa [sub_add_cancel] using abs_add_le
        (μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1)
        (∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1)
    have hsqrt_le1 : Real.sqrt c ≤ 1 :=
      hc_small.trans (by linarith [Real.log_pos one_lt_two])
    rw [hdiff_eq] at htri
    linarith
  have hd₃_le : ‖d₃‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    simp only [d₃, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    have hrow : ∑ r : Fin n, S n i r ≤ cRow S :=
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
    calc |t * ∑ r : Fin n, S n i r * μ r|
        = t * |∑ r : Fin n, S n i r * μ r| := by rw [abs_mul, abs_of_nonneg ht.pos.le]
      _ ≤ t * ∑ r : Fin n, |S n i r * μ r| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht.pos.le
      _ ≤ t * ∑ r : Fin n, S n i r * 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (hVP.nonneg i r)]
            exact mul_le_mul_of_nonneg_left (hμ_le r) (hVP.nonneg i r)) ht.pos.le
      _ = 2 * (t * ∑ r : Fin n, S n i r) := by rw [← Finset.sum_mul]; ring
      _ ≤ 2 * (t * cRow S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow ht.pos.le) zero_le_two
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (ht.mul_cRow_lt.trans log_two_lt_one).le zero_le_two
      _ = 2 := mul_one 2
  have hμν_le : ∀ r : Fin n, |μ r - ν r| ≤ η := fun r ↦ by
    have hq_nn := hqcq.2.2.1 r
    have hq_le1 : cqIter t (S n) p (l + 1) r ≤ 1 :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (cqIter t (S n) p (l + 1)) r).trans
          hqcq.2.2.2.1)
    have hα : Real.sqrt (cqIter t (S n) p (l + 1) r) ∈ Set.Icc (0 : ℝ) (Real.sqrt 2) :=
      ⟨Real.sqrt_nonneg _,
        (Real.sqrt_le_one.mpr hq_le1).trans (Real.one_le_sqrt.mpr one_le_two)⟩
    have hqq_nn : 0 ≤ qIter t h (S n) 0 (l + 1) r :=
      qIter_nonneg ht.pos.le hVP.nonneg (fun _ ↦ le_rfl) (l + 1) r
    have hν_eq : ν r = ∫ ξ, skTanhDeriv h (Real.sqrt (qIter t h (S n) 0 (l + 1) r) * ξ)
        ∂gaussianReal 0 1 := by
      dsimp [ν]
      rw [← gaussianReal_map_sqrt_mul hqq_nn, integral_map
        (measurable_const_mul _).aemeasurable (measurable_skTanhDeriv h).aestronglyMeasurable]
    have hdiff_m : AEStronglyMeasurable (fun ξ : ℝ ↦
        p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) :=
      ((p.derivative.continuous.sub (continuous_skTanhDeriv h)).comp
        (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable
    have hdiff_int2 : Integrable (fun ξ : ℝ ↦
        (p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
          skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) ^ 2)
        (gaussianReal 0 1) := by
      simpa [zero_add] using
        (((Polynomial.isPseudoLipschitz p.derivative).sub
          (isPseudoLipschitz_skTanhDeriv h)).sq).integrable_comp_affine_gaussianReal
            0 (Real.sqrt (cqIter t (S n) p (l + 1) r)) 0 1
    have hdiff_int1 : Integrable (fun ξ : ℝ ↦
        p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) := by
      simpa [zero_add] using
        ((Polynomial.isPseudoLipschitz p.derivative).sub
          (isPseudoLipschitz_skTanhDeriv h)).integrable_comp_affine_gaussianReal
            0 (Real.sqrt (cqIter t (S n) p (l + 1) r)) 0 1
    have ht1_int : Integrable (fun ξ : ℝ ↦
        skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)) (gaussianReal 0 1) :=
      Integrable.of_bound ((measurable_skTanhDeriv h).comp
        (measurable_const_mul _)).aestronglyMeasurable 1
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]; exact abs_skTanhDeriv_le_one h _)
    have hp_int := hdiff_int1.add ht1_int
    have ht2_int : Integrable (fun ξ : ℝ ↦
        skTanhDeriv h (Real.sqrt (qIter t h (S n) 0 (l + 1) r) * ξ)) (gaussianReal 0 1) :=
      Integrable.of_bound ((measurable_skTanhDeriv h).comp
        (measurable_const_mul _)).aestronglyMeasurable 1
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs]; exact abs_skTanhDeriv_le_one h _)
    have hpart1 : |μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
        ∂gaussianReal 0 1| ≤ Real.sqrt c := by
      have hde : μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1 =
          ∫ ξ, (p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
            skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ))
            ∂gaussianReal 0 1 := by
        dsimp [μ]
        exact (integral_sub (hp_int.congr (Eventually.of_forall fun _ ↦ sub_add_cancel _ _))
          ht1_int).symm
      rw [hde]
      exact (abs_integral_gaussianReal_le_sqrt_integral_sq hdiff_m hdiff_int2).trans
        (Real.sqrt_le_sqrt (hp_deriv _ hα))
    have hdiff_q : |cqIter t (S n) p (l + 1) r - qIter t h (S n) 0 (l + 1) r| ≤
        10 * Real.sqrt c := by
      have h1 : |cqIter t (S n) p (l + 1) r - qIter t h (S n) 0 (l + 1) r| ≤
          ‖cqIter t (S n) p (l + 1) - qIter t h (S n) 0 (l + 1)‖ := by
        simpa [Real.norm_eq_abs] using
          norm_le_pi_norm (cqIter t (S n) p (l + 1) - qIter t h (S n) 0 (l + 1)) r
      exact h1.trans hqcq.2.2.2.2
    have hsqrt_diff : |Real.sqrt (cqIter t (S n) p (l + 1) r) -
        Real.sqrt (qIter t h (S n) 0 (l + 1) r)| ≤ Real.sqrt (10 * Real.sqrt c) := by
      have h1 := sq_sqrt_sub_sqrt_le hq_nn hqq_nn
      rw [← sq_abs] at h1
      exact Real.le_sqrt_of_sq_le (h1.trans hdiff_q)
    have hξ_abs_le : ∫ ξ : ℝ, |ξ| ∂gaussianReal 0 1 ≤ 1 := by
      have hξ2 : Integrable (fun ξ : ℝ ↦ |ξ| ^ 2) (gaussianReal 0 1) :=
        integrable_abs_pow_gaussianReal 0 1 2
      have hcs := abs_integral_gaussianReal_le_sqrt_integral_sq
        continuous_abs.measurable.aestronglyMeasurable hξ2
      have h1 : ∫ ξ : ℝ, |ξ| ^ 2 ∂gaussianReal 0 1 = 1 := by
        simp_rw [sq_abs]
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), h1, Real.sqrt_one] at hcs
      exact hcs
    have hpart2 : |∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1 - ν r| ≤
        2 * Real.sqrt (10 * Real.sqrt c) := by
      rw [hν_eq, ← integral_sub ht1_int ht2_int]
      calc |∫ ξ, (skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
              skTanhDeriv h (Real.sqrt (qIter t h (S n) 0 (l + 1) r) * ξ))
              ∂gaussianReal 0 1|
          ≤ ∫ ξ, |skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ) -
              skTanhDeriv h (Real.sqrt (qIter t h (S n) 0 (l + 1) r) * ξ)|
              ∂gaussianReal 0 1 := abs_integral_le_integral_abs
        _ ≤ ∫ ξ, (2 * |Real.sqrt (cqIter t (S n) p (l + 1) r) -
              Real.sqrt (qIter t h (S n) 0 (l + 1) r)|) * |ξ| ∂gaussianReal 0 1 := by
            have hξ_int : Integrable (fun ξ : ℝ ↦ |ξ|) (gaussianReal 0 1) := by
              simpa using integrable_abs_pow_gaussianReal 0 1 1
            refine integral_mono (ht1_int.sub ht2_int).abs (hξ_int.const_mul _) fun ξ ↦ ?_
            have hlip := (lipschitzWith_skTanhDeriv h).dist_le_mul
              (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
              (Real.sqrt (qIter t h (S n) 0 (l + 1) r) * ξ)
            simp only [Real.dist_eq, NNReal.coe_ofNat, ← sub_mul, abs_mul] at hlip
            exact hlip.trans_eq (by ring)
        _ = 2 * |Real.sqrt (cqIter t (S n) p (l + 1) r) -
              Real.sqrt (qIter t h (S n) 0 (l + 1) r)| *
              ∫ ξ : ℝ, |ξ| ∂gaussianReal 0 1 := integral_const_mul _ _
        _ ≤ 2 * Real.sqrt (10 * Real.sqrt c) * 1 := by gcongr
        _ = 2 * Real.sqrt (10 * Real.sqrt c) := mul_one _
    have htri : |μ r - ν r| ≤
        |μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1| +
        |∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1 - ν r| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        (μ r - ∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1)
        (∫ ξ, skTanhDeriv h (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
          ∂gaussianReal 0 1 - ν r)
    dsimp [η]; linarith
  have hd₃₄_le : ‖d₃ - d₄‖ ≤ η := by
    have hη_nn : 0 ≤ η := by dsimp [η]; positivity
    rw [pi_norm_le_iff_of_nonneg hη_nn]
    intro i
    simp only [d₃, d₄, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ht.pos.le]
    have hrow : ∑ r : Fin n, S n i r ≤ cRow S :=
      (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
    calc t * |∑ r : Fin n, (S n i r * μ r - S n i r * ν r)|
        ≤ t * ∑ r : Fin n, |S n i r * (μ r - ν r)| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun r _ ↦ by ring_nf)) ht.pos.le
      _ ≤ t * ∑ r : Fin n, S n i r * η :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (hVP.nonneg i r)]
            exact mul_le_mul_of_nonneg_left (hμν_le r) (hVP.nonneg i r)) ht.pos.le
      _ = (t * ∑ r : Fin n, S n i r) * η := by rw [← Finset.sum_mul]; ring
      _ ≤ (t * cRow S) * η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrow ht.pos.le) hη_nn
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (ht.mul_cRow_lt.trans log_two_lt_one).le hη_nn
      _ = η := one_mul _
  have hons_pt : ∀ ω, normN (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
        (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
        (p.eval ∘ ampZIter p (W n ω) l) -
      Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ^ 2 * indE ω ≤
      4 * (normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        4 * (normN (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 * indE ω) +
        η ^ 2) := fun ω ↦ by
    have hid : Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
        Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l) =
        (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l) +
          Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) +
        (Matrix.diagonal d₃ *ᵥ (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l) +
          Matrix.diagonal (d₃ - d₄) *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply]
      simp_rw [Matrix.mulVec_diagonal]
      simp only [d₁, d₂, d₃, d₄, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Function.comp_apply, hadamardSq_apply]
      have hs1 : ∑ r : Fin n, ((W n ω i r) ^ 2 - t * S n i r) *
          p.derivative.eval (ampZIter p (W n ω) (l + 1) r) =
          (∑ r : Fin n, (W n ω i r) ^ 2 *
            p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) -
          t * ∑ r : Fin n, S n i r * p.derivative.eval (ampZIter p (W n ω) (l + 1) r) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      have hs2 : ∑ r : Fin n, S n i r *
          (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) =
          (∑ r : Fin n, S n i r * p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) -
          ∑ r : Fin n, S n i r * μ r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hs1, hs2]; ring
    have htri : normN (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
        Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ≤
        normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) +
        normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) +
        normN (Matrix.diagonal d₃ *ᵥ (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l)) +
        normN (Matrix.diagonal (d₃ - d₄) *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) := by
      rw [hid]
      calc normN (_ + _)
          ≤ normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l) +
              Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) +
            normN (Matrix.diagonal d₃ *ᵥ (p.eval ∘ ampZIter p (W n ω) l -
              skTanh h ∘ ampXIter t h (S n) (W n ω) l) +
              Matrix.diagonal (d₃ - d₄) *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) :=
            normN_add_le _ _
        _ ≤ (normN _ + normN _) + (normN _ + normN _) :=
            add_le_add (normN_add_le _ _) (normN_add_le _ _)
        _ = _ := by ring
    have ht3_le : normN (Matrix.diagonal d₃ *ᵥ (p.eval ∘ ampZIter p (W n ω) l -
        skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ≤
        2 * normN (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l) :=
      (normN_diagonal_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right hd₃_le (normN_nonneg _))
    have hη_nn : 0 ≤ η := by dsimp [η]; positivity
    have ht4_le : normN (Matrix.diagonal (d₃ - d₄) *ᵥ
        (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ≤ η :=
      (normN_diagonal_mulVec_le _ _).trans
        ((mul_le_mul_of_nonneg_right hd₃₄_le (normN_nonneg _)).trans
          (mul_le_of_le_one_right hη_nn (normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h _)))
    have hsq1 : normN (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
        Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ^ 2 ≤
        4 * (normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
          normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
          4 * normN (p.eval ∘ ampZIter p (W n ω) l -
            skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 + η ^ 2) := by
      refine (pow_le_pow_left₀ (normN_nonneg _) htri 2).trans ?_
      refine four_mul_sum_sq_le.trans ?_
      have h3sq := pow_le_pow_left₀ (normN_nonneg _) ht3_le 2
      have h4sq := pow_le_pow_left₀ (normN_nonneg _) ht4_le 2
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h3sq
      linarith
    have hmul_I := mul_le_mul_of_nonneg_right hsq1 (hindE_nn ω)
    have h12 : ∀ u : ℝ, 0 ≤ u → u * indE ω ≤ u := fun u hu ↦
      mul_le_of_le_one_right hu (hindE_le1 ω)
    have hη2 : η ^ 2 * indE ω ≤ η ^ 2 := h12 _ (sq_nonneg _)
    have hnd1 := h12 _ (sq_nonneg (normN (Matrix.diagonal (d₁ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l))))
    have hnd2 := h12 _ (sq_nonneg (normN (Matrix.diagonal (d₂ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l))))
    linarith
  have hzx_pt : ∀ ω, normN (ampZIter p (W n ω) (l + 2) -
        ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ≤
      2 * C_W ^ 2 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
        skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 * indE ω) +
      8 * (normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        4 * (normN (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 * indE ω) + η ^ 2) := by
    intro ω
    have hdiff_eq : ampZIter p (W n ω) (l + 2) - ampXIter t h (S n) (W n ω) (l + 2) =
        W n ω *ᵥ (p.eval ∘ ampZIter p (W n ω) (l + 1) -
          skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) -
        (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
          Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) := by
      have hq_nn : ∀ j : Fin n, 0 ≤ qIter t h (S n) 0 (l + 1) j :=
        qIter_nonneg ht.pos.le hVP.nonneg (fun _ ↦ le_rfl) (l + 1)
      rw [ampZIter_succ_succ, ampXIter_succ_succ_eq_onsager_deriv t h (S n) (W n ω) hq_nn]
      ext i
      simp only [Pi.sub_apply, Matrix.mulVec_sub, d₄]
      ring
    have htri : normN (ampZIter p (W n ω) (l + 2) -
        ampXIter t h (S n) (W n ω) (l + 2)) ≤
        normN (W n ω *ᵥ (p.eval ∘ ampZIter p (W n ω) (l + 1) -
          skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1))) +
        normN (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
          Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) := by
      rw [hdiff_eq]; exact normN_sub_le _ _
    have hsq_sum : normN (ampZIter p (W n ω) (l + 2) -
        ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ≤
        2 * (normN (W n ω *ᵥ (p.eval ∘ ampZIter p (W n ω) (l + 1) -
          skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1))) ^ 2 * indE ω) +
        2 * (normN (Matrix.diagonal (hadamardSq (W n ω) *ᵥ
          (p.derivative.eval ∘ ampZIter p (W n ω) (l + 1))) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l) -
          Matrix.diagonal d₄ *ᵥ (skTanh h ∘ ampXIter t h (S n) (W n ω) l)) ^ 2 * indE ω) := by
      have h1 := pow_le_pow_left₀ (normN_nonneg _) htri 2
      have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      have h3 := mul_le_mul_of_nonneg_right (h1.trans (h2 _ _)) (hindE_nn ω)
      linarith
    have hw_le : normN (W n ω *ᵥ (p.eval ∘ ampZIter p (W n ω) (l + 1) -
        skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1))) ^ 2 * indE ω ≤
        C_W ^ 2 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
          skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 * indE ω) := by
      by_cases hE : spectralNorm (W n ω) ≤ C_W
      · have hmul := normN_mulVec_le_spectralNorm (W n ω)
          (p.eval ∘ ampZIter p (W n ω) (l + 1) -
            skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1))
        have hleC := hmul.trans (mul_le_mul_of_nonneg_right hE (normN_nonneg _))
        have hsq := pow_le_pow_left₀ (normN_nonneg _) hleC 2
        rw [mul_pow] at hsq
        simpa only [indE, hE, ↓reduceIte, mul_one] using hsq
      · simp [indE, hE]
    linarith [hons_pt ω]
  have hint_zx := integrable_normN_z_sub_x_on_event hC ht hW h C_W hCW p (l + 2) hn
  have hint_1 := integrable_normN_poly_z_sub_tanh_x_on_event hC ht.pos.le hW h C_W p (l + 1) hn
  have hint_0 := integrable_normN_poly_z_sub_tanh_x_on_event hC ht.pos.le hW h C_W p l hn
  have hint_d1 : Integrable (fun ω ↦ normN (Matrix.diagonal (d₁ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) (P n) := by
    have heq : (fun ω ↦ normN (Matrix.diagonal (d₁ ω) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) =
        fun ω ↦ normN (fun i : Fin n ↦ ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) i *
          p.eval (ampZIter p (W n ω) l i)) ^ 2 := by
      ext ω; congr 2; ext i; rw [Matrix.mulVec_diagonal]; rfl
    rw [heq]
    exact integrable_hadamardSq_sub_mul_sq hC ht.pos.le hW p p.derivative p (l + 1) l hn
  have hint_d2 : Integrable (fun ω ↦ normN (Matrix.diagonal (d₂ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) (P n) := by
    obtain ⟨_, _, hP4⟩ := integrable_poly_ampZIter_even_pow hC ht.pos.le hW p p l 2
    have hcoord_d2 : ∀ i : Fin n, Integrable (fun ω ↦
        ((Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) i) ^ 2) (P n) := by
      intro i
      have heq_c : (fun ω ↦ ((Matrix.diagonal (d₂ ω) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l)) i) ^ 2) =
          fun ω ↦ t ^ 2 * ((∑ r : Fin n, S n i r *
            (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)) ^ 2 *
            p.eval (ampZIter p (W n ω) l i) ^ 2) := funext fun ω ↦ by
        rw [Matrix.mulVec_diagonal]
        simp only [d₂, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Function.comp_apply]
        ring
      rw [heq_c]
      let SΔ : Ω n → ℝ := fun ω ↦ ∑ r : Fin n, S n i r *
        (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)
      have hSΔ_m : AEStronglyMeasurable (fun ω ↦ SΔ ω ^ 2) (P n) :=
        (((measurable_finset_sum_fun Finset.univ fun r _ ↦ measurable_const.mul
          ((p.derivative.continuous.measurable.comp
            (measurable_ampZIter p (l + 1) r)).sub measurable_const)).pow_const
            2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
      have hP2_m : AEStronglyMeasurable (fun ω ↦ p.eval (ampZIter p (W n ω) l i) ^ 2)
          (P n) :=
        (((p.continuous.measurable.comp (measurable_ampZIter p l i)).pow_const
          2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
      have hSΔ_4 : Integrable (fun ω ↦ (SΔ ω ^ 2) ^ 2) (P n) := by
        have hrow_sum : ∑ r : Fin n, S n i r ≤ cRow S :=
          (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn)
        have hSΔ_r : ∀ r : Fin n, Integrable (fun ω ↦
            (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4) (P n) := fun r ↦ by
          obtain ⟨_, _, hz4⟩ := integrable_poly_ampZIter_even_pow hC ht.pos.le hW p
            p.derivative (l + 1) 2
          have hdom := ((hz4 n hn r).1.add (integrable_const (|μ r| ^ 4))).const_mul (2 ^ 4)
          have hm : AEStronglyMeasurable (fun ω ↦
              (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4) (P n) :=
            ((((p.derivative.continuous.measurable.comp
              (measurable_ampZIter p (l + 1) r)).sub measurable_const).pow_const
                4).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
          refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
          have h4nn : 0 ≤ (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4 := by
            have h : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
              have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
              rw [hx]; exact sq_nonneg _
            exact h _
          rw [Real.norm_eq_abs, abs_of_nonneg h4nn]
          have h1 := pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub (p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) (μ r)) 4
          have h2 := two_pow_sum_le_ar
            (abs_nonneg (p.derivative.eval (ampZIter p (W n ω) (l + 1) r)))
            (abs_nonneg (μ r)) 4
          have hp1 : |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r| ^ 4 =
              (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          have hp2 : |p.derivative.eval (ampZIter p (W n ω) (l + 1) r)| ^ 4 =
              p.derivative.eval (ampZIter p (W n ω) (l + 1) r) ^ (2 * 2) := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          rw [hp1] at h1; rw [hp2] at h2
          simpa only [Pi.add_apply] using h1.trans h2
        obtain ⟨hs_dom, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
          (f := fun r ω ↦ S n i r *
            (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4)
          fun r _ ↦ (hSΔ_r r).const_mul (S n i r)
        refine (hs_dom.const_mul (cRow S ^ 3)).mono' ((hSΔ_m.pow 2).congr
          (Eventually.of_forall fun ω ↦ rfl)) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have h4nn : 0 ≤ (SΔ ω ^ 2) ^ 2 := sq_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h4nn, show (SΔ ω ^ 2) ^ 2 = SΔ ω ^ 4 by ring]
        have hw := weighted_sum_pow_succ_le (Finset.univ : Finset (Fin n))
          (w := fun r ↦ S n i r)
          (u := fun r ↦ |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r|)
          (fun r _ ↦ hVP.nonneg i r) (fun _ _ ↦ abs_nonneg _) 3
        have h1 : SΔ ω ^ 4 ≤ (∑ r : Fin n, S n i r *
            |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r|) ^ (3 + 1) := by
          rw [show (3 + 1 : ℕ) = 4 by rfl, show SΔ ω ^ 4 = |SΔ ω| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul (SΔ ω), pow_mul |SΔ ω|, sq_abs]]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
            rw [abs_mul, abs_of_nonneg (hVP.nonneg i r)])
        have h2 : (∑ r : Fin n, S n i r *
            |p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r| ^ (3 + 1)) =
            ∑ r : Fin n, S n i r *
              (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4 :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [show (3 + 1 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        have h3 : 0 ≤ ∑ r : Fin n, S n i r *
            (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r) ^ 4 :=
          Finset.sum_nonneg fun r _ ↦ mul_nonneg (hVP.nonneg i r) (by
            have h : ∀ x : ℝ, 0 ≤ x ^ 4 := fun x ↦ by
              have hx : x ^ 4 = (x ^ 2) ^ 2 := by ring
              rw [hx]; exact sq_nonneg _
            exact h _)
        rw [h2] at hw
        exact h1.trans (hw.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun r _ ↦ hVP.nonneg i r) hrow_sum 3) h3))
      have hP4' : Integrable (fun ω ↦ (p.eval (ampZIter p (W n ω) l i) ^ 2) ^ 2) (P n) := by
        simpa only [← pow_mul] using (hP4 n hn i).1
      exact ((integrable_and_abs_integral_mul_le hSΔ_m hP2_m hSΔ_4 hP4').1).const_mul _
    obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
      (f := fun i ω ↦ ((Matrix.diagonal (d₂ ω) *ᵥ
        (p.eval ∘ ampZIter p (W n ω) l)) i) ^ 2) fun i _ ↦ hcoord_d2 i
    have heq : (fun ω ↦ normN (Matrix.diagonal (d₂ ω) *ᵥ
        (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) i) ^ 2 := by
      ext ω; rw [normN_sq hn, div_eq_inv_mul]
    rw [heq]; exact hsum_int.const_mul _
  have hdom_zx : Integrable (fun ω ↦
      2 * C_W ^ 2 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
        skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 * indE ω) +
      8 * (normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 +
        4 * (normN (p.eval ∘ ampZIter p (W n ω) l -
          skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 * indE ω) + η ^ 2)) (P n) :=
    (hint_1.const_mul _).fun_add ((((hint_d1.fun_add hint_d2).fun_add
      (hint_0.const_mul 4)).fun_add (integrable_const _)).const_mul 8)
  refine (integral_mono hint_zx hdom_zx hzx_pt).trans ?_
  dsimp only [indE]
  rw [integral_add (hint_1.const_mul _) ((((hint_d1.fun_add hint_d2).fun_add
      (hint_0.const_mul 4)).fun_add (integrable_const _)).const_mul 8),
    integral_const_mul, integral_const_mul,
    integral_add ((hint_d1.fun_add hint_d2).fun_add (hint_0.const_mul 4)) (integrable_const _),
    integral_add (hint_d1.fun_add hint_d2) (hint_0.const_mul 4),
    integral_add hint_d1 hint_d2, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have ht1_le : ∫ ω, normN (Matrix.diagonal (d₁ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 ∂(P n) ≤ ε₁ / 8 := by
    have heq : (fun ω ↦ normN (Matrix.diagonal (d₁ ω) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) =
        fun ω ↦ normN (fun i : Fin n ↦ ((hadamardSq (W n ω) - t • S n) *ᵥ
          fun r ↦ p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) i *
          p.eval (ampZIter p (W n ω) l i)) ^ 2 := by
      ext ω; congr 2; ext i; rw [Matrix.mulVec_diagonal]; rfl
    rw [heq]; exact ht1_n
  have ht2_le : ∫ ω, normN (Matrix.diagonal (d₂ ω) *ᵥ
      (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 ∂(P n) ≤ ε₁ / 8 := by
    have heq : (fun ω ↦ normN (Matrix.diagonal (d₂ ω) *ᵥ
          (p.eval ∘ ampZIter p (W n ω) l)) ^ 2) =
        fun ω ↦ normN (fun i : Fin n ↦ t * (∑ r : Fin n, S n i r *
          (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) - μ r)) *
          p.eval (ampZIter p (W n ω) l i)) ^ 2 := by
      ext ω; congr 2; ext i
      rw [Matrix.mulVec_diagonal]
      simp only [d₂, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Function.comp_apply]
    rw [heq]; exact ht2_n
  have h1_le : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
      skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 *
      (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ b₁ := h1_n
  have h0_le : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) l -
      skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
      (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ b₀ := h0_n
  calc 2 * C_W ^ 2 * ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 1) -
          skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 1)) ^ 2 *
          (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) +
        8 * (∫ ω, normN (Matrix.diagonal (d₁ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 ∂(P n) +
          ∫ ω, normN (Matrix.diagonal (d₂ ω) *ᵥ (p.eval ∘ ampZIter p (W n ω) l)) ^ 2 ∂(P n) +
          4 * ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) l -
            skTanh h ∘ ampXIter t h (S n) (W n ω) l) ^ 2 *
            (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) + η ^ 2)
      ≤ 2 * C_W ^ 2 * b₁ + 8 * (ε₁ / 8 + ε₁ / 8 + 4 * b₀ + η ^ 2) := by
        gcongr
    _ = 2 * C_W ^ 2 * b₁ + 32 * b₀ + 8 * η ^ 2 + 2 * ε₁ := by ring

end Papers.arxiv_2604_25535
