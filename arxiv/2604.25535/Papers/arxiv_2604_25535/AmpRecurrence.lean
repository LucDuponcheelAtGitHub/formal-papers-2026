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

public import Papers.arxiv_2604_25535.AmpRecurrenceStep

import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2604_25535.PathCavityBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Polynomial AMP Convergence to TAP-AMP on Bounded-Norm Events (Lemma 17)

Proof of **Lemma 17** (`lemma_z_x`), establishing that on the spectral-norm event
$\mathcal{E} = \{ \|W^{(n)}\| \le C_W \}$, the polynomial AMP iterates $z^k$ and the
$\mathrm{Tanh}$ AMP iterates $x^k$ satisfy $\limsup_n \mathbb{E}[\|z^k - x^k\|_n^2
\mathbf{1}_{\mathcal{E}}] \le \varepsilon$ for a suitable approximating polynomial
$f_\varepsilon$.

We also provide the parameterized modulus version `lemma_z_x_of_approx` so Theorem 5 can apply
both Lemma 14 (`lemma_tx_cx_of_approx_normN`) and Lemma 17 to the same polynomial `f`.

## Main declarations

- `Papers.arxiv_2604_25535.lemma_z_x_of_approx`: parameterized strong induction bounding both
  $\|z^k - x^k\|_n^2 \mathbf{1}_{\mathcal{E}}$ and $\|p(z^k) - \mathrm{Tanh}(x^k)\|_n^2
  \mathbf{1}_{\mathcal{E}}$ with a common vanishing modulus $\delta(c) \to 0$ as $c \to 0^+$.
- `Papers.arxiv_2604_25535.lemma_z_x`: **Lemma 17**.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3,
  Lemma 17 (Equation (26), `arxiv.tex`, lines 1887--2024).

## Formalization Notes

- In `arxiv.tex` (lines 2013--2023), the second bound of the inductive step attempts to
  bound $\|p_c(z^{l+1}) - \mathrm{Tanh}(z^{l+1})\|_n$ via
  $\|p_c(z^{l+1}) - \mathbb{E} p_c(\widecheck{X}^{l+1})\|_n + \cdots$, claiming
  $\limsup_n \mathbb{E}\|p_c(z^{l+1}) - \mathbb{E} p_c(\widecheck{X}^{l+1})\|_n^2
  \mathbf{1}_{\mathcal{E}} \le \delta(c)$, which is false whenever $\check{q}^{l+1} > 0$
  because $\mathrm{Var}(p_c(\widecheck{X}^{l+1}_i))$ does not vanish as $c \to 0$ (refuted in
  `AmpConvergence.lean` by `lemma17_meanSubtraction_counterexample`). Here the second inductive
  bound is proved directly by comparing $p(z^{l+2})$ to $p(\check{x}^{l+2})$,
  $p(\check{x}^{l+2})$ to $\mathrm{Tanh}(\tilde{x}^{l+2})$ (`lemma_tx_cx_of_approx_cavity`),
  $\mathrm{Tanh}(\tilde{x}^{l+2})$ to $\mathrm{Tanh}(z^{l+2})$, and $\mathrm{Tanh}(z^{l+2})$ to
  $\mathrm{Tanh}(x^{l+2})$.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

private lemma sq_sub_le_two_mul_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private lemma sq_sub_le_two_mul_sq_add (x y z : ℝ) :
    (x - z) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (y - z) ^ 2 := by
  nlinarith [sq_nonneg ((x - y) - (y - z))]

private theorem lemma_z_x_of_approx_eventually
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (hCW : 0 < C_W) (k : ℕ) :
    ∃ (δ : ℝ → ℝ), Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ {c : ℝ}, 0 < c → Real.sqrt c ≤ (1 - Real.log 2) / 10 →
        ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
          (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
            ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) →
          (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
            ∫ ξ, (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2
              ∂gaussianReal 0 1 ≤ c) →
          ∀ ε > 0, ∀ᶠ n in atTop,
            ∫ ω, normN (ampZIter p (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ δ c + ε ∧
            ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) k -
              skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ δ c + ε := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | l
      · refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun {c} _ _ {p} hp0 _ _ ε hε ↦ ?_⟩
        refine (eventually_gt_atTop 0).mono fun n _ ↦ ?_
        have hpx : p.eval ∘ (0 : Fin n → ℝ) - skTanh h ∘ (0 : Fin n → ℝ) = 0 := by
          ext i; simp [hp0]
        refine ⟨by simp [ampZIter_zero, ampXIter_zero, hε.le], ?_⟩
        simp only [ampZIter_zero, ampXIter_zero, hpx]
        simp [hε.le]
      · refine ⟨fun c ↦ c, continuousWithinAt_id.tendsto,
            fun {c} hc0 _ {p} hp0 hp_val _ ε hε ↦ ?_⟩
        refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
        have hWn := hW' n hn
        have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
        have hVP := hK.isVarianceProfile hn
        have hzx : ∀ ω, ampZIter p (W n ω) 1 = ampXIter t h (S n) (W n ω) 1 := fun ω ↦ by
          simp [ampZIter_one, ampXIter_one, hp0]
        have hz_eq : ∫ ω, normN (ampZIter p (W n ω) 1 - ampXIter t h (S n) (W n ω) 1) ^ 2 *
            (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) = 0 := by
          simp [hzx]
        refine ⟨by rw [hz_eq]; linarith, ?_⟩
        let φ : ℝ → ℝ := fun x ↦ (p.eval x - skTanh h x) ^ 2
        have hφ : IsPseudoLipschitz φ := isPseudoLipschitz_poly_sub_skTanh_sq p h
        have hcoord : ∀ i : Fin n, ∫ ω, (p.eval (ampZIter p (W n ω) 1 i) -
            skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2 ∂(P n) ≤ c := fun i ↦ by
          obtain ⟨_, _, h1d⟩ := integral_skMatrix_mul_pl_cxIter_succ hK ht.pos.le hn hWn p hφ 0
            (Finset.notMem_empty i) (ψ := fun _ ↦ (1 : ℝ)) measurable_const
            (fun _ _ _ ↦ rfl) (integrable_const _)
          simp only [one_mul, zero_add] at h1d
          have hae_coord : (fun ω ↦ (p.eval (ampZIter p (W n ω) 1 i) -
                skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2) =ᵐ[P n]
              fun ω ↦ φ (cxIter p (W n ω) 1 ∅ i) := by
            filter_upwards [hWn.ae_diag_zero hVP.diag_zero] with ω hdiag
            rw [hzx ω]
            have hcx_eq : cxIter p (W n ω) 1 ∅ i = ampXIter t h (S n) (W n ω) 1 i := by
              rw [ampXIter_one, cxIter_succ_of_notMem p (W n ω) 0 (Finset.notMem_empty i)]
              simp only [cxIter_zero, Matrix.mulVec, dotProduct, ← hp0]
              have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
                (· ∉ insert i (∅ : Finset (Fin n)))
                fun r ↦ W n ω i r * p.eval 0).symm
              have hdiag_sum : ∑ r ∈ Finset.univ.filter
                  (fun r ↦ ¬ r ∉ insert i (∅ : Finset (Fin n))), W n ω i r * p.eval 0 = 0 :=
                Finset.sum_eq_zero fun r hr ↦ by
                  have hri : r = i := by simpa using Finset.mem_filter.mp hr
                  rw [hri, hdiag i, zero_mul]
              linarith
            rw [hcx_eq]
          rw [integral_congr_ae hae_coord, h1d]
          have hcond_eq : ∀ ω, cxCondVar t (S n) p (W n ω) 0 ∅ i =
              cqIter t (S n) p 1 i := fun ω ↦ by
            simp only [cxCondVar_def, cxIter_zero, cqIter_succ, cqIter_zero, cqIterStep_apply,
              Pi.zero_apply, Real.sqrt_zero, zero_mul, integral_const, probReal_univ, one_smul]
            congr 1
            have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
              (· ∉ insert i (∅ : Finset (Fin n)))
              fun r ↦ S n i r * (p.eval 0) ^ 2).symm
            have hdiag_s : ∑ r ∈ Finset.univ.filter
                (fun r ↦ ¬ r ∉ insert i (∅ : Finset (Fin n))), S n i r * (p.eval 0) ^ 2 = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by
                have hri : r = i := by simpa using Finset.mem_filter.mp hr
                rw [hri, hVP.diag_zero i, zero_mul]
            linarith
          have hq_le1 : cqIter t (S n) p 1 i ≤ 1 := by
            rw [cqIter_succ, cqIter_zero, cqIterStep_apply]
            have hrow : ∑ j : Fin n, S n i j *
                ∫ ξ, p.eval (Real.sqrt 0 * ξ) ^ 2 ∂gaussianReal 0 1 ≤ cRow S := by
              calc ∑ j : Fin n, S n i j *
                      ∫ ξ, p.eval (Real.sqrt 0 * ξ) ^ 2 ∂gaussianReal 0 1
                  = ∑ j : Fin n, S n i j * (p.eval 0) ^ 2 := by simp
                _ ≤ ∑ j : Fin n, S n i j * 1 := Finset.sum_le_sum fun j _ ↦ by
                    have hp0_sq : (p.eval 0) ^ 2 ≤ 1 := by
                      rw [hp0, ← sq_abs]
                      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h 0) 2).trans_eq
                        (one_pow 2)
                    exact mul_le_mul_of_nonneg_left hp0_sq (hVP.nonneg i j)
                _ ≤ cRow S := by
                    simpa using (sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans
                      (hK.rowSumNorm_le_cRow hn)
            have hlog := (mul_le_mul_of_nonneg_left hrow ht.pos.le).trans_lt ht.mul_cRow_lt
            exact (hlog.trans log_two_lt_one).le
          have hα : Real.sqrt (cqIter t (S n) p 1 i) ∈ Set.Icc (0 : ℝ) (Real.sqrt 2) :=
            ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr hq_le1).trans
              (Real.one_le_sqrt.mpr one_le_two)⟩
          have hconst_int : (fun ω ↦ ∫ ξ, φ (Real.sqrt (cxCondVar t (S n) p (W n ω) 0 ∅ i) * ξ)
              ∂gaussianReal 0 1) = fun _ ↦ ∫ ξ, φ (Real.sqrt (cqIter t (S n) p 1 i) * ξ)
              ∂gaussianReal 0 1 := funext fun ω ↦ by rw [hcond_eq ω]
          rw [hconst_int, integral_const, probReal_univ, one_smul]
          exact hp_val (Real.sqrt (cqIter t (S n) p 1 i)) hα
        have hmain_int := integrable_normN_poly_z_sub_tanh_x_on_event hC ht.pos.le hW h C_W p 1 hn
        have hnoE_int : Integrable (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) 1 -
            skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ^ 2) (P n) := by
          have hp_int := integrable_normN_poly_ampZIter_sq hC ht.pos.le hW p 1 hn
          have hdom := (hp_int.fun_add (integrable_const (1 : ℝ))).const_mul 2
          have hm_norm : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
              normN (p.eval ∘ ampZIter p M 1 - skTanh h ∘ ampXIter t h (S n) M 1) ^ 2 := by
            have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦
                  normN (p.eval ∘ ampZIter p M 1 - skTanh h ∘ ampXIter t h (S n) M 1) ^ 2) =
                fun M ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
                  (p.eval (ampZIter p M 1 i) - skTanh h (ampXIter t h (S n) M 1 i)) ^ 2 := by
              ext M; rw [normN_sq hn, div_eq_inv_mul]; rfl
            rw [heq]
            exact measurable_const.mul (measurable_finset_sum_fun Finset.univ fun i _ ↦
              ((p.continuous.measurable.comp (measurable_ampZIter p 1 i)).sub
                ((measurable_skTanh h).comp (measurable_ampXIter t h (S n) 1 i))).pow_const 2)
          refine hdom.mono' (hm_norm.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri := normN_sub_le (p.eval ∘ ampZIter p (W n ω) 1)
            (skTanh h ∘ ampXIter t h (S n) (W n ω) 1)
          have htanh : normN (skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ≤ 1 :=
            normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h (ampXIter t h (S n) (W n ω) 1 i)
          have hle : normN (p.eval ∘ ampZIter p (W n ω) 1 -
              skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ≤
              normN (p.eval ∘ ampZIter p (W n ω) 1) + 1 :=
            htri.trans (by linarith)
          have hsq := pow_le_pow_left₀ (normN_nonneg _) hle 2
          nlinarith [sq_nonneg (normN (p.eval ∘ ampZIter p (W n ω) 1) - 1)]
        have hle1 : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) 1 -
              skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤
            ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) 1 -
              skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ^ 2 ∂(P n) :=
          integral_mono hmain_int hnoE_int fun ω ↦ by
            have hI : (if spectralNorm (W n ω) ≤ C_W then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
            exact mul_le_of_le_one_right (sq_nonneg _) hI
        have hcoord_int : ∀ i : Fin n, Integrable (fun ω ↦
            (p.eval (ampZIter p (W n ω) 1 i) -
              skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2) (P n) := fun i ↦ by
          obtain ⟨_, _, hz2⟩ := integrable_poly_ampZIter_even_pow hC ht.pos.le hW p p 1 1
          have hz2_int : Integrable (fun ω ↦ p.eval (ampZIter p (W n ω) 1 i) ^ 2) (P n) := by
            simpa only [mul_one] using (hz2 n hn i).1
          have hdom := (hz2_int.fun_add (integrable_const (1 : ℝ))).const_mul 2
          have hm : AEStronglyMeasurable (fun ω ↦
              (p.eval (ampZIter p (W n ω) 1 i) -
                skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2) (P n) :=
            ((((p.continuous.measurable.comp (measurable_ampZIter p 1 i)).sub
              ((measurable_skTanh h).comp (measurable_ampXIter t h (S n) 1 i))).pow_const
                2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
          refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hsq : skTanh h (ampXIter t h (S n) (W n ω) 1 i) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h _) 2).trans_eq (one_pow 2)
          nlinarith [sq_nonneg (p.eval (ampZIter p (W n ω) 1 i) +
            skTanh h (ampXIter t h (S n) (W n ω) 1 i))]
        obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
          (f := fun i ω ↦ (p.eval (ampZIter p (W n ω) 1 i) -
            skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2) fun i _ ↦ hcoord_int i
        have heq_noE : (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) 1 -
              skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ^ 2) =
            fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n ω) 1 i) -
              skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2 := by
          ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
        have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have havg_le : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) 1 -
              skTanh h ∘ ampXIter t h (S n) (W n ω) 1) ^ 2 ∂(P n) ≤ c := by
          rw [heq_noE, integral_const_mul, hsum_eq]
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (p.eval (ampZIter p (W n ω) 1 i) -
                  skTanh h (ampXIter t h (S n) (W n ω) 1 i)) ^ 2 ∂(P n)
              ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
                  (inv_nonneg.mpr hn_pos'.le)
            _ = (n : ℝ)⁻¹ * ((n : ℝ) * c) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = c := by field_simp [hn_pos'.ne']
        exact (hle1.trans havg_le).trans (by linarith)
      · obtain ⟨δ₁, hδ₁, hih₁⟩ := ih (l + 1) (by omega)
        obtain ⟨δ₀, hδ₀, hih₀⟩ := ih l (by omega)
        obtain ⟨C_tx, hC_tx, D_tx, hD_tx, htx⟩ :=
          lemma_tx_cx_of_approx_cavity hK ht.toNonneg hW h (l + 2) (l + 2) le_rfl
        let η : ℝ → ℝ := fun c ↦ Real.sqrt c + 2 * Real.sqrt (10 * Real.sqrt c)
        let δz : ℝ → ℝ := fun c ↦ 2 * C_W ^ 2 * δ₁ c + 32 * δ₀ c + 8 * (η c) ^ 2
        let δp : ℝ → ℝ := fun c ↦ 4 * (D_tx + 2 * C_tx) * c + 4 * δz c
        let δ : ℝ → ℝ := fun c ↦ max (δz c) (δp c)
        have hη_lim : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa only [Real.sqrt_zero] using
              (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
          have hs2 : Tendsto (fun c : ℝ ↦ 2 * Real.sqrt (10 * Real.sqrt c))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h1 : Tendsto (fun c : ℝ ↦ 10 * Real.sqrt c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              simpa only [mul_zero] using hs.const_mul 10
            have h2 : Tendsto (fun c : ℝ ↦ Real.sqrt (10 * Real.sqrt c))
                (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have hcomp := (Real.continuous_sqrt.tendsto 0).comp h1
              rwa [Real.sqrt_zero] at hcomp
            simpa only [mul_zero] using h2.const_mul 2
          simpa only [add_zero] using hs.add hs2
        have hδz_lim : Tendsto δz (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 := hδ₁.const_mul (2 * C_W ^ 2)
          have h2 := hδ₀.const_mul 32
          have h3 := (hη_lim.pow 2).const_mul 8
          simpa only [mul_zero, add_zero, zero_pow two_ne_zero] using (h1.add h2).add h3
        have hδp_lim : Tendsto δp (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hid : Tendsto (fun c : ℝ ↦ c) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
          have h1 := hid.const_mul (4 * (D_tx + 2 * C_tx))
          have h2 := hδz_lim.const_mul 4
          simpa only [mul_zero, add_zero] using h1.add h2
        have hδ_lim : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [max_self] using hδz_lim.max hδp_lim
        refine ⟨δ, hδ_lim, fun {c} hc0 hc_small {p} hp0 hp_val hp_deriv ε hε ↦ ?_⟩
        let ε₁ : ℝ := ε / 20
        let ε_ind₁ : ℝ := ε₁ / (4 * C_W ^ 2 + 1)
        let ε_ind₀ : ℝ := ε₁ / 33
        have hε_ind₁ : 0 < ε_ind₁ := by positivity
        have hε_ind₀ : 0 < ε_ind₀ := by positivity
        have hev_ih1 := hih₁ hc0 hc_small hp0 hp_val hp_deriv ε_ind₁ hε_ind₁
        have hev_ih0 := hih₀ hc0 hc_small hp0 hp_val hp_deriv ε_ind₀ hε_ind₀
        have hev_t1 :=
          tendsto_hadamardSq_sub_mul_sq hC ht.pos.le hW p p.derivative p (l + 1) l
        have hev_t2 := onsager_row_centered_tendsto_zero hC ht.pos.le hW p l
        have hev_pz :=
          tendsto_sup_poly_ampZIter_sub_cxIter_pow hC ht.pos.le hW p p (l + 2) 1 le_rfl
        have hev_xz :=
          tendsto_sup_poly_ampZIter_sub_cxIter_pow hC ht.pos.le hW p Polynomial.X (l + 2) 1 le_rfl
        have hev_tx := htx hc0 hc_small hp0 (fun α hα ↦ hp_val α hα)
        have hε_pz : 0 < ε₁ / 4 := by positivity
        have hε_xz : 0 < ε₁ / 8 := by positivity
        filter_upwards [eventually_gt_atTop 0, hev_ih1, hev_ih0,
          hev_t1.eventually (Iio_mem_nhds (by positivity : 0 < ε₁ / 8)),
          hev_t2.eventually (Iio_mem_nhds (by positivity : 0 < ε₁ / 8)),
          hev_pz.eventually (Iio_mem_nhds hε_pz),
          hev_xz.eventually (Iio_mem_nhds hε_xz), hev_tx] with
            n hn h1_n h0_n ht1_n ht2_n hpz_n hxz_n htx_n
        have hWn := hW' n hn
        have hPn : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        let indE : Ω n → ℝ := fun ω ↦ if spectralNorm (W n ω) ≤ C_W then 1 else 0
        have hindE_nn : ∀ ω, 0 ≤ indE ω := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
        have hindE_le1 : ∀ ω, indE ω ≤ 1 := fun ω ↦ by dsimp [indE]; split_ifs <;> norm_num
        have ht1_le : ∫ ω, normN (fun i : Fin n ↦
            ((hadamardSq (W n ω) - t • S n) *ᵥ
              fun r ↦ p.derivative.eval (ampZIter p (W n ω) (l + 1) r)) i *
              p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n) ≤ ε₁ / 8 :=
          ht1_n.le
        have ht2_le : ∫ ω, normN (fun i : Fin n ↦
            t * (∑ r : Fin n, S n i r * (p.derivative.eval (ampZIter p (W n ω) (l + 1) r) -
              ∫ ξ, p.derivative.eval (Real.sqrt (cqIter t (S n) p (l + 1) r) * ξ)
                ∂gaussianReal 0 1)) * p.eval (ampZIter p (W n ω) l i)) ^ 2 ∂(P n) ≤
            ε₁ / 8 :=
          ht2_n.le
        have hstep_zx := ampZIter_sub_ampXIter_succ_succ_step hC ht hW h C_W hCW l hc0
          hc_small hp0 hp_val hp_deriv hn h1_n.2 h0_n.2 ht1_le ht2_le
        have hc1 : 2 * C_W ^ 2 * ε_ind₁ ≤ ε₁ / 2 := by
          dsimp [ε_ind₁]
          calc 2 * C_W ^ 2 * (ε₁ / (4 * C_W ^ 2 + 1))
              ≤ (2 * C_W ^ 2 + 1 / 2) * (ε₁ / (4 * C_W ^ 2 + 1)) := by gcongr; linarith
            _ = ε₁ / 2 := by field_simp; ring
        have hc0_ind : 32 * ε_ind₀ ≤ ε₁ := by
          dsimp [ε_ind₀]; field_simp; nlinarith
        have hbd_zx : ∫ ω, normN (ampZIter p (W n ω) (l + 2) -
            ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ∂(P n) ≤ δz c + 4 * ε₁ := by
          dsimp [δz, η, indE]
          linarith
        have hp_pt : ∀ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
              skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ≤
            4 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2 +
              normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2 +
              normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2 +
              normN (ampZIter p (W n ω) (l + 2) - ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 *
                indE ω) := fun ω ↦ by
          have htri : normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
              skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ≤
              normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                p.eval ∘ cxIter p (W n ω) (l + 2) ∅) +
              normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                skTanh h ∘ txIter h (W n ω) (l + 2) ∅) +
              normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                skTanh h ∘ ampZIter p (W n ω) (l + 2)) +
              normN (skTanh h ∘ ampZIter p (W n ω) (l + 2) -
                skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) := by
            have hid : p.eval ∘ ampZIter p (W n ω) (l + 2) -
                  skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2) =
                ((p.eval ∘ ampZIter p (W n ω) (l + 2) - p.eval ∘ cxIter p (W n ω) (l + 2) ∅) +
                  (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                    skTanh h ∘ txIter h (W n ω) (l + 2) ∅)) +
                ((skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                    skTanh h ∘ ampZIter p (W n ω) (l + 2)) +
                  (skTanh h ∘ ampZIter p (W n ω) (l + 2) -
                    skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2))) := by
              ext i; simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]; ring
            rw [hid]
            calc normN (_ + _)
                ≤ normN ((p.eval ∘ ampZIter p (W n ω) (l + 2) -
                      p.eval ∘ cxIter p (W n ω) (l + 2) ∅) +
                    (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                      skTanh h ∘ txIter h (W n ω) (l + 2) ∅)) +
                  normN ((skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                      skTanh h ∘ ampZIter p (W n ω) (l + 2)) +
                    (skTanh h ∘ ampZIter p (W n ω) (l + 2) -
                      skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2))) := normN_add_le _ _
              _ ≤ (normN _ + normN _) + (normN _ + normN _) :=
                  add_le_add (normN_add_le _ _) (normN_add_le _ _)
              _ = _ := by ring
          have hlip_zx : normN (skTanh h ∘ ampZIter p (W n ω) (l + 2) -
              skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 ≤
              normN (ampZIter p (W n ω) (l + 2) - ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 := by
            rw [normN_sq hn, normN_sq hn]
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
            simp only [Pi.sub_apply, Function.comp_apply]
            rw [← sq_abs (skTanh h _ - skTanh h _),
              ← sq_abs (ampZIter _ _ _ _ - ampXIter _ _ _ _ _ _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
          have hsq1 : normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 ≤
              4 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                  p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2 +
                normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                  skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2 +
                normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                  skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2 +
                normN (ampZIter p (W n ω) (l + 2) -
                  ampXIter t h (S n) (W n ω) (l + 2)) ^ 2) := by
            refine (pow_le_pow_left₀ (normN_nonneg _) htri 2).trans ?_
            exact four_mul_sum_sq_le.trans (by linarith)
          have hmul := mul_le_mul_of_nonneg_right hsq1 (hindE_nn ω)
          have h12 : ∀ u : ℝ, 0 ≤ u → u * indE ω ≤ u := fun u hu ↦
            mul_le_of_le_one_right hu (hindE_le1 ω)
          have h1 := h12 _ (sq_nonneg (normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
            p.eval ∘ cxIter p (W n ω) (l + 2) ∅)))
          have h2 := h12 _ (sq_nonneg (normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
            skTanh h ∘ txIter h (W n ω) (l + 2) ∅)))
          have h3 := h12 _ (sq_nonneg (normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
            skTanh h ∘ ampZIter p (W n ω) (l + 2))))
          linarith
        have hint_pz_coord : ∀ i : Fin n, Integrable (fun ω ↦
            (p.eval (ampZIter p (W n ω) (l + 2) i) -
              p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2) (P n) := fun i ↦ by
          obtain ⟨_, _, hz2⟩ := integrable_poly_ampZIter_even_pow hC ht.pos.le hW p p (l + 2) 1
          obtain ⟨_, _, hx2⟩ := exists_integral_pl_cxIter_le hK ht.pos.le p
            ((Polynomial.isPseudoLipschitz p).sq) (l + 2)
          have hz2_int : Integrable (fun ω ↦ p.eval (ampZIter p (W n ω) (l + 2) i) ^ 2) (P n) := by
            simpa only [mul_one] using (hz2 n hn i).1
          have hx2_int : Integrable (fun ω ↦ p.eval (cxIter p (W n ω) (l + 2) ∅ i) ^ 2) (P n) :=
            (hx2 n hn (P n) (W n) hWn ∅ i).1
          have hdom := (hz2_int.fun_add hx2_int).const_mul 2
          have hm : AEStronglyMeasurable (fun ω ↦
              (p.eval (ampZIter p (W n ω) (l + 2) i) -
                p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2) (P n) :=
            ((((p.continuous.measurable.comp (measurable_ampZIter p (l + 2) i)).sub
              (p.continuous.measurable.comp
                (measurable_cxIter p (l + 2) ∅ i))).pow_const 2).comp_aemeasurable
                  hWn.aemeasurable).aestronglyMeasurable
          refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (p.eval (ampZIter p (W n ω) (l + 2) i) +
            p.eval (cxIter p (W n ω) (l + 2) ∅ i))]
        have hint_pz : Integrable (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
            p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2) (P n) := by
          obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
            (f := fun i ω ↦ (p.eval (ampZIter p (W n ω) (l + 2) i) -
              p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2) fun i _ ↦ hint_pz_coord i
          have heq : (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n ω) (l + 2) i) -
                p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2 := by
            ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
          rw [heq]; exact hsum_int.const_mul _
        have hint_tx_coord : ∀ i : Fin n, Integrable (fun ω ↦
            (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
              skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2) (P n) := fun i ↦ by
          obtain ⟨_, _, hx2⟩ := exists_integral_pl_cxIter_le hK ht.pos.le p
            ((Polynomial.isPseudoLipschitz p).sq) (l + 2)
          have hx2_int : Integrable (fun ω ↦ p.eval (cxIter p (W n ω) (l + 2) ∅ i) ^ 2) (P n) :=
            (hx2 n hn (P n) (W n) hWn ∅ i).1
          have hdom := (hx2_int.fun_add (integrable_const (1 : ℝ))).const_mul 2
          have hm : AEStronglyMeasurable (fun ω ↦
              (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
                skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2) (P n) :=
            ((((p.continuous.measurable.comp (measurable_cxIter p (l + 2) ∅ i)).sub
              ((measurable_skTanh h).comp (measurable_txIter h (l + 2) ∅ i))).pow_const
                2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
          refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h2 : skTanh h (txIter h (W n ω) (l + 2) ∅ i) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_le_one h _) 2).trans_eq (one_pow 2)
          nlinarith [sq_nonneg (p.eval (cxIter p (W n ω) (l + 2) ∅ i) +
            skTanh h (txIter h (W n ω) (l + 2) ∅ i))]
        have hint_tx : Integrable (fun ω ↦ normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
            skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2) (P n) := by
          obtain ⟨hsum_int, _⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
            (f := fun i ω ↦ (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
              skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2) fun i _ ↦ hint_tx_coord i
          have heq : (fun ω ↦ normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
                skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2 := by
            ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
          rw [heq]; exact hsum_int.const_mul _
        have hint_tz : Integrable (fun ω ↦ normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
            skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2) (P n) := by
          have hm : Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦
              normN (skTanh h ∘ txIter h M (l + 2) ∅ - skTanh h ∘ ampZIter p M (l + 2)) ^ 2 := by
            have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦
                  normN (skTanh h ∘ txIter h M (l + 2) ∅ -
                    skTanh h ∘ ampZIter p M (l + 2)) ^ 2) =
                fun M ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
                  (skTanh h (txIter h M (l + 2) ∅ i) - skTanh h (ampZIter p M (l + 2) i)) ^ 2 := by
              ext M; rw [normN_sq hn, div_eq_inv_mul]; rfl
            rw [heq]
            exact measurable_const.mul (measurable_finset_sum_fun Finset.univ fun i _ ↦
              (((measurable_skTanh h).comp (measurable_txIter h (l + 2) ∅ i)).sub
                ((measurable_skTanh h).comp (measurable_ampZIter p (l + 2) i))).pow_const 2)
          refine Integrable.of_bound (hm.comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable
            4 (Filter.Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have htri := normN_sub_le (skTanh h ∘ txIter h (W n ω) (l + 2) ∅)
            (skTanh h ∘ ampZIter p (W n ω) (l + 2))
          have h1 : normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ≤ 1 :=
            normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h (txIter h (W n ω) (l + 2) ∅ i)
          have h2 : normN (skTanh h ∘ ampZIter p (W n ω) (l + 2)) ≤ 1 :=
            normN_comp_abs_le_one fun i ↦ abs_skTanh_le_one h (ampZIter p (W n ω) (l + 2) i)
          have hle : normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
              skTanh h ∘ ampZIter p (W n ω) (l + 2)) ≤ 2 :=
            htri.trans (by linarith)
          exact (pow_le_pow_left₀ (normN_nonneg _) hle 2).trans_eq (by norm_num)
        have hint_zx := integrable_normN_z_sub_x_on_event hC ht hW h C_W hCW p (l + 2) hn
        have hint_p := integrable_normN_poly_z_sub_tanh_x_on_event hC ht.pos.le hW h C_W p
          (l + 2) hn
        have hdom_p : Integrable (fun ω ↦
            4 * (normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2 +
              normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2 +
              normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2 +
              normN (ampZIter p (W n ω) (l + 2) - ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 *
                indE ω)) (P n) :=
          (((hint_pz.fun_add hint_tx).fun_add hint_tz).fun_add hint_zx).const_mul 4
        have hbd_pz : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
            p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2 ∂(P n) ≤ ε₁ / 4 := by
          obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
            (f := fun i ω ↦ (p.eval (ampZIter p (W n ω) (l + 2) i) -
              p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2) fun i _ ↦ hint_pz_coord i
          have heq : (fun ω ↦ normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
                p.eval ∘ cxIter p (W n ω) (l + 2) ∅) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (ampZIter p (W n ω) (l + 2) i) -
                p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2 := by
            ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
          rw [heq, integral_const_mul, hsum_eq]
          have hpz_le : ⨆ i : Fin n, ∫ ω, (p.eval (ampZIter p (W n ω) (l + 2) i) -
              p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2 ∂(P n) < ε₁ / 4 := by
            simpa only [mul_one] using hpz_n
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (p.eval (ampZIter p (W n ω) (l + 2) i) -
                  p.eval (cxIter p (W n ω) (l + 2) ∅ i)) ^ 2 ∂(P n)
              ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (ε₁ / 4) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                  (le_ciSup (Set.toFinite _).bddAbove i).trans hpz_le.le) (inv_nonneg.mpr hn_pos.le)
            _ = ε₁ / 4 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hn_pos.ne']
        have hbd_tx : ∫ ω, normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
            skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2 ∂(P n) ≤ D_tx * c := by
          obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
            (f := fun i ω ↦ (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
              skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2) fun i _ ↦ hint_tx_coord i
          have heq : (fun ω ↦ normN (p.eval ∘ cxIter p (W n ω) (l + 2) ∅ -
                skTanh h ∘ txIter h (W n ω) (l + 2) ∅) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
                skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2 := by
            ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
          rw [heq, integral_const_mul, hsum_eq]
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (p.eval (cxIter p (W n ω) (l + 2) ∅ i) -
                  skTanh h (txIter h (W n ω) (l + 2) ∅ i)) ^ 2 ∂(P n)
              ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (D_tx * c) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                  (htx_n ∅ (by simp) i (Finset.notMem_empty i)).2) (inv_nonneg.mpr hn_pos.le)
            _ = D_tx * c := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hn_pos.ne']
        have hbd_tz : ∫ ω, normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
            skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2 ∂(P n) ≤
            2 * C_tx * c + ε₁ / 4 := by
          have hint_cx_tx : ∀ i : Fin n, Integrable (fun ω ↦
              (txIter h (W n ω) (l + 2) ∅ i - cxIter p (W n ω) (l + 2) ∅ i) ^ 2) (P n) :=
            fun i ↦ by
              simpa only [sub_sq_comm] using
                integrable_cxIter_sub_txIter_sq hK ht.pos.le hn hWn h p (l + 2) ∅ i
          have hint_cx_z : ∀ i : Fin n, Integrable (fun ω ↦
              (cxIter p (W n ω) (l + 2) ∅ i - ampZIter p (W n ω) (l + 2) i) ^ 2) (P n) :=
            fun i ↦ by
              obtain ⟨_, _, hz2⟩ := exists_integral_ampZIter_even_pow_le hC ht.pos.le hW p (l + 2) 1
              obtain ⟨_, _, hx2⟩ := exists_integral_cxIter_even_pow_le hK ht.pos.le p (l + 2) 1
              have hx2_int : Integrable (fun ω ↦ cxIter p (W n ω) (l + 2) ∅ i ^ 2) (P n) := by
                simpa only [mul_one] using (hx2 n hn (P n) (W n) hWn ∅ i).1
              have hz2_int : Integrable (fun ω ↦ ampZIter p (W n ω) (l + 2) i ^ 2) (P n) := by
                simpa only [mul_one] using (hz2 n hn i).1
              have hdom := (hx2_int.fun_add hz2_int).const_mul 2
              have hm : AEStronglyMeasurable (fun ω ↦
                  (cxIter p (W n ω) (l + 2) ∅ i - ampZIter p (W n ω) (l + 2) i) ^ 2) (P n) :=
                ((((measurable_cxIter p (l + 2) ∅ i).sub
                  (measurable_ampZIter p (l + 2) i)).pow_const 2).comp_aemeasurable
                    hWn.aemeasurable).aestronglyMeasurable
              refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact sq_sub_le_two_mul_add_sq _ _
          have hcoord_tz : ∀ i : Fin n, ∫ ω, (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
              skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2 ∂(P n) ≤
              2 * C_tx * c + ε₁ / 4 := fun i ↦ by
            have hm_tz : AEStronglyMeasurable (fun ω ↦
                (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                  skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2) (P n) :=
              ((((measurable_skTanh h).comp (measurable_txIter h (l + 2) ∅ i)).sub
                ((measurable_skTanh h).comp (measurable_ampZIter p (l + 2) i))).pow_const
                  2).comp_aemeasurable hWn.aemeasurable |>.aestronglyMeasurable
            have hdom_tz := ((hint_cx_tx i).const_mul 2).fun_add ((hint_cx_z i).const_mul 2)
            have hpt_tz : ∀ ω, (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2 ≤
                2 * (txIter h (W n ω) (l + 2) ∅ i - cxIter p (W n ω) (l + 2) ∅ i) ^ 2 +
                2 * (cxIter p (W n ω) (l + 2) ∅ i - ampZIter p (W n ω) (l + 2) i) ^ 2 := fun ω ↦ by
              have h1 : (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                  skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2 ≤
                  (txIter h (W n ω) (l + 2) ∅ i - ampZIter p (W n ω) (l + 2) i) ^ 2 := by
                rw [← sq_abs (skTanh h _ - skTanh h _), ← sq_abs (_ - ampZIter _ _ _ _)]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTanh_sub_le h _ _) 2
              exact h1.trans (sq_sub_le_two_mul_sq_add _ _ _)
            have htz_i : Integrable (fun ω ↦
                (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                  skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2) (P n) :=
              hdom_tz.mono' hm_tz (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_tz ω)
            have hxz_i : ∫ ω, (cxIter p (W n ω) (l + 2) ∅ i -
                ampZIter p (W n ω) (l + 2) i) ^ 2 ∂(P n) < ε₁ / 8 := by
              have hxz_n' : ⨆ j : Fin n, ∫ ω, (ampZIter p (W n ω) (l + 2) j -
                  cxIter p (W n ω) (l + 2) ∅ j) ^ 2 ∂(P n) < ε₁ / 8 := by
                simpa only [Polynomial.eval_X, mul_one] using hxz_n
              have hi_le : ∫ ω, (ampZIter p (W n ω) (l + 2) i -
                  cxIter p (W n ω) (l + 2) ∅ i) ^ 2 ∂(P n) < ε₁ / 8 :=
                (le_ciSup (Set.toFinite _).bddAbove i).trans_lt hxz_n'
              simpa only [sub_sq_comm] using hi_le
            have hct_i : ∫ ω, (txIter h (W n ω) (l + 2) ∅ i -
                cxIter p (W n ω) (l + 2) ∅ i) ^ 2 ∂(P n) ≤ C_tx * c := by
              simpa only [sub_sq_comm] using (htx_n ∅ (by simp) i (Finset.notMem_empty i)).1
            refine (integral_mono htz_i hdom_tz hpt_tz).trans ?_
            rw [integral_add ((hint_cx_tx i).const_mul 2) ((hint_cx_z i).const_mul 2),
              integral_const_mul, integral_const_mul]
            linarith only [hct_i, hxz_i]
          have hint_tz_c : ∀ i : Fin n, Integrable (fun ω ↦
              (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2) (P n) := fun i ↦
            Integrable.of_bound
              (((((measurable_skTanh h).comp (measurable_txIter h (l + 2) ∅ i)).sub
                ((measurable_skTanh h).comp (measurable_ampZIter p (l + 2) i))).pow_const
                  2).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable 4
              (Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have hsub : |skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                    skTanh h (ampZIter p (W n ω) (l + 2) i)| ≤ 2 :=
                  (abs_sub _ _).trans (by
                    linarith only [abs_skTanh_le_one h (txIter h (W n ω) (l + 2) ∅ i),
                      abs_skTanh_le_one h (ampZIter p (W n ω) (l + 2) i)])
                exact (pow_le_pow_left₀ (abs_nonneg _) hsub 2).trans_eq
                  (show (2 : ℝ) ^ 2 = 4 by norm_num))
          obtain ⟨_, hsum_eq⟩ := integrable_sum_and_integral (Finset.univ : Finset (Fin n))
            (f := fun i ω ↦ (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
              skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2) fun i _ ↦ hint_tz_c i
          have heq : (fun ω ↦ normN (skTanh h ∘ txIter h (W n ω) (l + 2) ∅ -
                skTanh h ∘ ampZIter p (W n ω) (l + 2)) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2 := by
            ext ω; rw [normN_sq hn, div_eq_inv_mul]; rfl
          rw [heq, integral_const_mul, hsum_eq]
          calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (skTanh h (txIter h (W n ω) (l + 2) ∅ i) -
                  skTanh h (ampZIter p (W n ω) (l + 2) i)) ^ 2 ∂(P n)
              ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * C_tx * c + ε₁ / 4) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord_tz i)
                  (inv_nonneg.mpr hn_pos.le)
            _ = 2 * C_tx * c + ε₁ / 4 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hn_pos.ne']
        have hbd_p : ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
            skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ∂(P n) ≤
            δp c + 18 * ε₁ := by
          dsimp only [indE] at hdom_p hp_pt hbd_zx ⊢
          refine (integral_mono hint_p hdom_p hp_pt).trans ?_
          rw [integral_const_mul,
            integral_add ((hint_pz.fun_add hint_tx).fun_add hint_tz) hint_zx,
            integral_add (hint_pz.fun_add hint_tx) hint_tz,
            integral_add hint_pz hint_tx]
          dsimp [δp]
          linarith only [hbd_pz, hbd_tx, hbd_tz, hbd_zx]
        change ∫ ω, normN (ampZIter p (W n ω) (l + 2) -
            ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ∂(P n) ≤ δ c + ε ∧
          ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) (l + 2) -
            skTanh h ∘ ampXIter t h (S n) (W n ω) (l + 2)) ^ 2 * indE ω ∂(P n) ≤ δ c + ε
        refine ⟨?_, ?_⟩
        · dsimp [δ, ε₁] at hbd_zx ⊢
          linarith only [hbd_zx, hε, le_max_left (δz c) (δp c)]
        · dsimp [δ, ε₁] at hbd_p ⊢
          linarith only [hbd_p, hε, le_max_right (δz c) (δp c)]

/-- Parameterized strong-induction version of **Lemma 17**: there exists a
modulus $\delta : \mathbb{R} \to \mathbb{R}$ with $\delta(c) \to 0$ as $c \to 0^+$ (depending on
$k$, $C_W$, $h$, $t$, $S$, and $W$, independent of $c$, $p$, and $n$) such that every polynomial
$p$ approximating `skTanh h` and `skTanhDeriv h` within $c$ on $[0, \sqrt{2}]$ in Gaussian
$L^2$ norm satisfies both the eventual and $\limsup$ bounds for
$\mathbb{E}[\|z^k - x^k\|_n^2 \mathbf{1}_{\mathcal{E}}]$ and
$\mathbb{E}[\|p(z^k) - \mathrm{Tanh}(x^k)\|_n^2 \mathbf{1}_{\mathcal{E}}]$. -/
theorem lemma_z_x_of_approx
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (hCW : 0 < C_W) (k : ℕ) :
    ∃ (δ : ℝ → ℝ), Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ {c : ℝ}, 0 < c → Real.sqrt c ≤ (1 - Real.log 2) / 10 →
        ∀ {p : Polynomial ℝ}, p.eval 0 = skTanh h 0 →
          (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
            ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) →
          (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
            ∫ ξ, (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2
              ∂gaussianReal 0 1 ≤ c) →
          (∀ ε > 0, ∀ᶠ n in atTop,
            ∫ ω, normN (ampZIter p (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ δ c + ε ∧
            ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) k -
              skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n) ≤ δ c + ε) ∧
          atTop.limsup (fun n : ℕ ↦
            ∫ ω, normN (ampZIter p (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n)) ≤ δ c ∧
          atTop.limsup (fun n : ℕ ↦
            ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) k -
              skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 *
              (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n)) ≤ δ c := by
  obtain ⟨δ, hδ, hbd⟩ := lemma_z_x_of_approx_eventually hC ht hW h C_W hCW k
  refine ⟨δ, hδ, fun {c} hc0 hc_small {p} hp0 hp_val hp_deriv ↦ ?_⟩
  have hev := hbd hc0 hc_small hp0 hp_val hp_deriv
  refine ⟨hev, ?_, ?_⟩
  · have hcob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n : ℕ ↦
        ∫ ω, normN (ampZIter p (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
          (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n)) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
    refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcob ?_
    exact (hev ε hε).mono fun _ h ↦ h.1
  · have hcob : Filter.IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n : ℕ ↦
        ∫ ω, normN (p.eval ∘ ampZIter p (W n ω) k -
          skTanh h ∘ ampXIter t h (S n) (W n ω) k) ^ 2 *
          (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n)) :=
      Filter.isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num))
    refine le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hcob ?_
    exact (hev ε hε).mono fun _ h ↦ h.2

/-- **Lemma 17** (`arxiv.tex`, lines 1887--1907): for every $C_W > 0$,
$k \in \mathbb{N}$, and $\varepsilon > 0$, there exist $c > 0$ and a polynomial $f_\varepsilon$
satisfying $f_\varepsilon(0) = \mathrm{Tanh}(0)$,
$\sup_{\alpha \in [0, \sqrt{2}]} \mathbb{E}[(f_\varepsilon(\alpha\xi) -
\mathrm{Tanh}(\alpha\xi))^2] \le c$, and
$\sup_{\alpha \in [0, \sqrt{2}]} \mathbb{E}[(f_\varepsilon'(\alpha\xi) -
\mathrm{Tanh}'(\alpha\xi))^2] \le c$ such that
$\limsup_n \mathbb{E}[\|z^k - x^k\|_n^2 \mathbf{1}_{\{\|W\| \le C_W\}}] \le \varepsilon$. -/
theorem lemma_z_x
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : SatisfiesAssHT t S)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (h C_W : ℝ) (hCW : 0 < C_W) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ f : Polynomial ℝ,
      f.eval 0 = skTanh h 0 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
        ∫ ξ, (f.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ c) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.sqrt 2),
        ∫ ξ, (f.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2
          ∂gaussianReal 0 1 ≤ c) ∧
      atTop.limsup (fun n : ℕ ↦
        ∫ ω, normN (ampZIter f (W n ω) k - ampXIter t h (S n) (W n ω) k) ^ 2 *
          (if spectralNorm (W n ω) ≤ C_W then 1 else 0) ∂(P n)) ≤ ε := by
  obtain ⟨δ, hδ, hbd⟩ := lemma_z_x_of_approx hC ht hW h C_W hCW k
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hδ ε hε
  have h1m : 0 < (1 - Real.log 2) / 10 := by linarith [log_two_lt_one]
  let c : ℝ := min (r / 2) (((1 - Real.log 2) / 10) ^ 2)
  have hc0 : 0 < c := lt_min (half_pos hr_pos) (sq_pos_of_pos h1m)
  have hc_small : Real.sqrt c ≤ (1 - Real.log 2) / 10 :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq h1m.le)
  have hδ_le : δ c ≤ ε := by
    have hdist : dist c 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
    have hd := hr hc0 hdist
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  obtain ⟨f, hf0, hf_val, hf_deriv⟩ := lemma_approx h (C := Real.sqrt 2) (by positivity) hc0
  exact ⟨c, hc0, f, hf0, hf_val, hf_deriv,
    (hbd hc0 hc_small hf0 hf_val hf_deriv).2.1.trans hδ_le⟩

end Papers.arxiv_2604_25535
