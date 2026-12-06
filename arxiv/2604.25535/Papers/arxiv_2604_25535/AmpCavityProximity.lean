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

public import Papers.arxiv_2604_25535.PathStateEvolution
public import Papers.arxiv_2604_25535.TreeCombinatorics

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cavity Proximity and Diagonal Hadamard Fourth-Moment Bound

Uniform $L^b$ proximity of polynomial AMP iterates $z^l_r$ to leave-one-out cavity iterates
$\check{x}^l_{(\{i\}), r}$ across pairs $r \neq i$, uniform even-moment bounds on
$q(z^l_i)$, and the fourth-moment Hadamard-square fluctuation bound on the cavity iterates
$\check{x}^l_{(\{i\})}$.

## Main declarations

- `Papers.arxiv_2604_25535.integrable_poly_ampZIter_even_pow`: uniform even-moment bound
  on `q.eval (ampZIter f (W n ω) l i)`.
- `Papers.arxiv_2604_25535.tendsto_sup_ampZIter_sub_cxIter_rpow`: uniform $L^b$ convergence of
  $z^l_r - \check{x}^l_{(\{i\}), r}$ across $i \neq r$.
- `Papers.arxiv_2604_25535.hadamard_diag_cavity_fourth_le`: $O(K_n^{-2})$ fourth-moment bound
  on $\sum_{r \neq i} (W_{ir}^2 - t S_{ir}) q(\check{x}^l_{(\{i\}), r})$.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3, Proof of
  Lemma 17 (Equation (26), `arxiv.tex`, lines 1941--1955).
- Walid Hachem, *Approximate message passing for sparse matrices with application to the
  equilibria of large ecological Lotka--Volterra systems*, *Stochastic Process. Appl.* **170**
  (2024), Paper No. 104276, Lemma 21.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

/-! ### Elementary power, Gaussian moment, and polynomial AMP integrability helpers -/

private lemma two_pow_sum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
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

private lemma abs_mul_four_le_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have h1 : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : 2 * |c * d| ≤ c ^ 2 + d ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|c| - |d|), sq_abs c, sq_abs d]
  have h3 : 8 * |a * b * c * d| ≤ (a ^ 2 + b ^ 2) ^ 2 + (c ^ 2 + d ^ 2) ^ 2 := by
    rw [mul_assoc (a * b) c d, abs_mul]
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)),
      abs_nonneg (a * b), abs_nonneg (c * d)]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), abs_nonneg (a * b * c * d),
    pow_nonneg (sq_nonneg a) 2, pow_nonneg (sq_nonneg b) 2,
    pow_nonneg (sq_nonneg c) 2, pow_nonneg (sq_nonneg d) 2]

/-- Integrability of $(\xi^2 - 1)^k$ under the standard normal distribution. -/
theorem integrable_sq_sub_one_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ (x ^ 2 - 1) ^ k) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ 2 ^ k * (|x| ^ (2 * k) + 1)) (gaussianReal 0 1) :=
    ((integrable_abs_pow_gaussianReal 0 1 (2 * k)).add (integrable_const 1)).const_mul (2 ^ k)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |x ^ 2 - 1| ≤ x ^ 2 + 1 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x), abs_one])
  have h2 : (x ^ 2 + 1) ^ k ≤ 2 ^ k * ((x ^ 2) ^ k + 1 ^ k) :=
    two_pow_sum_le (sq_nonneg x) zero_le_one k
  have h3 : (x ^ 2) ^ k = |x| ^ (2 * k) := by rw [← sq_abs x, ← pow_mul]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 k).trans (by rw [h3, one_pow] at h2; exact h2)

private lemma integral_sq_sub_one_gaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [sq_abs] using integrable_abs_pow_gaussianReal 0 1 2
  rw [integral_sub h2 (integrable_const 1), TauCeti.Probability.integral_sq_gaussianReal,
    NNReal.coe_one, zero_pow two_ne_zero, add_zero, integral_const, probReal_univ, one_smul,
    sub_self]

/-- Uniform even-moment bound on `q.eval (ampZIter f (W n ω) l i)` across all `n > 0` and
spin indices `i : Fin n`. -/
theorem integrable_poly_ampZIter_even_pow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f q : Polynomial ℝ) (l m : ℕ) :
    ∃ M > 0, ∀ (n : ℕ), 0 < n → ∀ i : Fin n,
      Integrable (fun ω ↦ (q.eval (ampZIter f (W n ω) l i)) ^ (2 * m)) (P n) ∧
        ∫ ω, (q.eval (ampZIter f (W n ω) l i)) ^ (2 * m) ∂(P n) ≤ M := by
  obtain ⟨Bq, hBq, d, _, hbd⟩ := (Polynomial.isPseudoLipschitz q).exists_bound
  obtain ⟨Mz, _, hbd_z⟩ := exists_integral_ampZIter_even_pow_le hC ht hW f l (d * m)
  let Cq : ℝ := (2 * Bq) ^ (2 * m)
  refine ⟨Cq * (1 + Mz) + 1, by positivity, fun n hn i ↦ ?_⟩
  have hWn := (isSKMatrixSeq_def t S P W).mp hW n hn
  have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
  obtain ⟨hz_int, hz_le⟩ := hbd_z n hn i
  have hdom : Integrable (fun ω ↦ Cq * (1 + (ampZIter f (W n ω) l i) ^ (2 * (d * m)))) (P n) :=
    ((integrable_const 1).add hz_int).const_mul Cq
  have hpt : ∀ ω, (q.eval (ampZIter f (W n ω) l i)) ^ (2 * m) ≤
      Cq * (1 + (ampZIter f (W n ω) l i) ^ (2 * (d * m))) := fun ω ↦ by
    let x := ampZIter f (W n ω) l i
    have hmax : |q.eval x| ≤ 2 * Bq * max 1 (|x| ^ d) := (hbd x).trans (by
      nlinarith [hBq, le_max_left (1 : ℝ) (|x| ^ d), le_max_right (1 : ℝ) (|x| ^ d)])
    have hpow : (q.eval x) ^ (2 * m) ≤ Cq * (max 1 (|x| ^ d)) ^ (2 * m) := by
      rw [show (q.eval x) ^ (2 * m) = |q.eval x| ^ (2 * m) by rw [pow_mul, ← sq_abs, ← pow_mul],
        ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hmax (2 * m)
    refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total (|x| ^ d) 1 with hle | hle
    · rw [max_eq_left hle, one_pow, pow_mul]; linarith [pow_nonneg (sq_nonneg x) (d * m)]
    · rw [max_eq_right hle, ← pow_mul, show d * (2 * m) = 2 * (d * m) by ring,
        pow_mul, sq_abs, ← pow_mul]
      linarith
  have hm : Integrable (fun ω ↦ (q.eval (ampZIter f (W n ω) l i)) ^ (2 * m)) (P n) :=
    hdom.mono' ((((q.continuous.measurable.comp (measurable_ampZIter f l i)).pow_const
      (2 * m)).comp_aemeasurable hWn.aemeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg _)]
        exact hpt ω)
  refine ⟨hm, (integral_mono hm hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const 1) hz_int, integral_const,
    probReal_univ, one_smul]
  nlinarith [show 0 ≤ Cq by positivity]

/-! ### Uniform $L^b$ proximity of `ampZIter l r` and `cxIter l {i} r` ($r \neq i$) -/

/-- Uniform $L^b$ convergence of $z^l_r - \check{x}^l_{(\{i\}), r}$ across all spin pairs
$(i, r)$ with $r \neq i$ for any $b > 0$. -/
theorem tendsto_sup_ampZIter_sub_cxIter_rpow
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {W : ∀ n, Ω n → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrixSeq t S P W) (f : Polynomial ℝ) (l : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ ⨆ (i : Fin n) (r : {r : Fin n // r ≠ i}),
      ∫ ω, |ampZIter f (W n ω) l r.1 - cxIter f (W n ω) l {i} r.1| ^ b ∂(P n))
      atTop (𝓝 0) := by
  have hK := hC.satisfiesAssK
  have hW' := (isSKMatrixSeq_def t S P W).mp hW
  let ι : ℕ → Type _ := fun n ↦ Σ i : Fin n, {r : Fin n // r ≠ i}
  let Z : ∀ n, ι n → Ω n → ℝ := fun n α ω ↦
    ampZIter f (W n ω) l α.2.1 - cxIter f (W n ω) l {α.1} α.2.1
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (P n) :=
    (eventually_gt_atTop 0).mono fun n hn ↦ (hW' n hn).isProbabilityMeasure
  have hmeas : ∀ᶠ n in atTop, ∀ α : ι n, AEStronglyMeasurable (Z n α) (P n) :=
    (eventually_gt_atTop 0).mono fun n hn α ↦
      (((measurable_ampZIter f l α.2.1).sub
        (measurable_cxIter f l {α.1} α.2.1)).comp_aemeasurable
          (hW' n hn).aemeasurable).aestronglyMeasurable
  have hmom : ∀ m : ℕ, ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ α : ι n,
      Integrable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) ∧
        ∫ ω, (Z n α ω) ^ (2 * m) ∂(P n) ≤ M := fun m ↦ by
    obtain ⟨Mz, _, hbd_z⟩ := exists_integral_ampZIter_even_pow_le hC ht hW f l m
    obtain ⟨Mx, _, hbd_x⟩ := exists_integral_cxIter_even_pow_le hK ht f l m
    refine ⟨2 ^ (2 * m) * (Mz + Mx) + 1, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn α
    have hWn := hW' n hn
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    obtain ⟨hz_int, hz_le⟩ := hbd_z n hn α.2.1
    obtain ⟨hx_int, hx_le⟩ := hbd_x n hn (P n) (W n) hWn {α.1} α.2.1
    have hdom : Integrable (fun ω ↦ 2 ^ (2 * m) * ((ampZIter f (W n ω) l α.2.1) ^ (2 * m) +
        (cxIter f (W n ω) l {α.1} α.2.1) ^ (2 * m))) (P n) :=
      (hz_int.add hx_int).const_mul _
    have hpt : ∀ ω, (Z n α ω) ^ (2 * m) ≤ 2 ^ (2 * m) *
        ((ampZIter f (W n ω) l α.2.1) ^ (2 * m) +
          (cxIter f (W n ω) l {α.1} α.2.1) ^ (2 * m)) := fun ω ↦ by
      have hpow_abs : ∀ z : ℝ, |z| ^ (2 * m) = z ^ (2 * m) := fun z ↦ by
        rw [pow_mul, sq_abs, ← pow_mul]
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub (ampZIter f (W n ω) l α.2.1) (cxIter f (W n ω) l {α.1} α.2.1)) (2 * m)
      have h2 := two_pow_sum_le (abs_nonneg (ampZIter f (W n ω) l α.2.1))
        (abs_nonneg (cxIter f (W n ω) l {α.1} α.2.1)) (2 * m)
      simpa only [Z, hpow_abs] using h1.trans h2
    have hZm : AEStronglyMeasurable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) :=
      ((((measurable_ampZIter f l α.2.1).sub
        (measurable_cxIter f l {α.1} α.2.1)).pow_const (2 * m)).comp_aemeasurable
          hWn.aemeasurable).aestronglyMeasurable
    have hint_Z : Integrable (fun ω ↦ (Z n α ω) ^ (2 * m)) (P n) :=
      hdom.mono' hZm (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ((even_two_mul m).pow_nonneg _)]
        exact hpt ω)
    refine ⟨hint_Z, (integral_mono hint_Z hdom hpt).trans ?_⟩
    rw [integral_const_mul, integral_add hz_int hx_int]
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (2 * m)]
  have hsq : Tendsto (fun n ↦ ⨆ α : ι n, ∫ ω, (Z n α ω) ^ 2 ∂(P n)) atTop (𝓝 0) := by
    obtain ⟨⟨C₁, _, hbd₁⟩, ⟨C₂, _, hbd₂⟩⟩ := prop_indep_amp hC ht hW f l 1 le_rfl
    have hrem := tendsto_sup_cxIter_remove_sq hK ht hW f l
    have hK_inv : Tendsto (fun n ↦ (K n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hK.isSparsityScale.tendsto_atTop
    have hlim_rhs : Tendsto (fun n ↦ 9 * (C₂ * (K n)⁻¹ + C₁ * (K n)⁻¹ +
        ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B})
          (r : {r : Fin n // r ∉ insert i.1 B}),
          ∫ ω, (cxIter f (W n ω) l B r.1 -
            cxIter f (W n ω) l (insert i.1 B) r.1) ^ 2 ∂(P n))) atTop (𝓝 0) := by
      have h1 := ((hK_inv.const_mul C₂).add (hK_inv.const_mul C₁)).add hrem
      simpa only [add_zero, mul_zero] using h1.const_mul 9
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun n ↦
        iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hWn := hW' n hn
    have : IsProbabilityMeasure (P n) := hWn.isProbabilityMeasure
    have hKpos := hC.isSparsityScale.pos hn
    have hrem_nn : 0 ≤ ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B})
        (r : {r : Fin n // r ∉ insert i.1 B}),
        ∫ ω, (cxIter f (W n ω) l B r.1 -
          cxIter f (W n ω) l (insert i.1 B) r.1) ^ 2 ∂(P n) :=
      iSup_nonneg_of_finite fun _ ↦ iSup_nonneg_of_finite fun _ ↦
        iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    refine Real.iSup_le (fun α ↦ ?_) (by positivity)
    obtain ⟨h1_int, h1_le⟩ := hbd₁ n hn α.2.1
    obtain ⟨h2_int, h2_le⟩ := hbd₂ n hn α.2.1
    obtain ⟨Mx, _, hMx⟩ := exists_integral_cxIter_even_pow_le hK ht f l 1
    obtain ⟨ha_int, _⟩ := hMx n hn (P n) (W n) hWn ∅ α.2.1
    obtain ⟨hb_int, _⟩ := hMx n hn (P n) (W n) hWn {α.1} α.2.1
    have h3_int : Integrable (fun ω ↦
        (cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1) ^ 2) (P n) := by
      have hdom3 := (ha_int.add hb_int).const_mul 2
      have hm3 : AEStronglyMeasurable (fun ω ↦
          (cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1) ^ 2) (P n) :=
        ((((measurable_cxIter f l ∅ α.2.1).sub
          (measurable_cxIter f l {α.1} α.2.1)).pow_const 2).comp_aemeasurable
            hWn.aemeasurable).aestronglyMeasurable
      exact hdom3.mono' hm3 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsq2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * (a ^ (2 * 1) + b ^ (2 * 1)) := fun a b ↦ by
          rw [mul_one]; nlinarith [sq_nonneg (a + b)]
        exact hsq2 _ _)
    have h1_int' : Integrable (fun ω ↦
        (cxIter f (W n ω) l ∅ α.2.1 - czIter f (W n ω) l α.2.1) ^ 2) (P n) := by
      simpa only [mul_one] using h1_int
    have h2_int' : Integrable (fun ω ↦
        (czIter f (W n ω) l α.2.1 - ampZIter f (W n ω) l α.2.1) ^ 2) (P n) := by
      simpa only [mul_one] using h2_int
    have hZ_sum_int : Integrable (fun ω ↦
        (czIter f (W n ω) l α.2.1 - ampZIter f (W n ω) l α.2.1) ^ 2 +
          (cxIter f (W n ω) l ∅ α.2.1 - czIter f (W n ω) l α.2.1) ^ 2 +
          (cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1) ^ 2) (P n) :=
      (h2_int'.fun_add h1_int').fun_add h3_int
    have hpt : ∀ ω, (Z n α ω) ^ 2 ≤ 9 *
        (((czIter f (W n ω) l α.2.1 - ampZIter f (W n ω) l α.2.1) ^ 2 +
          (cxIter f (W n ω) l ∅ α.2.1 - czIter f (W n ω) l α.2.1) ^ 2) +
          (cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1) ^ 2) := fun ω ↦ by
      let u := -(czIter f (W n ω) l α.2.1 - ampZIter f (W n ω) l α.2.1)
      let v := -(cxIter f (W n ω) l ∅ α.2.1 - czIter f (W n ω) l α.2.1)
      let w := cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1
      have htri : |Z n α ω| ≤ |u| + |v| + |w| := by
        have hZ : Z n α ω = u + v + w := by dsimp [Z, u, v, w]; ring
        rw [hZ]; linarith [abs_add_le u v, abs_add_le (u + v) w]
      have hpow := (sq_abs (Z n α ω)).symm ▸
        (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans
          (add_three_pow_le (abs_nonneg u) (abs_nonneg v) (abs_nonneg w) 2)
      have hu2 : |u| ^ 2 = (czIter f (W n ω) l α.2.1 - ampZIter f (W n ω) l α.2.1) ^ 2 := by
        dsimp [u]; rw [sq_abs]; ring
      have hv2 : |v| ^ 2 = (cxIter f (W n ω) l ∅ α.2.1 - czIter f (W n ω) l α.2.1) ^ 2 := by
        dsimp [v]; rw [sq_abs]; ring
      have hw2 : |w| ^ 2 = (cxIter f (W n ω) l ∅ α.2.1 - cxIter f (W n ω) l {α.1} α.2.1) ^ 2 := by
        dsimp [w]; rw [sq_abs]
      simpa only [hu2, hv2, hw2, show (3 : ℝ) ^ 2 = 9 by norm_num] using hpow
    have hZm2 : Integrable (fun ω ↦ (Z n α ω) ^ 2) (P n) :=
      (hZ_sum_int.const_mul 9).mono'
        ((((measurable_ampZIter f l α.2.1).sub
          (measurable_cxIter f l {α.1} α.2.1)).pow_const 2).comp_aemeasurable
            hWn.aemeasurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
    have hr_not : α.2.1 ∉ insert α.1 (∅ : Finset (Fin n)) := by simp [α.2.2]
    have hrem_le : ∫ ω, (cxIter f (W n ω) l ∅ α.2.1 -
        cxIter f (W n ω) l {α.1} α.2.1) ^ 2 ∂(P n) ≤
        ⨆ (B : Finset (Fin n)) (i : {i : Fin n // i ∉ B})
          (r : {r : Fin n // r ∉ insert i.1 B}),
          ∫ ω, (cxIter f (W n ω) l B r.1 -
            cxIter f (W n ω) l (insert i.1 B) r.1) ^ 2 ∂(P n) := by
      have hsub1 : ∫ ω, (cxIter f (W n ω) l ∅ α.2.1 -
          cxIter f (W n ω) l (insert α.1 ∅) α.2.1) ^ 2 ∂(P n) ≤
          ⨆ (r : {r : Fin n // r ∉ insert α.1 (∅ : Finset (Fin n))}),
            ∫ ω, (cxIter f (W n ω) l ∅ r.1 -
              cxIter f (W n ω) l (insert α.1 ∅) r.1) ^ 2 ∂(P n) :=
        le_ciSup (f := fun r : {r : Fin n // r ∉ insert α.1 (∅ : Finset (Fin n))} ↦
          ∫ ω, (cxIter f (W n ω) l ∅ r.1 -
            cxIter f (W n ω) l (insert α.1 ∅) r.1) ^ 2 ∂(P n))
          (Set.toFinite _).bddAbove (⟨α.2.1, hr_not⟩ :
            {r : Fin n // r ∉ insert α.1 (∅ : Finset (Fin n))})
      have hsub2 := hsub1.trans (le_ciSup
        (f := fun i' : {i' : Fin n // i' ∉ (∅ : Finset (Fin n))} ↦
          ⨆ r : {r : Fin n // r ∉ insert i'.1 (∅ : Finset (Fin n))},
            ∫ ω, (cxIter f (W n ω) l ∅ r.1 -
              cxIter f (W n ω) l (insert i'.1 ∅) r.1) ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove (⟨α.1, Finset.notMem_empty α.1⟩ :
          {i' : Fin n // i' ∉ (∅ : Finset (Fin n))}))
      have hsub3 := hsub2.trans (le_ciSup (f := fun B' : Finset (Fin n) ↦
        ⨆ (i' : {i' : Fin n // i' ∉ B'}) (r : {r : Fin n // r ∉ insert i'.1 B'}),
          ∫ ω, (cxIter f (W n ω) l B' r.1 -
            cxIter f (W n ω) l (insert i'.1 B') r.1) ^ 2 ∂(P n))
        (Set.toFinite _).bddAbove ∅)
      have hins : insert α.1 (∅ : Finset (Fin n)) = {α.1} := Finset.ext fun _ ↦ by simp
      rw [hins] at hsub3
      exact hsub3
    refine (integral_mono hZm2 (hZ_sum_int.const_mul 9) hpt).trans ?_
    rw [integral_const_mul, integral_add (h2_int'.fun_add h1_int') h3_int,
      integral_add h2_int' h1_int']
    have h2_le' : ∫ ω, (czIter f (W n ω) l α.2.1 -
        ampZIter f (W n ω) l α.2.1) ^ 2 ∂(P n) ≤ C₂ * (K n)⁻¹ := by
      simpa only [mul_one, div_eq_mul_inv] using h2_le
    have h1_le' : ∫ ω, (cxIter f (W n ω) l ∅ α.2.1 -
        czIter f (W n ω) l α.2.1) ^ 2 ∂(P n) ≤ C₁ * (K n)⁻¹ := by
      simpa only [mul_one, div_eq_mul_inv] using h1_le
    linarith
  have hev := tendsto_iSup_integral_abs_rpow_of_sq hprob hmeas hmom hsq hb
  refine hev.congr fun n ↦ le_antisymm ?_ ?_
  · refine Real.iSup_le (fun ⟨i, r⟩ ↦ ?_) (iSup_nonneg_of_finite fun _ ↦
      iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    exact (le_ciSup (Set.toFinite _).bddAbove r).trans
      (le_ciSup (f := fun i' : Fin n ↦ ⨆ r' : {r' : Fin n // r' ≠ i'},
        ∫ ω, |ampZIter f (W n ω) l r'.1 - cxIter f (W n ω) l {i'} r'.1| ^ b ∂(P n))
        (Set.toFinite _).bddAbove i)
  · refine Real.iSup_le (fun i ↦ Real.iSup_le (fun r ↦ ?_)
      (iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (iSup_nonneg_of_finite fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    exact le_ciSup (f := fun α : ι n ↦ ∫ ω, |Z n α ω| ^ b ∂(P n))
      (Set.toFinite _).bddAbove ⟨i, r⟩

/-! ### Term A: fourth-moment bound on `(W ⊙ W - t S) *ᵥ q(cxIter l {i})` -/

private lemma exists_unique_coord_of_not_paired {α : Type*} (a b c d : α)
    (h : ¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∨ (b ≠ a ∧ b ≠ c ∧ b ≠ d) ∨
    (c ≠ a ∧ c ≠ b ∧ c ≠ d) ∨ (d ≠ a ∧ d ≠ b ∧ d ≠ c) := by
  by_cases hab : a = b
  · by_cases hcd : c = d
    · exact absurd (Or.inl ⟨hab, hcd⟩) h
    · by_cases hca : c = a
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [← hca]; exact Ne.symm hcd,
          by rw [← hab, ← hca]; exact Ne.symm hcd, Ne.symm hcd⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hca, by rw [← hab]; exact hca, hcd⟩))
  · by_cases hac : a = c
    · by_cases hbd : b = d
      · exact absurd (Or.inr (Or.inl ⟨hac, hbd⟩)) h
      · exact Or.inr (Or.inl ⟨Ne.symm hab, by rw [← hac]; exact Ne.symm hab, hbd⟩)
    · by_cases had : a = d
      · by_cases hbc : b = c
        · exact absurd (Or.inr (Or.inr ⟨had, hbc⟩)) h
        · exact Or.inr (Or.inl ⟨Ne.symm hab, hbc, by rw [← had]; exact Ne.symm hab⟩)
      · exact Or.inl ⟨hab, hac, had⟩

private lemma integral_indep_mul_three_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : α → Ω → ℝ}
    (hind : iIndepFun Z μ) (hm : ∀ r, Measurable (Z r))
    (hzero : ∀ r, ∫ ω, Z r ω ∂μ = 0)
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, Z a ω * (Z b ω * Z c ω * Z d ω) ∂μ = 0 := by
  classical
  let S₁ : Finset α := {a}
  let S₂ : Finset α := {b, c, d}
  have hdisj : Disjoint S₁ S₂ := by
    simp [S₁, S₂, hab, hac, had]
  have hind_fin := hind.indepFun_finset S₁ S₂ hdisj hm
  let φ₁ : (S₁ → ℝ) → ℝ := fun w ↦ w ⟨a, Finset.mem_singleton_self _⟩
  let φ₂ : (S₂ → ℝ) → ℝ := fun w ↦
    w ⟨b, by simp [S₂]⟩ * w ⟨c, by simp [S₂]⟩ * w ⟨d, by simp [S₂]⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := by dsimp [φ₂]; fun_prop
  have hind_prod : IndepFun (Z a) (fun ω ↦ Z b ω * Z c ω * Z d ω) μ := by
    simpa [φ₁, φ₂, S₁, S₂, Function.comp_def] using hind_fin.comp hφ₁ hφ₂
  have heq := hind_prod.integral_fun_mul_eq_mul_integral
    (hm a).aestronglyMeasurable (((hm b).mul (hm c)).mul (hm d)).aestronglyMeasurable
  rw [heq, hzero a, zero_mul]

private lemma sum_union_three_le_of_nonneg {β : Type*} [DecidableEq β]
    (G₁ G₂ G₃ : Finset β) {f : β → ℝ} (hf : ∀ x ∈ G₁ ∪ G₂ ∪ G₃, 0 ≤ f x) :
    ∑ x ∈ G₁ ∪ G₂ ∪ G₃, f x ≤ ∑ x ∈ G₁, f x + ∑ x ∈ G₂, f x + ∑ x ∈ G₃, f x := by
  have h1 : ∀ x ∈ G₁ ∪ G₂, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_union_left G₃ hx)
  have h12 : ∑ x ∈ G₁ ∪ G₂, f x ≤ ∑ x ∈ G₁, f x + ∑ x ∈ G₂, f x := by
    rw [← Finset.sum_sdiff (Finset.subset_union_left : G₁ ⊆ G₁ ∪ G₂)]
    have hsub : (G₁ ∪ G₂) \ G₁ ⊆ G₂ := fun x hx ↦ by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h | h
      · exact False.elim ((Finset.mem_sdiff.mp hx).2 h)
      · exact h
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
      h1 x (Finset.mem_union_right G₁ hx)
    linarith
  rw [← Finset.sum_sdiff (Finset.subset_union_left : G₁ ∪ G₂ ⊆ G₁ ∪ G₂ ∪ G₃)]
  have hsub : (G₁ ∪ G₂ ∪ G₃) \ (G₁ ∪ G₂) ⊆ G₃ := fun x hx ↦ by
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1 with h | h
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 h)
    · exact h
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦
    hf x (Finset.mem_union_right (G₁ ∪ G₂) hx)
  linarith

private lemma integral_sum_pow_four_le_of_iIndepFun
    {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} {Z : α → Ω → ℝ}
    (hind : iIndepFun Z μ) (hm : ∀ r : α, Measurable (Z r))
    (hint4 : ∀ r : α, Integrable (fun ω ↦ (Z r ω) ^ 4) μ)
    (hzero : ∀ r : α, ∫ ω, Z r ω ∂μ = 0) :
    ∫ ω, (∑ r : α, Z r ω) ^ 4 ∂μ ≤ 3 * (∑ r : α, Real.sqrt (∫ ω, (Z r ω) ^ 4 ∂μ)) ^ 2 := by
  classical
  let T := α × α × α × α
  let term : T → Ω → ℝ := fun t ω ↦ Z t.1 ω * Z t.2.1 ω * Z t.2.2.1 ω * Z t.2.2.2 ω
  have hint_t : ∀ t : T, Integrable (term t) μ := fun t ↦ by
    have hdom : Integrable (fun ω ↦
        (Z t.1 ω) ^ 4 + (Z t.2.1 ω) ^ 4 + (Z t.2.2.1 ω) ^ 4 + (Z t.2.2.2 ω) ^ 4) μ :=
      (((hint4 t.1).add (hint4 t.2.1)).add (hint4 t.2.2.1)).add (hint4 t.2.2.2)
    exact hdom.mono' ((((hm t.1).mul (hm t.2.1)).mul (hm t.2.2.1)).mul
      (hm t.2.2.2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_four_le_pow_four _ _ _ _)
  have hexp : ∀ ω, (∑ r : α, Z r ω) ^ 4 = ∑ t : T, term t ω := fun ω ↦ by
    have h4 : (∑ r : α, Z r ω) ^ 4 =
        (∑ a : α, Z a ω) * ((∑ b : α, Z b ω) * ((∑ c : α, Z c ω) * (∑ d : α, Z d ω))) := by
      ring
    rw [h4, Finset.sum_mul]
    simp only [T, Fintype.sum_prod_type, term]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [hexp]
  rw [(integrable_sum_and_integral Finset.univ fun t _ ↦ hint_t t).2]
  let G₁ : Finset T := Finset.univ.filter fun t ↦ t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2
  let G₂ : Finset T := Finset.univ.filter fun t ↦ t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2
  let G₃ : Finset T := Finset.univ.filter fun t ↦ t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1
  let Good : Finset T := G₁ ∪ G₂ ∪ G₃
  have hbad : ∀ t : T, t ∉ Good → ∫ ω, term t ω ∂μ = 0 := fun t ht ↦ by
    have hnp : ¬ ((t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨
        (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1)) := by
      simpa [Good, G₁, G₂, G₃] using ht
    rcases exists_unique_coord_of_not_paired t.1 t.2.1 t.2.2.1 t.2.2.2 hnp with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simpa only [term, mul_assoc] using integral_indep_mul_three_eq_zero hind hm hzero h1 h2 h3
    · have heq : term t = fun ω ↦ Z t.2.1 ω * (Z t.1 ω * Z t.2.2.1 ω * Z t.2.2.2 ω) :=
        funext fun ω ↦ by dsimp [term]; ring
      rw [heq]; exact integral_indep_mul_three_eq_zero hind hm hzero h1 h2 h3
    · have heq : term t = fun ω ↦ Z t.2.2.1 ω * (Z t.1 ω * Z t.2.1 ω * Z t.2.2.2 ω) :=
        funext fun ω ↦ by dsimp [term]; ring
      rw [heq]; exact integral_indep_mul_three_eq_zero hind hm hzero h1 h2 h3
    · have heq : term t = fun ω ↦ Z t.2.2.2 ω * (Z t.1 ω * Z t.2.1 ω * Z t.2.2.1 ω) :=
        funext fun ω ↦ by dsimp [term]; ring
      rw [heq]; exact integral_indep_mul_three_eq_zero hind hm hzero h1 h2 h3
  rw [← Finset.sum_subset (Finset.subset_univ Good) fun t _ ht ↦ hbad t ht]
  have hgood_nn : ∀ t ∈ Good, 0 ≤ ∫ ω, term t ω ∂μ := fun t ht ↦ by
    refine integral_nonneg fun ω ↦ ?_
    simp only [Good, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at ht
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> dsimp [term]
    · have : Z t.1 ω * Z t.2.1 ω * Z t.2.2.1 ω * Z t.2.2.2 ω =
          (Z t.2.1 ω * Z t.2.2.2 ω) ^ 2 := by rw [h1, h2]; ring
      rw [this]; exact sq_nonneg _
    · have : Z t.1 ω * Z t.2.1 ω * Z t.2.2.1 ω * Z t.2.2.2 ω =
          (Z t.2.2.1 ω * Z t.2.2.2 ω) ^ 2 := by rw [h1, h2]; ring
      rw [this]; exact sq_nonneg _
    · have : Z t.1 ω * Z t.2.1 ω * Z t.2.2.1 ω * Z t.2.2.2 ω =
          (Z t.2.2.2 ω * Z t.2.2.1 ω) ^ 2 := by rw [h1, h2]; ring
      rw [this]; exact sq_nonneg _
  have hsum_pair : ∀ (a b : α), ∫ ω, (Z a ω) ^ 2 * (Z b ω) ^ 2 ∂μ ≤
      Real.sqrt (∫ ω, (Z a ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Z b ω) ^ 4 ∂μ) := fun a b ↦ by
    obtain ⟨_, hcs⟩ := integrable_and_abs_integral_mul_le
      ((hm a).pow_const 2).aestronglyMeasurable ((hm b).pow_const 2).aestronglyMeasurable
      (by simpa [← pow_mul] using hint4 a) (by simpa [← pow_mul] using hint4 b)
    have h4a : (fun ω ↦ ((Z a ω) ^ 2) ^ 2) = fun ω ↦ (Z a ω) ^ 4 := funext fun ω ↦ by ring
    have h4b : (fun ω ↦ ((Z b ω) ^ 2) ^ 2) = fun ω ↦ (Z b ω) ^ 4 := funext fun ω ↦ by ring
    rw [h4a, h4b] at hcs
    exact (le_abs_self _).trans hcs
  let P_sum : ℝ := ∑ r : α, ∑ s : α, ∫ ω, (Z r ω) ^ 2 * (Z s ω) ^ 2 ∂μ
  have hP_prod : P_sum = ∑ p : α × α, ∫ ω, (Z p.1 ω) ^ 2 * (Z p.2 ω) ^ 2 ∂μ :=
    (Fintype.sum_prod_type (fun p : α × α ↦ ∫ ω, (Z p.1 ω) ^ 2 * (Z p.2 ω) ^ 2 ∂μ)).symm
  have hG1 : ∑ t ∈ G₁, ∫ ω, term t ω ∂μ = P_sum := by
    have hbij : ∑ p ∈ (Finset.univ : Finset (α × α)),
        ∫ ω, (Z p.1 ω) ^ 2 * (Z p.2 ω) ^ 2 ∂μ = ∑ t ∈ G₁, ∫ ω, term t ω ∂μ :=
      Finset.sum_bij (fun p _ ↦ (p.1, p.1, p.2, p.2))
        (fun p _ ↦ by simp [G₁])
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z : T ↦ z.1) h)
          (congrArg (fun z : T ↦ z.2.2.1) h))
        (fun t ht ↦ by
          simp only [G₁, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨(t.1, t.2.2.1), Finset.mem_univ _, ?_⟩
          rcases t with ⟨a, b, c, d⟩; dsimp only at ht ⊢; rw [← ht.1, ← ht.2])
        (fun p _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [term]; ring))
    exact hbij.symm.trans hP_prod.symm
  have hG2 : ∑ t ∈ G₂, ∫ ω, term t ω ∂μ = P_sum := by
    have hbij : ∑ p ∈ (Finset.univ : Finset (α × α)),
        ∫ ω, (Z p.1 ω) ^ 2 * (Z p.2 ω) ^ 2 ∂μ = ∑ t ∈ G₂, ∫ ω, term t ω ∂μ :=
      Finset.sum_bij (fun p _ ↦ (p.1, p.2, p.1, p.2))
        (fun p _ ↦ by simp [G₂])
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z : T ↦ z.1) h)
          (congrArg (fun z : T ↦ z.2.1) h))
        (fun t ht ↦ by
          simp only [G₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨(t.1, t.2.1), Finset.mem_univ _, ?_⟩
          rcases t with ⟨a, b, c, d⟩; dsimp only at ht ⊢; rw [← ht.1, ← ht.2])
        (fun p _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [term]; ring))
    exact hbij.symm.trans hP_prod.symm
  have hG3 : ∑ t ∈ G₃, ∫ ω, term t ω ∂μ = P_sum := by
    have hbij : ∑ p ∈ (Finset.univ : Finset (α × α)),
        ∫ ω, (Z p.1 ω) ^ 2 * (Z p.2 ω) ^ 2 ∂μ = ∑ t ∈ G₃, ∫ ω, term t ω ∂μ :=
      Finset.sum_bij (fun p _ ↦ (p.1, p.2, p.2, p.1))
        (fun p _ ↦ by simp [G₃])
        (fun _ _ _ _ h ↦ Prod.ext (congrArg (fun z : T ↦ z.1) h)
          (congrArg (fun z : T ↦ z.2.1) h))
        (fun t ht ↦ by
          simp only [G₃, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨(t.1, t.2.1), Finset.mem_univ _, ?_⟩
          rcases t with ⟨a, b, c, d⟩; dsimp only at ht ⊢; rw [← ht.1, ← ht.2])
        (fun p _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [term]; ring))
    exact hbij.symm.trans hP_prod.symm
  have hP_le : P_sum ≤ (∑ r : α, Real.sqrt (∫ ω, (Z r ω) ^ 4 ∂μ)) ^ 2 := by
    calc P_sum ≤ ∑ r : α, ∑ s : α,
            Real.sqrt (∫ ω, (Z r ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (Z s ω) ^ 4 ∂μ) :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hsum_pair r s
      _ = (∑ r : α, Real.sqrt (∫ ω, (Z r ω) ^ 4 ∂μ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
  calc ∑ t ∈ Good, ∫ ω, term t ω ∂μ
      ≤ ∑ t ∈ G₁, ∫ ω, term t ω ∂μ + ∑ t ∈ G₂, ∫ ω, term t ω ∂μ +
          ∑ t ∈ G₃, ∫ ω, term t ω ∂μ := sum_union_three_le_of_nonneg G₁ G₂ G₃ hgood_nn
    _ = 3 * P_sum := by rw [hG1, hG2, hG3]; ring
    _ ≤ 3 * (∑ r : α, Real.sqrt (∫ ω, (Z r ω) ^ 4 ∂μ)) ^ 2 := by gcongr

private def upperTriPair {n : ℕ} {a b : Fin n} (hab : a ≠ b) : UpperTriIdx n :=
  if hlt : a < b then ⟨(a, b), hlt⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hlt) hab.symm⟩

private lemma canonicalSKMatrix_apply_upperTriPair {n : ℕ} (t : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hSymm : S.IsSymm)
    (g : UpperTriIdx n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    canonicalSKMatrix t S g a b = Real.sqrt (t * S a b) * g (upperTriPair hab) := by
  unfold upperTriPair; split_ifs with hlt
  · exact canonicalSKMatrix_apply_of_lt t S g hlt
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    rw [canonicalSKMatrix_apply_of_gt t S g hgt, hSymm.apply b a]

private lemma upperTriPair_inj_right {n : ℕ} {i r₁ r₂ : Fin n}
    (h₁ : i ≠ r₁) (h₂ : i ≠ r₂) (heq : upperTriPair h₁ = upperTriPair h₂) : r₁ = r₂ := by
  have hval : (upperTriPair h₁).1 = (upperTriPair h₂).1 := congrArg Subtype.val heq
  unfold upperTriPair at hval; split_ifs at hval with hlt₁ hlt₂ hlt₂
  · exact (Prod.mk.inj hval).2
  · exact False.elim (h₂ (Prod.mk.inj hval).1)
  · exact False.elim (h₁ (Prod.mk.inj hval).1.symm)
  · exact (Prod.mk.inj hval).1

private abbrev touchesIdx {n : ℕ} (i : Fin n) (p : UpperTriIdx n) : Prop :=
  p.1.1 = i ∨ p.1.2 = i

private lemma touchesIdx_upperTriPair {n : ℕ} {i r : Fin n} (hir : i ≠ r) :
    touchesIdx i (upperTriPair hir) := by
  unfold touchesIdx upperTriPair; split_ifs <;> simp

private lemma canonicalSKMatrix_congr_not_touchesIdx {n : ℕ} (t : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} {g₁ g₂ : UpperTriIdx n → ℝ}
    (hg : ∀ p : UpperTriIdx n, ¬ touchesIdx i p → g₁ p = g₂ p)
    {a b : Fin n} (ha : a ≠ i) (hb : b ≠ i) :
    canonicalSKMatrix t S g₁ a b = canonicalSKMatrix t S g₂ a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · simp only [canonicalSKMatrix_apply_of_lt t S _ hlt]; rw [hg ⟨(a, b), hlt⟩ (by simp [ha, hb])]
  · simp
  · simp only [canonicalSKMatrix_apply_of_gt t S _ hgt]; rw [hg ⟨(b, a), hgt⟩ (by simp [ha, hb])]

private noncomputable abbrev splitIdxEquiv {n : ℕ} (i : Fin n) :
    (UpperTriIdx n → ℝ) ≃ᵐ
      ({p : UpperTriIdx n // touchesIdx i p} → ℝ) ×
        ({p : UpperTriIdx n // ¬ touchesIdx i p} → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UpperTriIdx n ↦ ℝ) (touchesIdx i)

private lemma measurable_matrix_apply_ho {n : ℕ} (i j : Fin n) :
    Measurable (fun W : Matrix (Fin n) (Fin n) ℝ ↦ W i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma integrable_hadamard_sub_entry_pow {n : ℕ} {t : ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSKMatrix t S P W) (i r : Fin n) (m : ℕ) :
    Integrable (fun ω ↦ ((W ω i r) ^ 2 - t * S i r) ^ (2 * m)) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let ψ : ℝ → ℝ := fun x ↦ (x ^ 2 - t * S i r) ^ (2 * m)
  have hlaw := hW.hasLaw_entry i r
  refine hlaw.integrable_fun_comp (f := ψ) ?_
  have hdom : Integrable (fun x : ℝ ↦ 2 ^ (2 * m) * ((x ^ 2) ^ (2 * m) + |t * S i r| ^ (2 * m)))
      (gaussianReal 0 (t * S i r).toNNReal) := by
    have h4m : Integrable (fun x : ℝ ↦ |x| ^ (4 * m)) (gaussianReal 0 (t * S i r).toNNReal) :=
      integrable_abs_pow_gaussianReal 0 _ (4 * m)
    rw [show 4 * m = 2 * (2 * m) by ring] at h4m
    have h4m' : Integrable (fun x : ℝ ↦ (x ^ 2) ^ (2 * m))
        (gaussianReal 0 (t * S i r).toNNReal) :=
      h4m.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [← sq_abs x, ← pow_mul])
    exact (h4m'.add (integrable_const _)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [ψ]
  have h2 : (x ^ 2 - t * S i r) ^ (2 * m) = |x ^ 2 - t * S i r| ^ (2 * m) := by
    rw [pow_mul, ← sq_abs (x ^ 2 - t * S i r), ← pow_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg (by rw [h2]; exact pow_nonneg (abs_nonneg _) _), h2]
  have h1 : |x ^ 2 - t * S i r| ≤ x ^ 2 + |t * S i r| :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg x)])
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 (2 * m)).trans
    (two_pow_sum_le (sq_nonneg x) (abs_nonneg _) (2 * m))

/-- Fourth-moment Hadamard-residual bound on the leave-one-out cavity iterates
$\check{x}^l_{(\{i\}), r}$: there exists $C > 0$ depending only on $(t, \boldsymbol{C}_s,
\boldsymbol{C}_{\mathrm{row}}, f, q, l)$ such that
$\mathbb{E}[(\sum_{r \neq i} (W_{ir}^2 - t S_{ir}) q(\check{x}^l_{(\{i\}), r}))^4] \le
C / K_n^2$. -/
theorem hadamard_diag_cavity_fourth_le
    {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs Ccard t : ℝ}
    (hC : SatisfiesAssCard S K Cs Ccard) (ht : 0 ≤ t) (f q : Polynomial ℝ) (l : ℕ) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ}, IsSKMatrix t (S n) P W → ∀ i : Fin n,
      Integrable (fun ω ↦ (∑ r ∈ Finset.univ.filter (· ≠ i),
        ((W ω i r) ^ 2 - t * S n i r) * q.eval (cxIter f (W ω) l {i} r)) ^ 4) P ∧
      ∫ ω, (∑ r ∈ Finset.univ.filter (· ≠ i),
        ((W ω i r) ^ 2 - t * S n i r) * q.eval (cxIter f (W ω) l {i} r)) ^ 4 ∂P ≤
          C * (K n)⁻¹ ^ 2 := by
  have hK := hC.satisfiesAssK
  obtain ⟨M₄, hM₄, hbd₄⟩ := exists_integral_pl_cxIter_le hK ht f
    ((Polynomial.isPseudoLipschitz q).pow 4) l
  obtain ⟨M₈, hM₈, hbd₈⟩ := exists_integral_pl_cxIter_le hK ht f
    ((Polynomial.isPseudoLipschitz q).pow 8) l
  let G₄ : ℝ := ∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂gaussianReal 0 1
  have hG₄_nn : 0 ≤ G₄ := integral_nonneg fun x ↦ by
    have : (x ^ 2 - 1) ^ 4 = ((x ^ 2 - 1) ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hcRow : 0 ≤ cRow S := hK.cRow_nonneg
  let C_A : ℝ := 3 * G₄ * (t * Cs) ^ 2 * (t * cRow S) ^ 2 * M₄ + 1
  refine ⟨C_A, by positivity, fun {n} hn {Ω} _ {P} {W} hW i ↦ ?_⟩
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hVP := hK.isVarianceProfile hn
  let R : Finset (Fin n) := Finset.univ.filter (· ≠ i)
  let c : Fin n → Matrix (Fin n) (Fin n) ℝ → ℝ := fun r M ↦ q.eval (cxIter f M l {i} r)
  let F : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
    (∑ r ∈ R, ((M i r) ^ 2 - t * S n i r) * c r M) ^ 4
  have hc_m : ∀ r : Fin n, Measurable (c r) := fun r ↦
    q.continuous.measurable.comp (measurable_cxIter f l {i} r)
  have hc_off : ∀ r W₁ W₂, (∀ a b, a ≠ i → b ≠ i → W₁ a b = W₂ a b) → c r W₁ = c r W₂ :=
    fun r _ _ hM ↦ congrArg q.eval (cxIter_congr_ne_of_mem f hM (Finset.mem_singleton_self i) l r)
  have hF_m : Measurable F :=
    (measurable_finset_sum_fun R fun r _ ↦
      (((measurable_matrix_apply_ho i r).pow_const 2).sub measurable_const).mul
        (hc_m r)).pow_const 4
  have hterm_int : ∀ r ∈ R, Integrable (fun ω ↦
      (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4) P := fun r _ ↦ by
    have hA8 := integrable_hadamard_sub_entry_pow hW i r 4
    have hB8 := (hbd₈ n hn P W hW {i} r).1
    have hdom : Integrable (fun ω ↦
        ((W ω i r) ^ 2 - t * S n i r) ^ (2 * 4) + |c r (W ω) ^ 8|) P := hA8.add hB8.abs
    have hm : AEStronglyMeasurable (fun ω ↦
        (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4) P :=
      ((((measurable_matrix_apply_ho i r).pow_const 2).sub measurable_const).mul
        (hc_m r) |>.pow_const 4 |>.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
    refine hdom.mono' hm (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have : (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 =
          ((((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _), mul_pow]
    have hB_eq : (c r (W ω) ^ 4) ^ 2 ≤ |c r (W ω) ^ 8| := by
      rw [← pow_mul]; exact le_abs_self _
    nlinarith [sq_nonneg (((W ω i r) ^ 2 - t * S n i r) ^ 4 - c r (W ω) ^ 4),
      show ((W ω i r) ^ 2 - t * S n i r) ^ (2 * 4) = (((W ω i r) ^ 2 - t * S n i r) ^ 4) ^ 2
        from by ring]
  have hF_int : Integrable (fun ω ↦ F (W ω)) P := by
    obtain ⟨hs_int, _⟩ := integrable_sum_and_integral R fun r hr ↦ (hterm_int r hr).const_mul
      ((R.card : ℝ) ^ 3)
    have hF_le : ∀ ω, F (W ω) ≤
        ∑ r ∈ R, (R.card : ℝ) ^ 3 * (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 := fun ω ↦ by
      have hw := weighted_sum_pow_succ_le R (w := fun _ ↦ (1 : ℝ))
        (u := fun r ↦ |((W ω i r) ^ 2 - t * S n i r) * c r (W ω)|)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ abs_nonneg _) 3
      simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hw
      have habs : F (W ω) ≤
          (∑ r ∈ R, |((W ω i r) ^ 2 - t * S n i r) * c r (W ω)|) ^ 4 := by
        dsimp [F]
        have h4 : (∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 =
            |∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 4 := by
          calc (∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4
              = ((∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 2) ^ 2 := by ring
            _ = (|∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 4 := by ring
        rw [h4]
        exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4
      refine habs.trans (hw.trans (le_of_eq ?_))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        have h4r : |((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 4 =
            (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 := by
          calc |((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 4
              = (|((W ω i r) ^ 2 - t * S n i r) * c r (W ω)| ^ 2) ^ 2 := by ring
            _ = ((((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 := by ring
        rw [h4r]
    exact hs_int.mono' ((hF_m.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          dsimp [F]
          have : (∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 4 =
              ((∑ r ∈ R, ((W ω i r) ^ 2 - t * S n i r) * c r (W ω)) ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _)]
        exact hF_le ω)
  refine ⟨hF_int, ?_⟩
  let G : Matrix (Fin n) (Fin n) ℝ → ℝ := fun M ↦
    3 * G₄ * (t * Cs * (K n)⁻¹) ^ 2 * (t * cRow S) * ∑ r ∈ R, (t * S n i r) * (c r M) ^ 4
  have hG_m : Measurable G := measurable_const.mul (measurable_finset_sum_fun R fun r _ ↦
    measurable_const.mul ((hc_m r).pow_const 4))
  have hG_int : Integrable (fun ω ↦ G (W ω)) P := by
    obtain ⟨hs_int, _⟩ := integrable_sum_and_integral R fun r _ ↦
      (hbd₄ n hn P W hW {i} r).1.abs.const_mul (t * S n i r)
    have hs' : Integrable (fun ω ↦ ∑ r ∈ R, (t * S n i r) * (c r (W ω)) ^ 4) P :=
      hs_int.congr (Filter.Eventually.of_forall fun ω ↦ Finset.sum_congr rfl fun r _ ↦ by
        congr 1; exact abs_of_nonneg (by
          have : c r (W ω) ^ 4 = (c r (W ω) ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _))
    exact hs'.const_mul _
  have hlaw := hW.hasLaw_canonical ht hVP
  have hF_can : Integrable (fun g ↦ F (canonicalSKMatrix t (S n) g))
      (stdUpperGaussianMeasure n) :=
    (hlaw.map_eq ▸ (integrable_map_measure hF_m.aestronglyMeasurable
      hlaw.aemeasurable).mpr hF_int).comp_measurable (measurable_canonicalSKMatrix t (S n))
  have hG_can : Integrable (fun g ↦ G (canonicalSKMatrix t (S n) g))
      (stdUpperGaussianMeasure n) :=
    (hlaw.map_eq ▸ (integrable_map_measure hG_m.aestronglyMeasurable
      hlaw.aemeasurable).mpr hG_int).comp_measurable (measurable_canonicalSKMatrix t (S n))
  have hFG_can : ∫ g, F (canonicalSKMatrix t (S n) g) ∂(stdUpperGaussianMeasure n) ≤
      ∫ g, G (canonicalSKMatrix t (S n) g) ∂(stdUpperGaussianMeasure n) := by
    let e := splitIdxEquiv i
    let μ_in : Measure ({p : UpperTriIdx n // touchesIdx i p} → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 1
    let μ_out : Measure ({p : UpperTriIdx n // ¬ touchesIdx i p} → ℝ) :=
      Measure.pi fun _ ↦ gaussianReal 0 1
    have hmp : MeasurePreserving e (stdUpperGaussianMeasure n) (μ_in.prod μ_out) := by
      rw [stdUpperGaussianMeasure_def]
      exact measurePreserving_piEquivPiSubtypeProd _ (touchesIdx i)
    have hmp_s := hmp.symm e
    let K₁ := fun z ↦ F (canonicalSKMatrix t (S n) (e.symm z))
    let K₂ := fun z ↦ G (canonicalSKMatrix t (S n) (e.symm z))
    have hK₁_int := hmp_s.integrable_comp_of_integrable hF_can
    have hK₂_int := hmp_s.integrable_comp_of_integrable hG_can
    rw [← (hmp_s.integral_comp e.symm.measurableEmbedding
          (fun g ↦ F (canonicalSKMatrix t (S n) g))),
      ← (hmp_s.integral_comp e.symm.measurableEmbedding
          (fun g ↦ G (canonicalSKMatrix t (S n) g))),
      integral_prod_symm K₁ hK₁_int, integral_prod_symm K₂ hK₂_int]
    refine integral_mono hK₁_int.integral_prod_right hK₂_int.integral_prod_right fun v ↦ ?_
    let W₀ := canonicalSKMatrix t (S n) (e.symm (0, v))
    have he_in : ∀ (u : {p // touchesIdx i p} → ℝ) (p : UpperTriIdx n) (hp : touchesIdx i p),
        e.symm (u, v) p = u ⟨p, hp⟩ := fun u p hp ↦ by
      change (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (u, v) p = u ⟨p, hp⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hp]
    have he_out : ∀ (u : {p // touchesIdx i p} → ℝ) (p : UpperTriIdx n),
        ¬ touchesIdx i p → e.symm (u, v) p = e.symm (0, v) p := fun u p hp ↦ by
      change (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (u, v) p =
        (Equiv.piEquivPiSubtypeProd (touchesIdx i) (fun _ ↦ ℝ)).symm (0, v) p
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hp]
    have hoff : ∀ u a b, a ≠ i → b ≠ i →
        canonicalSKMatrix t (S n) (e.symm (u, v)) a b = W₀ a b :=
      fun u a b ha hb ↦ canonicalSKMatrix_congr_not_touchesIdx t (S n) (he_out u) ha hb
    have hir : ∀ r : R, i ≠ r.1 := fun r h ↦ (Finset.mem_filter.mp r.2).2 h.symm
    let idx : R → {p // touchesIdx i p} :=
      fun r ↦ ⟨upperTriPair (hir r), touchesIdx_upperTriPair (hir r)⟩
    have hinj : Function.Injective idx := fun r₁ r₂ heq ↦
      Subtype.ext (upperTriPair_inj_right (hir r₁) (hir r₂) (Subtype.ext_iff.mp heq))
    let Z : R → ({p // touchesIdx i p} → ℝ) → ℝ :=
      fun r u ↦ (t * S n i r.1) * ((u (idx r)) ^ 2 - 1) * c r.1 W₀
    have hK₁_u : ∀ u, K₁ (u, v) = (∑ r : R, Z r u) ^ 4 := fun u ↦ by
      dsimp [K₁, F]; rw [← R.sum_attach]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hc_off r.1 _ _ (hoff u),
        canonicalSKMatrix_apply_upperTriPair t hVP.isSymm _ (hir r),
        he_in u (upperTriPair (hir r)) (touchesIdx_upperTriPair (hir r)),
        mul_pow, Real.sq_sqrt (mul_nonneg ht (hVP.nonneg i r.1))]
      dsimp [Z, idx]; ring
    have hK₂_u : (∫ u, K₂ (u, v) ∂μ_in) = G W₀ := by
      have hc : (fun u ↦ K₂ (u, v)) = fun _ ↦ G W₀ := funext fun u ↦ by
        dsimp [K₂, G]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [hc_off r _ _ (hoff u)]
      rw [hc, integral_const, probReal_univ, one_smul]
    have hind_Z : iIndepFun Z μ_in := by
      have hpi : iIndepFun (fun (p : {p // touchesIdx i p}) u ↦ u p) μ_in :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      exact (hpi.precomp hinj).comp
        (fun r x ↦ (t * S n i r.1) * (x ^ 2 - 1) * c r.1 W₀)
        (fun _ ↦ by fun_prop)
    have hm_Z : ∀ r : R, Measurable (Z r) := fun r ↦
      (measurable_const.mul (((measurable_pi_apply (idx r)).pow_const 2).sub
        measurable_const)).mul measurable_const
    have hint4_Z : ∀ r : R, Integrable (fun u ↦ (Z r u) ^ 4) μ_in := fun r ↦ by
      have hcoord : HasLaw (fun u : {p // touchesIdx i p} → ℝ ↦ u (idx r))
          (gaussianReal 0 1) μ_in :=
        (measurePreserving_eval (fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1)
          (idx r)).hasLaw
      have hmul : (fun u ↦ (Z r u) ^ 4) = fun u ↦
          ((t * S n i r.1 * c r.1 W₀) ^ 4) * ((u (idx r)) ^ 2 - 1) ^ 4 := funext fun u ↦ by
        dsimp [Z]; ring
      rw [hmul]
      exact (hcoord.integrable_fun_comp (integrable_sq_sub_one_pow_gaussianReal 4)).const_mul _
    have hzero_Z : ∀ r : R, ∫ u, Z r u ∂μ_in = 0 := fun r ↦ by
      have hcoord : HasLaw (fun u : {p // touchesIdx i p} → ℝ ↦ u (idx r))
          (gaussianReal 0 1) μ_in :=
        (measurePreserving_eval (fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1)
          (idx r)).hasLaw
      have hmul : (fun u ↦ Z r u) = fun u ↦ (t * S n i r.1 * c r.1 W₀) * ((u (idx r)) ^ 2 - 1) :=
        funext fun u ↦ by dsimp [Z]; ring
      have hcomp_m : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2 - 1) (gaussianReal 0 1) :=
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 - 1).measurable.aestronglyMeasurable
      have hcomp_eq : ∫ u, ((u (idx r)) ^ 2 - 1) ∂μ_in = ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 :=
        hcoord.integral_comp hcomp_m
      rw [hmul, integral_const_mul, hcomp_eq, integral_sq_sub_one_gaussianReal, mul_zero]
    have hbound_u := integral_sum_pow_four_le_of_iIndepFun hind_Z hm_Z hint4_Z hzero_Z
    have hZ4_val : ∀ r : R, Real.sqrt (∫ u, (Z r u) ^ 4 ∂μ_in) =
        Real.sqrt G₄ * ((t * S n i r.1) ^ 2 * (c r.1 W₀) ^ 2) := fun r ↦ by
      have hcoord : HasLaw (fun u : {p // touchesIdx i p} → ℝ ↦ u (idx r))
          (gaussianReal 0 1) μ_in :=
        (measurePreserving_eval (fun _ : {p // touchesIdx i p} ↦ gaussianReal 0 1)
          (idx r)).hasLaw
      have hmul : (fun u ↦ (Z r u) ^ 4) = fun u ↦
          ((t * S n i r.1) ^ 4 * (c r.1 W₀) ^ 4) * ((u (idx r)) ^ 2 - 1) ^ 4 := funext fun u ↦ by
        dsimp [Z]; ring
      have hcomp_m : AEStronglyMeasurable (fun x : ℝ ↦ (x ^ 2 - 1) ^ 4) (gaussianReal 0 1) :=
        (by fun_prop : Continuous fun x : ℝ ↦ (x ^ 2 - 1) ^ 4).measurable.aestronglyMeasurable
      have hcomp_eq : ∫ u, ((u (idx r)) ^ 2 - 1) ^ 4 ∂μ_in = G₄ := hcoord.integral_comp hcomp_m
      have hsq : ((t * S n i r.1) ^ 4 * (c r.1 W₀) ^ 4) * G₄ =
          ((t * S n i r.1) ^ 2 * (c r.1 W₀) ^ 2) ^ 2 * G₄ := by ring
      rw [hmul, integral_const_mul, hcomp_eq, hsq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm]
    simp_rw [hZ4_val, ← Finset.mul_sum] at hbound_u
    have hsum_u : (∑ r : R, (t * S n i r.1) ^ 2 * (c r.1 W₀) ^ 2) =
        ∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 2 :=
      R.sum_attach (fun r ↦ (t * S n i r) ^ 2 * (c r W₀) ^ 2)
    have hw_sq_raw := weighted_sum_pow_succ_le R (w := fun r ↦ (t * S n i r) ^ 2)
      (u := fun r ↦ (c r W₀) ^ 2) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _) 1
    have hw_sq : (∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 2) ^ 2 ≤
        (∑ r ∈ R, (t * S n i r) ^ 2) * ∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 4 := by
      have h := hw_sq_raw
      simp only [pow_one] at h
      have h4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
      simpa only [show (1 + 1 : ℕ) = 2 by rfl, h4] using h
    have hKpos := hC.isSparsityScale.pos hn
    have hCs_nn : 0 ≤ t * Cs * (K n)⁻¹ := mul_nonneg (mul_nonneg ht hC.cs_pos.le)
      (inv_nonneg.mpr hKpos.le)
    have hrow_le : ∑ r ∈ R, S n i r ≤ cRow S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        fun _ _ _ ↦ hVP.nonneg i _).trans
        ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
    have hts_le : ∀ r ∈ R, t * S n i r ≤ t * Cs * (K n)⁻¹ := fun r _ ↦ by
      have := mul_le_mul_of_nonneg_left (hC.entry_le hn i r) ht
      linarith
    have hw1 : ∑ r ∈ R, (t * S n i r) ^ 2 ≤ (t * Cs * (K n)⁻¹) * (t * cRow S) := by
      calc ∑ r ∈ R, (t * S n i r) ^ 2
          ≤ ∑ r ∈ R, (t * Cs * (K n)⁻¹) * (t * S n i r) :=
            Finset.sum_le_sum fun r hr ↦ by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hts_le r hr)
                (mul_nonneg ht (hVP.nonneg i r))
        _ = (t * Cs * (K n)⁻¹) * (t * ∑ r ∈ R, S n i r) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (t * Cs * (K n)⁻¹) * (t * cRow S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow_le ht) hCs_nn
    have hw2 : ∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 4 ≤
        (t * Cs * (K n)⁻¹) * ∑ r ∈ R, (t * S n i r) * (c r W₀) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hc4_nn : 0 ≤ (t * S n i r) * (c r W₀) ^ 4 :=
        mul_nonneg (mul_nonneg ht (hVP.nonneg i r)) (by
          have : c r W₀ ^ 4 = (c r W₀ ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _)
      calc (t * S n i r) ^ 2 * (c r W₀) ^ 4
          = (t * S n i r) * ((t * S n i r) * (c r W₀) ^ 4) := by ring
        _ ≤ (t * Cs * (K n)⁻¹) * ((t * S n i r) * (c r W₀) ^ 4) :=
            mul_le_mul_of_nonneg_right (hts_le r hr) hc4_nn
    have hprod_le : (∑ r ∈ R, (t * S n i r) ^ 2) * ∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 4 ≤
        ((t * Cs * (K n)⁻¹) * (t * cRow S)) *
          ((t * Cs * (K n)⁻¹) * ∑ r ∈ R, (t * S n i r) * (c r W₀) ^ 4) :=
      mul_le_mul hw1 hw2
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (by
          have : c r W₀ ^ 4 = (c r W₀ ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _))
        (mul_nonneg hCs_nn (mul_nonneg ht hcRow))
    simp_rw [hK₁_u]
    rw [hK₂_u]
    calc ∫ u, (∑ r : R, Z r u) ^ 4 ∂μ_in
        ≤ 3 * (Real.sqrt G₄ * ∑ r : R, (t * S n i r.1) ^ 2 * (c r.1 W₀) ^ 2) ^ 2 := hbound_u
      _ = 3 * G₄ * (∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hG₄_nn, hsum_u]; ring
      _ ≤ 3 * G₄ * ((∑ r ∈ R, (t * S n i r) ^ 2) *
            ∑ r ∈ R, (t * S n i r) ^ 2 * (c r W₀) ^ 4) :=
          mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ ≤ 3 * G₄ * (((t * Cs * (K n)⁻¹) * (t * cRow S)) *
            ((t * Cs * (K n)⁻¹) * ∑ r ∈ R, (t * S n i r) * (c r W₀) ^ 4)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = G W₀ := by dsimp [G]; ring
  have hF_eq : ∫ ω, F (W ω) ∂P =
      ∫ g, F (canonicalSKMatrix t (S n) g) ∂(stdUpperGaussianMeasure n) :=
    (hlaw.integral_comp hF_m.aestronglyMeasurable).trans
      (integral_map (measurable_canonicalSKMatrix t (S n)).aemeasurable
        hF_m.aestronglyMeasurable)
  have hG_eq : ∫ ω, G (W ω) ∂P =
      ∫ g, G (canonicalSKMatrix t (S n) g) ∂(stdUpperGaussianMeasure n) :=
    (hlaw.integral_comp hG_m.aestronglyMeasurable).trans
      (integral_map (measurable_canonicalSKMatrix t (S n)).aemeasurable
        hG_m.aestronglyMeasurable)
  have hG_bd : ∫ ω, G (W ω) ∂P ≤ C_A * (K n)⁻¹ ^ 2 := by
    dsimp [G]
    rw [integral_const_mul]
    obtain ⟨_, hsum_int_eq⟩ := integrable_sum_and_integral R fun r _ ↦
      (hbd₄ n hn P W hW {i} r).1.abs.const_mul (t * S n i r)
    have hs_eq : (∫ ω, ∑ r ∈ R, (t * S n i r) * (c r (W ω)) ^ 4 ∂P) =
        ∑ r ∈ R, (t * S n i r) * ∫ ω, (c r (W ω)) ^ 4 ∂P := by
      have h1 : (fun ω ↦ ∑ r ∈ R, (t * S n i r) * (c r (W ω)) ^ 4) =
          fun ω ↦ ∑ r ∈ R, (t * S n i r) * |c r (W ω) ^ 4| := funext fun ω ↦
        Finset.sum_congr rfl fun r _ ↦ by
          congr 1; exact (abs_of_nonneg (by
            have : c r (W ω) ^ 4 = (c r (W ω) ^ 2) ^ 2 := by ring
            rw [this]; exact sq_nonneg _)).symm
      rw [h1, hsum_int_eq]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [integral_const_mul]; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall
          fun ω ↦ abs_of_nonneg (by
            have : c r (W ω) ^ 4 = (c r (W ω) ^ 2) ^ 2 := by ring
            rw [this]; exact sq_nonneg _))
    rw [hs_eq]
    have hrow_le : ∑ r ∈ R, S n i r ≤ cRow S :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
        fun _ _ _ ↦ hVP.nonneg i _).trans
        ((sum_row_le_rowSumNorm_of_nonneg hVP.nonneg i).trans (hK.rowSumNorm_le_cRow hn))
    have hsum_le : ∑ r ∈ R, (t * S n i r) * ∫ ω, (c r (W ω)) ^ 4 ∂P ≤ (t * cRow S) * M₄ := by
      calc ∑ r ∈ R, (t * S n i r) * ∫ ω, (c r (W ω)) ^ 4 ∂P
          ≤ ∑ r ∈ R, (t * S n i r) * M₄ := Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans
              (abs_integral_le_integral_abs.trans (hbd₄ n hn P W hW {i} r).2))
              (mul_nonneg ht (hVP.nonneg i r))
        _ = (t * ∑ r ∈ R, S n i r) * M₄ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (t * cRow S) * M₄ := by gcongr
    calc 3 * G₄ * (t * Cs * (K n)⁻¹) ^ 2 * (t * cRow S) *
            ∑ r ∈ R, (t * S n i r) * ∫ ω, (c r (W ω)) ^ 4 ∂P
        ≤ 3 * G₄ * (t * Cs * (K n)⁻¹) ^ 2 * (t * cRow S) * ((t * cRow S) * M₄) := by gcongr
      _ = (3 * G₄ * (t * Cs) ^ 2 * (t * cRow S) ^ 2 * M₄) * (K n)⁻¹ ^ 2 := by ring
      _ ≤ C_A * (K n)⁻¹ ^ 2 := by dsimp [C_A]; gcongr; linarith
  exact (hF_eq ▸ hG_eq ▸ hFG_can).trans hG_bd

end Papers.arxiv_2604_25535
