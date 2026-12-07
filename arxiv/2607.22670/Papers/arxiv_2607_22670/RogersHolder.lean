module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimai Sarkar, Gobinda Ghosh, "Kernel-Type
   Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on
   Time Scales", arXiv:2607.22670v1, https://arxiv.org/abs/2607.22670v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22670.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Kernel-Type Reverse Rogers--Hölder and Cauchy--Schwarz Inequalities

Formalization of Theorems 3.7, 3.10, and 3.13, Corollary 3.12, and the unit-kernel specialization
(Remark 3.9) from Nimai Sarkar and Gobinda Ghosh, *Kernel-Type Fractional Extensions of Reverse
Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on Time Scales* (`arXiv:2607.22670v1`,
Section 3, lines 504–1099):
1. **Theorem 3.7 (`theorem_3_7_kernel_reverse_rogers_holder`)**: two-sided Kittaneh--Manasrah-type
   kernel reverse Rogers--Hölder inequality for conjugate exponents $p, q > 1$ ($1/p + 1/q = 1$).
2. **Theorem 3.10 (`theorem_3_10_bounded_reverse_rogers_holder`)**: bounded reverse Rogers--Hölder
   inequality under the kernel-weight normalization $\mathcal{I}_K^\alpha(|w|)(t) = 1$ and
   two-sided bounds $0 < m \le |f(s)| \le M$, $0 < n \le |g(s)| \le N$ on $[a, t]_{\mathbb{T}}$.
3. **Corollary 3.12 (`corollary_3_12_bounded_reverse_cauchy_schwarz`)**: bounded reverse
   Cauchy--Schwarz inequality obtained by specializing Theorem 3.10 to $p = q = 2$.
4. **Theorem 3.13 (`theorem_3_13_kantorovich_reverse_rogers_holder`)**: multiplicative
   Kantorovich-type reverse Rogers--Hölder inequality.
5. **Remark 3.9 specialization (`diamondAlpha_reverse_rogers_holder_unit_kernel`)**: unweighted
   diamond-$\alpha$ reverse Rogers--Hölder inequality ($K(t, s) = 1$).

## Main declarations

`Papers.arxiv_2607_22670.theorem_3_7_kernel_reverse_rogers_holder`,
`Papers.arxiv_2607_22670.theorem_3_10_bounded_reverse_rogers_holder`,
`Papers.arxiv_2607_22670.corollary_3_12_bounded_reverse_cauchy_schwarz`,
`Papers.arxiv_2607_22670.theorem_3_13_kantorovich_reverse_rogers_holder`,
`Papers.arxiv_2607_22670.diamondAlpha_reverse_rogers_holder_unit_kernel`.

## Source correspondence

* `main.tex` (Section 3, lines 504–1099; compiled shared-counter numbering):
  * Theorem 3.7 (`main.tex:504-549`): `theorem_3_7_kernel_reverse_rogers_holder`
  * Remark 3.9 (`main.tex:711-716`): `diamondAlpha_reverse_rogers_holder_unit_kernel`
  * Theorem 3.10 (`main.tex:721-772`): `theorem_3_10_bounded_reverse_rogers_holder`
  * Corollary 3.12 (`main.tex:914-947`): `corollary_3_12_bounded_reverse_cauchy_schwarz`
  * Theorem 3.13 (`main.tex:952-990`): `theorem_3_13_kantorovich_reverse_rogers_holder`
-/

public section

open Filter MeasureTheory Set Real

namespace Papers.arxiv_2607_22670

/-! ### 1. Pointwise Holder-Normalized Identities and Estimates -/

section PointwiseHolderHelpers

private lemma Icc_subset_of_mem_Ioc_rh {𝕋 : TimeScale} {a b t : ℝ} (ht : t ∈ 𝕋.Ioc a b) :
    𝕋.Icc a t ⊆ 𝕋.Icc a b := fun _ hx ↦
  TimeScale.mem_Icc.mpr
    ⟨(TimeScale.mem_Icc.mp hx).1, (TimeScale.mem_Icc.mp hx).2.1.trans (TimeScale.mem_Ioc.mp ht).2.1,
      (TimeScale.mem_Icc.mp hx).2.2⟩

private lemma continuousOn_triple_Icc {𝕋 : TimeScale} {a b t : ℝ} (ht : t ∈ 𝕋.Ioc a b)
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b)) (hf : ContinuousOn f (𝕋.Icc a b))
    (hg : ContinuousOn g (𝕋.Icc a b)) :
    ContinuousOn w (𝕋.Icc a t) ∧ ContinuousOn f (𝕋.Icc a t) ∧ ContinuousOn g (𝕋.Icc a t) :=
  ⟨hw.mono (Icc_subset_of_mem_Ioc_rh ht), hf.mono (Icc_subset_of_mem_Ioc_rh ht),
    hg.mono (Icc_subset_of_mem_Ioc_rh ht)⟩

private lemma inv_q_mem_Icc {p q : ℝ} (hpq : p.HolderConjugate q) :
    (1 / q) ∈ Set.Icc 0 1 := by
  have hsum := hpq.inv_add_inv_eq_inv
  simp only [one_div, inv_one] at hsum ⊢
  exact ⟨inv_nonneg.mpr hpq.right_pos.le,
    by linarith [inv_nonneg.mpr hpq.left_pos.le]⟩

private lemma one_sub_inv_q {p q : ℝ} (hpq : p.HolderConjugate q) :
    1 - 1 / q = 1 / p := by
  have h := hpq.inv_add_inv_eq_inv
  simp only [one_div, inv_one] at h ⊢
  linarith

private lemma rogers_holder_sqrt_prod {Ω u v A B p q : ℝ}
    (hΩ : 0 ≤ Ω) (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 < A) :
    √(Ω * u ^ p / A) * √(Ω * v ^ q / B) =
      Ω * u ^ (p / 2) * v ^ (q / 2) / √(A * B) := by
  rw [sqrt_div (by positivity), sqrt_div (by positivity),
    sqrt_mul hΩ (u ^ p), sqrt_mul hΩ (v ^ q),
    sqrt_eq_rpow (u ^ p), sqrt_eq_rpow (v ^ q),
    ← rpow_mul hu, ← rpow_mul hv, sqrt_mul hA.le]
  have hp2 : p * (1 / 2) = p / 2 := by ring
  have hq2 : q * (1 / 2) = q / 2 := by ring
  rw [hp2, hq2, div_mul_div_comm]
  congr 1
  calc √Ω * u ^ (p / 2) * (√Ω * v ^ (q / 2))
      = (√Ω * √Ω) * u ^ (p / 2) * v ^ (q / 2) := by ring
    _ = Ω * u ^ (p / 2) * v ^ (q / 2) := by rw [mul_self_sqrt hΩ]

private lemma rogers_holder_rpow_prod {Ω u v A B p q : ℝ} (hpq : p.HolderConjugate q)
    (hΩ : 0 ≤ Ω) (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 < A) (hB : 0 < B) :
    (Ω * u ^ p / A) ^ (1 / p) * (Ω * v ^ q / B) ^ (1 / q) =
      Ω * u * v / (A ^ (1 / p) * B ^ (1 / q)) := by
  have hp0 : p ≠ 0 := hpq.ne_zero
  have hq0 : q ≠ 0 := hpq.symm.ne_zero
  rw [div_rpow (by positivity) hA.le, div_rpow (by positivity) hB.le,
    mul_rpow hΩ (rpow_nonneg hu _), mul_rpow hΩ (rpow_nonneg hv _),
    ← rpow_mul hu, ← rpow_mul hv, mul_one_div_cancel hp0, mul_one_div_cancel hq0,
    rpow_one, rpow_one, div_mul_div_comm,
    show Ω ^ (1 / p) * u * (Ω ^ (1 / q) * v) = (Ω ^ (1 / p) * Ω ^ (1 / q)) * u * v by ring]
  have hΩ_pow : Ω ^ (1 / p) * Ω ^ (1 / q) = Ω := by
    rcases eq_or_lt_of_le hΩ with rfl | hΩ_pos
    · rw [zero_rpow (one_div_ne_zero hp0), zero_mul]
    · rw [← rpow_add hΩ_pos]
      have hsum : 1 / p + 1 / q = 1 := by
        simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_inv
      rw [hsum, rpow_one]
  rw [hΩ_pow]

private lemma unnormalized_rpow_prod {u v A B p q : ℝ} (hpq : p.HolderConjugate q)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 < A) (hB : 0 < B) :
    (u ^ p / A) ^ (1 / p) * (v ^ q / B) ^ (1 / q) =
      u * v / (A ^ (1 / p) * B ^ (1 / q)) := by
  have h := rogers_holder_rpow_prod hpq zero_le_one hu hv hA hB
  simpa only [one_mul] using h

private lemma measure_moment_bounds {𝕋 : TimeScale} {α a t p m M : ℝ}
    (hα : α ∈ Set.Icc 0 1) {K : ℝ → ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hw_norm : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s|) t = 1)
    (hp : 0 < p) (hm : 0 < m) (hf_bnd : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| ∧ |f s| ≤ M) :
    m ^ p ≤ kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t ∧
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t ≤ M ^ p := by
  have hfp : ContinuousOn (fun s ↦ |f s| ^ p) (𝕋.Icc a t) :=
    hf.abs.rpow_const fun _ _ ↦ Or.inr hp.le
  have hIw : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * 1) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw continuousOn_const
  have hIfp : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |f s| ^ p) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw hfp
  have hΩ_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ kernelWeight K w t s := fun s hs ↦
    mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
  have hlow_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ m ^ p * (kernelWeight K w t s * 1)) :=
    hIw.const_mul (m ^ p)
  have hhi_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ M ^ p * (kernelWeight K w t s * 1)) :=
    hIw.const_mul (M ^ p)
  have hlow : m ^ p ≤ kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t := by
    have hmono := 𝕋.diamondAlphaIntegral_mono hα hlow_int hIfp fun s hs ↦ by
      have hpow : m ^ p ≤ |f s| ^ p := rpow_le_rpow hm.le (hf_bnd s hs).1 hp.le
      have hmul := mul_le_mul_of_nonneg_left hpow (hΩ_nonneg s hs)
      linarith [mul_one (kernelWeight K w t s)]
    rw [𝕋.diamondAlphaIntegral_const_mul, ← kernelDiamondAlphaIntegral_abs_mul_eq,
      ← kernelDiamondAlphaIntegral_abs_mul_eq,
      kernelDiamondAlphaIntegral_congr (h₂ := fun s ↦ |w s|) (fun s _ ↦ mul_one _),
      hw_norm, mul_one] at hmono
    exact hmono
  have hhi : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t ≤ M ^ p := by
    have hmono := 𝕋.diamondAlphaIntegral_mono hα hIfp hhi_int fun s hs ↦ by
      have hpow : |f s| ^ p ≤ M ^ p :=
        rpow_le_rpow (abs_nonneg _) (hf_bnd s hs).2 hp.le
      have hmul := mul_le_mul_of_nonneg_left hpow (hΩ_nonneg s hs)
      linarith [mul_one (kernelWeight K w t s)]
    rw [𝕋.diamondAlphaIntegral_const_mul, ← kernelDiamondAlphaIntegral_abs_mul_eq,
      ← kernelDiamondAlphaIntegral_abs_mul_eq,
      kernelDiamondAlphaIntegral_congr (h₂ := fun s ↦ |w s|) (fun s _ ↦ mul_one _),
      hw_norm, mul_one] at hmono
    exact hmono
  exact ⟨hlow, hhi⟩

private lemma sqrt_rpow_eq_rpow_half {x p : ℝ} (hx : 0 ≤ x) :
    √(x ^ p) = x ^ (p / 2) := by
  rw [sqrt_eq_rpow, ← rpow_mul hx]
  congr 1; ring

private lemma sqrt_rpow_max_min_eq_gap {p q m M n N : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hn : 0 < n) (hN : 0 < N) :
    √(max ((M / m) ^ p) ((N / n) ^ q)) - √(min ((m / M) ^ p) ((n / N) ^ q)) =
      boundedHolderGapFactor p q m M n N := by
  have hMm : 0 ≤ M / m := div_nonneg hM.le hm.le
  have hNn : 0 ≤ N / n := div_nonneg hN.le hn.le
  have hmM : 0 ≤ m / M := div_nonneg hm.le hM.le
  have hnN : 0 ≤ n / N := div_nonneg hn.le hN.le
  have hmax : √(max ((M / m) ^ p) ((N / n) ^ q)) =
      max ((M / m) ^ (p / 2)) ((N / n) ^ (q / 2)) := by
    rcases le_total ((M / m) ^ p) ((N / n) ^ q) with hle | hle
    · rw [max_eq_right hle, sqrt_rpow_eq_rpow_half hNn, max_eq_right]
      rw [← sqrt_rpow_eq_rpow_half hMm, ← sqrt_rpow_eq_rpow_half hNn]
      exact Real.sqrt_le_sqrt hle
    · rw [max_eq_left hle, sqrt_rpow_eq_rpow_half hMm, max_eq_left]
      rw [← sqrt_rpow_eq_rpow_half hMm, ← sqrt_rpow_eq_rpow_half hNn]
      exact Real.sqrt_le_sqrt hle
  have hmin : √(min ((m / M) ^ p) ((n / N) ^ q)) =
      min ((m / M) ^ (p / 2)) ((n / N) ^ (q / 2)) := by
    rcases le_total ((m / M) ^ p) ((n / N) ^ q) with hle | hle
    · rw [min_eq_left hle, sqrt_rpow_eq_rpow_half hmM, min_eq_left]
      rw [← sqrt_rpow_eq_rpow_half hmM, ← sqrt_rpow_eq_rpow_half hnN]
      exact Real.sqrt_le_sqrt hle
    · rw [min_eq_right hle, sqrt_rpow_eq_rpow_half hnN, min_eq_right]
      rw [← sqrt_rpow_eq_rpow_half hmM, ← sqrt_rpow_eq_rpow_half hnN]
      exact Real.sqrt_le_sqrt hle
  rw [boundedHolderGapFactor_def, hmax, hmin]

private lemma quotient_kantorovich_bounds {p q m M n N u v A B : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hn : 0 < n)
    (hu : m ≤ u ∧ u ≤ M) (hv : n ≤ v ∧ v ≤ N)
    (hA : m ^ p ≤ A ∧ A ≤ M ^ p) (hB : n ^ q ≤ B ∧ B ≤ N ^ q) :
    1 ≤ (M / m) ^ p * (N / n) ^ q ∧
      ((M / m) ^ p * (N / n) ^ q)⁻¹ ≤ (u ^ p / A) / (v ^ q / B) ∧
      (u ^ p / A) / (v ^ q / B) ≤ (M / m) ^ p * (N / n) ^ q := by
  have hM : 0 < M := lt_of_lt_of_le hm (hu.1.trans hu.2)
  have hN : 0 < N := lt_of_lt_of_le hn (hv.1.trans hv.2)
  have hmM : 1 ≤ M / m := (one_le_div hm).mpr (hu.1.trans hu.2)
  have hnN : 1 ≤ N / n := (one_le_div hn).mpr (hv.1.trans hv.2)
  have hL : 1 ≤ (M / m) ^ p * (N / n) ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow hmM hp.le) (one_le_rpow hnN hq.le)
  have hA_pos : 0 < A := lt_of_lt_of_le (rpow_pos_of_pos hm p) hA.1
  have hB_pos : 0 < B := lt_of_lt_of_le (rpow_pos_of_pos hn q) hB.1
  have hu_pos : 0 < u := lt_of_lt_of_le hm hu.1
  have hv_pos : 0 < v := lt_of_lt_of_le hn hv.1
  have hup_lo : m ^ p ≤ u ^ p := rpow_le_rpow hm.le hu.1 hp.le
  have hup_hi : u ^ p ≤ M ^ p := rpow_le_rpow hu_pos.le hu.2 hp.le
  have hvq_lo : n ^ q ≤ v ^ q := rpow_le_rpow hn.le hv.1 hq.le
  have hvq_hi : v ^ q ≤ N ^ q := rpow_le_rpow hv_pos.le hv.2 hq.le
  have hPhi_hi : u ^ p / A ≤ (M / m) ^ p := by
    rw [div_rpow hM.le hm.le]
    exact div_le_div₀ (rpow_nonneg hM.le _) hup_hi (rpow_pos_of_pos hm p) hA.1
  have hPhi_lo : (m / M) ^ p ≤ u ^ p / A := by
    rw [div_rpow hm.le hM.le]
    exact div_le_div₀ (rpow_nonneg hu_pos.le _) hup_lo hA_pos hA.2
  have hPsi_hi : v ^ q / B ≤ (N / n) ^ q := by
    rw [div_rpow hN.le hn.le]
    exact div_le_div₀ (rpow_nonneg hN.le _) hvq_hi (rpow_pos_of_pos hn q) hB.1
  have hPsi_lo : (n / N) ^ q ≤ v ^ q / B := by
    rw [div_rpow hn.le hN.le]
    exact div_le_div₀ (rpow_nonneg hv_pos.le _) hvq_lo hB_pos hB.2
  have hPsi_pos : 0 < v ^ q / B := div_pos (rpow_pos_of_pos hv_pos q) hB_pos
  have hhi : (u ^ p / A) / (v ^ q / B) ≤ (M / m) ^ p * (N / n) ^ q := by
    have hinv_Psi : (v ^ q / B)⁻¹ ≤ (N / n) ^ q := by
      have h1 : ((N / n) ^ q)⁻¹ = (n / N) ^ q := by
        rw [← inv_rpow (div_nonneg hN.le hn.le), inv_div]
      rw [← inv_inv ((N / n) ^ q), h1]
      exact inv_anti₀ (rpow_pos_of_pos (div_pos hn hN) q) hPsi_lo
    rw [div_eq_mul_inv]
    exact mul_le_mul hPhi_hi hinv_Psi (inv_nonneg.mpr hPsi_pos.le)
      (rpow_nonneg (div_nonneg hM.le hm.le) _)
  have hlo : ((M / m) ^ p * (N / n) ^ q)⁻¹ ≤ (u ^ p / A) / (v ^ q / B) := by
    have hinv_L : ((M / m) ^ p * (N / n) ^ q)⁻¹ = (m / M) ^ p * (n / N) ^ q := by
      rw [mul_inv, ← inv_rpow (div_nonneg hM.le hm.le), ← inv_rpow (div_nonneg hN.le hn.le),
        inv_div, inv_div]
    rw [hinv_L, div_eq_mul_inv]
    have hinv_Psi : (n / N) ^ q ≤ (v ^ q / B)⁻¹ := by
      have h1 : ((N / n) ^ q)⁻¹ = (n / N) ^ q := by
        rw [← inv_rpow (div_nonneg hN.le hn.le), inv_div]
      rw [← h1]
      exact inv_anti₀ hPsi_pos hPsi_hi
    exact mul_le_mul hPhi_lo hinv_Psi (rpow_nonneg (div_nonneg hn.le hN.le) _)
      (div_nonneg (rpow_nonneg hu_pos.le _) hA_pos.le)
  exact ⟨hL, hlo, hhi⟩

end PointwiseHolderHelpers

/-! ### 2. Kernel-Type Reverse Rogers--Hölder and Cauchy--Schwarz Theorems -/

section MainHolderTheorems

private noncomputable def holderGapLin (K : ℝ → ℝ → ℝ) (w f g : ℝ → ℝ)
    (t p q A B s : ℝ) : ℝ :=
  (kernelWeight K w t s * |f s| ^ p) * ((1 / p) * A⁻¹) +
  (kernelWeight K w t s * |g s| ^ q) * ((1 / q) * B⁻¹) -
  (kernelWeight K w t s * (|f s| * |g s|)) * (A ^ (1 / p) * B ^ (1 / q))⁻¹

private lemma holderGapLin_integrableOn {𝕋 : TimeScale} {a t p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t)) (A B : ℝ) :
    𝕋.DiamondAlphaIntegrableOn a t (holderGapLin K w f g t p q A B) := by
  have hIfp := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw
    (hf.abs.rpow_const fun _ _ ↦ Or.inr hp.le)
  have hIgq := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw
    (hg.abs.rpow_const fun _ _ ↦ Or.inr hq.le)
  have hIfg := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw (hf.abs.mul hg.abs)
  exact ((hIfp.mul_const _).add (hIgq.mul_const _)).sub (hIfg.mul_const _)

private lemma integral_holderGapLin_eq {𝕋 : TimeScale} {α a t p q : ℝ}
    (hpq : p.HolderConjugate q)
    {K : ℝ → ℝ → ℝ} (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a t)) (hf : ContinuousOn f (𝕋.Icc a t))
    (hg : ContinuousOn g (𝕋.Icc a t))
    (hA : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t ≠ 0)
    (hB : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t ≠ 0) :
    let A := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t
    let B := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t
    𝕋.diamondAlphaIntegral α a t (holderGapLin K w f g t p q A B) =
      1 - kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t /
        (A ^ (1 / p) * B ^ (1 / q)) := by
  dsimp only
  unfold holderGapLin
  have hIfp : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |f s| ^ p) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw
      (hf.abs.rpow_const fun _ _ ↦ Or.inr hpq.left_pos.le)
  have hIgq : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |g s| ^ q) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw
      (hg.abs.rpow_const fun _ _ ↦ Or.inr hpq.right_pos.le)
  have hIfg : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * (|f s| * |g s|)) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw (hf.abs.mul hg.abs)
  rw [𝕋.diamondAlphaIntegral_sub ((hIfp.mul_const _).add (hIgq.mul_const _))
      (hIfg.mul_const _),
    𝕋.diamondAlphaIntegral_add (hIfp.mul_const _) (hIgq.mul_const _),
    𝕋.diamondAlphaIntegral_mul_const, 𝕋.diamondAlphaIntegral_mul_const,
    𝕋.diamondAlphaIntegral_mul_const,
    ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
    ← kernelDiamondAlphaIntegral_abs_mul_eq]
  have hassoc : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * (|f s| * |g s|)) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hassoc, ← mul_assoc, mul_rotate _ (1 / p) _, mul_assoc (1 / p), inv_mul_cancel₀ hA, mul_one,
    ← mul_assoc, mul_rotate _ (1 / q) _, mul_assoc (1 / q), inv_mul_cancel₀ hB, mul_one]
  have hsum : 1 / p + 1 / q = 1 := by
    simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_inv
  linarith [div_eq_mul_inv
    (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t)
    ((kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t) ^ (1 / p) *
      (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) ^ (1 / q))]

/-- **Kernel-type reverse Rogers--Hölder inequality** (Theorem 3.7): for conjugate exponents
$p, q > 1$ ($1/p + 1/q = 1$), $A(t) := \mathcal{I}_K^\alpha(|w||f|^p)(t) > 0$, and
$B(t) := \mathcal{I}_K^\alpha(|w||g|^q)(t) > 0$,
$$2\beta \Big[\sqrt{A(t)B(t)} - \mathcal{I}_K^{\alpha}\bigl(|w||f|^{p/2}|g|^{q/2}\bigr)(t)\Big]
A(t)^{\frac{1}{p}-\frac{1}{2}} B(t)^{\frac{1}{q}-\frac{1}{2}}$$
$$\le A(t)^{1/p} B(t)^{1/q} - \mathcal{I}_K^{\alpha}(|w||f||g|)(t)$$
$$\le 2\gamma \Big[\sqrt{A(t)B(t)} - \mathcal{I}_K^{\alpha}\bigl(|w||f|^{p/2}|g|^{q/2}\bigr)(t)\Big]
A(t)^{\frac{1}{p}-\frac{1}{2}} B(t)^{\frac{1}{q}-\frac{1}{2}}.$$ -/
theorem theorem_3_7_kernel_reverse_rogers_holder {𝕋 : TimeScale} {a b t α p q : ℝ}
    (ht : t ∈ 𝕋.Ioc a b) (hα : α ∈ Set.Icc 0 1)
    (hpq : p.HolderConjugate q)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hA : 0 < kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t)
    (hB : 0 < kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) :
    let A := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t
    let B := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t
    2 * reverseYoungLowerWeight (1 / q) *
        (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
        A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) ≤
      A ^ (1 / p) * B ^ (1 / q) -
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ∧
    A ^ (1 / p) * B ^ (1 / q) -
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ≤
      2 * reverseYoungUpperWeight (1 / q) *
        (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
        A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) := by
  dsimp only
  set A := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t
  set B := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t
  obtain ⟨hw_t, hf_t, hg_t⟩ := continuousOn_triple_Icc ht hw hf hg
  have hp0 : 0 < p := hpq.left_pos
  have hq0 : 0 < q := hpq.right_pos
  have hIfp : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |f s| ^ p) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t
      (hf_t.abs.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hIgq : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * |g s| ^ q) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t
      (hg_t.abs.rpow_const fun _ _ ↦ Or.inr hq0.le)
  have hIfph : 𝕋.DiamondAlphaIntegrableOn a t
      (fun s ↦ kernelWeight K w t s * (|f s| ^ (p / 2) * |g s| ^ (q / 2))) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t
      ((hf_t.abs.rpow_const fun _ _ ↦ Or.inr (half_pos hp0).le).mul
        (hg_t.abs.rpow_const fun _ _ ↦ Or.inr (half_pos hq0).le))
  let sqLin : ℝ → ℝ := fun s ↦
    (kernelWeight K w t s * |f s| ^ p) * A⁻¹ +
    (kernelWeight K w t s * |g s| ^ q) * B⁻¹ -
    (kernelWeight K w t s * (|f s| ^ (p / 2) * |g s| ^ (q / 2))) * (2 / √(A * B))
  have hsq_int : 𝕋.DiamondAlphaIntegrableOn a t sqLin :=
    ((hIfp.mul_const _).add (hIgq.mul_const _)).sub (hIfph.mul_const _)
  have hgap_int := holderGapLin_integrableOn hp0 hq0 hK_int hw_t hf_t hg_t A B
  have hpt : ∀ s ∈ 𝕋.Icc a t,
      reverseYoungLowerWeight (1 / q) * sqLin s ≤ holderGapLin K w f g t p q A B s ∧
      holderGapLin K w f g t p q A B s ≤ reverseYoungUpperWeight (1 / q) * sqLin s := by
    intro s hs
    have hΩ : 0 ≤ kernelWeight K w t s := mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
    set Φs := kernelWeight K w t s * |f s| ^ p / A
    set Ψs := kernelWeight K w t s * |g s| ^ q / B
    have hΦs : 0 ≤ Φs := div_nonneg (mul_nonneg hΩ (rpow_nonneg (abs_nonneg _) _)) hA.le
    have hΨs : 0 ≤ Ψs := div_nonneg (mul_nonneg hΩ (rpow_nonneg (abs_nonneg _) _)) hB.le
    have hkm := lemma_2_1_reverse_young_nonneg hΦs hΨs (inv_q_mem_Icc hpq)
    have hsq_id : (√Φs - √Ψs) ^ 2 = sqLin s := by
      rw [sub_sq, sq_sqrt hΦs, sq_sqrt hΨs, mul_assoc 2]
      dsimp only [Φs, Ψs, sqLin]
      rw [rogers_holder_sqrt_prod hΩ (abs_nonneg _) (abs_nonneg _) hA]
      ring
    have hgap_id : (1 - 1 / q) * Φs + (1 / q) * Ψs - Φs ^ (1 - 1 / q) * Ψs ^ (1 / q) =
        holderGapLin K w f g t p q A B s := by
      rw [one_sub_inv_q hpq]
      dsimp only [Φs, Ψs, holderGapLin]
      rw [rogers_holder_rpow_prod hpq hΩ (abs_nonneg _) (abs_nonneg _) hA hB]
      ring
    rw [hsq_id, hgap_id] at hkm
    exact hkm
  have hlo_int :
      reverseYoungLowerWeight (1 / q) * 𝕋.diamondAlphaIntegral α a t sqLin ≤
        𝕋.diamondAlphaIntegral α a t (holderGapLin K w f g t p q A B) := by
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    exact 𝕋.diamondAlphaIntegral_mono hα (hsq_int.const_mul _) hgap_int fun s hs ↦ (hpt s hs).1
  have hhi_int :
      𝕋.diamondAlphaIntegral α a t (holderGapLin K w f g t p q A B) ≤
        reverseYoungUpperWeight (1 / q) * 𝕋.diamondAlphaIntegral α a t sqLin := by
    rw [← 𝕋.diamondAlphaIntegral_const_mul]
    exact 𝕋.diamondAlphaIntegral_mono hα hgap_int (hsq_int.const_mul _) fun s hs ↦ (hpt s hs).2
  have hsq_eval : 𝕋.diamondAlphaIntegral α a t sqLin =
      2 * (1 - kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B)) := by
    dsimp only [sqLin]
    rw [𝕋.diamondAlphaIntegral_sub ((hIfp.mul_const _).add (hIgq.mul_const _))
        (hIfph.mul_const _),
      𝕋.diamondAlphaIntegral_add (hIfp.mul_const _) (hIgq.mul_const _),
      𝕋.diamondAlphaIntegral_mul_const, 𝕋.diamondAlphaIntegral_mul_const,
      𝕋.diamondAlphaIntegral_mul_const,
      ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq,
      ← kernelDiamondAlphaIntegral_abs_mul_eq,
      mul_inv_cancel₀ hA.ne', mul_inv_cancel₀ hB.ne']
    have hassoc : kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * (|f s| ^ (p / 2) * |g s| ^ (q / 2))) t =
        kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t :=
      kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
    rw [hassoc]
    ring
  rw [hsq_eval, integral_holderGapLin_eq hpq hK_int hw_t hf_t hg_t hA.ne' hB.ne'] at hlo_int hhi_int
  set P := A ^ (1 / p) * B ^ (1 / q)
  have hP : 0 < P := mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hB _)
  have hmul_lo := mul_le_mul_of_nonneg_right hlo_int hP.le
  have hmul_hi := mul_le_mul_of_nonneg_right hhi_int hP.le
  have hgap_mul : (1 - kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t / P) *
      P = P - kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hP.ne']
  have hsq_mul : (1 - kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B)) * P =
      (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
        A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) := by
    have hAB_pos : 0 < √(A * B) := sqrt_pos.mpr (mul_pos hA hB)
    have hP_split : P = √(A * B) * (A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)) := by
      rw [sqrt_mul hA.le, sqrt_eq_rpow A, sqrt_eq_rpow B]
      have hA_exp : A ^ (1 / 2 : ℝ) * A ^ (1 / p - 1 / 2) = A ^ (1 / p) := by
        rw [← rpow_add hA]; congr 1; ring
      have hB_exp : B ^ (1 / 2 : ℝ) * B ^ (1 / q - 1 / 2) = B ^ (1 / q) := by
        rw [← rpow_add hB]; congr 1; ring
      dsimp only [P]
      calc A ^ (1 / p) * B ^ (1 / q)
          = (A ^ (1 / 2 : ℝ) * A ^ (1 / p - 1 / 2)) * (B ^ (1 / 2 : ℝ) * B ^ (1 / q - 1 / 2)) := by
              rw [hA_exp, hB_exp]
        _ = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * (A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)) := by
              ring
    rw [hP_split, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hAB_pos.ne']
    ring
  rw [hgap_mul] at hmul_lo hmul_hi
  have hlo_final : 2 * reverseYoungLowerWeight (1 / q) *
      (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
      A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) =
      reverseYoungLowerWeight (1 / q) *
        (2 * (1 - kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B))) * P := by
    calc 2 * reverseYoungLowerWeight (1 / q) *
          (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
            (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
          A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)
        = 2 * reverseYoungLowerWeight (1 / q) *
            ((√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
              A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)) := by ring
      _ = 2 * reverseYoungLowerWeight (1 / q) *
            ((1 - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B)) * P) := by
            rw [← hsq_mul]
      _ = reverseYoungLowerWeight (1 / q) *
            (2 * (1 - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B))) * P := by ring
  have hhi_final : 2 * reverseYoungUpperWeight (1 / q) *
      (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
        (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
      A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) =
      reverseYoungUpperWeight (1 / q) *
        (2 * (1 - kernelDiamondAlphaIntegral 𝕋 α a K
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B))) * P := by
    calc 2 * reverseYoungUpperWeight (1 / q) *
          (√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
            (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
          A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)
        = 2 * reverseYoungUpperWeight (1 / q) *
            ((√(A * B) - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t) *
              A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2)) := by ring
      _ = 2 * reverseYoungUpperWeight (1 / q) *
            ((1 - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B)) * P) := by
            rw [← hsq_mul]
      _ = reverseYoungUpperWeight (1 / q) *
            (2 * (1 - kernelDiamondAlphaIntegral 𝕋 α a K
              (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2)) t / √(A * B))) * P := by ring
  rw [hlo_final]
  rw [hhi_final]
  exact ⟨hmul_lo, hmul_hi⟩

/-- **Bounded reverse Rogers--Hölder inequality** (Theorem 3.10): for conjugate exponents
$p, q > 1$ ($1/p + 1/q = 1$), $\mathcal{I}_K^\alpha(|w|)(t) = 1$, and
$0 < m \le |f(s)| \le M$, $0 < n \le |g(s)| \le N$ on $[a, t]_{\mathbb{T}}$,
$$0 \le \Big[\mathcal{I}_K^{\alpha}(|w||f|^p)(t)\Big]^{1/p}
\Big[\mathcal{I}_K^{\alpha}(|w||g|^q)(t)\Big]^{1/q} -
\mathcal{I}_K^{\alpha}(|w||f||g|)(t)
\le \gamma \Lambda^2 \Big[\mathcal{I}_K^{\alpha}(|w||f|^p)(t)\Big]^{1/p}
\Big[\mathcal{I}_K^{\alpha}(|w||g|^q)(t)\Big]^{1/q}.$$ -/
theorem theorem_3_10_bounded_reverse_rogers_holder {𝕋 : TimeScale} {a b t α p q m M n N : ℝ}
    (ht : t ∈ 𝕋.Ioc a b) (hα : α ∈ Set.Icc 0 1)
    (hpq : p.HolderConjugate q)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hw_norm : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s|) t = 1)
    (hm : 0 < m) (hn : 0 < n)
    (hf_bnd : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| ∧ |f s| ≤ M)
    (hg_bnd : ∀ s ∈ 𝕋.Icc a t, n ≤ |g s| ∧ |g s| ≤ N) :
    0 ≤ (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t) ^ (1 / p) *
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) ^ (1 / q) -
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ∧
    (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t) ^ (1 / p) *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) ^ (1 / q) -
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ≤
      reverseYoungUpperWeight (1 / q) * (boundedHolderGapFactor p q m M n N) ^ 2 *
        ((kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t) ^ (1 / p) *
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) ^ (1 / q)) := by
  set A := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t
  set B := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t
  obtain ⟨hw_t, hf_t, hg_t⟩ := continuousOn_triple_Icc ht hw hf hg
  have hp0 : 0 < p := hpq.left_pos
  have hq0 : 0 < q := hpq.right_pos
  have hA_bnd := measure_moment_bounds hα hK_nonneg hK_int hw_t hf_t hw_norm hp0 hm hf_bnd
  have hB_bnd := measure_moment_bounds hα hK_nonneg hK_int hw_t hg_t hw_norm hq0 hn hg_bnd
  have hA : 0 < A := lt_of_lt_of_le (rpow_pos_of_pos hm p) hA_bnd.1
  have hB : 0 < B := lt_of_lt_of_le (rpow_pos_of_pos hn q) hB_bnd.1
  have ht_mem : t ∈ 𝕋.Icc a t :=
    TimeScale.mem_Icc.mpr ⟨(TimeScale.mem_Ioc.mp ht).1.le, le_rfl, (TimeScale.mem_Ioc.mp ht).2.2⟩
  have hM : 0 < M := lt_of_lt_of_le hm ((hf_bnd t ht_mem).1.trans (hf_bnd t ht_mem).2)
  have hN : 0 < N := lt_of_lt_of_le hn ((hg_bnd t ht_mem).1.trans (hg_bnd t ht_mem).2)
  have hIw : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * 1) :=
    diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t continuousOn_const
  have hgap_int := holderGapLin_integrableOn hp0 hq0 hK_int hw_t hf_t hg_t A B
  let uMin : ℝ := min ((m / M) ^ p) ((n / N) ^ q)
  let uMax : ℝ := max ((M / m) ^ p) ((N / n) ^ q)
  have huMin_pos : 0 < uMin :=
    lt_min (rpow_pos_of_pos (div_pos hm hM) p) (rpow_pos_of_pos (div_pos hn hN) q)
  have hΩ_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ kernelWeight K w t s := fun s hs ↦
    mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
  have hpt : ∀ s ∈ 𝕋.Icc a t,
      0 ≤ holderGapLin K w f g t p q A B s ∧
      holderGapLin K w f g t p q A B s ≤
        (reverseYoungUpperWeight (1 / q) * (boundedHolderGapFactor p q m M n N) ^ 2) *
          (kernelWeight K w t s * 1) := by
    intro s hs
    set Ω := kernelWeight K w t s
    have hΩ : 0 ≤ Ω := hΩ_nonneg s hs
    set Φs := |f s| ^ p / A
    set Ψs := |g s| ^ q / B
    have hΦ_lo : (m / M) ^ p ≤ Φs := by
      rw [div_rpow hm.le hM.le]
      exact div_le_div₀ (rpow_nonneg (abs_nonneg _) _)
        (rpow_le_rpow hm.le (hf_bnd s hs).1 hp0.le) hA hA_bnd.2
    have hΦ_hi : Φs ≤ (M / m) ^ p := by
      rw [div_rpow hM.le hm.le]
      exact div_le_div₀ (rpow_nonneg hM.le _)
        (rpow_le_rpow (abs_nonneg _) (hf_bnd s hs).2 hp0.le) (rpow_pos_of_pos hm p) hA_bnd.1
    have hΨ_lo : (n / N) ^ q ≤ Ψs := by
      rw [div_rpow hn.le hN.le]
      exact div_le_div₀ (rpow_nonneg (abs_nonneg _) _)
        (rpow_le_rpow hn.le (hg_bnd s hs).1 hq0.le) hB hB_bnd.2
    have hΨ_hi : Ψs ≤ (N / n) ^ q := by
      rw [div_rpow hN.le hn.le]
      exact div_le_div₀ (rpow_nonneg hN.le _)
        (rpow_le_rpow (abs_nonneg _) (hg_bnd s hs).2 hq0.le) (rpow_pos_of_pos hn q) hB_bnd.1
    have hΦ_mem : Φs ∈ Set.Icc uMin uMax :=
      ⟨(min_le_left _ _).trans hΦ_lo, hΦ_hi.trans (le_max_left _ _)⟩
    have hΨ_mem : Ψs ∈ Set.Icc uMin uMax :=
      ⟨(min_le_right _ _).trans hΨ_lo, hΨ_hi.trans (le_max_right _ _)⟩
    have hΦ_nonneg : 0 ≤ Φs := div_nonneg (rpow_nonneg (abs_nonneg _) _) hA.le
    have hΨ_nonneg : 0 ≤ Ψs := div_nonneg (rpow_nonneg (abs_nonneg _) _) hB.le
    have hgap_fac : Ω * ((1 - 1 / q) * Φs + (1 / q) * Ψs - Φs ^ (1 - 1 / q) * Ψs ^ (1 / q)) =
        holderGapLin K w f g t p q A B s := by
      rw [one_sub_inv_q hpq, unnormalized_rpow_prod hpq (abs_nonneg _) (abs_nonneg _) hA hB]
      dsimp only [Ω, Φs, Ψs, holderGapLin]
      ring
    have hkm := lemma_2_1_reverse_young_nonneg hΦ_nonneg hΨ_nonneg (inv_q_mem_Icc hpq)
    have hβ_nonneg : 0 ≤ reverseYoungLowerWeight (1 / q) := by
      have hq_mem := inv_q_mem_Icc hpq
      rw [reverseYoungLowerWeight_def]
      exact le_min (sub_nonneg.mpr hq_mem.2) hq_mem.1
    have hlow_pt : 0 ≤ holderGapLin K w f g t p q A B s := by
      rw [← hgap_fac]
      exact mul_nonneg hΩ ((mul_nonneg hβ_nonneg (sq_nonneg _)).trans hkm.1)
    have hbnd_pt := lemma_2_2_bounded_reverse_young huMin_pos hΦ_mem hΨ_mem (inv_q_mem_Icc hpq)
    rw [sqrt_rpow_max_min_eq_gap hm hM hn hN] at hbnd_pt
    have hhi_pt : holderGapLin K w f g t p q A B s ≤
        (reverseYoungUpperWeight (1 / q) * (boundedHolderGapFactor p q m M n N) ^ 2) *
          (kernelWeight K w t s * 1) := by
      rw [← hgap_fac, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right hbnd_pt hΩ
    exact ⟨hlow_pt, hhi_pt⟩
  have hlow_int : 0 ≤ 𝕋.diamondAlphaIntegral α a t (holderGapLin K w f g t p q A B) :=
    𝕋.diamondAlphaIntegral_nonneg hα fun s hs ↦ (hpt s hs).1
  have hhi_int : 𝕋.diamondAlphaIntegral α a t (holderGapLin K w f g t p q A B) ≤
      reverseYoungUpperWeight (1 / q) * (boundedHolderGapFactor p q m M n N) ^ 2 := by
    have hmono := 𝕋.diamondAlphaIntegral_mono hα hgap_int
      (hIw.const_mul (reverseYoungUpperWeight (1 / q) * (boundedHolderGapFactor p q m M n N) ^ 2))
      fun s hs ↦ (hpt s hs).2
    rw [𝕋.diamondAlphaIntegral_const_mul, ← kernelDiamondAlphaIntegral_abs_mul_eq,
      kernelDiamondAlphaIntegral_congr (h₂ := fun s ↦ |w s|) (fun s _ ↦ mul_one _),
      hw_norm, mul_one] at hmono
    exact hmono
  rw [integral_holderGapLin_eq hpq hK_int hw_t hf_t hg_t hA.ne' hB.ne'] at hlow_int hhi_int
  set P := A ^ (1 / p) * B ^ (1 / q)
  have hP : 0 < P := mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hB _)
  have hmul_lo := mul_le_mul_of_nonneg_right hlow_int hP.le
  have hmul_hi := mul_le_mul_of_nonneg_right hhi_int hP.le
  rw [zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hP.ne'] at hmul_lo
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hP.ne'] at hmul_hi
  exact ⟨hmul_lo, hmul_hi⟩

/-- **Bounded reverse Cauchy--Schwarz inequality** (Corollary 3.12): specializing
`theorem_3_10_bounded_reverse_rogers_holder` to $p = q = 2$ yields
$$0 \le \Big[\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\Big]^{1/2}
\Big[\mathcal{I}_K^{\alpha}(|w||g|^2)(t)\Big]^{1/2} -
\mathcal{I}_K^{\alpha}(|w||f||g|)(t)$$
$$\le \frac{1}{2} \left[\max\left\{\frac{M}{m}, \frac{N}{n}\right\} -
\min\left\{\frac{m}{M}, \frac{n}{N}\right\}\right]^2
\Big[\mathcal{I}_K^{\alpha}(|w||f|^2)(t)\Big]^{1/2}
\Big[\mathcal{I}_K^{\alpha}(|w||g|^2)(t)\Big]^{1/2}.$$ -/
theorem corollary_3_12_bounded_reverse_cauchy_schwarz {𝕋 : TimeScale} {a b t α m M n N : ℝ}
    (ht : t ∈ 𝕋.Ioc a b) (hα : α ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hw_norm : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s|) t = 1)
    (hm : 0 < m) (hn : 0 < n)
    (hf_bnd : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| ∧ |f s| ≤ M)
    (hg_bnd : ∀ s ∈ 𝕋.Icc a t, n ≤ |g s| ∧ |g s| ≤ N) :
    0 ≤ (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t) ^ (1 / 2 : ℝ) *
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ (1 / 2 : ℝ) -
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ∧
    (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t) ^ (1 / 2 : ℝ) *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ (1 / 2 : ℝ) -
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t ≤
      (1 / 2 : ℝ) * (max (M / m) (N / n) - min (m / M) (n / N)) ^ 2 *
        ((kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t) ^ (1 / 2 : ℝ) *
          (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t) ^ (1 / 2 : ℝ)) := by
  have hthm := theorem_3_10_bounded_reverse_rogers_holder ht hα Real.HolderConjugate.two_two
    hK_nonneg hK_int hw hf hg hw_norm hm hn hf_bnd hg_bnd
  have hγ : reverseYoungUpperWeight (1 / (2 : ℝ)) = 1 / 2 := by
    rw [reverseYoungUpperWeight_def]
    norm_num
  have hΛ : boundedHolderGapFactor 2 2 m M n N = max (M / m) (N / n) - min (m / M) (n / N) := by
    rw [boundedHolderGapFactor_def]
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h1, rpow_one, rpow_one, rpow_one, rpow_one]
  have hf2 : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ (2 : ℝ)) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ 2) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by
      rw [← rpow_natCast |f s| 2, Nat.cast_ofNat]
  have hg2 : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ (2 : ℝ)) t =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ 2) t :=
    kernelDiamondAlphaIntegral_congr fun s _ ↦ by
      rw [← rpow_natCast |g s| 2, Nat.cast_ofNat]
  rw [hγ, hΛ, hf2, hg2] at hthm
  exact hthm

/-- **Kantorovich-type reverse Rogers--Hölder inequality** (Theorem 3.13): for conjugate exponents
$p, q > 1$ ($1/p + 1/q = 1$), $\mathcal{I}_K^\alpha(|w|)(t) = 1$, and
$0 < m \le |f(s)| \le M$, $0 < n \le |g(s)| \le N$ on $[a, t]_{\mathbb{T}}$,
$$\Big[\mathcal{I}_K^{\alpha}(|w||f|^p)(t)\Big]^{1/p}
\Big[\mathcal{I}_K^{\alpha}(|w||g|^q)(t)\Big]^{1/q}
\le K^{\gamma}\!\left[\left(\frac{M}{m}\right)^p \left(\frac{N}{n}\right)^q\right]
\mathcal{I}_K^{\alpha}(|w||f||g|)(t).$$ -/
theorem theorem_3_13_kantorovich_reverse_rogers_holder {𝕋 : TimeScale} {a b t α p q m M n N : ℝ}
    (ht : t ∈ 𝕋.Ioc a b) (hα : α ∈ Set.Icc 0 1)
    (hpq : p.HolderConjugate q)
    {K : ℝ → ℝ → ℝ} (hK_nonneg : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    (hK_int : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hw_norm : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s|) t = 1)
    (hm : 0 < m) (hn : 0 < n)
    (hf_bnd : ∀ s ∈ 𝕋.Icc a t, m ≤ |f s| ∧ |f s| ≤ M)
    (hg_bnd : ∀ s ∈ 𝕋.Icc a t, n ≤ |g s| ∧ |g s| ≤ N) :
    (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t) ^ (1 / p) *
        (kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t) ^ (1 / q) ≤
      kantorovichRatio ((M / m) ^ p * (N / n) ^ q) ^ reverseYoungUpperWeight (1 / q) *
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t := by
  set A := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t
  set B := kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t
  set L := (M / m) ^ p * (N / n) ^ q
  obtain ⟨hw_t, hf_t, hg_t⟩ := continuousOn_triple_Icc ht hw hf hg
  have hp0 : 0 < p := hpq.left_pos
  have hq0 : 0 < q := hpq.right_pos
  have hA_bnd := measure_moment_bounds hα hK_nonneg hK_int hw_t hf_t hw_norm hp0 hm hf_bnd
  have hB_bnd := measure_moment_bounds hα hK_nonneg hK_int hw_t hg_t hw_norm hq0 hn hg_bnd
  have hA : 0 < A := lt_of_lt_of_le (rpow_pos_of_pos hm p) hA_bnd.1
  have hB : 0 < B := lt_of_lt_of_le (rpow_pos_of_pos hn q) hB_bnd.1
  have hIfp := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t
    (hf_t.abs.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hIgq := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t
    (hg_t.abs.rpow_const fun _ _ ↦ Or.inr hq0.le)
  have hIfg := diamondAlphaIntegrableOn_kernelWeight_mul hK_int hw_t (hf_t.abs.mul hg_t.abs)
  let lhsLin : ℝ → ℝ := fun s ↦
    (kernelWeight K w t s * |f s| ^ p) * ((1 / p) * A⁻¹) +
    (kernelWeight K w t s * |g s| ^ q) * ((1 / q) * B⁻¹)
  let rhsLin : ℝ → ℝ := fun s ↦
    (kernelWeight K w t s * (|f s| * |g s|)) *
      (kantorovichRatio L ^ reverseYoungUpperWeight (1 / q) / (A ^ (1 / p) * B ^ (1 / q)))
  have hlhs_int : 𝕋.DiamondAlphaIntegrableOn a t lhsLin :=
    (hIfp.mul_const _).add (hIgq.mul_const _)
  have hrhs_int : 𝕋.DiamondAlphaIntegrableOn a t rhsLin :=
    hIfg.mul_const _
  have hpt : ∀ s ∈ 𝕋.Icc a t, lhsLin s ≤ rhsLin s := by
    intro s hs
    set Ω := kernelWeight K w t s
    have hΩ : 0 ≤ Ω := mul_nonneg (hK_nonneg s hs) (abs_nonneg _)
    set Φs := |f s| ^ p / A
    set Ψs := |g s| ^ q / B
    have hΦ_pos : 0 < Φs := div_pos (rpow_pos_of_pos (lt_of_lt_of_le hm (hf_bnd s hs).1) p) hA
    have hΨ_pos : 0 < Ψs := div_pos (rpow_pos_of_pos (lt_of_lt_of_le hn (hg_bnd s hs).1) q) hB
    obtain ⟨hL_one, hlo, hhi⟩ := quotient_kantorovich_bounds hp0 hq0 hm hn
      (hf_bnd s hs) (hg_bnd s hs) hA_bnd hB_bnd
    have hk := kantorovich_reverse_young_of_one_le hΦ_pos hΨ_pos (inv_q_mem_Icc hpq) hL_one hlo hhi
    rw [one_sub_inv_q hpq, unnormalized_rpow_prod hpq (abs_nonneg _) (abs_nonneg _) hA hB] at hk
    have hmul := mul_le_mul_of_nonneg_left hk hΩ
    have hlhs_id : Ω * ((1 / p) * Φs + (1 / q) * Ψs) = lhsLin s := by
      dsimp only [Ω, Φs, Ψs, lhsLin]; ring
    have hrhs_id : Ω * (kantorovichRatio L ^ reverseYoungUpperWeight (1 / q) *
        (|f s| * |g s| / (A ^ (1 / p) * B ^ (1 / q)))) = rhsLin s := by
      dsimp only [Ω, rhsLin]; ring
    rw [hlhs_id, hrhs_id] at hmul
    exact hmul
  have hint_le := 𝕋.diamondAlphaIntegral_mono hα hlhs_int hrhs_int hpt
  have hlhs_eval : 𝕋.diamondAlphaIntegral α a t lhsLin = 1 := by
    dsimp only [lhsLin]
    rw [𝕋.diamondAlphaIntegral_add (hIfp.mul_const _) (hIgq.mul_const _),
      𝕋.diamondAlphaIntegral_mul_const, 𝕋.diamondAlphaIntegral_mul_const,
      ← kernelDiamondAlphaIntegral_abs_mul_eq, ← kernelDiamondAlphaIntegral_abs_mul_eq]
    have hsum : 1 / p + 1 / q = 1 := by
      simpa only [one_div, inv_one] using hpq.inv_add_inv_eq_inv
    calc kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| ^ p) t * ((1 / p) * A⁻¹) +
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |g s| ^ q) t * ((1 / q) * B⁻¹)
        = (A * A⁻¹) * (1 / p) + (B * B⁻¹) * (1 / q) := by
            change A * ((1 / p) * A⁻¹) + B * ((1 / q) * B⁻¹) = _
            ring
      _ = 1 := by
            rw [mul_inv_cancel₀ hA.ne', mul_inv_cancel₀ hB.ne']
            linarith
  have hrhs_eval : 𝕋.diamondAlphaIntegral α a t rhsLin =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t *
        (kantorovichRatio L ^ reverseYoungUpperWeight (1 / q) / (A ^ (1 / p) * B ^ (1 / q))) := by
    dsimp only [rhsLin]
    rw [𝕋.diamondAlphaIntegral_mul_const, ← kernelDiamondAlphaIntegral_abs_mul_eq]
    have hassoc : kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * (|f s| * |g s|)) t =
        kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * |f s| * |g s|) t :=
      kernelDiamondAlphaIntegral_congr fun s _ ↦ by ring
    rw [hassoc]
  rw [hlhs_eval, hrhs_eval] at hint_le
  set P := A ^ (1 / p) * B ^ (1 / q)
  have hP : 0 < P := mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hB _)
  have hmul := mul_le_mul_of_nonneg_right hint_le hP.le
  rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ hP.ne', mul_comm] at hmul
  exact hmul

/-- Unit-kernel specialization ($K(t, s) = 1$, $t = b$; Remark 3.9): classical
diamond-$\alpha$ reverse Rogers--Hölder inequality on $[a, b]_{\mathbb{T}}$. -/
theorem diamondAlpha_reverse_rogers_holder_unit_kernel {𝕋 : TimeScale} {a b α p q : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a < b) (hα : α ∈ Set.Icc 0 1)
    (hpq : p.HolderConjugate q)
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (𝕋.Icc a b))
    (hf : ContinuousOn f (𝕋.Icc a b)) (hg : ContinuousOn g (𝕋.Icc a b))
    (hA : 0 < 𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ p))
    (hB : 0 < 𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ q)) :
    let A := 𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| ^ p)
    let B := 𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |g s| ^ q)
    2 * reverseYoungLowerWeight (1 / q) *
        (√(A * B) - 𝕋.diamondAlphaIntegral α a b
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2))) *
        A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) ≤
      A ^ (1 / p) * B ^ (1 / q) -
        𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| * |g s|) ∧
    A ^ (1 / p) * B ^ (1 / q) -
      𝕋.diamondAlphaIntegral α a b (fun s ↦ |w s| * |f s| * |g s|) ≤
      2 * reverseYoungUpperWeight (1 / q) *
        (√(A * B) - 𝕋.diamondAlphaIntegral α a b
          (fun s ↦ |w s| * |f s| ^ (p / 2) * |g s| ^ (q / 2))) *
        A ^ (1 / p - 1 / 2) * B ^ (1 / q - 1 / 2) := by
  have hK_int : 𝕋.DiamondAlphaIntegrableOn a b (fun _ ↦ (1 : ℝ)) :=
    𝕋.continuousOn_diamondAlphaIntegrableOn ha hb continuousOn_const
  have hA' : 0 < kernelDiamondAlphaIntegral 𝕋 α a (fun _ _ ↦ 1) (fun s ↦ |w s| * |f s| ^ p) b := by
    simpa only [kernelDiamondAlphaIntegral_one_kernel] using hA
  have hB' : 0 < kernelDiamondAlphaIntegral 𝕋 α a (fun _ _ ↦ 1) (fun s ↦ |w s| * |g s| ^ q) b := by
    simpa only [kernelDiamondAlphaIntegral_one_kernel] using hB
  have hthm := theorem_3_7_kernel_reverse_rogers_holder (K := fun _ _ ↦ 1)
    (TimeScale.mem_Ioc.mpr ⟨hab, le_rfl, hb⟩) hα hpq
    (fun _ _ ↦ zero_le_one) hK_int hw hf hg hA' hB'
  simpa only [kernelDiamondAlphaIntegral_one_kernel] using hthm

end MainHolderTheorems

end Papers.arxiv_2607_22670
