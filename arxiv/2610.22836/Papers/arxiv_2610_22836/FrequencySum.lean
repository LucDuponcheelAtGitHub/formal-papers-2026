module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.Defs

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Papers.arxiv_2610_22836.ThirdDerivative

/-!
# Dyadic Integer Frequency Dirichlet Sum Bounds

This module formalizes Subsection 3.3, Lemma 3.4 of Bo Tan, Zhen Zhang, and Qing-Long Zhou,
*Metric Poissonian Pair
Correlation Property Part 1: The Case $n + \log n$* (`arXiv:2610.22836v2`).

Combining Schwartz-space Fourier rapid decay with the dyadic logarithmic partial-sum bound
`Papers.arxiv_2610_22836.exists_norm_sum_Icc_exp_log_le` and finite summation by parts, we
establish:

1. **Smoothness and rapid decay of $\widehat{g}$ and $\widehat{g}'$**
   (`Papers.arxiv_2610_22836.contDiff_fourierReal`,
   `Papers.arxiv_2610_22836.exists_fourierReal_decay_and_deriv_integral_le`): for every smooth
   compactly supported test function $g : \mathbb{R} \to \mathbb{R}$, $\widehat{g}$ is smooth and
   satisfies
   $$\sup_{J \le x \le 2J} |\widehat{g}(x / N)| +
     \frac{1}{N} \int_J^{2J} |\widehat{g}'(x / N)|\,dx \ll_g (1 + J / N)^{-2}$$
   uniformly for $N, J \ge 1$.
2. **Abel summation bound for $D_J(t)$**
   (`Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le_of_pos`): for $N \ge 1$,
   $1 \le J \le N^2$, and $t > 0$,
   $$|D_J(t)| \ll_g (1 + J / N)^{-2} \bigl(J^{1/2} t^{1/6} + J t^{-1/6}\bigr).$$
3. **Localized frequency Dirichlet sum bound**
   (`Papers.arxiv_2610_22836.nonempty_image_norm_freqDirichletSum_Icc`,
   `Papers.arxiv_2610_22836.bddAbove_image_norm_freqDirichletSum_Icc`,
   `Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le`,
   `Papers.arxiv_2610_22836.exists_sSup_norm_freqDirichletSum_le`): on the localized Mellin
   frequency window $[\pi a J H / 2,\, 64 \pi b J H]$ ($0 < a \le b$, $N \ge 2$, $1 \le H \le N$,
   $1 \le J \le N^2$),
   $$\sup_{\pi a J H / 2 \le t \le 64 \pi b J H} |D_J(t)| \ll_{a, b, g}
     (1 + J / N)^{-2} \bigl(J^{2/3} H^{1/6} + J^{5/6} H^{-1/6}\bigr).$$

## Main declarations

- `Papers.arxiv_2610_22836.contDiff_fourierReal`,
  `Papers.arxiv_2610_22836.exists_fourierReal_decay_and_deriv_integral_le`: smoothness and
  $(1 + J/N)^{-2}$ decay of `Papers.arxiv_2610_22836.fourierReal` and its scaled derivative
  integral.
- `Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le_of_pos`: summation-by-parts bound
  for `Papers.arxiv_2610_22836.freqDirichletSum` at arbitrary $t > 0$.
- `Papers.arxiv_2610_22836.nonempty_image_norm_freqDirichletSum_Icc`,
  `Papers.arxiv_2610_22836.bddAbove_image_norm_freqDirichletSum_Icc`: explicit `Set.Nonempty` and
  `BddAbove` guards for the `sSup` norm over $[\pi a J H / 2,\, 64 \pi b J H]$.
- `Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le`,
  `Papers.arxiv_2610_22836.exists_sSup_norm_freqDirichletSum_le`: Lemma 3.4 pointwise and supremum
  bounds.

## Source correspondence

- Subsection 3.3, rapid decay of $\widehat{g}$ and $\widehat{g}'$
  (`n+logn.tex`, lines 956--961):
  `Papers.arxiv_2610_22836.contDiff_fourierReal`,
  `Papers.arxiv_2610_22836.exists_fourierReal_decay_and_deriv_integral_le`.
- Subsection 3.3, Abel summation step (`n+logn.tex`,
  lines 962--966): `Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le_of_pos`.
- Subsection 3.3, Lemma 3.4 (`\label{lem:frequency}`,
  lines 930--969): `Papers.arxiv_2610_22836.nonempty_image_norm_freqDirichletSum_Icc`,
  `Papers.arxiv_2610_22836.bddAbove_image_norm_freqDirichletSum_Icc`,
  `Papers.arxiv_2610_22836.exists_norm_freqDirichletSum_le`,
  `Papers.arxiv_2610_22836.exists_sSup_norm_freqDirichletSum_le`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff FourierTransform Interval

namespace Papers.arxiv_2610_22836

/-! ### Rapid decay of $\widehat{g}$ and its derivative -/

section FourierDecay

private noncomputable def fourierRealSchwartz {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) : SchwartzMap ℝ ℂ :=
  𝓕 ((hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg_smooth))

private lemma coe_fourierRealSchwartz {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) :
    ⇑(fourierRealSchwartz hg_smooth hg_supp) = fourierReal g := by
  ext ξ
  have hcoe : ⇑((hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)) = fun u : ℝ ↦ (g u : ℂ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  rw [fourierRealSchwartz, SchwartzMap.fourier_coe, hcoe, fourierReal_eq_fourierIntegral]

/-- For every $C^\infty$ compactly supported real function $g : \mathbb{R} \to \mathbb{R}$, its
Fourier transform $\widehat{g}$ is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_fourierReal {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) :
    ContDiff ℝ ∞ (fourierReal g) := by
  rw [← coe_fourierRealSchwartz hg_smooth hg_supp]
  exact (fourierRealSchwartz hg_smooth hg_supp).smooth ⊤

private lemma exists_cubic_decay_fourierReal_and_deriv {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ξ : ℝ,
      (1 + ‖ξ‖) ^ 3 * ‖fourierReal g ξ‖ ≤ C₀ ∧
        (1 + ‖ξ‖) ^ 3 * ‖deriv (fourierReal g) ξ‖ ≤ C₀ := by
  let ψ : SchwartzMap ℝ ℂ := fourierRealSchwartz hg_smooth hg_supp
  have hcoe : ⇑ψ = fourierReal g := coe_fourierRealSchwartz hg_smooth hg_supp
  set M₀ : ℝ := 2 ^ 3 * (Finset.Iic (3, 0)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) ψ
  set M₁ : ℝ := 2 ^ 3 * (Finset.Iic (3, 1)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) ψ
  have h0_bound : ∀ ξ : ℝ, (1 + ‖ξ‖) ^ 3 * ‖fourierReal g ξ‖ ≤ M₀ := fun ξ ↦ by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (3, 0)) le_rfl le_rfl ψ ξ
    rwa [norm_iteratedFDeriv_zero, hcoe] at h
  have h1_bound : ∀ ξ : ℝ, (1 + ‖ξ‖) ^ 3 * ‖deriv (fourierReal g) ξ‖ ≤ M₁ := fun ξ ↦ by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (3, 1)) le_rfl le_rfl ψ ξ
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, hcoe] at h
  have hM₀_nonneg : 0 ≤ M₀ :=
    le_trans (by positivity) (h0_bound 0)
  refine ⟨max M₀ M₁ + 1, by linarith [le_max_left M₀ M₁], fun ξ ↦ ⟨?_, ?_⟩⟩
  · exact (h0_bound ξ).trans (by linarith [le_max_left M₀ M₁])
  · exact (h1_bound ξ).trans (by linarith [le_max_right M₀ M₁])

/-- For any $C^\infty$ compactly supported function $g : \mathbb{R} \to \mathbb{R}$, there exists a
constant $C_g > 0$ such that for all integers $N, J \ge 1$, both $\sup_{J \le x \le 2J}
|\widehat{g}(x / N)|$ and $\frac{1}{N} \int_J^{2J} |\widehat{g}'(x / N)|\,dx$ are bounded by
$C_g (1 + J / N)^{-2}$. -/
theorem exists_fourierReal_decay_and_deriv_integral_le {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (N J : ℕ), 1 ≤ N → 1 ≤ J →
      (∀ x ∈ Set.Icc (J : ℝ) (2 * (J : ℝ)),
        ‖fourierReal g (x / (N : ℝ))‖ ≤ C_g * (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ)) ∧
      (1 / (N : ℝ)) * ∫ x in (J : ℝ)..(2 * (J : ℝ)), ‖deriv (fourierReal g) (x / (N : ℝ))‖ ≤
        C_g * (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) := by
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_cubic_decay_fourierReal_and_deriv hg_smooth hg_supp
  have hcd1 : ContDiff ℝ ((0 : ℕ) + 1) (fourierReal g) :=
    (contDiff_fourierReal hg_smooth hg_supp).of_le (by norm_num)
  have hcont_deriv : Continuous (deriv (fourierReal g)) := hcd1.deriv'.continuous
  refine ⟨C₀, hC₀_pos, fun N J hN hJ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  set w : ℝ := 1 + (J : ℝ) / (N : ℝ)
  have hw_ge1 : 1 ≤ w := by dsimp [w]; linarith [div_pos hJ_pos hN_pos]
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge1
  have hw_zpow : w ^ (-2 : ℤ) = (w ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hw_le_norm : ∀ x ∈ Set.Icc (J : ℝ) (2 * (J : ℝ)),
      w ^ 3 ≤ (1 + ‖x / (N : ℝ)‖) ^ 3 := fun x hx ↦ by
    have hxN_nn : 0 ≤ x / (N : ℝ) := div_nonneg (le_trans hJ_pos.le hx.1) hN_pos.le
    have hJN_le : (J : ℝ) / (N : ℝ) ≤ x / (N : ℝ) :=
      div_le_div_of_nonneg_right hx.1 hN_pos.le
    rw [Real.norm_of_nonneg hxN_nn]
    exact pow_le_pow_left₀ hw_pos.le (by dsimp [w]; linarith) 3
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h0 := (hdecay (x / (N : ℝ))).1
    have hw2_le : w ^ 2 ≤ (1 + ‖x / (N : ℝ)‖) ^ 3 := by
      calc w ^ 2 ≤ w ^ 3 := by nlinarith [sq_nonneg w]
        _ ≤ (1 + ‖x / (N : ℝ)‖) ^ 3 := hw_le_norm x hx
    rw [hw_zpow, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right hw2_le (norm_nonneg _)).trans h0
  · have hpt : ∀ x ∈ Set.Icc (J : ℝ) (2 * (J : ℝ)),
        ‖deriv (fourierReal g) (x / (N : ℝ))‖ ≤ C₀ / w ^ 3 := fun x hx ↦ by
      rw [le_div_iff₀' (by positivity)]
      exact (mul_le_mul_of_nonneg_right (hw_le_norm x hx) (norm_nonneg _)).trans
        (hdecay (x / (N : ℝ))).2
    have hint_fn : Continuous (fun x : ℝ ↦ ‖deriv (fourierReal g) (x / (N : ℝ))‖) :=
      (hcont_deriv.comp (continuous_id.div_const (N : ℝ))).norm
    have hint_le : ∫ x in (J : ℝ)..(2 * (J : ℝ)), ‖deriv (fourierReal g) (x / (N : ℝ))‖ ≤
        (J : ℝ) * (C₀ / w ^ 3) := by
      calc ∫ x in (J : ℝ)..(2 * (J : ℝ)), ‖deriv (fourierReal g) (x / (N : ℝ))‖
          ≤ ∫ _x in (J : ℝ)..(2 * (J : ℝ)), C₀ / w ^ 3 :=
            intervalIntegral.integral_mono_on (by linarith)
              (hint_fn.intervalIntegrable _ _) intervalIntegrable_const hpt
        _ = (J : ℝ) * (C₀ / w ^ 3) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hJN_le_w : (J : ℝ) / (N : ℝ) ≤ w := by dsimp [w]; linarith
    calc (1 / (N : ℝ)) * ∫ x in (J : ℝ)..(2 * (J : ℝ)), ‖deriv (fourierReal g) (x / (N : ℝ))‖
        ≤ (1 / (N : ℝ)) * ((J : ℝ) * (C₀ / w ^ 3)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ((J : ℝ) / (N : ℝ)) * (C₀ / w ^ 3) := by ring
      _ ≤ w * (C₀ / w ^ 3) := mul_le_mul_of_nonneg_right hJN_le_w (by positivity)
      _ = C₀ * w ^ (-2 : ℤ) := by rw [hw_zpow]; field_simp [hw_pos.ne']

end FourierDecay

/-! ### Summation by parts for $D_J(t)$ -/

section AbelSummation

private lemma filter_Ico_le_eq_Icc_min {J N : ℕ} (hJ : 1 ≤ J) :
    (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2) = Finset.Icc J (min (2 * J - 1) (N ^ 2)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, le_min_iff]
  omega

private lemma sum_Icc_mul_abel (a b : ℕ → ℂ) {J K : ℕ} (hJK : J ≤ K) :
    ∑ j ∈ Finset.Icc J K, a j * b j =
      a K * (∑ j ∈ Finset.Icc J K, b j) +
        ∑ j ∈ Finset.Ico J K, (a j - a (j + 1)) * (∑ i ∈ Finset.Icc J j, b i) := by
  induction K with
  | zero =>
    obtain rfl : J = 0 := by omega
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hJK with h_eq | h_lt
    · subst h_eq
      simp
    · have hJk : J ≤ k := Nat.le_of_lt_succ h_lt
      have hIcc : Finset.Icc J (k + 1) = insert (k + 1) (Finset.Icc J k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico J (k + 1) = insert k (Finset.Ico J k) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih hJk,
        hIco, Finset.sum_insert (by simp)]
      ring

private lemma sum_Ico_adjacent_integral_eq {f : ℝ → ℝ} (hf : Continuous f) {J K : ℕ}
    (hJK : J ≤ K) :
    ∑ j ∈ Finset.Ico J K, (∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), f x) =
      ∫ x in (J : ℝ)..(K : ℝ), f x := by
  induction K with
  | zero =>
    obtain rfl : J = 0 := by omega
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hJK with h_eq | h_lt
    · subst h_eq
      simp [Nat.cast_add, Nat.cast_one]
    · have hJk : J ≤ k := Nat.le_of_lt_succ h_lt
      rw [show Finset.Ico J (k + 1) = insert k (Finset.Ico J k) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih hJk, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- **Abel summation bound for `Papers.arxiv_2610_22836.freqDirichletSum`**: for every
$C^\infty$ compactly supported function $g : \mathbb{R} \to \mathbb{R}$, there exists $C' > 0$
such that for all $N \ge 1$, $1 \le J \le N^2$, and $t > 0$,
$$|D_J(t)| \le C' (1 + J / N)^{-2} \bigl(J^{1/2} t^{1/6} + J t^{-1/6}\bigr).$$ -/
theorem exists_norm_freqDirichletSum_le_of_pos {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (N J : ℕ), 1 ≤ N → 1 ≤ J → J ≤ N ^ 2 → ∀ (t : ℝ), 0 < t →
      ‖freqDirichletSum g N J t‖ ≤
        C' * (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
          ((J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) + (J : ℝ) * t ^ (-(1 / 6 : ℝ))) := by
  obtain ⟨C_g, hCg_pos, hCg_bd⟩ :=
    exists_fourierReal_decay_and_deriv_integral_le hg_smooth hg_supp
  obtain ⟨C_log, hClog_pos, hClog_bd⟩ := exists_norm_sum_Icc_exp_log_le
  have hcd1 : ContDiff ℝ ((0 : ℕ) + 1) (fourierReal g) :=
    (contDiff_fourierReal hg_smooth hg_supp).of_le (by norm_num)
  have hdiff_g : Differentiable ℝ (fourierReal g) := hcd1.differentiable one_ne_zero
  have hcont_dg : Continuous (deriv (fourierReal g)) := hcd1.deriv'.continuous
  refine ⟨2 * C_g * C_log, by positivity, fun N J hN hJ hJN2 t ht ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hsup_bd, hint_bd⟩ := hCg_bd N J hN hJ
  set v₀ : ℕ := min (2 * J - 1) (N ^ 2)
  have hJv₀ : J ≤ v₀ := le_min (by omega) hJN2
  have hv₀_lt : v₀ < 2 * J := lt_of_le_of_lt (min_le_left _ _) (by omega)
  set a_seq : ℕ → ℂ := fun j ↦ fourierReal g ((j : ℝ) / (N : ℝ))
  set b_seq : ℕ → ℂ := fun j ↦ Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ))
  set S_seq : ℕ → ℂ := fun v ↦ ∑ j ∈ Finset.Icc J v, b_seq j
  set B_t : ℝ := (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) + (J : ℝ) * t ^ (-(1 / 6 : ℝ))
  have hBt_nn : 0 ≤ B_t := by positivity
  set w_inv : ℝ := (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ)
  have hw_nn : 0 ≤ w_inv := by positivity
  rw [freqDirichletSum_def, filter_Ico_le_eq_Icc_min hJ]
  change ‖∑ j ∈ Finset.Icc J v₀, a_seq j * b_seq j‖ ≤ _
  rw [sum_Icc_mul_abel a_seq b_seq hJv₀]
  have hS_v₀ : ‖S_seq v₀‖ ≤ C_log * B_t := hClog_bd J v₀ hJ hJv₀ hv₀_lt t ht
  have hS_j : ∀ j ∈ Finset.Ico J v₀, ‖S_seq j‖ ≤ C_log * B_t := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    exact hClog_bd J j hJ hj.1 (lt_trans hj.2 hv₀_lt) t ht
  have ha_v₀ : ‖a_seq v₀‖ ≤ C_g * w_inv :=
    hsup_bd (v₀ : ℝ) ⟨Nat.cast_le.mpr hJv₀, by exact_mod_cast hv₀_lt.le⟩
  have hdiff_step : ∀ j ∈ Finset.Ico J v₀,
      ‖a_seq j - a_seq (j + 1)‖ ≤
        (1 / (N : ℝ)) * ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ),
          ‖deriv (fourierReal g) (x / (N : ℝ))‖ := fun j _ ↦ by
    have hderiv_at : ∀ x ∈ Set.uIcc (j : ℝ) ((j + 1 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ ↦ fourierReal g (y / (N : ℝ)))
          ((1 / (N : ℝ)) • deriv (fourierReal g) (x / (N : ℝ))) x := fun x _ ↦ by
      have h1 := (hdiff_g (x / (N : ℝ))).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ y / (N : ℝ)) (1 / (N : ℝ)) x := by
        simpa [one_div] using (hasDerivAt_id x).div_const (N : ℝ)
      exact h1.scomp x h2
    have hcont_scaled : Continuous (fun y : ℝ ↦
        (1 / (N : ℝ)) • deriv (fourierReal g) (y / (N : ℝ))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_at
      (hcont_scaled.intervalIntegrable _ _)
    have hj_le : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ j)
    rw [norm_sub_rev]
    calc ‖a_seq (j + 1) - a_seq j‖
        = ‖∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ),
            (1 / (N : ℝ)) • deriv (fourierReal g) (x / (N : ℝ))‖ := by rw [hftc]
      _ ≤ ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ),
            ‖(1 / (N : ℝ)) • deriv (fourierReal g) (x / (N : ℝ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hj_le
      _ = (1 / (N : ℝ)) * ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ),
            ‖deriv (fourierReal g) (x / (N : ℝ))‖ := by
          simp_rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N),
            intervalIntegral.integral_const_mul]
  have hcont_norm : Continuous (fun x : ℝ ↦ ‖deriv (fourierReal g) (x / (N : ℝ))‖) :=
    (hcont_dg.comp (continuous_id.div_const (N : ℝ))).norm
  have hsum_diff : ∑ j ∈ Finset.Ico J v₀, ‖a_seq j - a_seq (j + 1)‖ ≤ C_g * w_inv := by
    calc ∑ j ∈ Finset.Ico J v₀, ‖a_seq j - a_seq (j + 1)‖
        ≤ ∑ j ∈ Finset.Ico J v₀,
            (1 / (N : ℝ)) * ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ),
              ‖deriv (fourierReal g) (x / (N : ℝ))‖ := Finset.sum_le_sum hdiff_step
      _ = (1 / (N : ℝ)) * ∫ x in (J : ℝ)..(v₀ : ℝ),
            ‖deriv (fourierReal g) (x / (N : ℝ))‖ := by
          rw [← Finset.mul_sum, sum_Ico_adjacent_integral_eq hcont_norm hJv₀]
      _ ≤ (1 / (N : ℝ)) * ∫ x in (J : ℝ)..(2 * (J : ℝ)),
            ‖deriv (fourierReal g) (x / (N : ℝ))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (a := (J : ℝ)) (b := (v₀ : ℝ)) (c := 2 * (J : ℝ))
            (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) _ _)
            (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          rw [← hadj]
          exact le_add_of_nonneg_right
            (intervalIntegral.integral_nonneg (by exact_mod_cast hv₀_lt.le) fun _ _ ↦ norm_nonneg _)
      _ ≤ C_g * w_inv := hint_bd
  have hterm_var : ‖∑ j ∈ Finset.Ico J v₀, (a_seq j - a_seq (j + 1)) * S_seq j‖ ≤
      (C_g * w_inv) * (C_log * B_t) := by
    calc ‖∑ j ∈ Finset.Ico J v₀, (a_seq j - a_seq (j + 1)) * S_seq j‖
        ≤ ∑ j ∈ Finset.Ico J v₀, ‖a_seq j - a_seq (j + 1)‖ * ‖S_seq j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
      _ ≤ ∑ j ∈ Finset.Ico J v₀, ‖a_seq j - a_seq (j + 1)‖ * (C_log * B_t) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hS_j j hj) (norm_nonneg _)
      _ = (∑ j ∈ Finset.Ico J v₀, ‖a_seq j - a_seq (j + 1)‖) * (C_log * B_t) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (C_g * w_inv) * (C_log * B_t) :=
          mul_le_mul_of_nonneg_right hsum_diff (by positivity)
  have hterm_end : ‖a_seq v₀ * S_seq v₀‖ ≤ (C_g * w_inv) * (C_log * B_t) := by
    rw [norm_mul]
    exact mul_le_mul ha_v₀ hS_v₀ (norm_nonneg _) (by positivity)
  have htri := norm_add_le (a_seq v₀ * S_seq v₀)
    (∑ j ∈ Finset.Ico J v₀, (a_seq j - a_seq (j + 1)) * S_seq j)
  linarith [show (C_g * w_inv) * (C_log * B_t) + (C_g * w_inv) * (C_log * B_t) =
    (2 * C_g * C_log) * w_inv * B_t by ring]

end AbelSummation

/-! ### Localized frequency window bounds and supremum guards -/

section FrequencyBound

/-- Nonemptiness guard for the norm image of `Papers.arxiv_2610_22836.freqDirichletSum` over the
Mellin frequency window $[\pi a J H / 2,\, 64 \pi b J H]$ when $0 < a \le b$ and $H, J \ge 1$. -/
theorem nonempty_image_norm_freqDirichletSum_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (g : ℝ → ℝ) (N : ℕ) {H J : ℕ} (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    ((fun t : ℝ ↦ ‖freqDirichletSum g N J t‖) ''
      Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
        (64 * Real.pi * b * (J : ℝ) * (H : ℝ))).Nonempty := by
  refine (Set.nonempty_Icc.mpr ?_).image _
  have hJH_pos : 0 < (J : ℝ) * (H : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hH)
  have hcoef : Real.pi * a / 2 ≤ 64 * Real.pi * b := by
    have h1 : Real.pi * a / 2 ≤ Real.pi * b / 2 := by
      gcongr
    have h2 : 0 < Real.pi * b := mul_pos Real.pi_pos (lt_of_lt_of_le ha hab)
    linarith
  calc Real.pi * a * (J : ℝ) * (H : ℝ) / 2
      = (Real.pi * a / 2) * ((J : ℝ) * (H : ℝ)) := by ring
    _ ≤ (64 * Real.pi * b) * ((J : ℝ) * (H : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef hJH_pos.le
    _ = 64 * Real.pi * b * (J : ℝ) * (H : ℝ) := by ring

/-- Bounded-above guard for the norm image of `Papers.arxiv_2610_22836.freqDirichletSum` over any
compact frequency window $[\pi a J H / 2,\, 64 \pi b J H]$. -/
theorem bddAbove_image_norm_freqDirichletSum_Icc (a b : ℝ) (g : ℝ → ℝ) (N H J : ℕ) :
    BddAbove ((fun t : ℝ ↦ ‖freqDirichletSum g N J t‖) ''
      Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
        (64 * Real.pi * b * (J : ℝ) * (H : ℝ))) :=
  (isCompact_Icc.image (continuous_freqDirichletSum g N J).norm).bddAbove

/-- **Pointwise localized frequency Dirichlet sum bound**: for $0 < a \le b$ and any $C^\infty$
compactly supported function $g : \mathbb{R} \to \mathbb{R}$, there exists a constant $C > 0$ such
that for all $N \ge 2$, $1 \le H \le N$, $1 \le J \le N^2$, and
$t \in [\pi a J H / 2,\, 64 \pi b J H]$,
$$|D_J(t)| \le C (1 + J / N)^{-2} \bigl(J^{2/3} H^{1/6} + J^{5/6} H^{-1/6}\bigr).$$ -/
theorem exists_norm_freqDirichletSum_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N → 1 ≤ J → J ≤ N ^ 2 →
      ∀ t ∈ Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
        ‖freqDirichletSum g N J t‖ ≤
          C * ((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
            ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
              (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ)))) := by
  obtain ⟨C', hC'_pos, habel⟩ := exists_norm_freqDirichletSum_le_of_pos hg_smooth hg_supp
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  set K_hi : ℝ := (64 * Real.pi * b) ^ (1 / 6 : ℝ)
  set K_lo : ℝ := (Real.pi * a / 2) ^ (-(1 / 6 : ℝ))
  set K : ℝ := max K_hi K_lo
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : 0 < K_hi) (le_max_left _ _)
  refine ⟨C' * K, mul_pos hC'_pos hK_pos, fun N H J hN2 hH1 _ hJ1 hJN2 t ht ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH1
  have ht_lo_pos : 0 < Real.pi * a * (J : ℝ) * (H : ℝ) / 2 := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le ht_lo_pos ht.1
  have hbase := habel N J (by omega) hJ1 hJN2 t ht_pos
  have ht1 : (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) ≤
      K * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ)) := by
    have ht_rpow : t ^ (1 / 6 : ℝ) ≤
        K_hi * (J : ℝ) ^ (1 / 6 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) := by
      calc t ^ (1 / 6 : ℝ)
          ≤ ((64 * Real.pi * b) * (J : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow ht_pos.le (by linarith [ht.2]) (by norm_num)
        _ = K_hi * (J : ℝ) ^ (1 / 6 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) := by
            rw [Real.mul_rpow (by positivity) hH_pos.le, Real.mul_rpow (by positivity) hJ_pos.le]
    calc (J : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)
        ≤ (J : ℝ) ^ (1 / 2 : ℝ) * (K_hi * (J : ℝ) ^ (1 / 6 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_rpow (by positivity)
      _ = K_hi * (((J : ℝ) ^ (1 / 2 : ℝ) * (J : ℝ) ^ (1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 6 : ℝ)) := by
          ring
      _ = K_hi * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ)) := by
          rw [← Real.rpow_add hJ_pos]; norm_num
      _ ≤ K * ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have ht2 : (J : ℝ) * t ^ (-(1 / 6 : ℝ)) ≤
      K * ((J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) := by
    have ht_neg_rpow : t ^ (-(1 / 6 : ℝ)) ≤
        K_lo * (J : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (-(1 / 6 : ℝ)) := by
      calc t ^ (-(1 / 6 : ℝ))
          ≤ ((Real.pi * a / 2) * (J : ℝ) * (H : ℝ)) ^ (-(1 / 6 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [ht.1]) (by norm_num)
        _ = K_lo * (J : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (-(1 / 6 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hH_pos.le, Real.mul_rpow (by positivity) hJ_pos.le]
    calc (J : ℝ) * t ^ (-(1 / 6 : ℝ))
        ≤ (J : ℝ) * (K_lo * (J : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left ht_neg_rpow hJ_pos.le
      _ = K_lo * (((J : ℝ) ^ (1 : ℝ) * (J : ℝ) ^ (-(1 / 6 : ℝ))) *
            (H : ℝ) ^ (-(1 / 6 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = K_lo * ((J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) := by
          rw [← Real.rpow_add hJ_pos]; norm_num
      _ ≤ K * ((J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hw_nn : 0 ≤ C' * (1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) := by positivity
  refine hbase.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hw_nn).trans_eq ?_)
  ring

/-- **Supremum localized frequency Dirichlet sum bound**: for $0 < a \le b$ and any $C^\infty$
compactly supported function $g : \mathbb{R} \to \mathbb{R}$, there exists a constant $C > 0$ such
that for all $N \ge 2$, $1 \le H \le N$, and $1 \le J \le N^2$,
$$\sup_{\pi a J H / 2 \le t \le 64 \pi b J H} |D_J(t)| \le
  C (1 + J / N)^{-2} \bigl(J^{2/3} H^{1/6} + J^{5/6} H^{-1/6}\bigr).$$ -/
theorem exists_sSup_norm_freqDirichletSum_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N → 1 ≤ J → J ≤ N ^ 2 →
      sSup ((fun t : ℝ ↦ ‖freqDirichletSum g N J t‖) ''
          Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
            (64 * Real.pi * b * (J : ℝ) * (H : ℝ))) ≤
        C * ((1 + (J : ℝ) / (N : ℝ)) ^ (-2 : ℤ) *
          ((J : ℝ) ^ (2 / 3 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) +
            (J : ℝ) ^ (5 / 6 : ℝ) * (H : ℝ) ^ (-(1 / 6 : ℝ)))) := by
  obtain ⟨C, hC_pos, hpt⟩ := exists_norm_freqDirichletSum_le ha hab hg_smooth hg_supp
  refine ⟨C, hC_pos, fun N H J hN2 hH1 hHN hJ1 hJN2 ↦ ?_⟩
  refine csSup_le (nonempty_image_norm_freqDirichletSum_Icc ha hab g N hH1 hJ1) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hpt N H J hN2 hH1 hHN hJ1 hJN2 t ht

end FrequencyBound

end Papers.arxiv_2610_22836
