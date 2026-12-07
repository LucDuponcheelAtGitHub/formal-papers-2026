module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2608_23489.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Leading-Order $O(\varepsilon)$ Outer Perturbation Profile and Scaling Integral

Formalization of the leading-order perturbation integral
$\alpha(n) = \int_0^1 (1 - s^n)^{(1+n)/n}\,\mathrm{d}s$, its closed-form Euler Beta/Gamma
evaluation, exact values at $n = 1, 2, 3$, strict monotonicity in $n \ge 1$, large-$n$ limit
$\lim_{n \to \infty} \alpha(n) = 1$, and the $O(\varepsilon)$ outer perturbation profile
$h_1(U)$ solving the linear invariance ODE with boundary asymptotics at $U \to 1^-$ and
$U \to 0^+$ from Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave
transition* (`arXiv:2608.23489v2`, Section 2).

## Main declarations

- **Leading-order scaling integral $\alpha(n)$**:
  `Papers.arxiv_2608_23489.pertAlpha`, `Papers.arxiv_2608_23489.pertAlpha_pos`,
  `Papers.arxiv_2608_23489.pertAlpha_eq_gamma`, `Papers.arxiv_2608_23489.pertAlpha_one`,
  `Papers.arxiv_2608_23489.pertAlpha_two`, `Papers.arxiv_2608_23489.pertAlpha_three`,
  `Papers.arxiv_2608_23489.pertAlpha_strictMono`,
  `Papers.arxiv_2608_23489.strictMonoOn_pertAlpha`,
  `Papers.arxiv_2608_23489.tendsto_pertAlpha_atTop`.
- **Outer perturbation profile $h_1(U)$**:
  `Papers.arxiv_2608_23489.pertProfileH1`,
  `Papers.arxiv_2608_23489.hasDerivAt_pertProfileH1`,
  `Papers.arxiv_2608_23489.tendsto_pertProfileH1_nhdsLT_one`,
  `Papers.arxiv_2608_23489.tendsto_mul_pertProfileH1_nhdsGT_zero`.

## Source correspondence

- Section 2 (`\eqref{perturbed orbit}`, lines 211–223): `pertAlpha`, `pertAlpha_eq_gamma`,
  `pertAlpha_one`, `pertAlpha_two`, `pertAlpha_three`, `pertAlpha_strictMono`,
  `tendsto_pertAlpha_atTop`, `pertProfileH1`, `hasDerivAt_pertProfileH1`,
  `tendsto_pertProfileH1_nhdsLT_one`, `tendsto_mul_pertProfileH1_nhdsGT_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter MeasureTheory Set
open scoped Topology

/-- Leading-order matching integral
$\alpha(n) = \int_0^1 (1 - s^n)^{(1+n)/n}\,\mathrm{d}s$. -/
noncomputable def pertAlpha (n : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n)

/-- Definitional unfolding of `pertAlpha`. -/
theorem pertAlpha_def (n : ℕ) :
    pertAlpha n = ∫ s in (0 : ℝ)..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n) := rfl

@[simp, grind =] theorem pertAlpha_apply (n : ℕ) :
    pertAlpha n = ∫ s in (0 : ℝ)..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n) := rfl

private lemma continuousOn_pertIntegrand {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun s : ℝ ↦ (1 - s ^ n) ^ (((1 : ℝ) + n) / n)) (Icc 0 1) :=
  (continuousOn_const.sub (continuousOn_id.pow n)).rpow_const fun _ _ ↦ Or.inr (by positivity)

/-- Strict positivity $0 < \alpha(n)$ for every $n \ge 1$. -/
theorem pertAlpha_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pertAlpha n := by
  rw [pertAlpha_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuousOn_pertIntegrand hn).intervalIntegrable_of_Icc zero_le_one) ?_ zero_lt_one
  exact fun s hs ↦ Real.rpow_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hs.1.le hs.2 (by omega))) _

/-- Closed-form Euler Beta/Gamma identity
$\alpha(n) = \frac{\Gamma(1 + 1/n)\,\Gamma(2 + 1/n)}{\Gamma(2 + 2/n)}$ for $n \ge 1$. -/
theorem pertAlpha_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    pertAlpha n =
      Real.Gamma (1 + 1 / (n : ℝ)) * Real.Gamma (2 + 1 / (n : ℝ)) /
        Real.Gamma (2 + 2 / (n : ℝ)) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let a : ℝ := 1 / (n : ℝ)
  have ha_pos : 0 < a := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hexp_eq : ((1 : ℝ) + n) / n = 1 + a := by dsimp only [a]; field_simp [hnr]; ring
  let g : ℝ → ℝ := fun u ↦ a * u ^ (a - 1) * (1 - u) ^ (1 + a)
  have hae_not_end : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ 1 := by
    rw [eventually_and]
    exact ⟨compl_mem_ae_iff.mpr (measure_singleton 0), compl_mem_ae_iff.mpr (measure_singleton 1)⟩
  have hsub_eq : pertAlpha n = ∫ u in (0 : ℝ)..1, g u := by
    rw [pertAlpha_def, hexp_eq]
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1) (f := fun s ↦ s ^ n) (f' := fun s ↦ (n : ℝ) * s ^ (n - 1)) (g := g)
      (continuousOn_id.pow n)
      (fun x _ ↦ by simpa using (hasDerivAt_id x).fun_pow n)
      (fun x hx ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
        exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hx.1.le _))
    rw [zero_pow (by omega : n ≠ 0), one_pow] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_not_end] with s ⟨_, _⟩ hs_mem
    rw [uIoc_of_le zero_le_one] at hs_mem
    dsimp only [g, Function.comp_def]
    have hrpow_cancel : (s ^ n) ^ (a - 1) * s ^ (n - 1) = 1 := by
      rw [← Real.rpow_natCast s n, ← Real.rpow_mul hs_mem.1.le, ← Real.rpow_natCast s (n - 1),
        ← Real.rpow_add hs_mem.1]
      have hexp0 : (n : ℝ) * (a - 1) + ((n - 1 : ℕ) : ℝ) = 0 := by
        rw [Nat.cast_sub hn, Nat.cast_one]; dsimp only [a]; field_simp [hnr]; ring
      rw [hexp0, Real.rpow_zero]
    have ha_mul_n : a * (n : ℝ) = 1 := one_div_mul_cancel hnr
    calc
      (1 - s ^ n) ^ (1 + a)
          = (a * (n : ℝ)) * ((s ^ n) ^ (a - 1) * s ^ (n - 1)) * (1 - s ^ n) ^ (1 + a) := by
              rw [ha_mul_n, hrpow_cancel, one_mul, one_mul]
      _ = a * (s ^ n) ^ (a - 1) * (1 - s ^ n) ^ (1 + a) * ((n : ℝ) * s ^ (n - 1)) := by ring
  rw [hsub_eq, ← Complex.ofReal_inj, intervalIntegral.integral_ofReal.symm]
  have hbeta_eq : (∫ u in (0 : ℝ)..1, (g u : ℂ)) =
      (a : ℂ) * Complex.betaIntegral (a : ℂ) ((2 : ℂ) + a) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_not_end] with u ⟨_, hu1⟩ hu_mem
    rw [uIoc_of_le zero_le_one] at hu_mem
    have h1u_pos : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu_mem.2 hu1)
    dsimp only [g]; push_cast
    rw [Complex.ofReal_cpow hu_mem.1.le, Complex.ofReal_cpow h1u_pos.le]
    push_cast
    rw [show (1 : ℂ) + (a : ℂ) = (2 : ℂ) + (a : ℂ) - 1 by ring]; ring
  rw [hbeta_eq, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha_pos)
    (by simp only [Complex.add_re, Complex.re_ofNat, Complex.ofReal_re]; positivity)]
  have hGamma_a : (a : ℂ) * Complex.Gamma (a : ℂ) = Complex.Gamma (1 + (a : ℂ)) := by
    rw [add_comm, Complex.Gamma_add_one (a : ℂ) (Complex.ofReal_ne_zero.mpr ha_pos.ne')]
  rw [show (a : ℂ) + ((2 : ℂ) + (a : ℂ)) = (2 : ℂ) + 2 * (a : ℂ) by ring,
    mul_div_assoc', ← mul_assoc, hGamma_a]
  dsimp only [a]; push_cast; simp_rw [← Complex.Gamma_ofReal]; push_cast; ring_nf

/-- Exact evaluation $\alpha(1) = \frac{1}{3}$. -/
theorem pertAlpha_one : pertAlpha 1 = 1 / 3 := by rw [pertAlpha_eq_gamma le_rfl]; norm_num

/-- Exact evaluation $\alpha(2) = \frac{3\pi}{16}$. -/
theorem pertAlpha_two : pertAlpha 2 = 3 * Real.pi / 16 := by
  rw [pertAlpha_eq_gamma (by omega : 1 ≤ 2)]; push_cast
  have hrec1 : Real.Gamma (1 + 1 / (2 : ℝ)) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  have hrec2 : Real.Gamma (2 + 1 / (2 : ℝ)) = (3 / 2) * ((1 / 2) * Real.Gamma (1 / 2)) := by
    rw [show (2 : ℝ) + 1 / 2 = (1 + 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num), hrec1]
    ring
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 2 : ℝ)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, div_one] at href
  rw [hrec1, hrec2, show Real.Gamma (2 + 2 / (2 : ℝ)) = 2 by norm_num]
  linear_combination (3 / 16 : ℝ) * href

/-- Exact evaluation $\alpha(3) = \frac{2}{15} \frac{\Gamma(1/3)^2}{\Gamma(2/3)}$. -/
theorem pertAlpha_three :
    pertAlpha 3 = 2 / 15 * (Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3)) := by
  rw [pertAlpha_eq_gamma (by omega : 1 ≤ 3)]; push_cast
  have h1 : Real.Gamma (1 + 1 / (3 : ℝ)) = (1 / 3) * Real.Gamma (1 / 3) := by
    rw [show (1 : ℝ) + 1 / 3 = 1 / 3 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (2 + 1 / (3 : ℝ)) = (4 / 9) * Real.Gamma (1 / 3) := by
    rw [show (2 : ℝ) + 1 / 3 = (1 + 1 / 3) + 1 by ring, Real.Gamma_add_one (by norm_num), h1]; ring
  have h53 : Real.Gamma (2 / 3 + 1 : ℝ) = (2 / 3) * Real.Gamma (2 / 3) :=
    Real.Gamma_add_one (by norm_num)
  have h3 : Real.Gamma (2 + 2 / (3 : ℝ)) = (10 / 9) * Real.Gamma (2 / 3) := by
    rw [show (2 : ℝ) + 2 / 3 = (2 / 3 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num), h53]; ring
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [h1, h2, h3]; field_simp [hg23_ne]; ring

/-- Strict monotonicity step $\alpha(n) < \alpha(n + 1)$ for every $n \ge 1$. -/
theorem pertAlpha_strictMono {n : ℕ} (hn : 1 ≤ n) : pertAlpha n < pertAlpha (n + 1) := by
  rw [pertAlpha_def, pertAlpha_def]
  let p₁ : ℝ := ((1 : ℝ) + n) / n
  let p₂ : ℝ := ((1 : ℝ) + (n + 1 : ℕ)) / (n + 1 : ℕ)
  have hp₁_pos : 0 < p₁ := by positivity
  have hp₂_pos : 0 < p₂ := by positivity
  have hp₂_lt_p₁ : p₂ < p₁ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [show p₁ = 1 + 1 / (n : ℝ) by dsimp only [p₁]; field_simp [hn_pos.ne']; ring,
      show p₂ = 1 + 1 / ((n + 1 : ℕ) : ℝ) by dsimp only [p₂]; field_simp [hn1_pos.ne']; ring]
    gcongr; exact_mod_cast Nat.lt_succ_self n
  have hlt_interior : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - s ^ n) ^ p₁ < (1 - s ^ (n + 1)) ^ p₂ := by
    intro s hs
    have hpow_lt : s ^ (n + 1) < s ^ n := by
      rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hs.1 n) hs.2
    have hbase1_pos : 0 < 1 - s ^ n := sub_pos.mpr (pow_lt_one₀ hs.1.le hs.2 (by omega))
    have hstep1 : (1 - s ^ n) ^ p₁ < (1 - s ^ (n + 1)) ^ p₁ :=
      Real.rpow_lt_rpow hbase1_pos.le (by linarith) hp₁_pos
    have hstep2 : (1 - s ^ (n + 1)) ^ p₁ < (1 - s ^ (n + 1)) ^ p₂ :=
      Real.rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith [pow_pos hs.1 (n + 1)]) hp₂_lt_p₁
    exact hstep1.trans hstep2
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_pertIntegrand hn) (continuousOn_pertIntegrand (by omega)) ?_ ?_
  · intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · change (1 - (1 : ℝ) ^ n) ^ p₁ ≤ (1 - (1 : ℝ) ^ (n + 1)) ^ p₂
      rw [one_pow, one_pow, sub_self, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp₂_pos.ne']
    · exact (hlt_interior s ⟨hs.1, hs_lt⟩).le
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlt_interior (1 / 2) ⟨by norm_num, by norm_num⟩⟩

/-- Strict monotonicity of `pertAlpha` on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem strictMonoOn_pertAlpha : StrictMonoOn pertAlpha (Ici 1) := by
  intro a ha b _ hab
  have ha1 : 1 ≤ a := ha
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact pertAlpha_strictMono ha1
    · exact (ih (show 1 ≤ k by omega) hlt).trans (pertAlpha_strictMono (by omega))

/-- Large-$n$ asymptotic limit $\lim_{n \to \infty} \alpha(n) = 1$. -/
theorem tendsto_pertAlpha_atTop : Tendsto pertAlpha atTop (𝓝 1) := by
  have hc1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hc2 : ContinuousAt Real.Gamma 2 :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hg2_val : Real.Gamma 2 = 1 := by norm_num
  have hφ_cont : ContinuousAt
      (fun x : ℝ ↦ Real.Gamma (1 + x) * Real.Gamma (2 + x) / Real.Gamma (2 + 2 * x)) 0 := by
    refine ((hc1.comp_of_eq (by fun_prop) (by ring)).mul
      (hc2.comp_of_eq (by fun_prop) (by ring))).div
      (hc2.comp_of_eq (by fun_prop) (by ring)) ?_
    rw [mul_zero, add_zero, hg2_val]; exact one_ne_zero
  have hlim := hφ_cont.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simp only [Function.comp_def, add_zero, mul_zero, Real.Gamma_one, hg2_val, mul_one,
    div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [pertAlpha_eq_gamma hn, mul_one_div]

/-- Leading-order $O(\varepsilon)$ outer perturbation profile
$h_1(U) = \frac{\int_U^1 (1 - s^n)^{(1+n)/n}\,\mathrm{d}s}{U (1 - U^n)^{(1+n)/n}}$
in $W(U) = c_{\min} U^n + \varepsilon h_1(U) + O(\varepsilon^2)$. -/
noncomputable def pertProfileH1 (n : ℕ) (U : ℝ) : ℝ :=
  (∫ s in U..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n)) / (U * (1 - U ^ n) ^ (((1 : ℝ) + n) / n))

/-- Definitional unfolding of `pertProfileH1`. -/
theorem pertProfileH1_def (n : ℕ) (U : ℝ) :
    pertProfileH1 n U = (∫ s in U..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n)) /
      (U * (1 - U ^ n) ^ (((1 : ℝ) + n) / n)) := rfl

@[simp, grind =] theorem pertProfileH1_apply (n : ℕ) (U : ℝ) :
    pertProfileH1 n U = (∫ s in U..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n)) /
      (U * (1 - U ^ n) ^ (((1 : ℝ) + n) / n)) := rfl

/-- On $(0, 1)$ ($n \ge 1$), `pertProfileH1 n` solves the first-order linear invariance ODE
$h_1'(U) = \frac{1 - U^n + (1 - (2 + n) U^n) h_1(U)}{U (U^n - 1)}$. -/
theorem hasDerivAt_pertProfileH1 {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : U ∈ Ioo 0 1) :
    HasDerivAt (pertProfileH1 n)
      ((1 - U ^ n + (1 - (2 + (n : ℝ)) * U ^ n) * pertProfileH1 n U) / (U * (U ^ n - 1))) U := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p : ℝ := ((1 : ℝ) + n) / n
  let f : ℝ → ℝ := fun s ↦ (1 - s ^ n) ^ p
  have h1Un_pos : 0 < 1 - U ^ n := sub_pos.mpr (pow_lt_one₀ hU.1.le hU.2 (by omega))
  have hfU_pos : 0 < f U := Real.rpow_pos_of_pos h1Un_pos p
  have hf_cont_Icc : ContinuousOn f (Icc 0 1) := continuousOn_pertIntegrand hn
  have hf_cont_Ioo : ContinuousOn f (Ioo 0 1) := hf_cont_Icc.mono Ioo_subset_Icc_self
  have hI_deriv : HasDerivAt (fun u ↦ ∫ s in u..1, f s) (-f U) U :=
    intervalIntegral.integral_hasDerivAt_left
      ((hf_cont_Icc.mono (Icc_subset_Icc hU.1.le le_rfl)).intervalIntegrable_of_Icc hU.2.le)
      (hf_cont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo U hU)
      (hf_cont_Ioo.continuousAt (Ioo_mem_nhds hU.1 hU.2))
  have hD_deriv : HasDerivAt (fun u ↦ u * f u)
      (f U * (1 - (2 + (n : ℝ)) * U ^ n) / (1 - U ^ n)) U := by
    have h_inner : HasDerivAt (fun u ↦ 1 - u ^ n) (-(n : ℝ) * U ^ (n - 1)) U := by
      simpa [neg_mul] using ((hasDerivAt_id U).fun_pow n).const_sub 1
    refine ((hasDerivAt_id U).mul (h_inner.rpow_const (Or.inl h1Un_pos.ne'))).congr_deriv ?_
    have hrpow_sub : (1 - U ^ n) ^ (p - 1) = f U / (1 - U ^ n) := by
      rw [Real.rpow_sub h1Un_pos, Real.rpow_one]
    have hpow_succ : U * U ^ (n - 1) = U ^ n := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    have hpn : p * (n : ℝ) = 1 + (n : ℝ) := div_mul_cancel₀ _ hnr
    rw [hrpow_sub]
    calc
      1 * f U + U * (-(n : ℝ) * U ^ (n - 1) * p * (f U / (1 - U ^ n)))
          = f U - (p * (n : ℝ)) * (U * U ^ (n - 1)) * (f U / (1 - U ^ n)) := by ring
      _ = f U - (1 + (n : ℝ)) * U ^ n * (f U / (1 - U ^ n)) := by rw [hpn, hpow_succ]
      _ = f U * (1 - (2 + (n : ℝ)) * U ^ n) / (1 - U ^ n) := by field_simp [h1Un_pos.ne']; ring
  refine (hI_deriv.div hD_deriv (mul_ne_zero hU.1.ne' hfU_pos.ne')).congr_deriv ?_
  rw [pertProfileH1_def]
  change (-f U * (U * f U) - (∫ s in U..1, f s) *
      (f U * (1 - (2 + (n : ℝ)) * U ^ n) / (1 - U ^ n))) / (U * f U) ^ 2 =
    (1 - U ^ n + (1 - (2 + (n : ℝ)) * U ^ n) * ((∫ s in U..1, f s) / (U * f U))) /
      (U * (U ^ n - 1))
  have hU1_ne : U ^ n - 1 ≠ 0 := by linarith
  field_simp [hU.1.ne', hfU_pos.ne', h1Un_pos.ne', hU1_ne]; ring

/-- Back-state boundary asymptotic $\lim_{U \to 1^-} h_1(U) = 0$ for $n \ge 1$. -/
theorem tendsto_pertProfileH1_nhdsLT_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (pertProfileH1 n) (𝓝[<] 1) (𝓝 0) := by
  let p : ℝ := ((1 : ℝ) + n) / n
  have hp_nonneg : 0 ≤ p := by positivity
  have hupper_lim : Tendsto (fun U : ℝ ↦ (1 - U) / U) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun U : ℝ ↦ (1 - U) / U) 1 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with U hU
    rw [pertProfileH1_def]
    have h1Un_pos : 0 < 1 - U ^ n := sub_pos.mpr (pow_lt_one₀ hU.1.le hU.2 (by omega))
    refine div_nonneg (intervalIntegral.integral_nonneg hU.2.le fun s hs ↦
      Real.rpow_nonneg (sub_nonneg.mpr (pow_le_one₀ (hU.1.le.trans hs.1) hs.2)) p) ?_
    exact mul_nonneg hU.1.le (Real.rpow_nonneg h1Un_pos.le p)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with U hU
    rw [pertProfileH1_def]
    have h1Un_pos : 0 < 1 - U ^ n := sub_pos.mpr (pow_lt_one₀ hU.1.le hU.2 (by omega))
    have hrpow_pos : 0 < (1 - U ^ n) ^ p := Real.rpow_pos_of_pos h1Un_pos p
    have hint_le : (∫ s in U..1, (1 - s ^ n) ^ p) ≤ (1 - U) * (1 - U ^ n) ^ p := by
      have hle_const : ∀ s ∈ Icc U 1, (1 - s ^ n) ^ p ≤ (1 - U ^ n) ^ p := fun s hs ↦
        Real.rpow_le_rpow (sub_nonneg.mpr (pow_le_one₀ (hU.1.le.trans hs.1) hs.2))
          (sub_le_sub_left (pow_le_pow_left₀ hU.1.le hs.1 n) 1) hp_nonneg
      simpa using intervalIntegral.integral_mono_on (μ := volume) hU.2.le
        (((continuousOn_pertIntegrand hn).mono
          (Icc_subset_Icc hU.1.le le_rfl)).intervalIntegrable_of_Icc hU.2.le)
        intervalIntegrable_const hle_const
    exact (div_le_div_of_nonneg_right hint_le (mul_pos hU.1 hrpow_pos).le).trans_eq
      (mul_div_mul_right (1 - U) U hrpow_pos.ne')

/-- Leading-edge singular blow-up asymptotic $\lim_{U \to 0^+} U h_1(U) = \alpha(n)$ for
$n \ge 1$. -/
theorem tendsto_mul_pertProfileH1_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun U ↦ U * pertProfileH1 n U) (𝓝[>] 0) (𝓝 (pertAlpha n)) := by
  let p : ℝ := ((1 : ℝ) + n) / n
  let f : ℝ → ℝ := fun s ↦ (1 - s ^ n) ^ p
  have hf_int : IntegrableOn f (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]; exact (continuousOn_pertIntegrand hn).integrableOn_Icc
  have hnum_cont : ContinuousOn (fun U ↦ ∫ s in U..1, f s) (Icc 0 1) := by
    simpa [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left hf_int
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT zero_lt_one)
  have hnum_lim : Tendsto (fun U ↦ ∫ s in U..1, f s) (𝓝[>] 0) (𝓝 (pertAlpha n)) :=
    (hnum_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hle_nhds
  have hden_lim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    simpa [f, zero_pow (by omega : n ≠ 0)] using
      (continuousOn_pertIntegrand hn 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left hle_nhds
  have hquot : Tendsto (fun U ↦ (∫ s in U..1, f s) / f U) (𝓝[>] 0) (𝓝 (pertAlpha n / 1)) :=
    hnum_lim.div hden_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with U (hU : 0 < U)
  dsimp only [f, p]
  rw [pertProfileH1_def, mul_div_assoc', mul_div_mul_left _ _ hU.ne']

end Papers.arxiv_2608_23489
