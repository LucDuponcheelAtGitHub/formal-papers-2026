module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09569.LowerBoundMGF
public import Papers.arxiv_2605_09569.LowerBoundRates
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Truncated Chi-Squared and Max-Linear Rate Simplifications

Logarithmic comparison lemmas (`lem_logs`) and the Appendix A.3.1 rate simplifications and
`mainRate`-controlled tail MGF bounds in the truncated-$\chi^2$ and max-linear regimes
(`lem_simplify_s1d1big_truncchi2`, `lem_simplify_s2d2big_maxlin`, `lem_simplify_s2d2big_truncchi2`)
of `arXiv:2605.09569v2`.

## Main declarations

- Monotone $t / \log t$ and `lem_logs`: `strictMonoOn_div_log`, `lem_logs_i`, `lem_logs_ii`.
- $s_2^2 / d_2 \le 2e s_1^2 / d_1$ truncated $\chi^2$: `lem_simplify_s1d1big_truncchi2_rates`,
  `lem_simplify_s1d1big_truncchi2_of_ge`, `lem_simplify_s1d1big_truncchi2`.
- $s_2^2 / d_2 \ge 2e s_1^2 / d_1$ max-linear: `lem_simplify_s2d2big_maxlin_of_ge`,
  `lem_simplify_s2d2big_maxlin`.
- $s_2^2 / d_2 \ge 2e s_1^2 / d_1$ truncated $\chi^2$: `lem_simplify_s2d2big_truncchi2_rates`,
  `lem_simplify_s2d2big_truncchi2_of_ge`, `lem_simplify_s2d2big_truncchi2`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Appendix A.3.1
(`lem_simplify_s1d1big_truncchi2`, `lem_simplify_s2d2big_maxlin`, `lem_simplify_s2d2big_truncchi2`)
and Appendix C (`lem_logs`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

/-! ### Monotonicity of $t / \log t$ and Appendix C `lem_logs` -/
section LemLogs

lemma strictMonoOn_div_log :
    StrictMonoOn (fun t : ℝ ↦ t / Real.log t) (Set.Ici (Real.exp 1)) := by
  have hconv : Convex ℝ (Set.Ici (Real.exp 1)) := convex_Ici _
  refine strictMonoOn_of_deriv_pos hconv ?_ ?_
  · refine continuousOn_id.div (Real.continuousOn_log.mono fun t ht ↦ ?_) fun t ht ↦ ?_
    · exact (lt_of_lt_of_le (Real.exp_pos 1) ht).ne'
    · have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      exact (Real.log_pos (he1.trans_le ht)).ne'
  · intro t ht
    rw [interior_Ici] at ht
    have ht_e : Real.exp 1 < t := ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 1) ht_e
    have hlog_gt1 : 1 < Real.log t := by simpa using Real.log_lt_log (Real.exp_pos 1) ht_e
    have hlog_ne : Real.log t ≠ 0 := (zero_lt_one.trans hlog_gt1).ne'
    have hderiv : HasDerivAt (fun x ↦ x / Real.log x)
        ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') hlog_ne
    rw [hderiv.deriv]
    have hnum : 0 < 1 * Real.log t - t * t⁻¹ := by
      rw [one_mul, mul_inv_cancel₀ ht_pos.ne']; linarith
    exact div_pos hnum (sq_pos_of_pos (zero_lt_one.trans hlog_gt1))

/-- Appendix C `lem_logs.(i)`: for $x, y > e$, if $x / \log x \le y / 2$ then $x \le y \log y$. -/
lemma lem_logs_i {x y : ℝ} (hx : Real.exp 1 < x) (hy : Real.exp 1 < y)
    (h : x / Real.log x ≤ y / 2) : x ≤ y * Real.log y := by
  by_contra hlt
  push Not at hlt
  have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy
  have hlogy1 : 1 < Real.log y := by simpa using Real.log_lt_log (Real.exp_pos 1) hy
  have hylog_ge : Real.exp 1 ≤ y * Real.log y :=
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ y * Real.log y := mul_le_mul hy.le hlogy1.le zero_le_one hy_pos.le
  have hylog_mem : y * Real.log y ∈ Set.Ici (Real.exp 1) := hylog_ge
  have hx_mem : x ∈ Set.Ici (Real.exp 1) := hx.le
  have hmono : (y * Real.log y) / Real.log (y * Real.log y) < x / Real.log x :=
    strictMonoOn_div_log hylog_mem hx_mem hlt
  have hlog_mul : Real.log (y * Real.log y) = Real.log y + Real.log (Real.log y) :=
    Real.log_mul hy_pos.ne' (zero_lt_one.trans hlogy1).ne'
  have hlog_log : Real.log (Real.log y) < Real.log y := by
    have h1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogy1)
    linarith
  have hlog_pos : 0 < Real.log (y * Real.log y) := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    exact Real.log_pos (he1.trans_le hylog_ge)
  have hfrac : y / 2 < (y * Real.log y) / Real.log (y * Real.log y) := by
    rw [div_lt_div_iff₀ zero_lt_two hlog_pos]
    nlinarith only [hlog_mul, hlog_log, hy_pos]
  linarith

/-- Appendix C `lem_logs.(ii)`: for $x, y > e$, if $y \le x / \log x$ then $y \log y \le x$. -/
lemma lem_logs_ii {x y : ℝ} (hx : Real.exp 1 < x) (hy : Real.exp 1 < y)
    (h : y ≤ x / Real.log x) : y * Real.log y ≤ x := by
  by_contra hlt
  push Not at hlt
  have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy
  have hlogy1 : 1 < Real.log y := by simpa using Real.log_lt_log (Real.exp_pos 1) hy
  have hylog_ge : Real.exp 1 ≤ y * Real.log y :=
    calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ ≤ y * Real.log y := mul_le_mul hy.le hlogy1.le zero_le_one hy_pos.le
  have hmono : x / Real.log x < (y * Real.log y) / Real.log (y * Real.log y) :=
    strictMonoOn_div_log hx.le hylog_ge hlt
  have hlog_mul : Real.log (y * Real.log y) = Real.log y + Real.log (Real.log y) :=
    Real.log_mul hy_pos.ne' (zero_lt_one.trans hlogy1).ne'
  have hlog_log : 0 < Real.log (Real.log y) := Real.log_pos hlogy1
  have hlog_pos : 0 < Real.log (y * Real.log y) := by linarith
  have hfrac : (y * Real.log y) / Real.log (y * Real.log y) < y := by
    rw [div_lt_iff₀ hlog_pos]
    nlinarith only [hlog_mul, hlog_log, hy_pos]
  linarith

end LemLogs

/-! ### Shared Truncated-$\chi^2$ Threshold Lower Bounds -/
section SharedTruncBounds

private lemma trunc_branch_s1_ge {c_μ : ℝ} (hcμ : 0 < c_μ) {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hd₁s₁ : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁) :
    (min 1 (c_μ / 2) / 3) * psi s₁ s₂ d₁ d₂ ≤
      (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hd₁_e : Real.exp 1 * s₁ ≤ d₁ := by nlinarith only [hd₁s₁, he1, hs₁p]
  have hd₁_sq : (2 * Real.exp 1) ^ 2 ≤ (d₁ : ℝ) / s₁ := (le_div_iff₀ hs₁p).mpr hd₁s₁
  have hlog_half : Real.log ((d₁ : ℝ) / s₁) / 2 ≤ Real.log ((d₁ : ℝ) / s₁ / (2 * Real.exp 1)) :=
    log_div_ge_half_log (by linarith only [he1]) hd₁_sq
  have hdiv_eq : (d₁ : ℝ) / s₁ / (2 * Real.exp 1) = (d₁ : ℝ) / (2 * Real.exp 1 * s₁) := by
    rw [div_div, mul_comm (s₁ : ℝ)]
  rw [hdiv_eq] at hlog_half
  have hlog_d1_nn : 0 ≤ Real.log ((d₁ : ℝ) / s₁) :=
    Real.log_nonneg ((one_le_div hs₁p).mpr (by nlinarith only [hd₁_e, he1, hs₁p]))
  let m : ℝ := min 1 (c_μ / 2)
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm_c : 2 * m ≤ c_μ := by linarith only [min_le_right 1 (c_μ / 2)]
  have hconc := mul_log_one_add_le_log_one_add_mul
    (x := (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))
    (by positivity) hm0 hm1
  have harg_le : m * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) ≤
      c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) := by
    calc m * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))
        = (2 * m) * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) * (Real.log ((d₁ : ℝ) / s₁) / 2) := by ring
      _ ≤ c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) := by
          gcongr
  have hlog_mono : Real.log (1 + m * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))) ≤
      Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) := by
    refine Real.log_le_log (by positivity) (by linarith only [harg_le])
  have hm_psi : m * psiAsymp s₁ s₂ d₁ d₂ ≤
      (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) := by
    calc m * psiAsymp s₁ s₂ d₁ d₂
        = (s₁ : ℝ)⁻¹ * (m * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) / s₁))) := by rw [psiAsymp_def]; ring
      _ ≤ (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
            Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) := by
          gcongr; exact hconc.trans hlog_mono
  have hpsi3 := psi_le_three_mul_psiAsymp (s₂ := s₂) (d₂ := d₂) hs₁ hd₁_e
  have h3 : (m / 3) * psi s₁ s₂ d₁ d₂ ≤ m * psiAsymp s₁ s₂ d₁ d₂ := by
    calc (m / 3) * psi s₁ s₂ d₁ d₂ ≤ (m / 3) * (3 * psiAsymp s₁ s₂ d₁ d₂) := by gcongr
      _ = m * psiAsymp s₁ s₂ d₁ d₂ := by ring
  exact h3.trans hm_psi

private lemma trunc_branch_s2_ge {c_μ bar_c : ℝ} (hcμ : 0 < c_μ) (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) {s₁ s₂ d₁ d₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hd₂_exp : Real.exp 1 * s₂ ≤ d₂)
    (hd₂_c : (min 1 (c_μ / 4))⁻¹ ^ 2 * s₂ ≤ d₂) :
    (min 1 (c_μ / 4) / 12) * psi s₂ s₁ d₂ d₁ ≤
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
        Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
          Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)))) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂p : (0 : ℝ) < d₂ := by nlinarith only [hd₂_exp, Real.exp_pos 1, hs₂p]
  obtain ⟨hz_ge, h4log, hL_quarter⟩ := sparse_ratio_facts hbar0 hbar1 hs₁ hs₂ hsparse
  set z : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
  set L : ℝ := Real.log z
  have hz2 : 2 ≤ z := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have h2e : (2 : ℝ) ≤ 2 * Real.exp 1 := by linarith only [he1]
    have hpow : (2 : ℝ) ≤ (2 * Real.exp 1) ^ (4 : ℕ) :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2e 4)
    exact hpow.trans hz_ge
  have hlog1z : Real.log (1 + z) / 2 ≤ L := by
    linarith only [log_one_add_le_two_mul_log hz2]
  have hL_pos : 0 < L := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have hlog2e : 1 < Real.log (2 * Real.exp 1) := by
      simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith only [he1])
    linarith only [h4log, hlog2e]
  let m₁ : ℝ := min 1 (c_μ / 4)
  have hm₁_pos : 0 < m₁ := by positivity
  have hm₁_le1 : m₁ ≤ 1 := min_le_left _ _
  have hm₁_c : 4 * m₁ ≤ c_μ := by linarith only [min_le_right 1 (c_μ / 4)]
  have hd₂_inv : m₁⁻¹ ^ 2 ≤ (d₂ : ℝ) / s₂ := (le_div_iff₀ hs₂p).mpr hd₂_c
  have hd₂_e : Real.exp 1 ≤ (d₂ : ℝ) / s₂ := (le_div_iff₀ hs₂p).mpr hd₂_exp
  have hlog_d₂_ge1 : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by
    simpa using Real.log_le_log (Real.exp_pos 1) hd₂_e
  have hlog_half_d₂ : Real.log ((d₂ : ℝ) / s₂) / 2 ≤ Real.log (m₁ * ((d₂ : ℝ) / s₂)) :=
    log_mul_ge_half_log hm₁_pos hm₁_le1 hd₂_inv
  have hprod_le : m₁ * ((d₂ : ℝ) / s₂) ≤
      c_μ * ((d₂ : ℝ) / (s₂ * L)) *
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)) := by
    calc m₁ * ((d₂ : ℝ) / s₂)
        = (4 * m₁) * ((d₂ : ℝ) / (s₂ * L)) * (L / 4) := by field_simp [hs₂p.ne', hL_pos.ne']
      _ ≤ c_μ * ((d₂ : ℝ) / (s₂ * L)) *
            Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)) := by
          gcongr
  have hlog_d2_inner : Real.log ((d₂ : ℝ) / s₂) / 2 ≤
      Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) := by
    have h1 : Real.log (m₁ * ((d₂ : ℝ) / s₂)) ≤
        Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
          Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) :=
      Real.log_le_log (by positivity) (by linarith only [hprod_le])
    exact hlog_half_d₂.trans h1
  have hlog_add_le : Real.log (1 + z * Real.log ((d₂ : ℝ) / s₂)) ≤
      Real.log (1 + z) * Real.log ((d₂ : ℝ) / s₂) := by
    have hz_nn : 0 ≤ z := by positivity
    simpa [mul_comm] using log_one_add_mul_le_mul_log_one_add hz_nn hlog_d₂_ge1
  have hlog1z_nn : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith only [hz2])
  have hmul : Real.log (1 + z * Real.log ((d₂ : ℝ) / s₂)) / 4 ≤
      L * Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) := by
    calc Real.log (1 + z * Real.log ((d₂ : ℝ) / s₂)) / 4
        ≤ (Real.log (1 + z) * Real.log ((d₂ : ℝ) / s₂)) / 4 := by gcongr
      _ = (Real.log (1 + z) / 2) * (Real.log ((d₂ : ℝ) / s₂) / 2) := by ring
      _ ≤ L * Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
            Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) :=
          mul_le_mul hlog1z hlog_d2_inner (by positivity) hL_pos.le
  have hpsi_asymp : psiAsymp s₂ s₁ d₂ d₁ / 4 ≤
      L / s₂ * Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) := by
    rw [psiAsymp_def]
    calc (s₂ : ℝ)⁻¹ * Real.log (1 + z * Real.log ((d₂ : ℝ) / s₂)) / 4
        = (s₂ : ℝ)⁻¹ * (Real.log (1 + z * Real.log ((d₂ : ℝ) / s₂)) / 4) := by ring
      _ ≤ (s₂ : ℝ)⁻¹ * (L * Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
            Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)))) := by
          gcongr
      _ = L / s₂ * Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * L)) *
            Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L))) := by ring
  have hpsi3 := psi_le_three_mul_psiAsymp (s₂ := s₁) (d₂ := d₁) hs₂ hd₂_exp
  have h12 : (m₁ / 12) * psi s₂ s₁ d₂ d₁ ≤ psiAsymp s₂ s₁ d₂ d₁ / 4 := by
    have h1 : m₁ * (psi s₂ s₁ d₂ d₁ / 12) ≤ 1 * (psi s₂ s₁ d₂ d₁ / 12) :=
      mul_le_mul_of_nonneg_right hm₁_le1 (by positivity [psi_nonneg s₂ s₁ d₂ d₁])
    have h2 : psi s₂ s₁ d₂ d₁ / 12 ≤ psiAsymp s₂ s₁ d₂ d₁ / 4 := by linarith only [hpsi3]
    linarith only [h1, h2]
  exact h12.trans hpsi_asymp

end SharedTruncBounds

/-! ### Truncated $\chi^2$ ($s_2^2 / d_2 \le 2e s_1^2 / d_1$) Simplification -/
section S1D1BigTruncChi2

/-- Rate simplification when $s_2^2 / d_2 \le 2e s_1^2 / d_1$
(`lem_simplify_s1d1big_truncchi2` Part 2). -/
theorem lem_simplify_s1d1big_truncchi2_rates {bar_c : ℝ} (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ c' > (0 : ℝ), c' ≤ 1 / 256 ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ →
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ →
        if (s₁ : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) then
          min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤
            2 * mainRate s₁ s₂ d₁ d₂
        else
          min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤
            2 * mainRate s₁ s₂ d₁ d₂ := by
  refine ⟨1 / 256, by norm_num, le_rfl, fun {s₁ s₂ d₁ d₂} hs₁ hs₂ hs₁c hs₂c hsparse hs2d2 ↦ ?_⟩
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_256 : (256 : ℝ) ≤ (d₁ : ℝ) / s₁ := by
    rw [le_div_iff₀ hs₁p]; linarith only [hs₁c]
  have hd₂_256 : (256 : ℝ) ≤ (d₂ : ℝ) / s₂ := by
    rw [le_div_iff₀ hs₂p]; linarith only [hs₂c]
  have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have hd₁_e : Real.exp 1 * s₁ ≤ d₁ := by
    have : Real.exp 1 ≤ (d₁ : ℝ) / s₁ := by linarith only [he4, hd₁_256]
    exact (le_div_iff₀ hs₁p).mp this
  have hd₂_e : Real.exp 1 * s₂ ≤ d₂ := by
    have : Real.exp 1 ≤ (d₂ : ℝ) / s₂ := by linarith only [he4, hd₂_256]
    exact (le_div_iff₀ hs₂p).mp this
  have hd₁_gt_e : Real.exp 1 < (d₁ : ℝ) / s₁ := by linarith only [he4, hd₁_256]
  have hd₁s₁_ge : s₁ ≤ d₁ := by exact_mod_cast (by linarith only [hs₁c] : (s₁ : ℝ) ≤ d₁)
  have hd₂s₂_ge : s₂ ≤ d₂ := by exact_mod_cast (by linarith only [hs₂c] : (s₂ : ℝ) ≤ d₂)
  obtain ⟨hz_ge, h4log, _⟩ := sparse_ratio_facts hbar0 hbar1 hs₁ hs₂ hsparse
  set z : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
  set L : ℝ := Real.log z
  have hz_gt_e : Real.exp 1 < z := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have h2e : 2 ≤ 2 * Real.exp 1 := by linarith only [he1]
    have hlt : Real.exp 1 < (2 * Real.exp 1) ^ (4 : ℕ) := by
      have h1 : Real.exp 1 < 2 * Real.exp 1 := by linarith only [Real.exp_pos 1]
      have h2 : 2 * Real.exp 1 ≤ (2 * Real.exp 1) ^ (4 : ℕ) :=
        le_self_pow₀ (by linarith only [h2e]) (by norm_num)
      exact h1.trans_le h2
    exact hlt.trans_le hz_ge
  have hL_pos : 0 < L := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr one_pos) hz_gt_e)
  have of_phi_or_sum : ∀ {x y : ℝ}, x ≤ 2 * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) →
      min x (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤ 2 * mainRate s₁ s₂ d₁ d₂ := by
    intro x y hx
    rw [mainRate_def]
    rcases min_cases (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁)
        (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact (min_le_left _ _).trans hx
    · rw [hm]
      have hmin_nn : 0 ≤ min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) :=
        le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _)
      exact (min_le_right _ _).trans (le_mul_of_one_le_left hmin_nn (by norm_num))
  split_ifs with hcase
  · have hratio : (d₁ : ℝ) / s₁ ≤ z / L := by
      calc (d₁ : ℝ) / s₁ = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * s₁ := by field_simp [hs₁p.ne']
        _ ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (s₂ / L) := by gcongr
        _ = z / L := by dsimp [z]; ring
    have hlog_ineq := lem_logs_ii hz_gt_e hd₁_gt_e hratio
    have hinv_le : (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) ≤ (s₁ : ℝ)⁻¹ := by
      have hz_eq : (d₁ : ℝ) / s₁ * Real.log ((d₁ : ℝ) / s₁) ≤ (d₁ : ℝ) / s₁ * (s₂ / s₁) := by
        convert hlog_ineq using 1; dsimp [z]; ring
      have hs_log : Real.log ((d₁ : ℝ) / s₁) ≤ (s₂ : ℝ) / s₁ := by
        exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (d₁ : ℝ) / s₁)).mp hz_eq
      rw [← div_eq_inv_mul, div_le_iff₀ hs₂p]
      calc Real.log ((d₁ : ℝ) / s₁) ≤ (s₂ : ℝ) / s₁ := hs_log
        _ = (s₁ : ℝ)⁻¹ * s₂ := by ring
    have hbeta21 : beta s₂ s₁ d₂ d₁ ≤ 2 * (s₁ : ℝ)⁻¹ :=
      (beta_le_two_mul_inv_log hs₁ hd₁_e).trans (mul_le_mul_of_nonneg_left hinv_le zero_le_two)
    have hch_ge : s₁ * Real.log ((d₁ : ℝ) / s₁) ≤ Real.log (Real.exp 1 * d₁.choose s₁) := by
      linarith only [one_add_mul_log_div_le_log_exp_mul_choose hs₁ hd₁s₁_ge]
    have hlog_d1_ge1 : 1 ≤ Real.log ((d₁ : ℝ) / s₁) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hd₁_gt_e.le
    have hd2_s2 : 16 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) := by
      have h1 : (d₁ : ℝ) / (2 * Real.exp 1 * s₁) ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hs2d2
          (by positivity : 0 ≤ (d₁ : ℝ) * (d₂ : ℝ) / (2 * Real.exp 1 * s₁ * (s₂ : ℝ) ^ 2))
        have hl : (s₂ : ℝ) ^ 2 / d₂ *
            ((d₁ : ℝ) * d₂ / (2 * Real.exp 1 * s₁ * (s₂ : ℝ) ^ 2)) =
            (d₁ : ℝ) / (2 * Real.exp 1 * s₁) := by
          have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hd₂s₂_ge)
          field_simp [hs₂p.ne', hd₂p.ne', hs₁p.ne', Real.exp_ne_zero]
        have hr : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ *
            ((d₁ : ℝ) * d₂ / (2 * Real.exp 1 * s₁ * (s₂ : ℝ) ^ 2)) =
            (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 := by
          have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hd₁s₁_ge)
          field_simp [hs₂p.ne', hd₁p.ne', hs₁p.ne', Real.exp_ne_zero]
        linarith only [hm, hl, hr]
      have h2 : (16 : ℝ) ≤ (d₁ : ℝ) / (2 * Real.exp 1 * s₁) := by
        rw [le_div_iff₀ (by positivity)]
        have : 16 * (2 * Real.exp 1) ≤ 256 := by nlinarith only [he4]
        nlinarith only [this, hd₁_256, (le_div_iff₀ hs₁p).mp hd₁_256]
      calc (16 : ℝ) ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 := h2.trans h1
        _ = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * (s₁ * 1) := by ring
        _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * (s₁ * Real.log ((d₁ : ℝ) / s₁)) := by gcongr
        _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) := by gcongr
    have hlog9 :
        2 ≤ Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁)) := by
      have hexp2 : Real.exp (2 : ℝ) < 16 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [he4, Real.exp_pos 1]
      have h1 :
          Real.exp 2 ≤ 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (Real.exp 1 * d₁.choose s₁) := by
        linarith only [hexp2, hd2_s2]
      simpa using Real.log_le_log (Real.exp_pos 2) h1
    have hpsi12_lb : 2 * (s₁ : ℝ)⁻¹ ≤ psi s₁ s₂ d₁ d₂ := by
      rw [psi_def]; linarith only [mul_le_mul_of_nonneg_left hlog9 (inv_nonneg.mpr hs₁p.le)]
    exact of_phi_or_sum (y := 0) (by linarith only [hbeta21, hpsi12_lb, psi_nonneg s₂ s₁ d₂ d₁])
  · push Not at hcase
    have hd₁p : (0 : ℝ) < d₁ := by nlinarith only [hd₁_e, Real.exp_pos 1, hs₁p]
    have hd₂p : (0 : ℝ) < d₂ := by nlinarith only [hd₂_e, Real.exp_pos 1, hs₂p]
    have hratio : z / L ≤ (2 * ((d₁ : ℝ) / s₁)) / 2 := by
      have h1 : z / L < (d₁ : ℝ) / s₁ := by
        calc z / L = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (s₂ / L) := by dsimp [z]; ring
          _ < (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * s₁ := by gcongr
          _ = (d₁ : ℝ) / s₁ := by field_simp [hs₁p.ne']
      linarith only [h1]
    have h2d1_e : Real.exp 1 < 2 * ((d₁ : ℝ) / s₁) := by linarith only [hd₁_gt_e, Real.exp_pos 1]
    have hlogs := lem_logs_i hz_gt_e h2d1_e hratio
    have hlog_2 : Real.log (2 * ((d₁ : ℝ) / s₁)) ≤ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      have h2 : (2 : ℝ) ≤ (d₁ : ℝ) / s₁ := by linarith only [hd₁_256]
      rw [Real.log_mul two_ne_zero (by positivity)]
      have hlog2_le : Real.log 2 ≤ Real.log ((d₁ : ℝ) / s₁) :=
        Real.log_le_log zero_lt_two h2
      linarith only [hlog2_le]
    have hs2_le : (s₂ : ℝ) ≤ 4 * s₁ * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 :
          (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 ≤ (2 * ((d₁ : ℝ) / s₁)) * (2 * Real.log ((d₁ : ℝ) / s₁)) :=
        hlogs.trans (mul_le_mul_of_nonneg_left hlog_2 (by positivity))
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (s₁ : ℝ) ^ 2 / d₁)
      have hl : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * ((s₁ : ℝ) ^ 2 / d₁) = s₂ := by
        field_simp [hs₁p.ne', hd₁p.ne']
      have hr : (2 * ((d₁ : ℝ) / s₁)) * (2 * Real.log ((d₁ : ℝ) / s₁)) * ((s₁ : ℝ) ^ 2 / d₁) =
          4 * s₁ * Real.log ((d₁ : ℝ) / s₁) := by field_simp [hs₁p.ne', hd₁p.ne']; ring
      linarith only [hmul, hl, hr]
    have hprod_lb :
        (d₂ : ℝ) / (4 * s₂) ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      have h1 : (1 : ℝ) / 4 ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂ := by
        rw [le_div_iff₀ hs₂p]; linarith only [hs2_le]
      calc (d₂ : ℝ) / (4 * s₂) = ((d₂ : ℝ) / s₂) * (1 / 4) := by ring
        _ ≤ ((d₂ : ℝ) / s₂) * (s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
        _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hrpow : ((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4) ≤ (d₂ : ℝ) / (4 * s₂) := by
      have hd2p : 0 < (d₂ : ℝ) / s₂ := by positivity
      have h256 : (4 : ℝ) ≤ ((d₂ : ℝ) / s₂) ^ ((1 : ℝ) / 4) := by
        have h4 : (4 : ℝ) = (256 : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        conv_lhs => rw [h4]
        gcongr
      have hadd : ((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4) * ((d₂ : ℝ) / s₂) ^ ((1 : ℝ) / 4) =
          (d₂ : ℝ) / s₂ := by
        rw [← Real.rpow_add hd2p]; norm_num
      have hm := mul_le_mul_of_nonneg_left h256 (Real.rpow_nonneg hd2p.le ((3 : ℝ) / 4))
      rw [show (d₂ : ℝ) / (4 * s₂) = ((d₂ : ℝ) / s₂) / 4 by ring]
      linarith only [hm, hadd]
    have hpsi12_lb : (3 / 4 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤ psi s₁ s₂ d₁ d₂ := by
      have h1 : Real.log (((d₂ : ℝ) / s₂) ^ ((3 : ℝ) / 4)) ≤
          Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) := by
        refine Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) ?_
        linarith only [hrpow, hprod_lb]
      rw [Real.log_rpow (by positivity)] at h1
      calc (3 / 4 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
          = (s₁ : ℝ)⁻¹ * ((3 / 4 : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by ring
        _ ≤ (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) :=
            by gcongr
        _ = psiAsymp s₁ s₂ d₁ d₂ := (psiAsymp_def _ _ _ _).symm
        _ ≤ psi s₁ s₂ d₁ d₂ := psiAsymp_le_psi hs₁ hd₁s₁_ge
    have hbeta12_ub : beta s₁ s₂ d₁ d₂ ≤ (6 / 5 : ℝ) * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) := by
      have hlog5 : 5 ≤ Real.log ((d₂ : ℝ) / s₂) := by
        have h150 : Real.exp 5 < 256 := by
          rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add,
            Real.exp_add, Real.exp_add]
          have h272 : Real.exp 1 < 2.75 := by linarith only [Real.exp_one_lt_d9]
          have he0 : 0 < Real.exp 1 := Real.exp_pos 1
          have hexp2 : Real.exp 1 * Real.exp 1 < 8 := by nlinarith only [h272, he0]
          have hexp4 : (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) < 64 := by
            nlinarith only [hexp2, he0]
          nlinarith only [h272, hexp4, he0]
        simpa using Real.log_le_log (Real.exp_pos 5) (h150.le.trans hd₂_256)
      have hch := log_choose_le_mul_log_exp_mul_div hd₂s₂_ge
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at hch
      have hch' : Real.log (d₂.choose s₂ : ℝ) ≤
          (6 / 5 : ℝ) * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by
        calc Real.log (d₂.choose s₂ : ℝ)
            ≤ (s₂ : ℝ) * (1 + Real.log ((d₂ : ℝ) / s₂)) := hch
          _ ≤ (s₂ : ℝ) * (6 / 5 * Real.log ((d₂ : ℝ) / s₂)) := by gcongr; linarith only [hlog5]
          _ = (6 / 5 : ℝ) * ((s₂ : ℝ) * Real.log ((d₂ : ℝ) / s₂)) := by ring
      rw [beta_def]; split_ifs
      · have h1 := mul_le_mul_of_nonneg_left hch' (by positivity : 0 ≤ ((s₁ : ℝ) * s₂)⁻¹)
        refine h1.trans_eq ?_
        rw [mul_inv]; field_simp [hs₂p.ne', hs₁p.ne']
      · positivity [Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hd₂s₂_ge))]
    have hbeta_psi : beta s₁ s₂ d₁ d₂ ≤ 2 * psi s₁ s₂ d₁ d₂ := by
      linarith only [hpsi12_lb, hbeta12_ub, psi_nonneg s₁ s₂ d₁ d₂]
    exact of_phi_or_sum (y := 0) (by linarith only [hbeta_psi, psi_nonneg s₂ s₁ d₂ d₁])

/-- Parameterized $s_2^2 / d_2 \le 2e s_1^2 / d_1$ truncated-$\chi^2$ tail MGF lower bound
in terms of `mainRate`, holding for every $C_* \ge C_0$ (`lem_simplify_s1d1big_truncchi2`
Part 1). -/
theorem lem_simplify_s1d1big_truncchi2_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      2 * Real.exp 1 < C₀ ∧ c' ≤ 1 / 256 ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_raw, hc_raw0, hC1, hC2, hgen⟩ :=
    lem_lb_s1d1big_truncchi2_of_ge hα hbar0 hbar1
  let m : ℝ := min (min 1 (c_raw / 2) / 3) (min 1 (c_raw / 4) / 12)
  have hm0 : 0 < m := by positivity
  let c_μ : ℝ := m / 2
  let m₁ : ℝ := min 1 (c_raw / 4)
  have hm₁0 : 0 < m₁ := by positivity
  let c' : ℝ := min (1 / 256) (min (1 / (2 * Real.exp 1) ^ 2) (1 / (m₁⁻¹ ^ 2)))
  have hc'0 : 0 < c' := by positivity
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hC2e : 2 * Real.exp 1 < C₀ := by
    have : 2 * Real.exp 1 < 2 * Real.exp 1 ^ 2 := by nlinarith only [he1]
    exact this.trans_le hC1
  refine ⟨C₀, hC₀1, c_μ, by positivity, c', hc'0, hC2e, min_le_left _ _, ?_⟩
  intro C_star hC s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2 μ hμ
  set A : Finset ℕ := (Finset.Icc 1 s₁).filter fun k : ℕ ↦
    C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
  by_cases hAne : A.Nonempty
  · obtain ⟨k, hk⟩ := hAne
    have hmem := (Finset.mem_filter.mp hk).2
    have hk_s1 : (k : ℝ) ≤ s₁ := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hlow : C_star * (s₁ : ℝ) ^ 2 / d₁ ≤
        min (s₁ : ℝ) ((s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) :=
      le_min (hmem.1.trans hk_s1) (hmem.1.trans hmem.2)
    have h2M := two_mul_rateS1D1Big_ge hc_raw0 hbar0 hbar1 hs₁ hs₂ hs₂d hsparse hs2d2
      (hC1.trans hC) (hC2.trans hC) hlow
    have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
    have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
    have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    have hd₁s₁ : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁ := by
      have hc'1 : c' ≤ 1 / (2 * Real.exp 1) ^ 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h1 : (s₁ : ℝ) ≤ (1 / (2 * Real.exp 1) ^ 2) * d₁ :=
        hs₁c.trans (mul_le_mul_of_nonneg_right hc'1 (by positivity))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * Real.exp 1) ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
    have hd₂_exp : Real.exp 1 * s₂ ≤ d₂ := by
      have hc'00 : c' ≤ 1 / 256 := min_le_left _ _
      have h1 : (s₂ : ℝ) ≤ (1 / 256) * d₂ :=
        hs₂c.trans (mul_le_mul_of_nonneg_right hc'00 (by positivity))
      nlinarith only [h1, he4]
    have hd₂_c : m₁⁻¹ ^ 2 * s₂ ≤ d₂ := by
      have hc'2 : c' ≤ 1 / (m₁⁻¹ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : (s₂ : ℝ) ≤ (1 / m₁⁻¹ ^ 2) * d₂ :=
        hs₂c.trans (mul_le_mul_of_nonneg_right hc'2 (by positivity))
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ m₁⁻¹ ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
    have hb1 := trunc_branch_s1_ge (d₂ := d₂) hc_raw0 hs₁ hs₂ hd₁s₁
    have hb2 := trunc_branch_s2_ge hc_raw0 hbar0 hbar1 hs₁ hs₂ hsparse hd₂_exp hd₂_c
    have hmain_le : mainRate s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
      rw [mainRate_def]; exact min_le_left _ _
    have hm_le_M : c_μ * mainRate s₁ s₂ d₁ d₂ ≤ rateS1D1Big c_raw s₁ s₂ d₁ d₂ := by
      have h1 : m * mainRate s₁ s₂ d₁ d₂ ≤ 2 * rateS1D1Big c_raw s₁ s₂ d₁ d₂ := by
        calc m * mainRate s₁ s₂ d₁ d₂
            ≤ m * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) := by gcongr
          _ ≤ (min 1 (c_raw / 2) / 3) * psi s₁ s₂ d₁ d₂ +
                (min 1 (c_raw / 4) / 12) * psi s₂ s₁ d₂ d₁ := by
              have ha := mul_le_mul_of_nonneg_right (min_le_left (min 1 (c_raw / 2) / 3)
                (min 1 (c_raw / 4) / 12)) (psi_nonneg s₁ s₂ d₁ d₂)
              have hb := mul_le_mul_of_nonneg_right (min_le_right (min 1 (c_raw / 2) / 3)
                (min 1 (c_raw / 4) / 12)) (psi_nonneg s₂ s₁ d₂ d₁)
              linarith only [ha, hb]
          _ ≤ _ := (add_le_add hb1 hb2).trans h2M
      calc c_μ * mainRate s₁ s₂ d₁ d₂ = (m * mainRate s₁ s₂ d₁ d₂) / 2 := by dsimp [c_μ]; ring
        _ ≤ (2 * rateS1D1Big c_raw s₁ s₂ d₁ d₂) / 2 := by gcongr
        _ = rateS1D1Big c_raw s₁ s₂ d₁ d₂ := by ring
    exact hgen hC hs₁ hs₁d hs₂ hs₂d hsparse hs2d2 (hμ.trans hm_le_M)
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    rw [show A = ∅ from hAne, binomProdSum_def, Finset.sum_empty]
    exact hα

/-- Truncated-$\chi^2$ tail MGF lower bound when $s_2^2 / d_2 \le 2e s_1^2 / d_1$
(`lem_simplify_s1d1big_truncchi2` Part 1). -/
theorem lem_simplify_s1d1big_truncchi2 {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, _, _, hgen⟩ :=
    lem_simplify_s1d1big_truncchi2_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, fun hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2 ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2⟩

end S1D1BigTruncChi2

/-! ### Max-Linear ($s_2^2 / d_2 \ge 2e s_1^2 / d_1$) Simplification -/
section S2D2BigMaxLin

/-- Parameterized max-linear tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$
in terms of `mainRate`, holding for every $C_* \ge C_0$ (`lem_simplify_s2d2big_maxlin`). -/
theorem lem_simplify_s2d2big_maxlin_of_ge {α : ℝ} (hα : 0 < α) :
    ∃ C₀ ≥ (1 : ℝ), 2 * Real.exp 1 < C₀ ∧ 8 * Real.exp 1 ^ 2 ≤ C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star → ∃ c_μ > (0 : ℝ),
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                    Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))) < α := by
  obtain ⟨C_raw, hCraw1, hCraw2e, hCraw_2e2, hgen⟩ := lem_lb_s2d2big_maxlin_of_ge hα
  let C₀ : ℝ := max C_raw (8 * Real.exp 1 ^ 2)
  refine ⟨C₀, hCraw1.trans (le_max_left _ _), hCraw2e.trans_le (le_max_left _ _),
    le_max_right _ _, ?_⟩
  intro C_star hC
  have hC_raw : C_raw ≤ C_star := (le_max_left _ _).trans hC
  have hC_8e2 : 8 * Real.exp 1 ^ 2 ≤ C_star := (le_max_right _ _).trans hC
  obtain ⟨c'_μ, hc'0, hbound⟩ := hgen hC_raw
  let K : ℝ := max (Real.log (1 + C_star)) 2
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  let c_μ : ℝ := c'_μ / K
  refine ⟨c_μ, by positivity, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs2d2 μ hμ
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hC_2e2 : 2 * Real.exp 1 ^ 2 ≤ C_star := by nlinarith only [hC_8e2, he1]
  have hC_ge_e : Real.exp 1 ≤ C_star / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hC_2e2]
  set M : ℝ := max (C_star / (2 * Real.exp 1)) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
  have hlogM_ge1 : 1 ≤ Real.log M := by
    have h1 : Real.exp 1 ≤ M := hC_ge_e.trans (le_max_left _ _)
    simpa using Real.log_le_log (Real.exp_pos 1) h1
  have hlog_phi : Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) ≤ K * Real.log M := by
    rcases le_or_gt ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) C_star with hle | hgt
    · have h1 : Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) ≤ Real.log (1 + C_star) :=
        Real.log_le_log (by positivity) (by linarith only [hle])
      have h2 : Real.log (1 + C_star) ≤ K := le_max_left _ _
      calc Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2) ≤ K := h1.trans h2
        _ = K * 1 := (mul_one K).symm
        _ ≤ K * Real.log M := by gcongr
    · set x : ℝ := (d₁ : ℝ) / (s₁ : ℝ) ^ 2
      have hx_ge : 8 * Real.exp 1 ^ 2 < x := hC_8e2.trans_lt hgt
      have hx_1 : 1 ≤ x := by nlinarith only [hx_ge, he1]
      have hx_div : 2 < x / (4 * Real.exp 1 ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; linarith only [hx_ge]
      have hsq : 1 + x ≤ (x / (2 * Real.exp 1)) ^ 2 := by
        have h1 : 2 * x ≤ (x / (2 * Real.exp 1)) ^ 2 := by
          have : (x / (2 * Real.exp 1)) ^ 2 = x * (x / (4 * Real.exp 1 ^ 2)) := by ring
          rw [this]; nlinarith only [hx_div, hx_1]
        linarith only [h1, hx_1]
      have hlog1 : Real.log (1 + x) ≤ 2 * Real.log (x / (2 * Real.exp 1)) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
      have hlog2 : Real.log (x / (2 * Real.exp 1)) ≤ Real.log M := by
        refine Real.log_le_log (by positivity) ?_
        have heq : x / (2 * Real.exp 1) = (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by
          dsimp [x]; ring
        rw [heq]; exact le_max_right _ _
      have hlogM_nn : 0 ≤ Real.log M := zero_le_one.trans hlogM_ge1
      calc Real.log (1 + x) ≤ 2 * Real.log M := hlog1.trans (by gcongr)
        _ ≤ K * Real.log M := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogM_nn
  have hmain_phi : mainRate s₁ s₂ d₁ d₂ ≤ phi s₂ s₁ d₂ d₁ := by
    rw [mainRate_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcμ_nn : 0 ≤ c_μ := div_nonneg hc'0.le hK_pos.le
  have hmu_le : μ ^ 2 ≤ c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) * Real.log M := by
    calc μ ^ 2 ≤ c_μ * phi s₂ s₁ d₂ d₁ :=
          hμ.trans (mul_le_mul_of_nonneg_left hmain_phi hcμ_nn)
      _ = (c'_μ / K) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * Real.log (1 + (d₁ : ℝ) / (s₁ : ℝ) ^ 2)) := by
          rw [phi_def]
      _ ≤ (c'_μ / K) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2 * (K * Real.log M)) := by gcongr
      _ = c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) * Real.log M := by field_simp [hK_pos.ne']
  exact hbound hs₁ hs₁d hs₂ hs₂d hs2d2 hmu_le

/-- Max-linear tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$
(`lem_simplify_s2d2big_maxlin`). -/
theorem lem_simplify_s2d2big_maxlin {α : ℝ} (hα : 0 < α) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                  Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))) < α := by
  obtain ⟨C₀, hC₀1, _, _, hgen⟩ := lem_simplify_s2d2big_maxlin_of_ge hα
  obtain ⟨c_μ, hcμ0, hbound⟩ := hgen (C_star := C₀) le_rfl
  exact ⟨C₀, hC₀1, c_μ, hcμ0, fun hs₁ hs₁d hs₂ hs₂d hs2d2 ↦
    hbound hs₁ hs₁d hs₂ hs₂d hs2d2⟩

end S2D2BigMaxLin

/-! ### Mid-Range Truncated $\chi^2$ ($s_2^2 / d_2 \ge 2e s_1^2 / d_1$) Simplification -/
section S2D2BigTruncChi2

/-- Rate simplification in the mid-range truncated-$\chi^2$ regime $s_2^2 / d_2 \ge 2e s_1^2 / d_1$
(`lem_simplify_s2d2big_truncchi2` Part 2). -/
theorem lem_simplify_s2d2big_truncchi2_rates :
    ∃ c' > (0 : ℝ), c' ≤ 1 / 16 ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ →
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        if (s₂ : ℝ) ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) then
          min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤
            2 * mainRate s₁ s₂ d₁ d₂
        else
          min (psi s₁ s₂ d₁ d₂ + beta s₂ s₁ d₂ d₁) (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤
            2 * mainRate s₁ s₂ d₁ d₂ := by
  refine ⟨1 / 16, by norm_num, le_rfl, fun {s₁ s₂ d₁ d₂} hs₁ hs₂ hs₁c hs₂c ↦ ?_⟩
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have hd₁_e : Real.exp 1 * s₁ ≤ d₁ := by nlinarith only [hs₁c, he4]
  have hd₂_e : Real.exp 1 * s₂ ≤ d₂ := by nlinarith only [hs₂c, he4]
  have hd₁p : (0 : ℝ) < d₁ := by nlinarith only [hd₁_e, Real.exp_pos 1, hs₁p]
  have hd₂p : (0 : ℝ) < d₂ := by nlinarith only [hd₂_e, Real.exp_pos 1, hs₂p]
  have hd₁s₁ : s₁ ≤ d₁ := by exact_mod_cast (by linarith only [hs₁c] : (s₁ : ℝ) ≤ d₁)
  have hd₂s₂ : s₂ ≤ d₂ := by exact_mod_cast (by linarith only [hs₂c] : (s₂ : ℝ) ≤ d₂)
  have hlog_d1_ge1 : 1 ≤ Real.log ((d₁ : ℝ) / s₁) := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hs₁p).mpr hd₁_e)
  have hlog_d2_ge1 : 1 ≤ Real.log ((d₂ : ℝ) / s₂) := by
    simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hs₂p).mpr hd₂_e)
  have of_phi_or_sum : ∀ {x : ℝ}, x ≤ 2 * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) →
      min x (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) ≤ 2 * mainRate s₁ s₂ d₁ d₂ := by
    intro x hx
    rw [mainRate_def]
    rcases min_cases (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁)
        (min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact (min_le_left _ _).trans hx
    · rw [hm]
      have hmin_nn : 0 ≤ min (phi s₁ s₂ d₁ d₂) (phi s₂ s₁ d₂ d₁) :=
        le_min (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _)
      exact (min_le_right _ _).trans (le_mul_of_one_le_left hmin_nn (by norm_num))
  split_ifs with hcase
  · have h1 : (d₂ : ℝ) / s₂ ≤ (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
      have hle : (1 : ℝ) ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂ := (one_le_div hs₂p).mpr hcase
      calc (d₂ : ℝ) / s₂ = ((d₂ : ℝ) / s₂) * 1 := (mul_one _).symm
        _ ≤ ((d₂ : ℝ) / s₂) * (s₁ * Real.log ((d₁ : ℝ) / s₁) / s₂) := by gcongr
        _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
    have hpsi12 : (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂) ≤ psi s₁ s₂ d₁ d₂ := by
      have hlog_pos : 0 < 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity) (zero_le_one.trans hlog_d1_ge1))
      have hlog : Real.log ((d₂ : ℝ) / s₂) ≤
          Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) :=
        Real.log_le_log (by positivity) (by linarith only [h1])
      calc (s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)
          ≤ (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) :=
            by gcongr
        _ = psiAsymp s₁ s₂ d₁ d₂ := (psiAsymp_def _ _ _ _).symm
        _ ≤ psi s₁ s₂ d₁ d₂ := psiAsymp_le_psi hs₁ hd₁s₁
    have hbeta12 : beta s₁ s₂ d₁ d₂ ≤ 2 * psi s₁ s₂ d₁ d₂ :=
      (beta_le_two_mul_inv_log hs₂ hd₂_e).trans (mul_le_mul_of_nonneg_left hpsi12 zero_le_two)
    exact of_phi_or_sum (by linarith only [hbeta12, psi_nonneg s₂ s₁ d₂ d₁])
  · push Not at hcase
    have h1 : (d₁ : ℝ) / s₁ ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by
      have hle : (1 : ℝ) ≤ (s₂ : ℝ) / s₁ := by
        rw [one_le_div hs₁p]
        have : (s₁ : ℝ) ≤ s₁ * Real.log ((d₁ : ℝ) / s₁) :=
          le_mul_of_one_le_right hs₁p.le hlog_d1_ge1
        linarith only [this, hcase]
      calc (d₁ : ℝ) / s₁ = ((d₁ : ℝ) / s₁) * 1 * 1 := by ring
        _ ≤ ((d₁ : ℝ) / s₁) * ((s₂ : ℝ) / s₁) * Real.log ((d₂ : ℝ) / s₂) := by gcongr
        _ = (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by ring
    have hpsi21 : (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁) ≤ psi s₂ s₁ d₂ d₁ := by
      have hlog_pos : 0 < 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (by positivity) (zero_le_one.trans hlog_d2_ge1))
      have hlog : Real.log ((d₁ : ℝ) / s₁) ≤
          Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) :=
        Real.log_le_log (by positivity) (by linarith only [h1])
      calc (s₂ : ℝ)⁻¹ * Real.log ((d₁ : ℝ) / s₁)
          ≤ (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) :=
            by gcongr
        _ = psiAsymp s₂ s₁ d₂ d₁ := (psiAsymp_def _ _ _ _).symm
        _ ≤ psi s₂ s₁ d₂ d₁ := psiAsymp_le_psi hs₂ hd₂s₂
    have hbeta21 : beta s₂ s₁ d₂ d₁ ≤ 2 * psi s₂ s₁ d₂ d₁ :=
      (beta_le_two_mul_inv_log hs₁ hd₁_e).trans (mul_le_mul_of_nonneg_left hpsi21 zero_le_two)
    exact of_phi_or_sum (by linarith only [hbeta21, psi_nonneg s₁ s₂ d₁ d₂])

/-- Parameterized mid-range truncated-$\chi^2$ tail MGF lower bound when
$s_2^2 / d_2 \ge 2e s_1^2 / d_1$ in terms of `mainRate`, holding for every $C_* \ge C_0$
(`lem_simplify_s2d2big_truncchi2` Part 1). -/
theorem lem_simplify_s2d2big_truncchi2_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ), 2 * Real.exp 1 < C₀ ∧ c' ≤ 1 / 16 ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * Real.exp 1 * s₁ ≤ d₁),
          1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (by exact_mod_cast (show (s₁ : ℝ) ≤ d₁ by
                nlinarith only [Real.one_lt_exp_iff.mpr one_pos, hs₁d]))
              hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                    Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_raw, hc_raw0, hC₀2e, hgen⟩ :=
    lem_lb_s2d2big_truncchi2_of_ge hα hbar0 hbar1
  let m : ℝ := min (min 1 (c_raw / 2) / 3) (min 1 (c_raw / 4) / 12)
  have hm0 : 0 < m := by positivity
  let c_μ : ℝ := m / 2
  let m₁ : ℝ := min 1 (c_raw / 4)
  have hm₁0 : 0 < m₁ := by positivity
  let c' : ℝ := min (1 / 16) (min (1 / (2 * Real.exp 1) ^ 2) (1 / (m₁⁻¹ ^ 2)))
  have hc'0 : 0 < c' := by positivity
  refine ⟨C₀, hC₀1, c_μ, by positivity, c', hc'0, hC₀2e, min_le_left _ _, ?_⟩
  intro C_star hC s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2 μ hμ
  have he4 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
  have hd₁s₁ : (2 * Real.exp 1) ^ 2 * s₁ ≤ d₁ := by
    have hc'1 : c' ≤ 1 / (2 * Real.exp 1) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : (s₁ : ℝ) ≤ (1 / (2 * Real.exp 1) ^ 2) * d₁ :=
      hs₁c.trans (mul_le_mul_of_nonneg_right hc'1 (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * Real.exp 1) ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
  have hd₂_exp : Real.exp 1 * s₂ ≤ d₂ := by
    have hc'00 : c' ≤ 1 / 16 := min_le_left _ _
    have h1 : (s₂ : ℝ) ≤ (1 / 16) * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'00 (by positivity))
    nlinarith only [h1, he4]
  have hd₂_c : m₁⁻¹ ^ 2 * s₂ ≤ d₂ := by
    have hc'2 : c' ≤ 1 / (m₁⁻¹ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (s₂ : ℝ) ≤ (1 / m₁⁻¹ ^ 2) * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'2 (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ m₁⁻¹ ^ 2)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hm; exact hm
  have hb1 := trunc_branch_s1_ge (d₂ := d₂) hc_raw0 hs₁ hs₂ hd₁s₁
  have hb2 := trunc_branch_s2_ge hc_raw0 hbar0 hbar1 hs₁ hs₂ hsparse hd₂_exp hd₂_c
  have hmain_le : mainRate s₁ s₂ d₁ d₂ ≤ psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁ := by
    rw [mainRate_def]; exact min_le_left _ _
  have hmu_half : μ ^ 2 ≤ (1 / 2 : ℝ) *
      ((s₁ : ℝ)⁻¹ * Real.log (1 + c_raw * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) +
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
        Real.log (1 + c_raw * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
          Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))))) := by
    calc μ ^ 2 ≤ c_μ * (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) :=
          hμ.trans (mul_le_mul_of_nonneg_left hmain_le (by positivity))
      _ = (1 / 2 : ℝ) * (m * psi s₁ s₂ d₁ d₂ + m * psi s₂ s₁ d₂ d₁) := by
          dsimp [c_μ]; ring
      _ ≤ (1 / 2 : ℝ) * ((min 1 (c_raw / 2) / 3) * psi s₁ s₂ d₁ d₂ +
            (min 1 (c_raw / 4) / 12) * psi s₂ s₁ d₂ d₁) := by
          have ha := mul_le_mul_of_nonneg_right (min_le_left (min 1 (c_raw / 2) / 3)
            (min 1 (c_raw / 4) / 12)) (psi_nonneg s₁ s₂ d₁ d₂)
          have hb := mul_le_mul_of_nonneg_right (min_le_right (min 1 (c_raw / 2) / 3)
            (min 1 (c_raw / 4) / 12)) (psi_nonneg s₂ s₁ d₂ d₁)
          linarith only [ha, hb]
      _ ≤ _ := by gcongr
  exact hgen hC hs₁ hs₁d hs₂ hs₂d hsparse hs2d2 hmu_half

/-- Mid-range truncated-$\chi^2$ tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$
(`lem_simplify_s2d2big_truncchi2` Part 1). -/
theorem lem_simplify_s2d2big_truncchi2 {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * Real.exp 1 * s₁ ≤ d₁),
        1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (by exact_mod_cast (show (s₁ : ℝ) ≤ d₁ by
              nlinarith only [Real.one_lt_exp_iff.mpr one_pos, hs₁d]))
            hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                  Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, _, _, hgen⟩ :=
    lem_simplify_s2d2big_truncchi2_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, fun hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2 ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hsparse hs2d2⟩

end S2D2BigTruncChi2

end Papers.arxiv_2605_09569
