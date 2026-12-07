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

public import Papers.arxiv_2605_09569.LowerBoundCore
public import Papers.arxiv_2605_09569.Model

/-!
# Tail MGF Lower-Bound Lemmas for Submatrix Detection

Moment-generating function bounds on the upper binomial overlap ranges in Appendix A.3 of
`arXiv:2605.09569v2`: monotone extension of the geometric-series control (`lem_geom_series_of_le`),
max-test tail MGF control, truncated chi-squared and max-linear tail MGF bounds under
$s_2^2 / d_2 \le 2e s_1^2 / d_1$ and $s_2^2 / d_2 \ge 2e s_1^2 / d_1$, and all three branches in
the dense case $s_1^2 \ge (2e)^{-4} d_1 s_2$.

## Main declarations

- Monotone geometric-series helper: `geom_g_val`, `geom_g_val_def`, `geom_g_val_apply`,
  `geom_g_val_mono`, `lem_geom_series_of_le` (in `Papers.arxiv_2605_09569`).
- Max-test tail MGF bound: `lem_max_test_lower_bound_of_ge`, `lem_max_test_lower_bound`.
- Truncated $\chi^2$ ($s_2^2/d_2 \le 2e s_1^2/d_1$): `rateS1D1Big`, `rateS1D1Big_def`,
  `rateS1D1Big_nonneg`, `two_mul_rateS1D1Big_ge`, `lem_lb_s1d1big_truncchi2_of_ge`,
  `lem_lb_s1d1big_truncchi2`.
- Max-linear and truncated $\chi^2$ ($s_2^2/d_2 \ge 2e s_1^2/d_1$):
  `lem_lb_s2d2big_maxlin_of_ge`, `lem_lb_s2d2big_maxlin`,
  `lem_lb_s2d2big_truncchi2_of_ge`, `lem_lb_s2d2big_truncchi2`.
- Dense all-rates tail MGF bound: `lem_lb_dense_allrates_of_ge`, `lem_lb_dense_allrates`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Appendix A.3
(`lem_max_test_lower_bound`, `lem_lb_s1d1big_truncchi2`, `lem_lb_s2d2big_maxlin`,
`lem_lb_s2d2big_truncchi2`, `lem_lb_dense_allrates`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

/-! ### Monotone Geometric-Series Control and Elementary Analytical Helpers -/
section MonotoneAndHelpers

/-- Pointwise geometric-series MGF threshold $g(k)$ from the tail overlap condition. -/
noncomputable def geom_g_val (c_μ : ℝ) (s₁ s₂ d₁ d₂ k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / s₂ *
    (Real.exp (c_μ * k / s₂ *
      Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1))

lemma geom_g_val_def (c_μ : ℝ) (s₁ s₂ d₁ d₂ k : ℕ) :
    geom_g_val c_μ s₁ s₂ d₁ d₂ k = (k : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / s₂ *
      (Real.exp (c_μ * k / s₂ *
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1)) := (rfl)

@[simp, grind =] lemma geom_g_val_apply (c_μ : ℝ) (s₁ s₂ d₁ d₂ k : ℕ) :
    geom_g_val c_μ s₁ s₂ d₁ d₂ k = (k : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) / s₂ *
      (Real.exp (c_μ * k / s₂ *
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1)) := (rfl)

lemma geom_g_val_mono {c₁ c₂ : ℝ} {s₁ s₂ d₁ d₂ k : ℕ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hk : 1 ≤ k)
    (hk_ge : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 ≤ (k : ℝ) * d₁) :
    geom_g_val c₁ s₁ s₂ d₁ d₂ k ≤ geom_g_val c₂ s₁ s₂ d₁ d₂ k := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he : (0 : ℝ) < 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 := by positivity
  have hratio : 1 ≤ (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := (one_le_div he).mpr hk_ge
  have hlog : 0 ≤ Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
    Real.log_nonneg hratio
  have hexp_le : c₁ * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ≤
      c₂ * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
    gcongr
  have hexp_ge1 : 1 ≤ Real.exp (c₁ * k / s₂ *
      Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) :=
    Real.one_le_exp (by positivity)
  have hpos1 : 0 < 1 + (d₂ : ℝ) / s₂ * (Real.exp (c₁ * k / s₂ *
      Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1) := by
    have hnn : 0 ≤ (d₂ : ℝ) / s₂ * (Real.exp (c₁ * k / s₂ *
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hexp_ge1)
    linarith
  rw [geom_g_val_def, geom_g_val_def]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 ?_) (by positivity)
  gcongr

/-- Monotone extension of `lem_geom_series` to any threshold $C_* \ge C_{\mathrm{geom}}$ and any
multiplier $0 < c_\mu \le c_{\mathrm{geom}}$. -/
theorem lem_geom_series_of_le {α : ℝ} (hα : 0 < α) :
    ∃ C_geom ≥ (1 : ℝ), ∃ c_geom > (0 : ℝ), 2 * Real.exp 1 < C_geom ∧ c_geom < 1 ∧
      ∀ {C_star c_μ : ℝ}, C_geom ≤ C_star → 0 < c_μ → c_μ ≤ c_geom →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂)
          {μ : ℝ} (A : Finset ℕ),
          A ⊆ (Finset.Icc 1 s₁).filter (fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) →
          (∀ k ∈ A, μ ^ 2 ≤ geom_g_val c_μ s₁ s₂ d₁ d₂ k) →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ A < α := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, hcg1, hbound⟩ := lem_geom_series hα
  refine ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, hcg1, ?_⟩
  intro C_star c_μ hC hcμ0 hcμ s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d μ A hA hμ
  have hs₁d_le : s₁ ≤ d₁ := Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hs₁d_le)
  have hA' : A ⊆ (Finset.Icc 1 s₁).filter (fun k : ℕ ↦ C_geom * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) := by
    intro k hk
    have hmem := Finset.mem_filter.mp (hA hk)
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hd₁_pos.le).trans hmem.2
  refine hbound hs₁ hs₁d hs₂ hs₂d A hA' fun k hk ↦ ?_
  have hmem := Finset.mem_filter.mp (hA hk)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hmem.1).1
  have hk_ge : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 ≤ (k : ℝ) * d₁ := by
    have hC2e : 2 * Real.exp 1 ≤ C_star := hCg2e.le.trans hC
    calc 2 * Real.exp 1 * (s₁ : ℝ) ^ 2
        ≤ C_star * (s₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC2e (sq_nonneg _)
      _ ≤ (k : ℝ) * d₁ := (div_le_iff₀ hd₁_pos).mp hmem.2
  exact (hμ k hk).trans ((geom_g_val_mono hcμ0.le hcμ hs₁ hs₂ hk1 hk_ge).trans_eq
    (geom_g_val_def c_geom s₁ s₂ d₁ d₂ k))

private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  have h3 : 0 ≤ (Real.sqrt x - 2) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hx.le]

private lemma sparse_ratio_ge_exp_four {bar_c : ℝ} {s₁ s₂ d₁ : ℕ}
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂) :
    (2 * Real.exp 1) ^ (4 : ℕ) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 ∧
      0 < (d₁ : ℝ) ∧
      4 * Real.log (2 * Real.exp 1) ≤ Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ∧
      1 < Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ∧
      2 * Real.exp 1 * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) < (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_pos : (0 : ℝ) < d₁ := by
    by_contra hd0
    have hd_le : (d₁ : ℝ) ≤ 0 := not_lt.mp hd0
    have hmul : bar_c * d₁ * s₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hbar0.le hd_le) hs₂_pos.le
    nlinarith [sq_pos_of_pos hs₁_pos]
  have hinv : (2 * Real.exp 1) ^ (4 : ℕ) ≤ bar_c⁻¹ := by
    have hpow : ((2 * Real.exp 1) ^ (4 : ℕ))⁻¹ = (2 * Real.exp 1) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
      norm_num
    rw [← inv_inv ((2 * Real.exp 1) ^ (4 : ℕ)), hpow]
    exact inv_anti₀ hbar0 hbar1
  have hge : (2 * Real.exp 1) ^ (4 : ℕ) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 := by
    refine hinv.trans ((le_div_iff₀ (sq_pos_of_pos hs₁_pos)).mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hsparse (inv_nonneg.mpr hbar0.le)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hbar0.ne', one_mul] at hmul
    nlinarith
  have hlog2e : 1 < Real.log (2 * Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (2 * Real.exp 1) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  have hlog_ge : 4 * Real.log (2 * Real.exp 1) ≤ Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hge
  set z : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
  have hz_pos : 0 < z := by positivity
  set u : ℝ := z ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := by positivity
  have hu4 : u ^ 4 = z := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num
  have h2e_u : 2 * Real.exp 1 ≤ u := by
    have hp := Real.rpow_le_rpow (by positivity) hge (show (0 : ℝ) ≤ (1 : ℝ) / 4 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hp
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hu4_gt : 4 < u := by linarith
  have hLz : Real.log z = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlog_u := Real.log_le_sub_one_of_pos hu_pos
  have h8eu : 8 * Real.exp 1 * (u - 1) ≤ 4 * u * (u - 1) := by
    nlinarith [show 0 < u - 1 by linarith]
  have hu_lt : 4 * u * (u - 1) < u ^ 4 := by
    have : u ^ 4 - 4 * u * (u - 1) = (u ^ 2 - 4) * u ^ 2 + 4 * u := by ring
    nlinarith
  have h2e_L : 2 * Real.exp 1 * Real.log z < z := by
    rw [hLz, ← hu4]
    nlinarith [Real.exp_pos 1]
  exact ⟨hge, hd₁_pos, hlog_ge, by linarith, h2e_L⟩

private lemma max_test_exp_lower {bar_c c_μ : ℝ} {s₁ s₂ d₁ k : ℕ}
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hcμ : 0 ≤ c_μ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hk_ge : (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ)) :
    c_μ / 4 ≤ c_μ * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ∧
      1 < (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) ∧
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / 4 ≤
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
  obtain ⟨_, hd₁_pos, h4log, hlog1, hexp_ge⟩ :=
    sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  set L : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hL_pos : 0 < L := zero_lt_one.trans hlog1
  have hinner_ge : (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) ≤
      (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hk_ge
      (div_nonneg hd₁_pos.le (by positivity : 0 ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
    calc (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)
        = (s₂ : ℝ) / L * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by ring
      _ ≤ (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := hmul
      _ = (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by ring
  have hinner_pos : 0 < (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) := by positivity
  have hinner_gt1 : 1 < (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) := by
    rw [one_lt_div (by positivity)]
    calc 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L
        = (2 * Real.exp 1 * L) * (s₁ : ℝ) ^ 2 := by ring
      _ < ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) * (s₁ : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hexp_ge (sq_pos_of_pos hs₁_pos)
      _ = (d₁ : ℝ) * s₂ := div_mul_cancel₀ _ (sq_pos_of_pos hs₁_pos).ne'
  have hk_log : Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)) ≤
      Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
    Real.log_le_log hinner_pos hinner_ge
  have hdiv_eq : (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) =
      ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / (2 * Real.exp 1 * L) := by ring
  have hlog_split : Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L)) =
      L - (Real.log (2 * Real.exp 1) + Real.log L) := by
    rw [hdiv_eq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hL_pos.ne']
  have hfrac1 : Real.log (2 * Real.exp 1) ≤ L / 4 := by linarith
  have hfrac2 : Real.log L ≤ L / 2 := log_le_half hL_pos
  have hL4 : L / 4 ≤ Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
    linarith [hk_log, hlog_split]
  have hmul : (c_μ / L) * (L / 4) ≤
      (c_μ * k / s₂) * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
    have hc_le : c_μ / L ≤ c_μ * k / s₂ := by
      rw [div_le_div_iff₀ hL_pos hs₂_pos]
      have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL_pos).mp hk_ge) hcμ
      nlinarith
    exact mul_le_mul hc_le hL4 (by positivity) (by positivity)
  have heq : (c_μ / L) * (L / 4) = c_μ / 4 := by field_simp [hL_pos.ne']
  exact ⟨heq ▸ hmul, hinner_gt1.trans_le hinner_ge, hL4⟩

private lemma exp_sub_one_ge_mul_exp {c₀ x : ℝ} (hc₀ : c₀ ≤ x) :
    (1 - Real.exp (-c₀)) * Real.exp x ≤ Real.exp x - 1 := by
  have h1 : 1 - Real.exp (-c₀) ≤ 1 - Real.exp (-x) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hc₀)) 1
  calc (1 - Real.exp (-c₀)) * Real.exp x
      ≤ (1 - Real.exp (-x)) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    _ = Real.exp x - 1 := by
        rw [sub_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne']

private lemma geom_g_val_ge_linLogFun {c_μ c₀ : ℝ} {s₁ s₂ d₁ d₂ k : ℕ}
    (hc₀ : 0 < c₀) (hs₂ : 1 ≤ s₂) (hd₂ : 1 ≤ d₂) (hk : 1 ≤ k)
    (hexp_ge :
      c₀ ≤ c_μ * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) :
    (k : ℝ)⁻¹ * Real.log ((1 - Real.exp (-c₀)) * ((d₂ : ℝ) / s₂)) +
      (c_μ / s₂) * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ≤
      geom_g_val c_μ s₁ s₂ d₁ d₂ k := by
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc_pos : 0 < 1 - Real.exp (-c₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀))
  set x : ℝ := c_μ * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
  have hprod_pos : 0 < (1 - Real.exp (-c₀)) * ((d₂ : ℝ) / s₂) * Real.exp x := by positivity
  have hle_arg : (1 - Real.exp (-c₀)) * ((d₂ : ℝ) / s₂) * Real.exp x ≤
      1 + (d₂ : ℝ) / s₂ * (Real.exp x - 1) := by
    have hsub := exp_sub_one_ge_mul_exp hexp_ge
    have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg hd₂_pos.le hs₂_pos.le)
    linarith [show (d₂ : ℝ) / s₂ * ((1 - Real.exp (-c₀)) * Real.exp x) =
      (1 - Real.exp (-c₀)) * ((d₂ : ℝ) / s₂) * Real.exp x by ring]
  have hlog := Real.log_le_log hprod_pos hle_arg
  rw [Real.log_mul (by positivity) (Real.exp_pos x).ne', Real.log_exp] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hk_pos.le)
  rw [mul_add, ← geom_g_val_def] at hm
  refine le_trans (le_of_eq ?_) hm
  dsimp only [x]
  field_simp [hk_pos.ne', hs₂_pos.ne']

private noncomputable def linLogFun (M₂ a B k : ℝ) : ℝ :=
  k⁻¹ * M₂ + a * Real.log (k * B)

private lemma linLogFun_ge_at_opt {M₂ a B k : ℝ} (hM₂ : 0 < M₂) (ha : 0 < a) (hB : 0 < B)
    (hk : 0 < k) : a * (1 + Real.log (M₂ * B / a)) ≤ linLogFun M₂ a B k := by
  have hopt : 0 < M₂ / (a * k) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hopt
  have hlog_eq : Real.log (M₂ / (a * k)) = Real.log (M₂ * B / a) - Real.log (k * B) := by
    rw [show M₂ / (a * k) = (M₂ * B / a) / (k * B) by field_simp [ha.ne', hk.ne', hB.ne']]
    rw [Real.log_div (by positivity) (by positivity)]
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  rw [linLogFun]
  have halg : a * (M₂ / (a * k)) = k⁻¹ * M₂ := by field_simp [ha.ne', hk.ne']
  linarith

private lemma linLogFun_antitoneOn {M₂ a B k u : ℝ} (ha : 0 < a) (hB : 0 < B) (hk : 0 < k)
    (hku : k ≤ u) (huM : a * u ≤ M₂) : linLogFun M₂ a B u ≤ linLogFun M₂ a B k := by
  have hu : 0 < u := lt_of_lt_of_le hk hku
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hk)
  rw [Real.log_div hu.ne' hk.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hk_diff : 0 ≤ k⁻¹ - u⁻¹ := sub_nonneg.mpr (inv_anti₀ hk hku)
  have hM_mul := mul_le_mul_of_nonneg_right huM hk_diff
  have halg : a * u * (k⁻¹ - u⁻¹) = a * (u / k - 1) := by field_simp [hk.ne', hu.ne']
  have hlog_diff : Real.log (u * B) - Real.log (k * B) = Real.log u - Real.log k := by
    rw [Real.log_mul hu.ne' hB.ne', Real.log_mul hk.ne' hB.ne']; ring
  rw [linLogFun, linLogFun]
  nlinarith

private lemma linLogFun_monotoneOn {M₂ a B k₀ k : ℝ} (ha : 0 < a) (hB : 0 < B) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k) (hM : M₂ ≤ a * k₀) : linLogFun M₂ a B k₀ ≤ linLogFun M₂ a B k := by
  have hk_pos : 0 < k := lt_of_lt_of_le hk₀ hk
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk₀ hk_pos)
  rw [Real.log_div hk₀.ne' hk_pos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hk_diff : 0 ≤ k₀⁻¹ - k⁻¹ := sub_nonneg.mpr (inv_anti₀ hk₀ hk)
  have hM_mul := mul_le_mul_of_nonneg_right hM hk_diff
  have halg : a * k₀ * (k₀⁻¹ - k⁻¹) = a * (1 - k₀ / k) := by field_simp [hk₀.ne', hk_pos.ne']
  have hlog_diff : Real.log (k * B) - Real.log (k₀ * B) = Real.log k - Real.log k₀ := by
    rw [Real.log_mul hk_pos.ne' hB.ne', Real.log_mul hk₀.ne' hB.ne']; ring
  rw [linLogFun, linLogFun]
  nlinarith

private noncomputable def truncChiSqFun (A B k : ℝ) : ℝ :=
  k⁻¹ * Real.log (1 + A * k * Real.log (k * B))

private lemma truncChiSqFun_le_geom_g_val {c_μ : ℝ} {s₁ s₂ d₁ d₂ k : ℕ}
    (hcμ : 0 ≤ c_μ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₂ : 1 ≤ d₂) (hk : 1 ≤ k)
    (hk_ge : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 ≤ (k : ℝ) * d₁) :
    truncChiSqFun (c_μ * d₂ / (s₂ : ℝ) ^ 2) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k ≤
      geom_g_val c_μ s₁ s₂ d₁ d₂ k := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set L : ℝ := Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
  have hratio : 1 ≤ (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) :=
    (one_le_div (by positivity)).mpr hk_ge
  have hL_nn : 0 ≤ L := Real.log_nonneg hratio
  have hadd := Real.add_one_le_exp (c_μ * k / s₂ * L)
  have hmul := mul_le_mul_of_nonneg_left (by linarith : c_μ * k / s₂ * L ≤
    Real.exp (c_μ * k / s₂ * L) - 1) (div_nonneg hd₂_pos.le hs₂_pos.le)
  have heq_in : (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
      (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by ring
  have heq_coef : c_μ * d₂ / (s₂ : ℝ) ^ 2 * k * L = (d₂ : ℝ) / s₂ * (c_μ * k / s₂ * L) := by
    field_simp [hs₂_pos.ne']
  rw [truncChiSqFun, geom_g_val_def, heq_in, heq_coef]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ (by linarith)) (inv_nonneg.mpr hk_pos.le)
  have hnn : 0 ≤ (d₂ : ℝ) / s₂ * (c_μ * k / s₂ * L) := by positivity
  linarith

private lemma truncChiSqFun_antitoneOn {A B k₀ : ℝ} (hA : 0 < A) (hB : 0 < B) (hk₀ : 0 < k₀)
    (hkB : Real.exp 1 ≤ k₀ * B) (hAB : Real.exp 2 ≤ A * k₀ * Real.log (k₀ * B)) :
    AntitoneOn (truncChiSqFun A B) (Set.Ici k₀) := by
  have hS : Set.Ici k₀ ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hk₀ hx
  have hf_pos : ∀ x ∈ Set.Ici k₀, 0 < A * x * Real.log (x * B) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hk₀ hx
    have hxB : Real.exp 1 ≤ x * B := hkB.trans (mul_le_mul_of_nonneg_right hx hB.le)
    have hlog1 : 1 ≤ Real.log (x * B) := by simpa using Real.log_le_log (Real.exp_pos 1) hxB
    positivity
  have hant : AntitoneOn (fun x ↦ Real.log (A * x * Real.log (x * B)) / x) (Set.Ici k₀) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hk₀ hx
    have hy_pos : 0 < y := lt_of_lt_of_le hk₀ hy
    have hk₀B_pos : 0 < k₀ * B := mul_pos hk₀ hB
    have hlog_k₀B_nn : 0 ≤ Real.log (k₀ * B) :=
      Real.log_nonneg ((Real.one_lt_exp_iff.mpr one_pos).le.trans hkB)
    have hxB : Real.exp 1 ≤ x * B := hkB.trans (mul_le_mul_of_nonneg_right hx hB.le)
    have hxB_pos : 0 < x * B := mul_pos hx_pos hB
    have hlog_xB1 : 1 ≤ Real.log (x * B) := by simpa using Real.log_le_log (Real.exp_pos 1) hxB
    have hlog_xB_pos : 0 < Real.log (x * B) := zero_lt_one.trans_le hlog_xB1
    have hAx_ge : Real.exp 2 ≤ A * x * Real.log (x * B) := by
      refine hAB.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx hA.le) ?_ hlog_k₀B_nn
        (by positivity))
      exact Real.log_le_log hk₀B_pos (mul_le_mul_of_nonneg_right hx hB.le)
    have hlog_Ax2 : 2 ≤ Real.log (A * x * Real.log (x * B)) := by
      simpa using Real.log_le_log (Real.exp_pos 2) hAx_ge
    set r : ℝ := y / x
    have hr1 : 1 ≤ r := (one_le_div hx_pos).mpr hxy
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hyB : y * B = r * (x * B) := by dsimp only [r]; field_simp [hx_pos.ne']
    have hlog_yB : Real.log (y * B) = Real.log (x * B) + Real.log r := by
      rw [hyB, Real.log_mul hr0.ne' hxB_pos.ne', add_comm]
    have hlog_yB_pos : 0 < Real.log (y * B) := by linarith
    have hlog_sum : Real.log (Real.log (x * B) + Real.log r) =
        Real.log (Real.log (x * B)) + Real.log (1 + Real.log r / Real.log (x * B)) := by
      have harg : Real.log (x * B) + Real.log r =
          Real.log (x * B) * (1 + Real.log r / Real.log (x * B)) := by
        field_simp [hlog_xB_pos.ne']
      rw [harg, Real.log_mul hlog_xB_pos.ne' (by positivity)]
    have hlog_frac : Real.log (1 + Real.log r / Real.log (x * B)) ≤ Real.log r := by
      have hsub := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log r / Real.log (x * B) by
        positivity)
      have hdiv : Real.log r / Real.log (x * B) ≤ Real.log r :=
        div_le_self hlog_r_nn hlog_xB1
      linarith
    have hlog_r_sub : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
    have hAy_eq : A * y * Real.log (y * B) = (A * x) * r * Real.log (y * B) := by
      dsimp only [r]; field_simp [hx_pos.ne']
    have hlog_Ay : Real.log (A * y * Real.log (y * B)) =
        Real.log (A * x) + Real.log r + Real.log (Real.log (x * B) + Real.log r) := by
      rw [hAy_eq, Real.log_mul (mul_pos (mul_pos hA hx_pos) hr0).ne' hlog_yB_pos.ne',
        Real.log_mul (mul_pos hA hx_pos).ne' hr0.ne', hlog_yB]
    have hlog_Ax_eq : Real.log (A * x * Real.log (x * B)) =
        Real.log (A * x) + Real.log (Real.log (x * B)) :=
      Real.log_mul (mul_pos hA hx_pos).ne' hlog_xB_pos.ne'
    have hmain : Real.log (A * y * Real.log (y * B)) ≤
        r * Real.log (A * x * Real.log (x * B)) := by
      have h2r : 2 * (r - 1) ≤ (r - 1) * Real.log (A * x * Real.log (x * B)) := by nlinarith
      linarith [hlog_Ay, hlog_sum, hlog_frac, hlog_r_sub, hlog_Ax_eq]
    rw [div_le_div_iff₀ hy_pos hx_pos]
    calc Real.log (A * y * Real.log (y * B)) * x
        ≤ (r * Real.log (A * x * Real.log (x * B))) * x :=
          mul_le_mul_of_nonneg_right hmain hx_pos.le
      _ = Real.log (A * x * Real.log (x * B)) * y := by
          dsimp only [r]; field_simp [hx_pos.ne']
  have hdiv := antitoneOn_div_log_one_add hS hf_pos hant
  intro x hx y hy hxy
  simpa [truncChiSqFun, div_eq_inv_mul] using hdiv hx hy hxy

end MonotoneAndHelpers

/-! ### Max-Test and Very-Dense Tail MGF Bounds -/
section MaxTestAndDense

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (2 : ℝ) / 3 < Real.exp (-1 / 3) := by
    have := Real.add_one_lt_exp (by norm_num : (-1 / 3 : ℝ) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 3) < 3 / 2 := by
    have hpos : 0 < Real.exp (1 / 3) := Real.exp_pos _
    have hneg : Real.exp (-1 / 3) = (Real.exp (1 / 3))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [hneg, lt_inv_comm₀ (by positivity) hpos] at h1
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp (1 / 3) ^ 3 < (3 / 2 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h2 (Real.exp_pos _).le (by norm_num)
  linarith

private lemma lem_max_test_hk_low {bar_c cx : ℝ} (hbar0 : 0 < bar_c)
    (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) (hcx : 0 < cx) {s₁ s₂ d₁ d₂ k : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂) (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hk1 : 1 ≤ k) (hk_ge : (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ)) :
    linLogFun (Real.log ((1 - Real.exp (-cx)) * ((d₂ : ℝ) / s₂))) (4 * cx / s₂)
      ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k ≤ geom_g_val (4 * cx) s₁ s₂ d₁ d₂ k := by
  have hexp_k :=
    (max_test_exp_lower hbar0 hbar1 (by positivity : 0 ≤ 4 * cx) hs₁ hs₂ hsparse hk_ge).1
  rw [show (4 * cx) * k / s₂ = (4 * cx * k) / s₂ by ring,
    show 4 * cx / 4 = cx by ring] at hexp_k
  have hg := geom_g_val_ge_linLogFun hcx hs₂ (hs₂.trans hs₂d) hk1 hexp_k
  refine le_trans (le_of_eq ?_) hg
  rw [linLogFun, (mul_div_assoc (k : ℝ) (d₁ : ℝ) (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)).symm]

private lemma lem_max_test_part1 {bar_c c₀ c_base B_const c_μ μ : ℝ}
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hc₀_pos : 0 < c₀) (h1024c₀_le : 1024 * c₀ ≤ 1) (hcb_eq : c_base = 1 - Real.exp (-c₀))
    (hcb_pos : 0 < c_base) (h4cb_gt4 : 4 < 4 / c_base ^ 2)
    (hlog4cb_gt1 : 1 < Real.log (4 / c_base ^ 2))
    (hBc_eq : B_const = 1 + Real.log (1 + Real.log (4 / c_base ^ 2))) (hB_gt1 : 1 < B_const)
    (hcμ_eq : c_μ = c₀ / B_const) (hcμ_le_c₀ : c_μ ≤ c₀)
    {s₁ s₂ d₁ d₂ k : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂) (hk1 : 1 ≤ k)
    (hk_ge : (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ))
    (hμ : μ ^ 2 ≤ c_μ / s₂ *
      Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂))) :
    μ ^ 2 ≤ geom_g_val (4 * c₀) s₁ s₂ d₁ d₂ k := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hcμ_pos : 0 < c_μ := hcμ_eq ▸ div_pos hc₀_pos (zero_lt_one.trans hB_gt1)
  have hd₂_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) / s₂ := (one_le_div hs₂_pos).mpr (Nat.cast_le.mpr hs₂d)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  obtain ⟨hge_z, hd₁_pos, _, hlog_z1, _⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  have hB_pos : 0 < (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by positivity
  by_cases hbig : 4 / c_base ^ 2 ≤ (d₂ : ℝ) / s₂
  · have hcb_inv_sq : c_base⁻¹ ^ 2 ≤ (d₂ : ℝ) / s₂ := by
      rw [inv_pow, ← one_div]
      exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4)
        (sq_pos_of_pos hcb_pos).le).trans hbig
    have hlog_d₂_gt1 : 1 < Real.log ((d₂ : ℝ) / s₂) :=
      (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1)
        (exp_one_lt_four.trans (h4cb_gt4.trans_le hbig))
    have hcb_log_half :
        Real.log ((d₂ : ℝ) / s₂) / 2 ≤ Real.log (c_base * ((d₂ : ℝ) / s₂)) := by
      have hlog_sq := Real.log_le_log (by positivity : 0 < c_base⁻¹ ^ 2) hcb_inv_sq
      rw [Real.log_pow, Real.log_inv, Nat.cast_ofNat] at hlog_sq
      rw [Real.log_mul hcb_pos.ne' (by positivity)]; linarith
    have hM₂_pos : 0 < Real.log (c_base * ((d₂ : ℝ) / s₂)) := by linarith
    have hopt := linLogFun_ge_at_opt hM₂_pos (by positivity : 0 < 4 * c₀ / s₂) hB_pos hk_pos
    have harg_le : (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂) ≤
        Real.log (c_base * ((d₂ : ℝ) / s₂)) *
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) / (4 * c₀ / s₂) := by
      have hc_ratio :
          Real.log ((d₂ : ℝ) / s₂) ≤ Real.log (c_base * ((d₂ : ℝ) / s₂)) / (4 * c₀) := by
        rw [le_div_iff₀ (by positivity)]
        calc Real.log ((d₂ : ℝ) / s₂) * (4 * c₀)
            ≤ (2 * Real.log (c_base * ((d₂ : ℝ) / s₂))) * (1 / 2) :=
              mul_le_mul (by linarith) (by linarith [h1024c₀_le]) (by positivity) (by positivity)
          _ = Real.log (c_base * ((d₂ : ℝ) / s₂)) := by ring
      exact (mul_le_mul_of_nonneg_left hc_ratio (by positivity)).trans_eq
        (by field_simp [hs₁_pos.ne', hs₂_pos.ne', hc₀_pos.ne'])
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have harg_gt1 :
        1 < (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂) := by
      have hpow : (2 * Real.exp 1) * (2 * Real.exp 1) ≤ (2 * Real.exp 1) ^ (4 : ℕ) :=
        (show (2 * Real.exp 1) * (2 * Real.exp 1) =
          (2 * Real.exp 1) ^ (2 : ℕ) by ring).symm ▸ pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 1 < (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) :=
        calc (1 : ℝ) < 2 * Real.exp 1 := by linarith
          _ ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 / (2 * Real.exp 1) :=
              (le_div_iff₀ (by positivity)).mpr (hpow.trans hge_z)
          _ = (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by ring
      exact h2.trans_le (le_mul_of_one_le_right (by positivity) hlog_d₂_gt1.le)
    have hbranch1 : c_μ / s₂ * Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
        Real.log ((d₂ : ℝ) / s₂)) ≤
          4 * c₀ / s₂ * (1 + Real.log (Real.log (c_base * ((d₂ : ℝ) / s₂)) *
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) / (4 * c₀ / s₂))) :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hs₂_pos.le)
        (Real.log_pos harg_gt1).le).trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_log (zero_lt_one.trans harg_gt1) harg_le).trans
          (le_add_of_nonneg_left zero_le_one))
        (by positivity))
    exact hμ.trans (hbranch1.trans (hopt.trans (hcb_eq ▸
      lem_max_test_hk_low hbar0 hbar1 hc₀_pos hs₁ hs₂ hs₂d hsparse hk1 hk_ge)))
  · push Not at hbig
    have hmt := max_test_exp_lower hbar0 hbar1 (by positivity : 0 ≤ 4 * c₀) hs₁ hs₂ hsparse hk_ge
    set L₁ : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
    have hx_nn : 0 ≤
        (4 * c₀) * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
      mul_nonneg (by positivity) (Real.log_pos hmt.2.1).le
    have harg_ge : Real.exp ((4 * c₀) * k / s₂ *
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) ≤
        1 + (d₂ : ℝ) / s₂ * (Real.exp ((4 * c₀) * k / s₂ *
          Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) - 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hd₂_ge1 (sub_nonneg.mpr (Real.one_le_exp hx_nn))]
    have hgeom_ge : c₀ / s₂ * L₁ ≤ geom_g_val (4 * c₀) s₁ s₂ d₁ d₂ k := by
      have hlog_ge := Real.log_le_log (Real.exp_pos _) harg_ge
      rw [Real.log_exp] at hlog_ge
      have hm := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hk_pos.le)
      rw [← geom_g_val_def] at hm
      refine le_trans ?_ hm
      calc c₀ / s₂ * L₁ = (4 * c₀ / s₂) * (L₁ / 4) := by ring
        _ ≤ (4 * c₀ / s₂) * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmt.2.2 (by positivity)
        _ = (k : ℝ)⁻¹ * ((4 * c₀) * k / s₂ *
              Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) := by
            field_simp [hk_pos.ne', hs₂_pos.ne']
    by_cases hlog_pos : 0 < Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
        Real.log ((d₂ : ℝ) / s₂))
    · have harg_gt1 :
          1 < (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) * Real.log ((d₂ : ℝ) / s₂) :=
        (Real.log_pos_iff (mul_nonneg (by positivity) (Real.log_nonneg hd₂_ge1))).mp hlog_pos
      have hlog_d₂_pos : 0 < Real.log ((d₂ : ℝ) / s₂) := by
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) hle]
      have hprod_le : (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
          Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log (4 / c_base ^ 2) := by
        have he2 : 1 ≤ 2 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
        have h1 :
            (s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 := by
          rw [mul_comm (s₂ : ℝ) d₁]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs₁_pos)
            (le_mul_of_one_le_left (sq_nonneg _) he2)
        exact mul_le_mul h1 (Real.log_le_log (by positivity) hbig.le) hlog_d₂_pos.le (by positivity)
      have hlog1 := Real.log_le_log (zero_lt_one.trans harg_gt1) hprod_le
      have hlog_rhs : Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log (4 / c_base ^ 2)) =
          L₁ + Real.log (Real.log (4 / c_base ^ 2)) :=
        Real.log_mul (by positivity) (by linarith)
      have hlog_ll := Real.log_le_log (by linarith)
        (by linarith : Real.log (4 / c_base ^ 2) ≤ 1 + Real.log (4 / c_base ^ 2))
      have hll_nn : 0 ≤ Real.log (1 + Real.log (4 / c_base ^ 2)) := Real.log_nonneg (by linarith)
      have hadd : L₁ + Real.log (Real.log (4 / c_base ^ 2)) ≤ L₁ * B_const := by
        rw [hBc_eq]; nlinarith [hlog_z1, hlog_ll, hll_nn]
      have hB_ne : B_const ≠ 0 := (zero_lt_one.trans hB_gt1).ne'
      have heq_bd : c_μ / s₂ * (L₁ * B_const) = c₀ / s₂ * L₁ := by
        rw [hcμ_eq]; field_simp [hs₂_pos.ne', hB_ne]
      exact hμ.trans
        (((mul_le_mul_of_nonneg_left (hlog1.trans (hlog_rhs ▸ hadd)) (by positivity)).trans_eq
          heq_bd).trans hgeom_ge)
    · push Not at hlog_pos
      exact (hμ.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_pos)).trans
        (le_trans (by positivity) hgeom_ge)

private lemma lem_max_test_part2 {bar_c c_μ μ : ℝ}
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hcμ_pos : 0 < c_μ) (h1024cμ_le : 1024 * c_μ ≤ 1)
    {s₁ s₂ d₁ d₂ k : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hs₂_lt : (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))
    (hk1 : 1 ≤ k) (hks₁_nat : k ≤ s₁)
    (hk_ge : (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ))
    (hd₂_ge : 2 * (1 - Real.exp (-c_μ))⁻¹ ≤ (d₂ : ℝ) / s₂)
    (hs₁_lt : (s₁ : ℝ) < s₂ * Real.log ((d₂ : ℝ) / s₂))
    (hμ : μ ^ 2 ≤ c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
      (s₁ : ℝ)⁻¹ * Real.log ((1 - Real.exp (-c_μ)) * ((d₂ : ℝ) / s₂))) :
    μ ^ 2 ≤ geom_g_val (4 * c_μ) s₁ s₂ d₁ d₂ k := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hks₁ : (k : ℝ) ≤ s₁ := by exact_mod_cast hks₁_nat
  obtain ⟨_, hd₁_pos, _, hlog_z1, hexp_z⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  have hB_pos : 0 < (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by positivity
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = 1 - Real.exp (-c_μ) := ⟨_, rfl⟩
  have hc_pos : 0 < c := hc_eq ▸ sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcμ_pos))
  have hc_lt1 : c < 1 := by linarith [hc_eq, Real.exp_pos (-c_μ)]
  have hc_ge_half : c_μ / 2 ≤ c := by
    have hexp_neg : Real.exp (-c_μ) ≤ (1 + c_μ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp c_μ])
    have h2 : c_μ / 2 ≤ 1 - (1 + c_μ)⁻¹ := by
      rw [show (1 : ℝ) - (1 + c_μ)⁻¹ = c_μ / (1 + c_μ) by
        field_simp [show 1 + c_μ ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_left hcμ_pos.le (by linarith) (by linarith)
    linarith [hc_eq, hexp_neg, h2]
  have hc_inv_le : c⁻¹ ≤ 2 / c_μ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hc_pos hcμ_pos]; linarith
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (1 : ℝ) < Real.log (2 ^ (2 : ℕ)) := by
      simpa [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
        Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four
    rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
  have h4cμ_log_d₂ : 4 * c_μ * Real.log ((d₂ : ℝ) / s₂) ≤ Real.log (c * ((d₂ : ℝ) / s₂)) := by
    have hlog_sq : Real.log c⁻¹ ≤ 2 * √(2 / c_μ) := by
      have h1 := Real.log_le_log (inv_pos.mpr hc_pos) hc_inv_le
      have h2 : Real.log (2 / c_μ) = 2 * Real.log √(2 / c_μ) := by
        conv_lhs => rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 / c_μ)]
        rw [Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 / c_μ))]
    have hnn : 0 ≤ 4 * c_μ * Real.log c⁻¹ :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_inv₀ hc_pos |>.mpr hc_lt1.le))
    have h1 : 4 * c_μ * Real.log c⁻¹ ≤ 8 * c_μ * √(2 / c_μ) :=
      (mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq (by ring)
    have h2 : (8 * c_μ * √(2 / c_μ)) ^ 2 = 128 * c_μ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hcμ_pos.ne']; ring
    have h49 : 4 * c_μ * Real.log c⁻¹ ≤ 49 / 100 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by norm_num)
        ((pow_le_pow_left₀ hnn h1 2).trans (h2 ▸ by linarith))
    have h4cμ_log_inv : 4 * c_μ * Real.log c⁻¹ ≤ (1 - 4 * c_μ) * Real.log 2 :=
      h49.trans ((by linarith : (49 / 100 : ℝ) ≤ (1 - 4 * c_μ) * (1 / 2)).trans
        (mul_le_mul_of_nonneg_left hlog2_gt_half.le (by linarith)))
    have hlog_2inv : Real.log 2 + Real.log c⁻¹ ≤ Real.log ((d₂ : ℝ) / s₂) := by
      rw [← Real.log_mul two_pos.ne' (inv_pos.mpr hc_pos).ne']
      exact Real.log_le_log (by positivity) (hc_eq ▸ hd₂_ge)
    have hmul_c := mul_le_mul_of_nonneg_left hlog_2inv (by linarith : 0 ≤ 1 - 4 * c_μ)
    have hlog_c : Real.log c = -Real.log c⁻¹ := by rw [Real.log_inv, neg_neg]
    rw [Real.log_mul hc_pos.ne' (by positivity), hlog_c]; linarith
  have hau : 4 * c_μ / s₂ * s₁ ≤ Real.log (c * ((d₂ : ℝ) / s₂)) :=
    ((mul_le_mul_of_nonneg_left hs₁_lt.le (by positivity)).trans_eq
      (by field_simp [hs₂_pos.ne'])).trans h4cμ_log_d₂
  have hant := linLogFun_antitoneOn (by positivity) hB_pos hk_pos hks₁ hau
  have h2e_d₁ : 2 * Real.exp 1 * s₁ < d₁ := by
    have hL_pos : 0 < Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) := zero_lt_one.trans hlog_z1
    have h2 : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 <
        (d₁ : ℝ) / s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) :=
      calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 = (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * s₂ := by ring
        _ < (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_left hs₂_lt (div_pos hd₁_pos (sq_pos_of_pos hs₁_pos))
        _ = (d₁ : ℝ) / s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) := by field_simp [hs₁_pos.ne']
    exact (lt_div_iff₀ hs₁_pos).mp ((mul_lt_mul_iff_left₀ hL_pos).mp (hexp_z.trans h2))
  have hlog_d₁ : 0 ≤ Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr h2e_d₁.le)
  have hbranch2 : c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
      (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) ≤
      linLogFun (Real.log (c * ((d₂ : ℝ) / s₂))) (4 * c_μ / s₂)
        ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) s₁ := by
    rw [linLogFun, show (s₁ : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
      (d₁ : ℝ) / (2 * Real.exp 1 * s₁) by field_simp [hs₁_pos.ne']]
    have hmul_cμ : c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) ≤
        4 * c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith : c_μ ≤ 4 * c_μ) hs₂_pos.le) hlog_d₁
    linarith
  have hk_low := lem_max_test_hk_low hbar0 hbar1 hcμ_pos hs₁ hs₂ hs₂d hsparse hk1 hk_ge
  rw [← hc_eq] at hk_low hμ
  exact hμ.trans (hbranch2.trans (hant.trans hk_low))

/-- Parameterized max-test tail MGF lower bound holding for every $C_* \ge C_0$. -/
theorem lem_max_test_lower_bound_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), 2 * Real.exp 1 < C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) →
          ∀ {μ : ℝ},
            (μ ^ 2 ≤ c_μ / s₂ *
              Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
                Real.log ((d₂ : ℝ) / s₂)) →
              binomProdSum s₁ s₂ d₁ d₂
                (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
                ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                  (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                    C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
            (2 * (1 - Real.exp (-c_μ))⁻¹ ≤ (d₂ : ℝ) / s₂ →
              (s₁ : ℝ) < s₂ * Real.log ((d₂ : ℝ) / s₂) →
              μ ^ 2 ≤ c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
                (s₁ : ℝ)⁻¹ * Real.log ((1 - Real.exp (-c_μ)) * ((d₂ : ℝ) / s₂)) →
              binomProdSum s₁ s₂ d₁ d₂
                (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
                ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                  (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                    C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, _, hgeom⟩ := lem_geom_series_of_le hα
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ, c₀ = min (c_geom / 4) (1 / 1024) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := hc₀_eq ▸ lt_min (by positivity) (by norm_num)
  have h4c₀_le : 4 * c₀ ≤ c_geom := by linarith [hc₀_eq ▸ min_le_left (c_geom / 4) (1 / 1024 : ℝ)]
  have h1024c₀_le : 1024 * c₀ ≤ 1 := by linarith [hc₀_eq ▸ min_le_right (c_geom / 4) (1 / 1024 : ℝ)]
  obtain ⟨c_base, hcb_eq⟩ : ∃ c_base : ℝ, c_base = 1 - Real.exp (-c₀) := ⟨_, rfl⟩
  have hcb_pos : 0 < c_base :=
    hcb_eq ▸ sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀_pos))
  have hcb_lt1 : c_base < 1 := by linarith [hcb_eq, Real.exp_pos (-c₀)]
  have h4cb_gt4 : 4 < 4 / c_base ^ 2 := by
    have hsq : c_base ^ 2 < 1 := by nlinarith
    rw [lt_div_iff₀ (sq_pos_of_pos hcb_pos)]; nlinarith
  have hlog4cb_gt1 : 1 < Real.log (4 / c_base ^ 2) :=
    (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_four.trans h4cb_gt4)
  obtain ⟨B_const, hBc_eq⟩ : ∃ B_const : ℝ,
      B_const = 1 + Real.log (1 + Real.log (4 / c_base ^ 2)) := ⟨_, rfl⟩
  have hB_gt1 : 1 < B_const :=
    hBc_eq ▸ by linarith [Real.log_pos (by linarith : 1 < 1 + Real.log (4 / c_base ^ 2))]
  obtain ⟨c_μ, hcμ_eq⟩ : ∃ c_μ : ℝ, c_μ = c₀ / B_const := ⟨_, rfl⟩
  have hcμ_pos : 0 < c_μ := hcμ_eq ▸ div_pos hc₀_pos (zero_lt_one.trans hB_gt1)
  have hcμ_le_c₀ : c_μ ≤ c₀ := hcμ_eq ▸ div_le_self hc₀_pos.le hB_gt1.le
  refine ⟨C_geom, hCg1, c_μ, hcμ_pos, hCg2e, fun {C_star} hC {s₁ s₂ d₁ d₂} hs₁ hs₁d hs₂ hs₂d
      hsparse hs₂_lt {μ} ↦ ?_⟩
  have hA_sub : (Finset.Icc 1 s₁).filter (fun k : ℕ ↦
      (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
        C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) ⊆
      (Finset.Icc 1 s₁).filter (fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) :=
    fun _ hk ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.2⟩
  refine ⟨fun hμ ↦ hgeom hC (by positivity) h4c₀_le hs₁ hs₁d hs₂ hs₂d _ hA_sub fun k hk ↦
      lem_max_test_part1 hbar0 hbar1 hc₀_pos h1024c₀_le hcb_eq hcb_pos h4cb_gt4 hlog4cb_gt1
        hBc_eq hB_gt1 hcμ_eq hcμ_le_c₀ hs₁ hs₂ hs₂d hsparse
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1 (Finset.mem_filter.mp hk).2.1 hμ,
    fun hd₂_ge hs₁_lt hμ ↦ hgeom hC (by positivity) (by linarith) hs₁ hs₁d hs₂ hs₂d _ hA_sub
      fun k hk ↦ lem_max_test_part2 hbar0 hbar1 hcμ_pos (by linarith) hs₁ hs₂ hs₂d hsparse hs₂_lt
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        (Finset.mem_filter.mp hk).2.1 hd₂_ge hs₁_lt hμ⟩

/-- Max-test tail MGF lower bound (existential threshold $C_* \ge 1$). -/
theorem lem_max_test_lower_bound {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        (s₂ : ℝ) < s₁ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) →
        ∀ {μ : ℝ},
          (μ ^ 2 ≤ c_μ / s₂ *
            Real.log ((s₂ : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) *
              Real.log ((d₂ : ℝ) / s₂)) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                  C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
          (2 * (1 - Real.exp (-c_μ))⁻¹ ≤ (d₂ : ℝ) / s₂ →
            (s₁ : ℝ) < s₂ * Real.log ((d₂ : ℝ) / s₂) →
            μ ^ 2 ≤ c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) +
              (s₁ : ℝ)⁻¹ * Real.log ((1 - Real.exp (-c_μ)) * ((d₂ : ℝ) / s₂)) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≤ (k : ℝ) ∧
                  C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, _, hgen⟩ :=
    lem_max_test_lower_bound_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, fun hs₁ hs₁d hs₂ hs₂d hsparse hs₂_lt ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hsparse hs₂_lt⟩

/-- Parameterized dense-regime tail MGF lower bound covering all three sub-regimes for every
$C_* \ge C_0$. -/
theorem lem_lb_dense_allrates_of_ge {α : ℝ} (hα : 0 < α) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), 2 * Real.exp 1 < C₀ ∧ c_μ < 1 ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        let c := 1 - Real.exp (-c_μ * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
          Real.log (C_star / (2 * Real.exp 1)))
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (2 * Real.exp 1) ^ (-4 : ℝ) * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
          ∀ {μ : ℝ},
            ((c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁ →
              μ ^ 2 ≤ C_star⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * Real.log (c * ((d₂ : ℝ) / s₂)) +
                c_μ / s₂ * Real.log (C_star / (2 * Real.exp 1)) →
              binomProdSum s₁ s₂ d₁ d₂
                (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
                ((Finset.Icc 1 s₁).filter
                  fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
            (C_star * (s₁ : ℝ) ^ 2 / d₁ < c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) →
              c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) ≤ s₁ →
              μ ^ 2 ≤ c_μ / s₂ * Real.log ((s₂ : ℝ) * d₁ * Real.log (c * ((d₂ : ℝ) / s₂)) /
                (c_μ * 2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) →
              binomProdSum s₁ s₂ d₁ d₂
                (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
                ((Finset.Icc 1 s₁).filter
                  fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
            ((s₁ : ℝ) < c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) →
              μ ^ 2 ≤ (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) +
                c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) →
              binomProdSum s₁ s₂ d₁ d₂
                (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
                ((Finset.Icc 1 s₁).filter
                  fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α)) := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, hcg1, hgeom⟩ := lem_geom_series_of_le hα
  refine ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, hcg1, ?_⟩
  intro C_star hC c s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hdense μ
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₁d_le : s₁ ≤ d₁ := Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans hs₁d_le)
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hC_gt_2e : 2 * Real.exp 1 < C_star := hCg2e.trans_le hC
  have hC_pos : 0 < C_star := lt_trans (by positivity) hC_gt_2e
  have hlogC : 0 < Real.log (C_star / (2 * Real.exp 1)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hC_gt_2e)
  set c₀ : ℝ := c_geom * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
    Real.log (C_star / (2 * Real.exp 1))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc_eq : c = 1 - Real.exp (-c₀) := by dsimp only [c, c₀]; congr 2; ring
  set A : Finset ℕ := (Finset.Icc 1 s₁).filter fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)
  have hB_pos : 0 < (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by positivity
  have ha_pos : 0 < c_geom / s₂ := by positivity
  have hk_low : ∀ k ∈ A,
      linLogFun (Real.log (c * ((d₂ : ℝ) / s₂))) (c_geom / s₂)
        ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k ≤ geom_g_val c_geom s₁ s₂ d₁ d₂ k := by
    intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hmem.1).1
    have hk_ge : C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) := hmem.2
    have hlog_ge : Real.log (C_star / (2 * Real.exp 1)) ≤
        Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [(div_le_iff₀ hd₁_pos).mp hk_ge, Real.exp_pos 1]
    have hks₂ : C_star * (2 * Real.exp 1) ^ (-4 : ℝ) ≤ (k : ℝ) / s₂ := by
      rw [le_div_iff₀ hs₂_pos]
      have h2 := mul_le_mul_of_nonneg_left hdense (show 0 ≤ C_star / d₁ by positivity)
      have h3 : C_star / d₁ * ((2 * Real.exp 1) ^ (-4 : ℝ) * d₁ * s₂) =
          C_star * (2 * Real.exp 1) ^ (-4 : ℝ) * s₂ := by field_simp [hd₁_pos.ne']
      have h4 : C_star / d₁ * (s₁ : ℝ) ^ 2 ≤ k := by rw [div_mul_eq_mul_div]; exact hk_ge
      linarith
    have hexp_ge :
        c₀ ≤ c_geom * k / s₂ * Real.log ((k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
      (le_of_eq (by dsimp only [c₀]; ring)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hks₂ hcg0.le) hlog_ge hlogC.le
          (by positivity)).trans_eq (by ring))
    have hg := geom_g_val_ge_linLogFun hc₀_pos hs₂ (hs₂.trans hs₂d) hk1 hexp_ge
    rw [← hc_eq] at hg
    refine le_trans (le_of_eq ?_) hg
    rw [linLogFun, (mul_div_assoc (k : ℝ) (d₁ : ℝ) (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)).symm]
  refine ⟨fun hcase hμ ↦ ?_, fun hcase1 _ hμ ↦ ?_, fun hcase hμ ↦ ?_⟩
  · refine hgeom hC hcg0 le_rfl hs₁ hs₁d hs₂ hs₂d A Finset.Subset.rfl fun k hk ↦ ?_
    have hM_le : Real.log (c * ((d₂ : ℝ) / s₂)) ≤
        (c_geom / s₂) * (C_star * (s₁ : ℝ) ^ 2 / d₁) :=
      (le_of_eq (by field_simp [hcg0.ne', hs₂_pos.ne'])).trans
        (mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ c_geom / s₂))
    have hmono := linLogFun_monotoneOn ha_pos hB_pos
      (by positivity : 0 < C_star * (s₁ : ℝ) ^ 2 / d₁) (Finset.mem_filter.mp hk).2 hM_le
    have heq_k₀ : C_star⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * Real.log (c * ((d₂ : ℝ) / s₂)) +
        c_geom / s₂ * Real.log (C_star / (2 * Real.exp 1)) =
        linLogFun (Real.log (c * ((d₂ : ℝ) / s₂))) (c_geom / s₂)
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) (C_star * (s₁ : ℝ) ^ 2 / d₁) := by
      rw [linLogFun,
        show C_star * (s₁ : ℝ) ^ 2 / d₁ * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
        C_star / (2 * Real.exp 1) by field_simp [hs₁_pos.ne', hd₁_pos.ne']]
      congr 1; field_simp [hs₁_pos.ne', hd₁_pos.ne', hC_pos.ne']
    exact hμ.trans (heq_k₀ ▸ hmono.trans (hk_low k hk))
  · refine hgeom hC hcg0 le_rfl hs₁ hs₁d hs₂ hs₂d A Finset.Subset.rfl fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hM₂_pos : 0 < Real.log (c * ((d₂ : ℝ) / s₂)) :=
      (mul_pos_iff_of_pos_left (by positivity : 0 < c_geom⁻¹ * s₂)).mp
        (lt_of_le_of_lt (by positivity) hcase1)
    have hopt := linLogFun_ge_at_opt hM₂_pos ha_pos hB_pos hk_pos
    have harg_eq : Real.log (c * ((d₂ : ℝ) / s₂)) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) /
        (c_geom / s₂) = (s₂ : ℝ) * d₁ * Real.log (c * ((d₂ : ℝ) / s₂)) /
          (c_geom * 2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by
      field_simp [hs₁_pos.ne', hs₂_pos.ne', hcg0.ne']
    have hle_opt : c_geom / s₂ * Real.log ((s₂ : ℝ) * d₁ * Real.log (c * ((d₂ : ℝ) / s₂)) /
        (c_geom * 2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ≤
        c_geom / s₂ * (1 + Real.log (Real.log (c * ((d₂ : ℝ) / s₂)) *
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) / (c_geom / s₂))) :=
      harg_eq ▸ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha_pos.le
    exact hμ.trans (hle_opt.trans (hopt.trans (hk_low k hk)))
  · refine hgeom hC hcg0 le_rfl hs₁ hs₁d hs₂ hs₂d A Finset.Subset.rfl fun k hk ↦ ?_
    have hks₁ : (k : ℝ) ≤ s₁ := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hau : c_geom / s₂ * s₁ ≤ Real.log (c * ((d₂ : ℝ) / s₂)) :=
      (mul_le_mul_of_nonneg_left hcase.le (by positivity : 0 ≤ c_geom / s₂)).trans_eq
        (by field_simp [hcg0.ne', hs₂_pos.ne'])
    have hant := linLogFun_antitoneOn ha_pos hB_pos hk_pos hks₁ hau
    have heq_s₁ : (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) +
        c_geom / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) =
        linLogFun (Real.log (c * ((d₂ : ℝ) / s₂))) (c_geom / s₂)
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) s₁ := by
      rw [linLogFun, show (s₁ : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
        (d₁ : ℝ) / (2 * Real.exp 1 * s₁) by field_simp [hs₁_pos.ne']]
    exact hμ.trans (heq_s₁ ▸ hant.trans (hk_low k hk))

/-- Dense-regime tail MGF lower bound covering all three sub-regimes. -/
theorem lem_lb_dense_allrates {α : ℝ} (hα : 0 < α) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), 2 * Real.exp 1 < C_star ∧
      let c := 1 - Real.exp (-c_μ * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
        Real.log (C_star / (2 * Real.exp 1)))
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (2 * Real.exp 1) ^ (-4 : ℝ) * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
        ∀ {μ : ℝ},
          ((c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) ≤ C_star * (s₁ : ℝ) ^ 2 / d₁ →
            μ ^ 2 ≤ C_star⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * Real.log (c * ((d₂ : ℝ) / s₂)) +
              c_μ / s₂ * Real.log (C_star / (2 * Real.exp 1)) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter
                fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
          (C_star * (s₁ : ℝ) ^ 2 / d₁ < c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) →
            c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) ≤ s₁ →
            μ ^ 2 ≤ c_μ / s₂ * Real.log ((s₂ : ℝ) * d₁ * Real.log (c * ((d₂ : ℝ) / s₂)) /
              (c_μ * 2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter
                fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α) ∧
          ((s₁ : ℝ) < c_μ⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)) →
            μ ^ 2 ≤ (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) +
              c_μ / s₂ * Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter
                fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α)) := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, hC₀2e, _, hgen⟩ := lem_lb_dense_allrates_of_ge hα
  exact ⟨C₀, hC₀1, c_μ, hcμ0, hC₀2e, fun hs₁ hs₁d hs₂ hs₂d hdense ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hdense⟩

end MaxTestAndDense

/-! ### Truncated Chi-Squared and Max-Linear Tail MGF Bounds -/
section TruncChiSqAndMaxLin

/-- Truncated-$\chi^2$ threshold $M(c_\mu)$ in the regime $s_2^2 / d_2 \le 2 e s_1^2 / d_1$. -/
noncomputable def rateS1D1Big (c_μ : ℝ) (s₁ s₂ d₁ d₂ : ℕ) : ℝ :=
  if (s₁ : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) then
    (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
      Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)))
  else
    Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
      Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
          Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))))

lemma rateS1D1Big_def (c_μ : ℝ) (s₁ s₂ d₁ d₂ : ℕ) :
    rateS1D1Big c_μ s₁ s₂ d₁ d₂ =
      if (s₁ : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) then
        (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
          Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁)))
      else
        Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
          Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
            Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
              Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)))) := (rfl)

private lemma truncChiSqFun_at_s1 (c_μ : ℝ) {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) :
    truncChiSqFun (c_μ * d₂ / (s₂ : ℝ) ^ 2) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) s₁ =
      (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have h1 : c_μ * d₂ / (s₂ : ℝ) ^ 2 * s₁ = c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) := by ring
  have h2 : (s₁ : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
      (d₁ : ℝ) / (2 * Real.exp 1 * s₁) := by field_simp [hs₁_pos.ne']
  rw [truncChiSqFun, h1, h2]

private lemma truncChiSqFun_at_s2_div (c_μ : ℝ) {s₁ s₂ d₁ d₂ : ℕ} (hs₂ : 1 ≤ s₂)
    (hL : Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≠ 0) :
    truncChiSqFun (c_μ * d₂ / (s₂ : ℝ) ^ 2) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
        ((s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) =
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
        Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
          Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)))) := by
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  set L : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
  have h0 : ((s₂ : ℝ) / L)⁻¹ = L / s₂ := inv_div _ _
  have h1 : c_μ * (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * ((s₂ : ℝ) / L) =
      c_μ * ((d₂ : ℝ) / (s₂ * L)) := by field_simp [hs₂_pos.ne', hL]
  have h2 : (s₂ : ℝ) / L * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
      (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) := by ring
  rw [truncChiSqFun, h0, h1, h2]

private lemma ratio_s2d2_ge_two_exp {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hs2d2 : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂) :
    2 * Real.exp 1 ≤ (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂) ∧
      1 < Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hx : 2 * Real.exp 1 ≤ (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂) := by
    have hm := mul_le_mul_of_nonneg_right hs2d2 (by positivity : 0 ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2)
    have hl : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) =
        2 * Real.exp 1 := by field_simp [hs₁_pos.ne', hd₁_pos.ne']
    have hr : (s₂ : ℝ) ^ 2 / d₂ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) =
        (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂) := by ring
    linarith [hl, hr]
  have he_lt : Real.exp 1 < (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂) :=
    lt_of_lt_of_le (by linarith [Real.exp_pos 1]) hx
  have hlog : 1 < Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) he_lt
  exact ⟨hx, hlog⟩

private lemma truncChiSqFun_le_geom_of_C_star {C_geom C_star c_geom : ℝ}
    {s₁ s₂ d₁ d₂ k : ℕ} (hCg2e : 2 * Real.exp 1 < C_geom) (hC : C_geom ≤ C_star)
    (hcg0 : 0 ≤ c_geom) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hk1 : 1 ≤ k) (hk_ge : C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) :
    truncChiSqFun (c_geom * d₂ / (s₂ : ℝ) ^ 2)
      ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k ≤
      geom_g_val c_geom s₁ s₂ d₁ d₂ k := by
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hk_ge_2e : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 ≤ (k : ℝ) * d₁ :=
    calc 2 * Real.exp 1 * (s₁ : ℝ) ^ 2
        ≤ C_star * (s₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (hCg2e.le.trans hC) (sq_nonneg _)
      _ ≤ (k : ℝ) * d₁ := (div_le_iff₀ hd₁_pos).mp hk_ge
  exact truncChiSqFun_le_geom_g_val hcg0 hs₁ hs₂ hd₂ hk1 hk_ge_2e

private lemma truncChiSqFun_antitone_s1d1big {c_μ C_star : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hcμ : 0 < c_μ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hs2d2 : (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁)
    (hC1 : 2 * Real.exp 1 ^ 2 ≤ C_star) (hC2 : 2 * Real.exp 1 ^ 3 / c_μ ≤ C_star) :
    AntitoneOn (truncChiSqFun (c_μ * d₂ / (s₂ : ℝ) ^ 2)
      ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) (Set.Ici (C_star * (s₁ : ℝ) ^ 2 / d₁)) := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hC_pos : 0 < C_star := lt_of_lt_of_le (by positivity) hC1
  set k₀ : ℝ := C_star * (s₁ : ℝ) ^ 2 / d₁
  set A : ℝ := c_μ * (d₂ : ℝ) / (s₂ : ℝ) ^ 2
  set B : ℝ := (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)
  have hkB_eq : k₀ * B = C_star / (2 * Real.exp 1) := by
    dsimp only [k₀, B]; field_simp [hs₁_pos.ne', hd₁_pos.ne']
  have hkB : Real.exp 1 ≤ k₀ * B := by
    rw [hkB_eq, le_div_iff₀ (by positivity)]; linarith [sq (Real.exp 1), hC1]
  have hlog1 : 1 ≤ Real.log (k₀ * B) := by simpa using Real.log_le_log (Real.exp_pos 1) hkB
  have h1_le : 1 ≤ 2 * Real.exp 1 * ((s₁ : ℝ) ^ 2 / d₁) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right hs2d2 (by positivity : 0 ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
    have hinv : (s₂ : ℝ) ^ 2 / d₂ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) = 1 := by
      field_simp [hs₂_pos.ne', hd₂_pos.ne']
    have hrhs : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) =
        2 * Real.exp 1 * ((s₁ : ℝ) ^ 2 / d₁) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) := by ring
    linarith
  have hcC : Real.exp 1 ^ 2 ≤ c_μ * C_star / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := (div_le_iff₀ hcμ).mp hC2
    nlinarith only [hmul, Real.exp_pos 1]
  have hAk_eq : A * k₀ = (c_μ * C_star / (2 * Real.exp 1)) *
      (2 * Real.exp 1 * ((s₁ : ℝ) ^ 2 / d₁) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) := by
    dsimp only [A, k₀]; field_simp [Real.exp_ne_zero]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hAk₀ : Real.exp 2 ≤ A * k₀ := by
    rw [hexp2, hAk_eq]
    calc Real.exp 1 ^ 2 = Real.exp 1 ^ 2 * 1 := (mul_one _).symm
      _ ≤ (c_μ * C_star / (2 * Real.exp 1)) *
            (2 * Real.exp 1 * ((s₁ : ℝ) ^ 2 / d₁) * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2)) :=
          mul_le_mul hcC h1_le zero_le_one (by positivity)
  have hAB : Real.exp 2 ≤ A * k₀ * Real.log (k₀ * B) := by
    calc Real.exp 2 ≤ A * k₀ := hAk₀
      _ = A * k₀ * 1 := (mul_one _).symm
      _ ≤ A * k₀ * Real.log (k₀ * B) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
  exact truncChiSqFun_antitoneOn (by positivity) (by positivity) (by positivity) hkB hAB

private lemma truncChiSqFun_antitone_s2d2big {c_μ C_star : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hcμ : 0 < c_μ) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hs2d2 : 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂)
    (hC1 : 2 * Real.exp 1 ^ 2 ≤ C_star) (hC2 : 2 * Real.exp 1 ^ 2 / c_μ ≤ C_star) :
    AntitoneOn (truncChiSqFun (c_μ * d₂ / (s₂ : ℝ) ^ 2)
      ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)))
      (Set.Ici (max (C_star * (s₁ : ℝ) ^ 2 / d₁) (C_star * ((s₂ : ℝ) ^ 2 / d₂) /
        Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))))) := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  have hC_pos : 0 < C_star := lt_of_lt_of_le (by positivity) hC1
  set x : ℝ := (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)
  obtain ⟨_, hlogx_gt1⟩ := ratio_s2d2_ge_two_exp hs₁ hs₂ hd₁ hd₂ hs2d2
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  set k₀ : ℝ := max (C_star * (s₁ : ℝ) ^ 2 / d₁) (C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x)
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set A : ℝ := c_μ * (d₂ : ℝ) / (s₂ : ℝ) ^ 2
  set B : ℝ := (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)
  have hC_2e : Real.exp 1 ≤ C_star / (2 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith [sq (Real.exp 1), hC1]
  have hkB : Real.exp 1 ≤ k₀ * B := by
    have hm := mul_le_mul_of_nonneg_right (le_max_left (C_star * (s₁ : ℝ) ^ 2 / d₁)
      (C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x)) (by positivity : 0 ≤ B)
    have heq : C_star * (s₁ : ℝ) ^ 2 / d₁ * B = C_star / (2 * Real.exp 1) := by
      dsimp only [B]; field_simp [hs₁_pos.ne', hd₁_pos.ne']
    exact hC_2e.trans (heq ▸ hm)
  have hAk : c_μ * C_star / Real.log x ≤ A * k₀ := by
    have hm := mul_le_mul_of_nonneg_left (le_max_right (C_star * (s₁ : ℝ) ^ 2 / d₁)
      (C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x)) (by positivity : 0 ≤ A)
    have heq : A * (C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x) = c_μ * C_star / Real.log x := by
      dsimp only [A]; field_simp [hs₂_pos.ne', hd₂_pos.ne', hlogx_pos.ne']
    exact heq ▸ hm
  have hlog_kB : Real.log x / 2 ≤ Real.log (k₀ * B) := by
    have hm := mul_le_mul_of_nonneg_right (le_max_right (C_star * (s₁ : ℝ) ^ 2 / d₁)
      (C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x)) (by positivity : 0 ≤ B)
    have heq : C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x * B =
        (C_star / (2 * Real.exp 1)) * (x / Real.log x) := by
      dsimp only [B, x]; field_simp [hs₁_pos.ne', hd₂_pos.ne', hlogx_pos.ne', Real.exp_ne_zero]
    have hlog_le := Real.log_le_log
      (by positivity : 0 < (C_star / (2 * Real.exp 1)) * (x / Real.log x)) (heq ▸ hm)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hlogx_pos.ne'] at hlog_le
    have hlogC : 1 ≤ Real.log (C_star / (2 * Real.exp 1)) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hC_2e
    linarith [log_le_half hlogx_pos]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hAB : Real.exp 2 ≤ A * k₀ * Real.log (k₀ * B) := by
    have hcC : Real.exp 1 ^ 2 ≤ c_μ * C_star / 2 := by
      rw [le_div_iff₀ (by norm_num)]; linarith [(div_le_iff₀ hcμ).mp hC2]
    have hprod : (c_μ * C_star / Real.log x) * (Real.log x / 2) = c_μ * C_star / 2 := by
      field_simp [hlogx_pos.ne']
    linarith [mul_le_mul hAk hlog_kB (by positivity) (by positivity)]
  exact truncChiSqFun_antitoneOn (by positivity) (by positivity) hk₀_pos hkB hAB

/-- Nonnegativity of `rateS1D1Big` under the sparsity and aspect-ratio bounds. -/
lemma rateS1D1Big_nonneg {c_μ bar_c : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hcμ : 0 ≤ c_μ) (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hs₁ : 1 ≤ s₁) (hs₁d : 2 * Real.exp 1 * s₁ ≤ d₁) (hs₂ : 1 ≤ s₂)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂) :
    0 ≤ rateS1D1Big c_μ s₁ s₂ d₁ d₂ := by
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  obtain ⟨_, _, _, hlog1, hexp_z⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  rw [rateS1D1Big_def]; split_ifs
  · have hlog_nn := Real.log_nonneg ((one_le_div (by positivity)).mpr hs₁d)
    exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  · set L : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
    have hL_pos : 0 < L := zero_lt_one.trans hlog1
    have hratio : 1 ≤ (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) := by
      rw [one_le_div (by positivity)]
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hexp_z.le (sq_nonneg _)).trans_eq
          (div_mul_cancel₀ _ (sq_pos_of_pos hs₁_pos).ne'))
    have hlog_nn := Real.log_nonneg hratio
    exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

/-- Two-term lower bound $2 M(c_\mu) \ge f^{(1)}(s_1) + f^{(1)}(s_2 / \log(d_1 s_2 / s_1^2))$. -/
theorem two_mul_rateS1D1Big_ge {c_μ bar_c C_star : ℝ} {s₁ s₂ d₁ d₂ : ℕ}
    (hcμ : 0 < c_μ) (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂)
    (hs2d2 : (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁)
    (hC1 : 2 * Real.exp 1 ^ 2 ≤ C_star) (hC2 : 2 * Real.exp 1 ^ 3 / c_μ ≤ C_star)
    (hlow : C_star * (s₁ : ℝ) ^ 2 / d₁ ≤
      min (s₁ : ℝ) ((s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) :
    (s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
        Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) +
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
        Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
          Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
            Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)))) ≤
      2 * rateS1D1Big c_μ s₁ s₂ d₁ d₂ := by
  obtain ⟨_, hd₁_pos, _, hlog1, _⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd₁_pos
  have hant := truncChiSqFun_antitone_s1d1big hcμ hs₁ hs₂ hd₁ (hs₂.trans hs₂d) hs2d2 hC1 hC2
  set L : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
  have hL_ne : L ≠ 0 := (zero_lt_one.trans hlog1).ne'
  rw [← truncChiSqFun_at_s1 c_μ hs₁, ← truncChiSqFun_at_s2_div c_μ hs₂ hL_ne, rateS1D1Big_def]
  have hs₁_mem : (s₁ : ℝ) ∈ Set.Ici (C_star * (s₁ : ℝ) ^ 2 / d₁) := hlow.trans (min_le_left _ _)
  have hs₂_mem : (s₂ : ℝ) / L ∈ Set.Ici (C_star * (s₁ : ℝ) ^ 2 / d₁) :=
    hlow.trans (min_le_right _ _)
  split_ifs with hle
  · rw [← truncChiSqFun_at_s1 c_μ hs₁]; linarith [hant hs₁_mem hs₂_mem hle]
  · rw [← truncChiSqFun_at_s2_div c_μ hs₂ hL_ne]
    linarith [hant hs₂_mem hs₁_mem (not_le.mp hle).le]

private lemma binomProdSum_filter_and_lt {α C_geom c_geom C_star μ : ℝ}
    {s₁ s₂ d₁ d₂ : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hCg : 2 * Real.exp 1 < C_geom) (hC : C_geom ≤ C_star) (hcg0 : 0 < c_geom)
    (hs₁ : 1 ≤ s₁) (hs₁d : 2 * s₁ ≤ d₁) (hs₂ : 1 ≤ s₂) (hs₂d : s₂ ≤ d₂)
    (hgeom : ∀ {C_star c_μ : ℝ}, C_geom ≤ C_star → 0 < c_μ → c_μ ≤ c_geom →
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂)
        {μ : ℝ} (A : Finset ℕ),
        A ⊆ (Finset.Icc 1 s₁).filter (fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) →
        (∀ k ∈ A, μ ^ 2 ≤ geom_g_val c_μ s₁ s₂ d₁ d₂ k) →
        binomProdSum s₁ s₂ d₁ d₂
          (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ A < α)
    (hμ : ∀ k : ℕ, 1 ≤ k → k ≤ s₁ → C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) → P k →
      truncChiSqFun (c_geom * d₂ / (s₂ : ℝ) ^ 2)
        ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k ≤ geom_g_val c_geom s₁ s₂ d₁ d₂ k →
      μ ^ 2 ≤ geom_g_val c_geom s₁ s₂ d₁ d₂ k) :
    binomProdSum s₁ s₂ d₁ d₂
      (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
      ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
        C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧ P k) < α := by
  have hd₁ : 1 ≤ d₁ := hs₁.trans (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d)
  refine hgeom hC hcg0 le_rfl hs₁ hs₁d hs₂ hs₂d _
    (fun _ hk ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.1⟩)
    fun k hk ↦ ?_
  have hmem := Finset.mem_filter.mp hk
  have hk_icc := Finset.mem_Icc.mp hmem.1
  exact hμ k hk_icc.1 hk_icc.2 hmem.2.1 hmem.2.2
    (truncChiSqFun_le_geom_of_C_star hCg hC hcg0.le hs₁ hs₂ hd₁ (hs₂.trans hs₂d)
      hk_icc.1 hmem.2.1)

/-- Parameterized truncated-$\chi^2$ tail MGF lower bound when $s_2^2 / d_2 \le 2e s_1^2 / d_1$,
holding for every $C_* \ge C_0$. -/
theorem lem_lb_s1d1big_truncchi2_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ),
      2 * Real.exp 1 ^ 2 ≤ C₀ ∧ 2 * Real.exp 1 ^ 3 / c_μ ≤ C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ rateS1D1Big c_μ s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, _, hgeom⟩ := lem_geom_series_of_le hα
  let C₀ : ℝ := max C_geom (max (2 * Real.exp 1 ^ 2) (2 * Real.exp 1 ^ 3 / c_geom))
  refine ⟨C₀, hCg1.trans (le_max_left _ _), c_geom, hcg0,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro C_star hC s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hsparse hs2d2 μ hμ
  have hC_Cg : C_geom ≤ C_star := (le_max_left _ _).trans hC
  have hC1 : 2 * Real.exp 1 ^ 2 ≤ C_star := ((le_max_left _ _).trans (le_max_right _ _)).trans hC
  have hC2 : 2 * Real.exp 1 ^ 3 / c_geom ≤ C_star :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hC
  obtain ⟨_, hd₁_pos, _, hlog1, _⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd₁_pos
  have hant := truncChiSqFun_antitone_s1d1big hcg0 hs₁ hs₂ hd₁ (hs₂.trans hs₂d) hs2d2 hC1 hC2
  set L : ℝ := Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)
  have hL_ne : L ≠ 0 := (zero_lt_one.trans hlog1).ne'
  refine binomProdSum_filter_and_lt hCg2e hC_Cg hcg0 hs₁ hs₁d hs₂ hs₂d hgeom
    fun k _ hks₁_nat hk_low hk_up htrunc ↦ ?_
  have hks₁ : (k : ℝ) ≤ s₁ := by exact_mod_cast hks₁_nat
  have hrate_le : rateS1D1Big c_geom s₁ s₂ d₁ d₂ ≤
      truncChiSqFun (c_geom * d₂ / (s₂ : ℝ) ^ 2)
        ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k := by
    rw [rateS1D1Big_def]
    split_ifs
    · rw [← truncChiSqFun_at_s1 c_geom hs₁]
      exact hant hk_low (hk_low.trans hks₁) hks₁
    · rw [← truncChiSqFun_at_s2_div c_geom hs₂ hL_ne]
      exact hant hk_low (hk_low.trans hk_up) hk_up
  exact hμ.trans (hrate_le.trans htrunc)

/-- Truncated-$\chi^2$ tail MGF lower bound when $s_2^2 / d_2 \le 2e s_1^2 / d_1$. -/
theorem lem_lb_s1d1big_truncchi2 {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        (s₂ : ℝ) ^ 2 / d₂ ≤ 2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ rateS1D1Big c_μ s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, _, _, hgen⟩ := lem_lb_s1d1big_truncchi2_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, fun hs₁ hs₁d hs₂ hs₂d hsparse hs2d2 ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hsparse hs2d2⟩

/-- Parameterized max-linear tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$,
holding for every $C_* \ge C_0$ with a $C_*$-dependent multiplier $c'_\mu > 0$. -/
theorem lem_lb_s2d2big_maxlin_of_ge {α : ℝ} (hα : 0 < α) :
    ∃ C₀ ≥ (1 : ℝ), 2 * Real.exp 1 < C₀ ∧ 2 * Real.exp 1 ^ 2 ≤ C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star → ∃ c'_μ > (0 : ℝ),
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) *
              Real.log (max (C_star / (2 * Real.exp 1))
                ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                    Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))) < α := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, _, hgeom⟩ := lem_geom_series_of_le hα
  let C₀ : ℝ := max C_geom (2 * Real.exp 1 ^ 2)
  refine ⟨C₀, hCg1.trans (le_max_left _ _), hCg2e.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro C_star hC
  have hC_Cg : C_geom ≤ C_star := (le_max_left _ _).trans hC
  have hC_2e2 : 2 * Real.exp 1 ^ 2 ≤ C_star := (le_max_right _ _).trans hC
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hC_gt_e : Real.exp 1 < C_star := lt_of_lt_of_le (by nlinarith only [he1]) hC_2e2
  have hC_pos : 0 < C_star := lt_trans (Real.exp_pos 1) hC_gt_e
  have hlogC : 1 < Real.log C_star := by simpa using Real.log_lt_log (Real.exp_pos 1) hC_gt_e
  let B : ℝ := 2 * c_geom * C_star * Real.log C_star
  have hB_pos : 0 < B := by positivity
  let c : ℝ := Real.log (1 + B) / B
  have hc_pos : 0 < c := div_pos (Real.log_pos (by linarith)) hB_pos
  let c'_μ : ℝ := c * c_geom
  refine ⟨c'_μ, mul_pos hc_pos hcg0, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs2d2 μ hμ
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hd₁ : 1 ≤ d₁ := hs₁.trans (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d)
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hs₂_pos : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₂ : 1 ≤ d₂ := hs₂.trans hs₂d
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr hd₂
  set x : ℝ := (d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)
  obtain ⟨hx_ge, hlogx_gt1⟩ := ratio_s2d2_ge_two_exp hs₁ hs₂ hd₁ hd₂ hs2d2
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  refine binomProdSum_filter_and_lt hCg2e hC_Cg hcg0 hs₁ hs₁d hs₂ hs₂d hgeom
    fun k hk1 _ hk_low hk_up htrunc ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  set u : ℝ := c_geom * (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * k *
    Real.log ((k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)))
  have hkd₁_ge1 : 1 ≤ (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
    rw [← mul_div_assoc]
    exact (one_le_div (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (hCg2e.le.trans hC_Cg) (sq_nonneg _)).trans
        ((div_le_iff₀ hd₁_pos).mp hk_low))
  have hlogk_nn : 0 ≤ Real.log ((k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) :=
    Real.log_nonneg hkd₁_ge1
  have hu_le : u ≤ B := by
    have h1 : c_geom * (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * k ≤ c_geom * C_star / Real.log x :=
      (mul_le_mul_of_nonneg_left hk_up (by positivity : 0 ≤ c_geom * d₂ / (s₂ : ℝ) ^ 2)).trans_eq
        (by field_simp [hs₂_pos.ne', hd₂_pos.ne', hlogx_pos.ne'])
    have h2 : (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ≤ C_star * x := by
      have hm := mul_le_mul_of_nonneg_right hk_up
        (by positivity : 0 ≤ (d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))
      have heq : C_star * ((s₂ : ℝ) ^ 2 / d₂) / Real.log x *
          ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
          (C_star * x) / (2 * Real.exp 1 * Real.log x) := by
        dsimp only [x]; field_simp [hs₁_pos.ne', hd₂_pos.ne', hlogx_pos.ne', Real.exp_ne_zero]
      exact hm.trans (heq ▸ div_le_self (by positivity) (by nlinarith only [he1, hlogx_gt1]))
    have hlog_u : Real.log ((k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) ≤
        Real.log C_star + Real.log x := by
      rw [← Real.log_mul hC_pos.ne' hx_pos.ne']; exact Real.log_le_log (by positivity) h2
    have hdiv_le : Real.log C_star / Real.log x + 1 ≤ 2 * Real.log C_star := by
      have hd := div_le_self (by linarith : 0 ≤ Real.log C_star) hlogx_gt1.le; linarith
    have hrhs : (c_geom * C_star / Real.log x) * (Real.log C_star + Real.log x) =
        c_geom * C_star * (Real.log C_star / Real.log x + 1) := by field_simp [hlogx_pos.ne']
    calc u ≤ (c_geom * C_star / Real.log x) * (Real.log C_star + Real.log x) :=
          mul_le_mul h1 hlog_u hlogk_nn (by positivity)
      _ = c_geom * C_star * (Real.log C_star / Real.log x + 1) := hrhs
      _ ≤ c_geom * C_star * (2 * Real.log C_star) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = B := by dsimp only [B]; ring
  have hconc := mul_log_one_add_le_log_one_add_mul (x := B) (c := u / B)
    hB_pos.le (div_nonneg (by positivity) hB_pos.le) ((div_le_one hB_pos).mpr hu_le)
  have hc_u : c * u ≤ Real.log (1 + u) := by
    have h1 : (u / B) * Real.log (1 + B) = c * u := by dsimp only [c]; ring
    rwa [h1, div_mul_cancel₀ u hB_pos.ne'] at hconc
  have hlow : c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) *
      Real.log ((k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) ≤
      truncChiSqFun (c_geom * d₂ / (s₂ : ℝ) ^ 2)
        ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) k := by
    have hm := mul_le_mul_of_nonneg_left hc_u (inv_nonneg.mpr hk_pos.le)
    rw [truncChiSqFun]; refine le_trans (le_of_eq ?_) hm
    dsimp only [c'_μ, u]; field_simp [hk_pos.ne', hs₂_pos.ne']
  have hmax_le : max (C_star / (2 * Real.exp 1)) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) ≤
      (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by
    refine max_le ?_ (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk1))
    calc C_star / (2 * Real.exp 1)
        = C_star * (s₁ : ℝ) ^ 2 / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) := by
            field_simp [hs₁_pos.ne', Real.exp_ne_zero]
      _ ≤ (k : ℝ) * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right ((div_le_iff₀ hd₁_pos).mp hk_low) (by positivity)
      _ = (k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) := by ring
  have hrate_le : c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) *
      Real.log (max (C_star / (2 * Real.exp 1)) ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) ≤
      c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) *
        Real.log ((k : ℝ) * ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hmax_le) (by positivity)
  exact hμ.trans (hrate_le.trans (hlow.trans htrunc))

/-- Max-linear tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$. -/
theorem lem_lb_s2d2big_maxlin {α : ℝ} (hα : 0 < α) :
    ∃ C_star ≥ (1 : ℝ), ∃ c'_μ > (0 : ℝ), 2 * Real.exp 1 < C_star ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c'_μ * ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) *
            Real.log (max (C_star / (2 * Real.exp 1))
              ((d₁ : ℝ) / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2))) →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                (k : ℝ) ≤ C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                  Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂))) < α := by
  obtain ⟨C₀, hC₀1, hC₀2e, _, hgen⟩ := lem_lb_s2d2big_maxlin_of_ge hα
  obtain ⟨c'_μ, hc'0, hbound⟩ := hgen (C_star := C₀) le_rfl
  exact ⟨C₀, hC₀1, c'_μ, hc'0, hC₀2e, fun hs₁ hs₁d hs₂ hs₂d hs2d2 ↦ hbound hs₁ hs₁d hs₂ hs₂d hs2d2⟩

/-- Parameterized mid-range truncated-$\chi^2$ tail MGF lower bound when
$s_2^2 / d_2 \ge 2e s_1^2 / d_1$, holding for every $C_* \ge C_0$. -/
theorem lem_lb_s2d2big_truncchi2_of_ge {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C₀ ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), 2 * Real.exp 1 < C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star →
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * Real.exp 1 * s₁ ≤ d₁),
          1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
          2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ (1 / 2 : ℝ) *
              ((s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
                Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) +
              Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
                Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
                  Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
                    Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))))) →
            binomProdSum s₁ s₂ d₁ d₂
              (by exact_mod_cast (show (s₁ : ℝ) ≤ d₁ by
                nlinarith only [Real.one_lt_exp_iff.mpr one_pos, hs₁d]))
              hs₂d μ
              ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
                C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                  C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                    Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) ≤ (k : ℝ) ∧
                  (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C_geom, hCg1, c_geom, hcg0, hCg2e, _, hgeom⟩ := lem_geom_series_of_le hα
  let C₀ : ℝ := max C_geom (max (2 * Real.exp 1 ^ 2) (2 * Real.exp 1 ^ 2 / c_geom))
  refine ⟨C₀, hCg1.trans (le_max_left _ _), c_geom, hcg0, hCg2e.trans_le (le_max_left _ _), ?_⟩
  intro C_star hC s₁ s₂ d₁ d₂ hs₁ hs₁d_exp hs₂ hs₂d hsparse hs2d2 μ hμ
  have hs₁d : 2 * s₁ ≤ d₁ := by
    exact_mod_cast (show (2 * s₁ : ℝ) ≤
      d₁ by nlinarith only [Real.one_lt_exp_iff.mpr one_pos, hs₁d_exp])
  obtain ⟨_, hd₁_pos, _, hlogL1, _⟩ := sparse_ratio_ge_exp_four hbar0 hbar1 hs₁ hs₂ hsparse
  have hd₁ : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd₁_pos
  have hant := truncChiSqFun_antitone_s2d2big hcg0 hs₁ hs₂ hd₁ (hs₂.trans hs₂d) hs2d2
    (((le_max_left _ _).trans (le_max_right _ _)).trans hC)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hC)
  have hL_ne : Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ≠ 0 := (zero_lt_one.trans hlogL1).ne'
  refine binomProdSum_filter_and_lt hCg2e ((le_max_left _ _).trans hC) hcg0 hs₁ hs₁d hs₂ hs₂d hgeom
    fun k _ hks₁_nat hk_low hk_mid htrunc ↦ ?_
  have hks₁ : (k : ℝ) ≤ s₁ := by exact_mod_cast hks₁_nat
  have hk_mem : (k : ℝ) ∈ Set.Ici (max (C_star * (s₁ : ℝ) ^ 2 / d₁)
      (C_star * ((s₂ : ℝ) ^ 2 / d₂) /
        Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)))) := max_le hk_low hk_mid.1
  have hs₁_le := hant hk_mem (hk_mem.trans hks₁) hks₁
  have hs₂_le := hant hk_mem (hk_mem.trans hk_mid.2) hk_mid.2
  rw [truncChiSqFun_at_s1 c_geom hs₁] at hs₁_le
  rw [truncChiSqFun_at_s2_div c_geom hs₂ hL_ne] at hs₂_le
  linarith [hμ, hs₁_le, hs₂_le, htrunc]

/-- Mid-range truncated-$\chi^2$ tail MGF lower bound when $s_2^2 / d_2 \ge 2e s_1^2 / d_1$. -/
theorem lem_lb_s2d2big_truncchi2 {α bar_c : ℝ} (hα : 0 < α)
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ)) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * Real.exp 1 * s₁ ≤ d₁),
        1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂ →
        2 * Real.exp 1 * (s₁ : ℝ) ^ 2 / d₁ ≤ (s₂ : ℝ) ^ 2 / d₂ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ (1 / 2 : ℝ) *
            ((s₁ : ℝ)⁻¹ * Real.log (1 + c_μ * ((d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2) *
              Real.log ((d₁ : ℝ) / (2 * Real.exp 1 * s₁))) +
            Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / s₂ *
              Real.log (1 + c_μ * ((d₂ : ℝ) / (s₂ * Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) *
                Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
                  Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))))) →
          binomProdSum s₁ s₂ d₁ d₂
            (by exact_mod_cast (show (s₁ : ℝ) ≤ d₁ by
              nlinarith only [Real.one_lt_exp_iff.mpr one_pos, hs₁d]))
            hs₂d μ
            ((Finset.Icc 1 s₁).filter fun k : ℕ ↦
              C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ) ∧
                C_star * ((s₂ : ℝ) ^ 2 / d₂) /
                  Real.log ((d₁ : ℝ) * (s₂ : ℝ) ^ 2 / ((s₁ : ℝ) ^ 2 * d₂)) ≤ (k : ℝ) ∧
                (k : ℝ) ≤ (s₂ : ℝ) / Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2)) < α := by
  obtain ⟨C₀, hC₀1, c_μ, hcμ0, _, hgen⟩ := lem_lb_s2d2big_truncchi2_of_ge hα hbar0 hbar1
  exact ⟨C₀, hC₀1, c_μ, hcμ0, fun hs₁ hs₁d hs₂ hs₂d hsparse hs2d2 ↦
    hgen le_rfl hs₁ hs₁d hs₂ hs₂d hsparse hs2d2⟩

end TruncChiSqAndMaxLin

end Papers.arxiv_2605_09569
