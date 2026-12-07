module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Xufeng Cai, Jelena Diakonikolas,
   "Adaptive Delayed-Update Cyclic Algorithm for Variational Inequalities", arXiv:2603.29128
   (v1), https://arxiv.org/abs/2603.29128. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29128.GlobalComplexity
public import Papers.arxiv_2603_29128.Convergence
public import Papers.arxiv_2603_29128.RestrictedStrongMonotonicity

import Papers.arxiv_2603_29128.ErrorBounds
import Papers.arxiv_2603_29128.ProximalGap

/-!
# End-to-End Global Convergence and Complexity Bounds for ADUCA

Formalization of the end-to-end Theorem 5.3 (`main.tex:1270-1349`) for online `ADUCA`
(`aducaOnlineA`, `aducaOnlineU`, `aducaOnlineV`), its explicit $(L + \widehat{L})$ and
$(L + \widehat{L}) / \mu$ scaling estimates, the full Algorithm 2 backtracking + Algorithm 1 online
pipeline (`theorem_global_convergence_backtrack`), and the near-linear convergence guarantee under
restricted strong monotonicity (`main.tex:1140-1145`).

## Main declarations

- `Papers.arxiv_2603_29128.aducaUniformGapConst`: uniform constant $C_{\mathrm{gap}}$ for
  subsets bounded in $\|\cdot\|_{\boldsymbol{\Lambda}}$-distance from $\mathbf{u}_0$.
- `Papers.arxiv_2603_29128.aducaMonotoneIterBound_le`,
  `Papers.arxiv_2603_29128.aducaDistGoodBound_le`,
  `Papers.arxiv_2603_29128.aducaExcursionGapBound_le`: explicit $(L + \widehat{L})$ and
  $(L + \widehat{L}) / \mu$ scaling bounds on the complexity thresholds.
- `Papers.arxiv_2603_29128.theorem_global_convergence`,
  `Papers.arxiv_2603_29128.theorem_global_convergence_of_isBounded`,
  `Papers.arxiv_2603_29128.theorem_global_convergence_backtrack`: end-to-end Theorem 5.3 for
  monotone ($\mathcal{O}(1/\epsilon)$) and strongly convex (near-linear) GMVIs.
- `Papers.arxiv_2603_29128.globalDualLipschitz_shiftedOp`,
  `Papers.arxiv_2603_29128.theorem_global_convergence_restricted_strong_monotone`:
  global dual Lipschitz shift and near-linear convergence at $\mathbf{u}^*$ under restricted
  strong monotonicity.

## Source correspondence

Read against `main.tex` (`arXiv:2603.29128v1`):

- `main.tex:1140-1145` (Section 4, relaxed conditions):
  `globalDualLipschitz_shiftedOp`, `theorem_global_convergence_restricted_strong_monotone`.
- Theorem 5.3 (`main.tex:1270-1349`):
  `aducaUniformGapConst`, `aducaMonotoneIterBound_le`, `aducaDistGoodBound_le`,
  `aducaExcursionGapBound_le`, `theorem_global_convergence`,
  `theorem_global_convergence_of_isBounded`, `theorem_global_convergence_backtrack`.

## Formalization Notes

See `README.md#formalization-notes` for the initial $k = 2$ warmup term $T_0 =
\mathrm{aducaWarmupSteps}$ when $a_0$ exceeds $(s_\infty / 2) \rho_0^2$, the repaired initial
boundary constants in Theorem 4.4 (`aducaUniformGapConst`, `aducaDistConst`), and the shifted
GMVI iterate non-invariance note.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_29128

open Filter Set Topology BigOperators
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Uniform Gap Constant and `(L + Lhat)` Complexity Scaling Bounds -/

section ScalingBounds

/-- Uniform repaired Theorem 4.4 gap constant over a ball of $\boldsymbol{\Lambda}$-radius
`R_S` around $\mathbf{u}_0$. -/
def aducaUniformGapConst {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) (R_S : ℝ) : ℝ :=
  ((1 + μ * a₀) / (2 * β * (1 - β))) * R_S ^ 2 +
    (aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ + (1 + β * μ * a₀) / β) *
      Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2

theorem aducaUniformGapConst_def {m : ℕ} {d : Fin m → ℕ} (β γ μ a₀ : ℝ)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) (R_S : ℝ) :
    aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S =
      ((1 + μ * a₀) / (2 * β * (1 - β))) * R_S ^ 2 +
        (aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ + (1 + β * μ * a₀) / β) *
          Matrix.weightedNorm (concatDiag lam) (uStar - u₀) ^ 2 := by rfl

theorem aducaUniformGapConst_nonneg {m : ℕ} {d : Fin m → ℕ} {β γ ρ μ a₀ R_S : ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha₀ : 0 ≤ a₀)
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (u₀ uStar : TotalVec d) :
    0 ≤ aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S := by
  rw [aducaUniformGapConst_def]
  have := hp.beta_pos; have := hp.one_sub_beta_pos
  have := sq_nonneg (aducaEta β γ); have := sq_nonneg R_S
  have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) (uStar - u₀))
  positivity

theorem aducaGapConst_le_uniform {m : ℕ} {d : Fin m → ℕ} {β γ ρ μ a₀ R_S : ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 ≤ μ) (ha₀ : 0 ≤ a₀)
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {u₀ uStar u : TotalVec d}
    (hu : Matrix.weightedNorm (concatDiag lam) (u - u₀) ≤ R_S) :
    aducaGapConst β γ μ a₀ lam u₀ uStar u ≤
      aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S := by
  rw [aducaGapConst_def, aducaUniformGapConst_def]
  have := hp.beta_pos; have := hp.one_sub_beta_pos
  have hsq : Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 ≤ R_S ^ 2 :=
    pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hu 2
  have hmul : ((1 + μ * a₀) / (2 * β * (1 - β))) *
        Matrix.weightedNorm (concatDiag lam) (u - u₀) ^ 2 ≤
      ((1 + μ * a₀) / (2 * β * (1 - β))) * R_S ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  exact add_le_add hmul le_rfl

/-- Explicit $\mathcal{O}\bigl(\frac{(L + \widehat{L}) C_{\mathrm{gap}}}{\epsilon} + T_0\bigr)$
upper bound on `aducaMonotoneIterBound` (`main.tex:1274`). -/
theorem aducaMonotoneIterBound_le {β γ ρ L hatL a₀ C_gap ε : ℝ}
    (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hC : 0 ≤ C_gap) (hε : 0 < ε) :
    (aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε : ℝ) ≤
      (aducaWarmupSteps β γ ρ L hatL a₀ : ℝ) +
        (2 / (aducaGrowthConst β γ ρ *
          min (aducaConstC β γ ρ) (aducaConstChat β γ ρ))) *
          ((L + hatL) * C_gap / ε) + 2 := by
  set T₀ := aducaWarmupSteps β γ ρ L hatL a₀
  set c := aducaGrowthConst β γ ρ
  set mC := min (aducaConstC β γ ρ) (aducaConstChat β γ ρ)
  set sInf := aducaStepInf β γ ρ L hatL
  have hc_pos : 0 < c := aducaGrowthConst_pos hp
  have hmC_pos : 0 < mC := lt_min (aducaConstC_pos hp) (aducaConstChat_pos hp)
  have hsInf_pos : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hsInf_lb : mC / (L + hatL) ≤ sInf := aducaStepInf_ge_div_add hp hL hhatL
  have hinv_le : 1 / sInf ≤ (L + hatL) / mC := by
    rw [div_le_div_iff₀ hsInf_pos hmC_pos]
    have hmul := mul_le_mul_of_nonneg_right hsInf_lb (by linarith : 0 ≤ L + hatL)
    rw [div_mul_cancel₀ _ (by linarith : L + hatL ≠ 0)] at hmul
    linarith
  have hx_nn : 0 ≤ 2 * C_gap / (c * sInf * ε) := by positivity
  have hceil_lt : (⌈2 * C_gap / (c * sInf * ε)⌉₊ : ℝ) < 2 * C_gap / (c * sInf * ε) + 1 :=
    Nat.ceil_lt_add_one hx_nn
  have hrat_le : 2 * C_gap / (c * sInf * ε) ≤
      (2 / (c * mC)) * ((L + hatL) * C_gap / ε) := by
    have h1 : 2 * C_gap / (c * sInf * ε) = (2 * C_gap / (c * ε)) * (1 / sInf) := by
      field_simp [hc_pos.ne', hsInf_pos.ne', hε.ne']
    have h2 : (2 * C_gap / (c * ε)) * ((L + hatL) / mC) =
        (2 / (c * mC)) * ((L + hatL) * C_gap / ε) := by
      field_simp [hc_pos.ne', hmC_pos.ne', hε.ne']
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  rw [aducaMonotoneIterBound_def]
  push_cast
  linarith

/-- Explicit $\mathcal{O}\bigl((\frac{L + \widehat{L}}{\mu} + 1)\log\frac{\sqrt{C_{\mathrm{dist}}}}{
\epsilon}\bigr)$ upper bound on `aducaDistGoodBound` (`main.tex:1342`). -/
theorem aducaDistGoodBound_le {β γ ρ μ L hatL C_dist ε : ℝ}
    (hp : ValidHyperparams β γ ρ) (hμ : 0 < μ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hε : 0 < ε) (hC : ε ^ 2 ≤ C_dist) :
    (aducaDistGoodBound β γ ρ μ L hatL C_dist ε : ℝ) ≤
      ((4 * (L + hatL) / (min (aducaConstC β γ ρ) (aducaConstChat β γ ρ) * μ) + 2) /
        (1 - ρ * β)) * Real.log (Real.sqrt C_dist / ε) + 1 := by
  set mC := min (aducaConstC β γ ρ) (aducaConstChat β γ ρ)
  set sInf := aducaStepInf β γ ρ L hatL
  have hmC_pos : 0 < mC := lt_min (aducaConstC_pos hp) (aducaConstChat_pos hp)
  have hsInf_pos : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have h1ρβ : 0 < 1 - ρ * β := sub_pos.mpr hp.rho_mul_beta_lt_one
  have hsInf_lb : mC / (L + hatL) ≤ sInf := aducaStepInf_ge_div_add hp hL hhatL
  have hlog_nn : 0 ≤ Real.log (Real.sqrt C_dist / ε) := by
    refine Real.log_nonneg ((one_le_div hε).mpr ?_)
    simpa only [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hC
  have hfac_eq : (2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2)) =
      (4 / (μ * sInf) + 2) / (1 - ρ * β) := by
    field_simp [hμ.ne', hsInf_pos.ne', h1ρβ.ne']; ring
  have hfrac_le : 4 / (μ * sInf) ≤ 4 * (L + hatL) / (mC * μ) := by
    rw [div_le_div_iff₀ (mul_pos hμ hsInf_pos) (mul_pos hmC_pos hμ)]
    have hmul := mul_le_mul_of_nonneg_left hsInf_lb (by positivity : 0 ≤ 4 * μ * (L + hatL))
    have hid : 4 * μ * (L + hatL) * (mC / (L + hatL)) = 4 * mC * μ := by
      field_simp [(by linarith : L + hatL ≠ 0)]
    linarith
  have hfac_le : (2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2)) ≤
      (4 * (L + hatL) / (mC * μ) + 2) / (1 - ρ * β) := by
    rw [hfac_eq]
    exact div_le_div_of_nonneg_right (add_le_add hfrac_le le_rfl) h1ρβ.le
  have hx_nn : 0 ≤ ((2 + μ * sInf) / ((1 - ρ * β) * μ * (sInf / 2))) *
      Real.log (Real.sqrt C_dist / ε) :=
    mul_nonneg (by positivity) hlog_nn
  have hceil_lt := Nat.ceil_lt_add_one hx_nn
  have hmul_le := mul_le_mul_of_nonneg_right hfac_le hlog_nn
  rw [aducaDistGoodBound_def]
  dsimp only
  linarith

/-- Explicit $\mathcal{O}\bigl(T_0 + \log_{\rho_0}\frac{(L + \widehat{L}) C_{\mathrm{gap}}}{
\epsilon}\bigr)$ upper bound on `aducaExcursionGapBound` (`main.tex:1348`). -/
theorem aducaExcursionGapBound_le {β γ ρ L hatL a₀ C_gap ε : ℝ}
    (hp : ValidHyperparams β γ ρ) (hL : 0 < L) (hhatL : 0 < hatL)
    (hC : 0 < C_gap) (hε : 0 < ε) :
    (aducaExcursionGapBound β γ ρ L hatL a₀ C_gap ε : ℝ) ≤
      max ((aducaWarmupSteps β γ ρ L hatL a₀ : ℝ) + 1)
        (Real.logb (aducaRhoZero β γ ρ)
          (2 * (L + hatL) * C_gap /
            (min (aducaConstC β γ ρ) (aducaConstChat β γ ρ) * ε)) / 2 + 1) := by
  set mC := min (aducaConstC β γ ρ) (aducaConstChat β γ ρ)
  set sInf := aducaStepInf β γ ρ L hatL
  set ρ₀ := aducaRhoZero β γ ρ
  have hmC_pos : 0 < mC := lt_min (aducaConstC_pos hp) (aducaConstChat_pos hp)
  have hsInf_pos : 0 < sInf := aducaStepInf_pos hp hL hhatL
  have hρ0_gt1 : 1 < ρ₀ := one_lt_aducaRhoZero hp
  have hsInf_lb : mC / (L + hatL) ≤ sInf := aducaStepInf_ge_div_add hp hL hhatL
  have harg_le : 2 * C_gap / (sInf * ε) ≤ 2 * (L + hatL) * C_gap / (mC * ε) := by
    rw [div_le_div_iff₀ (mul_pos hsInf_pos hε) (mul_pos hmC_pos hε)]
    have hmul := mul_le_mul_of_nonneg_left hsInf_lb (by positivity : 0 ≤ 2 * C_gap * ε * (L + hatL))
    have hid : 2 * C_gap * ε * (L + hatL) * (mC / (L + hatL)) = 2 * C_gap * (mC * ε) := by
      field_simp [(by linarith : L + hatL ≠ 0)]
    linarith
  have hlog_le : Real.logb ρ₀ (2 * C_gap / (sInf * ε)) / 2 ≤
      Real.logb ρ₀ (2 * (L + hatL) * C_gap / (mC * ε)) / 2 :=
    div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le hρ0_gt1 (by positivity) harg_le) zero_le_two
  rw [aducaExcursionGapBound_def, Nat.cast_max]
  refine max_le (le_max_of_le_left (by push_cast; rfl)) ?_
  by_cases hnonpos : Real.logb ρ₀ (2 * C_gap / (sInf * ε)) / 2 ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hnonpos, Nat.cast_zero]
    exact le_max_of_le_left (by positivity)
  · push Not at hnonpos
    have hceil_lt := Nat.ceil_lt_add_one hnonpos.le
    exact le_max_of_le_right (by linarith)

end ScalingBounds

/-! ### End-to-End Global Convergence (Theorem 5.3) -/

section GlobalConvergence

private lemma theta_zero_dist_sq_le {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ a₀ : ℝ} {u₀ uStar : TotalVec d}
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ) (hp : ValidHyperparams β γ ρ)
    (ha₀ : 0 < a₀) (hInit : BacktrackStopCond lam F gBlock u₀ a₀) :
    aducaTheta ρ β μ (aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀) 0 *
        Matrix.weightedNorm (concatDiag lam)
          (uStar - aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀ 1) ^ 2 ≤
      aducaDistConst β γ μ a₀ lam u₀ uStar := by
  set M := concatDiag lam
  set aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
  set u₁ := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀ 1
  set v₁ := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀ 1
  have hM_psd : M.PosSemidef := (posDef_concatDiag hg.posDiag).posSemidef
  have hβ := hp.beta_pos; have h1β := hp.one_sub_beta_pos
  have hμ := hg.mu_nonneg
  have hu₁_eq : u₁ = aducaU lam F gBlock β ρ μ u₀ aSeq 1 :=
    aducaOnlineU_eq_aducaU lam F gBlock β γ ρ μ u₀ a₀ 1
  have hv₁_eq : v₁ = (1 - β) • u₁ + β • u₀ := by
    dsimp only [v₁]
    rw [aducaOnlineV_eq_aducaV, aducaV_succ, aducaV_zero, ← hu₁_eq]
  have hdiff : uStar - v₁ = (1 - β) • (uStar - u₁) + β • (uStar - u₀) := by
    rw [hv₁_eq]; module
  have haff := weightedNorm_sq_affine_comb hM_psd (uStar - u₁) (uStar - u₀) (1 - β)
  rw [show 1 - (1 - β) = β by ring, ← hdiff] at haff
  have hdrop : 0 ≤ (1 - β) * β * Matrix.weightedNorm M ((uStar - u₁) - (uStar - u₀)) ^ 2 := by
    have := sq_nonneg (Matrix.weightedNorm M ((uStar - u₁) - (uStar - u₀))); positivity
  have hv_le : Matrix.weightedNorm M (uStar - v₁) ^ 2 ≤
      (1 - β) * Matrix.weightedNorm M (uStar - u₁) ^ 2 +
        β * Matrix.weightedNorm M (uStar - u₀) ^ 2 := by linarith
  have htri : Matrix.weightedNorm M (uStar - u₁) ≤
      Matrix.weightedNorm M (uStar - u₀) + Matrix.weightedNorm M (u₁ - u₀) := by
    have h := Matrix.weightedNorm_add_le_of_posSemidef hM_psd (uStar - u₀) (-(u₁ - u₀))
    rwa [← sub_eq_add_neg, show (uStar - u₀) - (u₁ - u₀) = uStar - u₁ by abel,
      Matrix.weightedNorm_neg] at h
  have hu1_sq : Matrix.weightedNorm M (u₁ - u₀) ^ 2 ≤
      2 * Matrix.weightedNorm M (uStar - u₀) ^ 2 := by
    rw [hu₁_eq]
    have ha0_eq : aSeq 0 = a₀ := aducaOnlineA_zero lam F gBlock β γ ρ μ u₀ a₀
    exact first_step_dist_sq_le (β := β) (ρ := ρ) hsol hg (by rwa [ha0_eq])
      (by rwa [ha0_eq])
  have hsq_u1 : Matrix.weightedNorm M (uStar - u₁) ^ 2 ≤
      6 * Matrix.weightedNorm M (uStar - u₀) ^ 2 := by
    have hn1 := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg M (uStar - u₁)) htri 2
    have htwo : (Matrix.weightedNorm M (uStar - u₀) + Matrix.weightedNorm M (u₁ - u₀)) ^ 2 ≤
        2 * Matrix.weightedNorm M (uStar - u₀) ^ 2 +
          2 * Matrix.weightedNorm M (u₁ - u₀) ^ 2 := by
      nlinarith [sq_nonneg (Matrix.weightedNorm M (uStar - u₀) - Matrix.weightedNorm M (u₁ - u₀))]
    linarith
  have hv_norm : Matrix.weightedNorm M (uStar - v₁) ^ 2 ≤
      (6 - 5 * β) * Matrix.weightedNorm M (uStar - u₀) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsq_u1 h1β.le
    linarith [show (1 - β) * (6 * Matrix.weightedNorm M (uStar - u₀) ^ 2) +
      β * Matrix.weightedNorm M (uStar - u₀) ^ 2 =
      (6 - 5 * β) * Matrix.weightedNorm M (uStar - u₀) ^ 2 by ring]
  have hcoeff : 6 - 5 * β ≤ 4 * (1 - β) *
      ((1 + μ * a₀) / (2 * β * (1 - β)) + aducaEta β γ ^ 2 * β ^ 2 + 1 + μ * a₀ +
        (1 + β * μ * a₀) / β) := by
    have h1 : 4 * (1 - β) * ((1 + 0) / (2 * β * (1 - β)) + 0 + 1 + 0 + (1 + 0) / β) ≤
        4 * (1 - β) * ((1 + μ * a₀) / (2 * β * (1 - β)) + aducaEta β γ ^ 2 * β ^ 2 + 1 +
          μ * a₀ + (1 + β * μ * a₀) / β) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hma : 0 ≤ μ * a₀ := mul_nonneg hμ ha₀.le
      have hbma : 0 ≤ β * μ * a₀ := by positivity
      have hη2 : 0 ≤ aducaEta β γ ^ 2 * β ^ 2 := by positivity
      have ht1 : (1 + 0) / (2 * β * (1 - β)) ≤ (1 + μ * a₀) / (2 * β * (1 - β)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have ht2 : (1 + 0) / β ≤ (1 + β * μ * a₀) / β :=
        div_le_div_of_nonneg_right (by linarith) hβ.le
      linarith
    have h2 : 4 * (1 - β) * ((1 + 0) / (2 * β * (1 - β)) + 0 + 1 + 0 + (1 + 0) / β) =
        6 / β - 4 * β := by field_simp [hβ.ne', h1β.ne']; ring
    have h3 : 6 - 5 * β ≤ 6 / β - 4 * β := by
      rw [le_sub_iff_add_le, le_div_iff₀ hβ]
      nlinarith [sq_pos_of_pos hp.one_sub_beta_pos]
    linarith
  rw [aducaTheta_zero, one_mul, aducaDistConst_def]
  exact le_trans hv_norm (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

/-- **Theorem 5.3** (`main.tex:1270-1349`) for the online
adaptive `ADUCA` algorithm (`aducaOnlineA`, `aducaOnlineU`, `aducaOnlineV`):
under global monotonicity and solvability, $\mu$-strong convexity of $g$ ($\mu \ge 0$),
`GlobalDualLipschitz lam F L hatL`, `ValidHyperparams β γ ρ`, and initialization satisfying
$s_\infty / 2 < a_0$ and `BacktrackStopCond`, over any subset $S \subseteq \mathrm{dom}(g)$ of
bounded $\boldsymbol{\Lambda}$-radius $R_S$ around $\mathbf{u}_0$:
1. (**Monotone $\mathcal{O}(1/\epsilon)$ rate**, $\mu \ge 0$): for any $K \ge
   \mathrm{aducaMonotoneIterBound}$, $\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}) \le \epsilon$
   for all $\mathbf{u} \in S$.
2. (**Strongly convex near-linear rate**, $\mu > 0$): for any $K \ge \min\{
   \mathrm{aducaMonotoneIterBound}, \mathrm{aducaStrongConvexIterBound}\}$, either
   $\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}) \le \epsilon$ for all $\mathbf{u} \in S$ or
   $\|\mathbf{u}^* - \mathbf{v}_{K+1}\|_{\boldsymbol{\Lambda}} \le \epsilon$. -/
theorem theorem_global_convergence {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ L hatL a₀ R_S ε : ℝ} {u₀ uStar : TotalVec d} {S : Set (TotalVec d)} {K : ℕ}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ)
    (hG : GlobalDualLipschitz lam F L hatL)
    (hp : ValidHyperparams β γ ρ)
    (ha₀_lb : aducaStepInf β γ ρ L hatL / 2 < a₀)
    (hInit : BacktrackStopCond lam F gBlock u₀ a₀)
    (hS : ∀ u ∈ S,
      blockSumEReal gBlock u ≠ ⊤ ∧ Matrix.weightedNorm (concatDiag lam) (u - u₀) ≤ R_S)
    (hε : 0 < ε) :
    let aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
    let uSeq := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀
    let vSeq := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀
    let C_gap := aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S
    let C_dist := aducaDistConst β γ μ a₀ lam u₀ uStar
    (aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε ≤ K →
      ∀ u ∈ S,
        gmviGap F (blockSumEReal gBlock)
          (ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq) u ≤ ε) ∧
    (0 < μ →
      min (aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε)
        (aducaStrongConvexIterBound β γ ρ μ L hatL a₀ C_gap C_dist ε) ≤ K →
      (∀ u ∈ S,
        gmviGap F (blockSumEReal gBlock)
          (ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq) u ≤ ε) ∨
        Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ≤ ε) := by
  dsimp only
  set aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
  set uSeq := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀
  set vSeq := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀
  set C_gap := aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S
  set C_dist := aducaDistConst β γ μ a₀ lam u₀ uStar
  set Lseq : ℕ → ℝ := fun k ↦ localLipL lam F (uSeq k) (uSeq (k - 1))
  set hatLseq : ℕ → ℝ := fun k ↦ localLipHatL lam F (uSeq k) (uSeq (k - 1))
  have ha₀_pos : 0 < a₀ := lt_trans (half_pos (aducaStepInf_pos hp hG.L_pos hG.hatL_pos)) ha₀_lb
  have ha0_eq : aSeq 0 = a₀ := aducaOnlineA_zero lam F gBlock β γ ρ μ u₀ a₀
  have hCgap_nn : 0 ≤ C_gap := aducaUniformGapConst_nonneg hp hg.mu_nonneg ha₀_pos.le lam u₀ uStar
  have hCdist_nn : 0 ≤ C_dist := aducaDistConst_nonneg hp hg.mu_nonneg ha₀_pos.le lam u₀ uStar
  have hLip : LocalBlockLipschitzOp lam F := hG.localBlockLipschitzOp hg.posDiag
  have hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L :=
    fun k _ ↦ ⟨localLipL_nonneg _ _ _ _, hG.localLipL_le _ _⟩
  have hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL :=
    fun k _ ↦ ⟨localLipHatL_nonneg _ _ _ _, hG.localLipHatL_le _ _⟩
  have hRule : ∀ k ≥ 1, aSeq k = aducaGlobalStepRule β γ ρ (aSeq (k - 1))
      (stepAt (aSeq 0) aSeq ((k : ℤ) - 2)) (Lseq k) (hatLseq k) := fun k hk ↦ by
    rw [ha0_eq]
    exact aducaOnlineA_of_pos lam F gBlock β γ ρ μ u₀ a₀ k hk
  have hGapBound : ∀ u ∈ S,
      (∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β μ aSeq j * aSeq j) *
          gmviGap F (blockSumEReal gBlock) (ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq) u ≤
        C_gap := fun u hu ↦ by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simpa using hCgap_nn
    · have hbd := (theorem_bound_gap_online hmono hsol hg hLip hp ha₀_pos hInit hK).1 u (hS u hu).1
      have hterm_nn : 0 ≤ (aducaTheta ρ β μ aSeq K * (1 + μ * aSeq K) / (4 * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam) (u - vSeq (K + 1)) ^ 2 := by
        have hθ_nn := (aducaTheta_pos hp hg.mu_nonneg
          (aducaOnlineA_pos lam F gBlock hp μ u₀ ha₀_pos) K).le
        have haK_nn := (aducaOnlineA_pos lam F gBlock hp μ u₀ ha₀_pos K).le
        have hμ := hg.mu_nonneg
        have h1β := hp.one_sub_beta_pos
        have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) (u - vSeq (K + 1)))
        positivity
      have hu_le := aducaGapConst_le_uniform hp hg.mu_nonneg ha₀_pos.le (uStar := uStar) (hS u hu).2
      linarith
  have hDistBound : aducaTheta ρ β μ aSeq K *
      Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ^ 2 ≤ C_dist := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact theta_zero_dist_sq_le hsol hg hp ha₀_pos hInit
    · exact (theorem_bound_gap_online hmono hsol hg hLip hp ha₀_pos hInit hK).2
  have hgc := global_complexity_from_bounds (S := S)
    (gap := fun u ↦
      gmviGap F (blockSumEReal gBlock) (ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq) u)
    (distSq := Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ^ 2)
    (K := K) hp hg.mu_nonneg hG.L_pos hG.hatL_pos hLseq hhatLseq (by rwa [ha0_eq]) hRule
    hCdist_nn hε hGapBound hDistBound
  rw [ha0_eq] at hgc
  refine ⟨hgc.1, fun hμ_pos hmin ↦ ?_⟩
  rcases hgc.2 hμ_pos hmin with hgap | hdist
  · exact Or.inl hgap
  · exact Or.inr (by rwa [Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _)] at hdist)

/-- Specialization of Theorem 5.3 (`theorem_global_convergence`) for any bounded subset
$S \subseteq \mathrm{dom}(g)$ (`Bornology.IsBounded S`). -/
theorem theorem_global_convergence_of_isBounded {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ L hatL a₀ : ℝ} {u₀ uStar : TotalVec d} {S : Set (TotalVec d)}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ)
    (hG : GlobalDualLipschitz lam F L hatL)
    (hp : ValidHyperparams β γ ρ)
    (ha₀_lb : aducaStepInf β γ ρ L hatL / 2 < a₀)
    (hInit : BacktrackStopCond lam F gBlock u₀ a₀)
    (hS_dom : ∀ u ∈ S, blockSumEReal gBlock u ≠ ⊤)
    (hS_bdd : Bornology.IsBounded S) :
    ∃ R_S : ℝ, 0 ≤ R_S ∧ ∀ {ε : ℝ} {K : ℕ}, 0 < ε →
      let aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
      let uSeq := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀
      let vSeq := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀
      let C_gap := aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S
      let C_dist := aducaDistConst β γ μ a₀ lam u₀ uStar
      let uHat := ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq
      let K_mono := aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε
      let K_sc := aducaStrongConvexIterBound β γ ρ μ L hatL a₀ C_gap C_dist ε
      (K_mono ≤ K → ∀ u ∈ S, gmviGap F (blockSumEReal gBlock) uHat u ≤ ε) ∧
      (0 < μ → min K_mono K_sc ≤ K →
        (∀ u ∈ S, gmviGap F (blockSumEReal gBlock) uHat u ≤ ε) ∨
          Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ≤ ε) := by
  obtain ⟨r, hr⟩ := hS_bdd.subset_closedBall u₀
  have hne : (Finset.univ : Finset (BlockIdx d)).Nonempty ∨ IsEmpty (BlockIdx d) := by
    by_cases h : (Finset.univ : Finset (BlockIdx d)).Nonempty
    · exact Or.inl h
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      exact Or.inr ⟨fun p ↦ by
        have := Finset.mem_univ p; rw [h] at this; exact Finset.notMem_empty p this⟩
  have hmax : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : TotalVec d, Matrix.weightedNorm (concatDiag lam) w ≤ C * ‖w‖ := by
    rcases hne with hne | hemp
    · obtain ⟨p₀, _, hp₀⟩ :=
        Finset.exists_max_image Finset.univ (fun p : BlockIdx d ↦ lam p.1 p.2) hne
      have hp0_pos : 0 < lam p₀.1 p₀.2 := (isPosBlockDiag_iff.mp hg.posDiag) p₀.1 p₀.2
      refine ⟨Real.sqrt (lam p₀.1 p₀.2), Real.sqrt_nonneg _, fun w ↦ ?_⟩
      have hsq : Matrix.weightedNorm (concatDiag lam) w ^ 2 ≤ lam p₀.1 p₀.2 * ‖w‖ ^ 2 := by
        rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiag hg.posDiag).posSemidef]
        change ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (concatDiag lam) w⟫_ℝ ≤ lam p₀.1 p₀.2 * ‖w‖ ^ 2
        rw [Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, concatDiag_def, Matrix.mulVec_diagonal,
          EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.norm_eq_abs, sq_abs]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hterm := mul_le_mul_of_nonneg_right (hp₀ p (Finset.mem_univ p)) (sq_nonneg (w.ofLp p))
        linarith
      have hsq2 : Matrix.weightedNorm (concatDiag lam) w ^ 2 ≤
          (Real.sqrt (lam p₀.1 p₀.2) * ‖w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp0_pos.le]; exact hsq
      nlinarith [Matrix.weightedNorm_nonneg (concatDiag lam) w,
        mul_nonneg (Real.sqrt_nonneg (lam p₀.1 p₀.2)) (norm_nonneg w)]
    · refine ⟨0, le_rfl, fun w ↦ ?_⟩
      have hw0 : w = 0 := by apply WithLp.ofLp_injective 2; ext p; exact hemp.elim p
      simp [hw0]
  obtain ⟨C, hC_nn, hC_bd⟩ := hmax
  refine ⟨C * max r 0, mul_nonneg hC_nn (le_max_right _ _), fun {ε K} hε ↦ ?_⟩
  refine theorem_global_convergence hmono hsol hg hG hp ha₀_lb hInit
    (fun u hu ↦ ⟨hS_dom u hu, ?_⟩) hε
  have hnorm_le : ‖u - u₀‖ ≤ max r 0 := by
    have hm := Metric.mem_closedBall.mp (hr hu)
    rw [dist_eq_norm] at hm
    exact le_trans hm (le_max_left _ _)
  exact le_trans (hC_bd (u - u₀)) (mul_le_mul_of_nonneg_left hnorm_le hC_nn)

/-- Full end-to-end pipeline combining Algorithm 2 (`backtrackOutputStep`) with online `ADUCA`
(Algorithm 1 + rule `(5.1)`) and Theorem 5.3 (`main.tex:1167-1349`). -/
theorem theorem_global_convergence_backtrack {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ L hatL R_S ε : ℝ} {u₀ uStar : TotalVec d} {S : Set (TotalVec d)} {K : ℕ}
    (hmono : GameTheory.IsMonotoneOperatorOn Set.univ F)
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock μ)
    (hG : GlobalDualLipschitz lam F L hatL)
    (hp : ValidHyperparams β γ ρ)
    (hsum_pos :
      0 < localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀ +
        localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀)
    (hS : ∀ u ∈ S,
      blockSumEReal gBlock u ≠ ⊤ ∧ Matrix.weightedNorm (concatDiag lam) (u - u₀) ≤ R_S)
    (hε : 0 < ε) :
    let Lpr := localLipL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let hatLpr := localLipHatL lam F (backtrackTrialU1 lam F gBlock u₀ 1) u₀
    let sPr := backtrackStartStep β γ ρ Lpr hatLpr
    let a₀ := backtrackOutputStep lam F gBlock u₀ sPr
    let aSeq := aducaOnlineA lam F gBlock β γ ρ μ u₀ a₀
    let uSeq := aducaOnlineU lam F gBlock β γ ρ μ u₀ a₀
    let vSeq := aducaOnlineV lam F gBlock β γ ρ μ u₀ a₀
    let uHat := ergodicAvg K (aducaTheta ρ β μ aSeq) aSeq uSeq
    let C_gap := aducaUniformGapConst β γ μ a₀ lam u₀ uStar R_S
    let C_dist := aducaDistConst β γ μ a₀ lam u₀ uStar
    aducaStepInf β γ ρ L hatL / 2 < a₀ ∧
      BacktrackStopCond lam F gBlock u₀ a₀ ∧
      backtrackHalvingCount lam F gBlock u₀ sPr ≤
        ⌈Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)⌉₊ ∧
      (backtrackRepeatIters lam F gBlock u₀ sPr : ℤ) ≤
        Int.ceil (Real.logb 2 (sPr / aducaStepInf β γ ρ L hatL)) + 1 ∧
      (aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε ≤ K →
        ∀ u ∈ S, gmviGap F (blockSumEReal gBlock) uHat u ≤ ε) ∧
      (0 < μ →
        min (aducaMonotoneIterBound β γ ρ L hatL a₀ C_gap ε)
          (aducaStrongConvexIterBound β γ ρ μ L hatL a₀ C_gap C_dist ε) ≤ K →
        (∀ u ∈ S, gmviGap F (blockSumEReal gBlock) uHat u ≤ ε) ∨
          Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ≤ ε) := by
  dsimp only
  have hinit := lemma_robust_initialization_of_globalDualLipschitz (gBlock := gBlock) (u₀ := u₀)
    hp hG hsum_pos
  have hconv := theorem_global_convergence (K := K) hmono hsol hg hG hp hinit.2.1 hinit.2.2.1 hS hε
  exact ⟨hinit.2.1, hinit.2.2.1, hinit.2.2.2.1, hinit.2.2.2.2, hconv.1, hconv.2⟩

end GlobalConvergence

/-! ### Global Convergence under Restricted Strong Monotonicity (`main.tex:1140-1145`) -/

section RestrictedStrongMonotonicityConvergence

private lemma weightedNorm_concatDiagInv_toEuclideanLin_concatDiag {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} (hlam : IsPosBlockDiag lam) (w : TotalVec d) :
    Matrix.weightedNorm (concatDiagInv lam) ((concatDiag lam).toEuclideanLin w) =
      Matrix.weightedNorm (concatDiag lam) w := by
  have hcoord : ∀ p : BlockIdx d,
      ((concatDiag lam).toEuclideanLin w).ofLp p = lam p.1 p.2 * w.ofLp p := fun p ↦ by
    change ((concatDiag lam) *ᵥ w.ofLp) p = _
    simp [concatDiag_def, Matrix.mulVec_diagonal]
  have hsq : Matrix.weightedNorm (concatDiagInv lam) ((concatDiag lam).toEuclideanLin w) ^ 2 =
      Matrix.weightedNorm (concatDiag lam) w ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiagInv hlam).posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef (posDef_concatDiag hlam).posSemidef]
    change ⟪(concatDiag lam).toEuclideanLin w, Matrix.toEuclideanCLM (𝕜 := ℝ) (concatDiagInv lam)
        ((concatDiag lam).toEuclideanLin w)⟫_ℝ =
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (concatDiag lam) w⟫_ℝ
    simp only [Matrix.inner_toEuclideanCLM, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : lam p.1 p.2 ≠ 0 := (isPosBlockDiag_iff.mp hlam p.1 p.2).ne'
    have h1 : (concatDiagInv lam *ᵥ ((concatDiag lam).toEuclideanLin w).ofLp) p =
        (lam p.1 p.2)⁻¹ * ((concatDiag lam).toEuclideanLin w).ofLp p := by
      simp [concatDiagInv_def, Matrix.mulVec_diagonal]
    have h2 : (concatDiag lam *ᵥ w.ofLp) p = lam p.1 p.2 * w.ofLp p := by
      simp [concatDiag_def, Matrix.mulVec_diagonal]
    rw [h1, h2, hcoord p]
    field_simp [hp]
  nlinarith [Matrix.weightedNorm_nonneg (concatDiagInv lam) ((concatDiag lam).toEuclideanLin w),
    Matrix.weightedNorm_nonneg (concatDiag lam) w]

private lemma delayedCyclicOp_shiftedOp {m : ℕ} {d : Fin m → ℕ}
    (lam : ∀ i : Fin m, Fin (d i) → ℝ) (F : TotalVec d → TotalVec d) (uStar : TotalVec d)
    (μ : ℝ) (u v : TotalVec d) :
    delayedCyclicOp (shiftedOp lam F uStar μ) u v =
      delayedCyclicOp F u v - μ • (concatDiag lam).toEuclideanLin (v - uStar) := by
  apply totalVec_ext_block
  intro i
  rw [blockExtract_delayedCyclicOp, blockExtract_sub, blockExtract_delayedCyclicOp, blockOp_def,
    blockOp_def, shiftedOp_def, blockExtract_sub, blockExtract_smul, blockExtract_smul]
  congr 1
  ext j
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [blockExtract_ofLp, blockExtract_ofLp]
  simp only [show ∀ z : TotalVec d, ((concatDiag lam).toEuclideanLin z).ofLp ⟨i, j⟩ =
      lam i j * z.ofLp ⟨i, j⟩ by
    intro z
    change ((concatDiag lam) *ᵥ z.ofLp) ⟨i, j⟩ = _
    simp [concatDiag_def, Matrix.mulVec_diagonal]]
  congr 1
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, Pi.sub_apply, Pi.sub_apply,
    ← blockExtract_ofLp (cyclicHybrid u v i) i j,
    blockExtract_cyclicHybrid_of_le u v (le_rfl : i ≤ i), blockExtract_ofLp]

/-- If $\mathbf{F}$ satisfies `GlobalDualLipschitz lam F L hatL` and $\mu \ge 0$, then the shifted
operator `shiftedOp lam F uStar μ` satisfies `GlobalDualLipschitz` with constants $L + \mu$ and
$\widehat{L} + \mu$. -/
theorem globalDualLipschitz_shiftedOp {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    (hlam : IsPosBlockDiag lam) {L hatL μ : ℝ}
    (hG : GlobalDualLipschitz lam F L hatL) (hμ : 0 ≤ μ) (uStar : TotalVec d) :
    GlobalDualLipschitz lam (shiftedOp lam F uStar μ) (L + μ) (hatL + μ) where
  L_pos := by linarith [hG.L_pos]
  hatL_pos := by linarith [hG.hatL_pos]
  lip_full u v := by
    have hpsd : (concatDiagInv lam).PosSemidef := (posDef_concatDiagInv hlam).posSemidef
    have hdiff : shiftedOp lam F uStar μ u - shiftedOp lam F uStar μ v =
        (F u - F v) + (-(μ • (concatDiag lam).toEuclideanLin (u - v))) := by
      simp only [shiftedOp_def, map_sub]; module
    rw [hdiff]
    have htri := Matrix.weightedNorm_add_le_of_posSemidef hpsd (F u - F v)
      (-(μ • (concatDiag lam).toEuclideanLin (u - v)))
    rw [Matrix.weightedNorm_neg, Matrix.weightedNorm_smul, abs_of_nonneg hμ,
      weightedNorm_concatDiagInv_toEuclideanLin_concatDiag hlam] at htri
    linarith [hG.lip_full u v]
  lip_delayed u v := by
    have hpsd : (concatDiagInv lam).PosSemidef := (posDef_concatDiagInv hlam).posSemidef
    have hdiff : shiftedOp lam F uStar μ u - delayedCyclicOp (shiftedOp lam F uStar μ) u v =
        (F u - delayedCyclicOp F u v) + (-(μ • (concatDiag lam).toEuclideanLin (u - v))) := by
      rw [shiftedOp_def, delayedCyclicOp_shiftedOp]; simp only [map_sub]; module
    rw [hdiff]
    have htri := Matrix.weightedNorm_add_le_of_posSemidef hpsd (F u - delayedCyclicOp F u v)
      (-(μ • (concatDiag lam).toEuclideanLin (u - v)))
    rw [Matrix.weightedNorm_neg, Matrix.weightedNorm_smul, abs_of_nonneg hμ,
      weightedNorm_concatDiagInv_toEuclideanLin_concatDiag hlam] at htri
    linarith [hG.lip_delayed u v]

/-- Near-linear global convergence under restricted strong monotonicity (`main.tex:1140-1145`):
when $g$ is only convex (`BlockStronglyConvexReg lam gBlock 0`), $\mathbf{F}$ satisfies
`GlobalDualLipschitz lam F L hatL` and `IsRestrictedStronglyMonotone lam F gBlock uStar μ`
($\mu > 0$) at a GMVI solution $\mathbf{u}^*$, applying online `ADUCA` to the $(2\mu)$-strongly
convex shifted GMVI `(shiftedOp lam F uStar μ, shiftedBlockReg lam gBlock uStar μ)` yields the
near-linear complexity bound of Theorem 5.3 with constants $(L + \mu, \widehat{L} + \mu, 2\mu)$:
either $\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}^*) +
\mu\|\hat{\mathbf{u}}_K - \mathbf{u}^*\|_{\boldsymbol{\Lambda}}^2 \le \epsilon$ (and hence
$\mathrm{Gap}(\hat{\mathbf{u}}_K; \mathbf{u}^*) \le \epsilon$ and
$\|\hat{\mathbf{u}}_K - \mathbf{u}^*\|_{\boldsymbol{\Lambda}} \le \sqrt{\epsilon / \mu}$) or
$\|\mathbf{u}^* - \mathbf{v}_{K+1}\|_{\boldsymbol{\Lambda}} \le \epsilon$. -/
theorem theorem_global_convergence_restricted_strong_monotone {m : ℕ} {d : Fin m → ℕ}
    {lam : ∀ i : Fin m, Fin (d i) → ℝ} {F : TotalVec d → TotalVec d}
    {gBlock : ∀ i : Fin m, BlockVec d i → EReal}
    {β γ ρ μ L hatL a₀ ε : ℝ} {u₀ uStar : TotalVec d} {K : ℕ}
    (hsol : IsGMVISolution F (blockSumEReal gBlock) uStar)
    (hg : BlockStronglyConvexReg lam gBlock 0) (hμ : 0 < μ)
    (hrm : IsRestrictedStronglyMonotone lam F gBlock uStar μ)
    (hG : GlobalDualLipschitz lam F L hatL)
    (hp : ValidHyperparams β γ ρ)
    (ha₀_lb : aducaStepInf β γ ρ (L + μ) (hatL + μ) / 2 < a₀)
    (hInit : BacktrackStopCond lam (shiftedOp lam F uStar μ)
      (shiftedBlockReg lam gBlock uStar μ) u₀ a₀)
    (hε : 0 < ε) :
    let Fhat := shiftedOp lam F uStar μ
    let ghatBlock := shiftedBlockReg lam gBlock uStar μ
    let aSeq := aducaOnlineA lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
    let uSeq := aducaOnlineU lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
    let vSeq := aducaOnlineV lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
    let uHat := ergodicAvg K (aducaTheta ρ β (2 * μ) aSeq) aSeq uSeq
    let C_gap := aducaGapConst β γ (2 * μ) a₀ lam u₀ uStar uStar
    let C_dist := aducaDistConst β γ (2 * μ) a₀ lam u₀ uStar
    (aducaMonotoneIterBound β γ ρ (L + μ) (hatL + μ) a₀ C_gap ε ≤ K →
      gmviGap F (blockSumEReal gBlock) uHat uStar +
        μ * Matrix.weightedNorm (concatDiag lam) (uHat - uStar) ^ 2 ≤ ε) ∧
    (min (aducaMonotoneIterBound β γ ρ (L + μ) (hatL + μ) a₀ C_gap ε)
        (aducaStrongConvexIterBound β γ ρ (2 * μ) (L + μ) (hatL + μ) a₀ C_gap C_dist ε) ≤ K →
      (gmviGap F (blockSumEReal gBlock) uHat uStar +
        μ * Matrix.weightedNorm (concatDiag lam) (uHat - uStar) ^ 2 ≤ ε) ∨
        Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ≤ ε) := by
  dsimp only
  set Fhat := shiftedOp lam F uStar μ
  set ghatBlock := shiftedBlockReg lam gBlock uStar μ
  set aSeq := aducaOnlineA lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
  set uSeq := aducaOnlineU lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
  set vSeq := aducaOnlineV lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
  set uHat := ergodicAvg K (aducaTheta ρ β (2 * μ) aSeq) aSeq uSeq
  set C_gap := aducaGapConst β γ (2 * μ) a₀ lam u₀ uStar uStar
  set C_dist := aducaDistConst β γ (2 * μ) a₀ lam u₀ uStar
  set Lseq : ℕ → ℝ := fun k ↦ localLipL lam Fhat (uSeq k) (uSeq (k - 1))
  set hatLseq : ℕ → ℝ := fun k ↦ localLipHatL lam Fhat (uSeq k) (uSeq (k - 1))
  have hghat := blockStronglyConvexReg_shiftedBlockReg hg hμ.le uStar
  have hsol_hat := (isGMVISolution_shiftedOp_iff hg μ).mpr hsol
  have hG_hat := globalDualLipschitz_shiftedOp hg.posDiag hG hμ.le uStar
  have hLip := hG.localBlockLipschitzOp hg.posDiag
  have h2μ : 0 < 2 * μ := by linarith
  have ha₀_pos : 0 < a₀ :=
    lt_trans (half_pos (aducaStepInf_pos hp hG_hat.L_pos hG_hat.hatL_pos)) ha₀_lb
  have ha0_eq : aSeq 0 = a₀ := aducaOnlineA_zero lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀
  have hCgap_nn : 0 ≤ C_gap := aducaGapConst_nonneg hp h2μ.le ha₀_pos.le lam u₀ uStar uStar
  have hCdist_nn : 0 ≤ C_dist := aducaDistConst_nonneg hp h2μ.le ha₀_pos.le lam u₀ uStar
  have hLseq : ∀ k ≥ 1, 0 ≤ Lseq k ∧ Lseq k ≤ L + μ :=
    fun k _ ↦ ⟨localLipL_nonneg _ _ _ _, hG_hat.localLipL_le _ _⟩
  have hhatLseq : ∀ k ≥ 1, 0 ≤ hatLseq k ∧ hatLseq k ≤ hatL + μ :=
    fun k _ ↦ ⟨localLipHatL_nonneg _ _ _ _, hG_hat.localLipHatL_le _ _⟩
  have hRule : ∀ k ≥ 1, aSeq k = aducaGlobalStepRule β γ ρ (aSeq (k - 1))
      (stepAt (aSeq 0) aSeq ((k : ℤ) - 2)) (Lseq k) (hatLseq k) := fun k hk ↦ by
    rw [ha0_eq]
    exact aducaOnlineA_of_pos lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀ k hk
  have hStep : CompleteStepSizeCond β γ ρ (aducaTau β γ ρ) (2 * μ) (aSeq 0)
      (fun j ↦ localLipL lam Fhat (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq j)
        (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq (j - 1)))
      (fun j ↦ localLipHatL lam Fhat (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq j)
        (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq (j - 1))) aSeq := by
    have hu_eq : uSeq = aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq :=
      funext fun k ↦ aducaOnlineU_eq_aducaU lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀ k
    rw [ha0_eq]
    simpa only [← hu_eq] using
      completeStepSizeCond_aducaOnlineA lam Fhat ghatBlock hp h2μ.le (2 * μ) u₀ ha₀_pos
  have hInit' : BacktrackStopCond lam Fhat ghatBlock u₀ (aSeq 0) := by rwa [ha0_eq]
  have hu_eq : uSeq = aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq :=
    funext fun k ↦ aducaOnlineU_eq_aducaU lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀ k
  have hv_eq : vSeq = aducaV lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq :=
    funext fun k ↦ aducaOnlineV_eq_aducaV lam Fhat ghatBlock β γ ρ (2 * μ) u₀ a₀ k
  let gapVal : Unit → ℝ := fun _ ↦
    gmviGap F (blockSumEReal gBlock) uHat uStar +
      μ * Matrix.weightedNorm (concatDiag lam) (uHat - uStar) ^ 2
  have hGapBound : ∀ x ∈ (Set.univ : Set Unit),
      (∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq j * aSeq j) * gapVal x ≤ C_gap := by
    intro _ _
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simpa using hCgap_nn
    · have ha_pos := aducaOnlineA_pos lam Fhat ghatBlock hp (2 * μ) u₀ ha₀_pos
      have hθ_pos : ∀ k ∈ Finset.Icc 1 K, 0 < aducaTheta ρ β (2 * μ) aSeq k :=
        fun k _ ↦ aducaTheta_pos hp h2μ.le ha_pos k
      have huSeq_ghat : ∀ k ∈ Finset.Icc 1 K, blockSumEReal ghatBlock (uSeq k) ≠ ⊤ := by
        intro k hk_mem
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hu_eq, hn]; exact aducaU_ne_top hghat ha_pos n
      have hprop := isProper_blockSumEReal hg
      have hconv := convex_epigraph_blockSumEReal hg
      have hprop_hat := isProper_blockSumEReal hghat
      have huStar_dom : blockSumEReal gBlock uStar ≠ ⊤ := hsol.ne_top hprop
      have huStar_hat_dom : blockSumEReal ghatBlock uStar ≠ ⊤ := hsol_hat.ne_top hprop_hat
      have hsum := sum_theta_merit_le hp hghat hStep hK huStar_hat_dom
      have h1 := first_step_dist_sq_le (β := β) (ρ := ρ) hsol_hat hghat (ha_pos 0) hInit'
      have hfac_nn : 0 ≤ (aducaEta β γ ^ 2 * β ^ 2 + 1 + (2 * μ) * aSeq 0 +
          (1 + β * (2 * μ) * aSeq 0) / β) / 2 := by
        have := (ha_pos 0).le; have := hp.beta_pos; positivity
      have hinit_mul := mul_le_mul_of_nonneg_left h1 hfac_nn
      have hterm_nn : 0 ≤ (aducaTheta ρ β (2 * μ) aSeq K * (1 + (2 * μ) * aSeq K) /
          (4 * (1 - β))) *
          Matrix.weightedNorm (concatDiag lam)
            (uStar - aducaV lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq (K + 1)) ^ 2 := by
        have hθK := (aducaTheta_pos hp h2μ.le ha_pos K).le
        have haK := (ha_pos K).le; have h1β := hp.one_sub_beta_pos
        have := sq_nonneg (Matrix.weightedNorm (concatDiag lam)
          (uStar - aducaV lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq (K + 1)))
        positivity
      have hsum_le_C : ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq k *
            meritFunc Fhat (blockSumEReal ghatBlock) (aSeq k)
              (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq k) uStar ≤ C_gap := by
        dsimp only [C_gap]; rw [aducaGapConst_def, ← ha0_eq]; linarith
      have huSeq_g : ∀ k ∈ Finset.Icc 1 K, blockSumEReal gBlock (uSeq k) ≠ ⊤ := fun k hk_mem ↦
        (blockSumEReal_ne_top_iff hg (uSeq k)).mpr fun i htop ↦
          (blockSumEReal_ne_top_iff hghat (uSeq k)).mp (huSeq_ghat k hk_mem) i
            (by simp only [shiftedBlockReg_def, htop, EReal.top_add_coe])
      set S_w := ∑ j ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq j * aSeq j
      have hS_pos : 0 < S_w :=
        Finset.sum_pos (fun k hk_mem ↦ mul_pos (hθ_pos k hk_mem) (ha_pos k))
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
      have hjen_norm : Matrix.weightedNorm (concatDiag lam) (uHat - uStar) ^ 2 ≤
          (∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
            Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2) / S_w := by
        have hM_psd : (concatDiag lam).PosSemidef := (posDef_concatDiag hg.posDiag).posSemidef
        have hcvx : ConvexOn ℝ Set.univ
            (fun x : TotalVec d ↦ Matrix.weightedNorm (concatDiag lam) (x - uStar) ^ 2) := by
          refine ⟨convex_univ, fun x _ y _ t s ht hs hts ↦ ?_⟩
          simp only [smul_eq_mul]
          obtain rfl : s = 1 - t := by linarith
          have hsub_eq : (t • x + (1 - t) • y) - uStar =
              t • (x - uStar) + (1 - t) • (y - uStar) := by module
          have haff := weightedNorm_sq_affine_comb hM_psd (x - uStar) (y - uStar) t
          have hdrop : 0 ≤ t * (1 - t) *
              Matrix.weightedNorm (concatDiag lam) ((x - uStar) - (y - uStar)) ^ 2 := by
            have := sq_nonneg (Matrix.weightedNorm (concatDiag lam) ((x - uStar) - (y - uStar)))
            positivity
          rw [hsub_eq]; linarith
        let w : ℕ → ℝ := fun k ↦ (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) / S_w
        have hw_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k := fun k hk_mem ↦
          div_nonneg (mul_pos (hθ_pos k hk_mem) (ha_pos k)).le hS_pos.le
        have hw_sum : ∑ k ∈ Finset.Icc 1 K, w k = 1 := by
          simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'
        have havg_eq : uHat = ∑ k ∈ Finset.Icc 1 K, w k • uSeq k := by
          dsimp only [uHat]; rw [ergodicAvg_def, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]; congr 1; simp only [w, S_w, div_eq_inv_mul]
        have hj := hcvx.map_sum_le (p := uSeq) hw_nn hw_sum (fun _ _ ↦ Set.mem_univ _)
        rw [← havg_eq] at hj
        simpa only [w, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] using hj
      have hjen_g := (ergodicAvg_ne_top hK (fun k _ ↦ ha_pos k) hθ_pos huSeq_g hprop hconv).2
      have hlin : ⟪F uStar, uHat - uStar⟫_ℝ =
          (∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
            ⟪F uStar, uSeq k - uStar⟫_ℝ) / S_w := by
        have hu_eq' : uStar = S_w⁻¹ • ∑ k ∈ Finset.Icc 1 K,
            (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) • uStar := by
          rw [← Finset.sum_smul, inv_smul_smul₀ hS_pos.ne']
        have hdiff : uHat - uStar = S_w⁻¹ • ∑ k ∈ Finset.Icc 1 K,
            (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) • (uSeq k - uStar) := by
          dsimp only [uHat]; rw [ergodicAvg_def]
          conv_lhs => rhs; rw [hu_eq']
          rw [← smul_sub, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
        rw [hdiff, real_inner_smul_right, inner_sum, div_eq_inv_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [real_inner_smul_right]
      have hgu_eq : (blockSumEReal gBlock uStar).toReal =
          (∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
            (blockSumEReal gBlock uStar).toReal) / S_w := by
        rw [← Finset.sum_mul, mul_div_cancel_left₀ _ hS_pos.ne']
      have hgap_rm : S_w * gapVal () ≤
          ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq k *
            meritFunc F (blockSumEReal gBlock) (aSeq k) (uSeq k) uStar := by
        have hmul1 : S_w * (⟪F uStar, uHat - uStar⟫_ℝ +
            (blockSumEReal gBlock uHat).toReal - (blockSumEReal gBlock uStar).toReal) ≤
            ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              (⟪F uStar, uSeq k - uStar⟫_ℝ + (blockSumEReal gBlock (uSeq k)).toReal -
                (blockSumEReal gBlock uStar).toReal) := by
          conv_lhs => rw [hlin, hgu_eq]
          have h1 := mul_le_mul_of_nonneg_left hjen_g hS_pos.le
          rw [mul_div_cancel₀ _ hS_pos.ne'] at h1
          have h2 : S_w * ((∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              ⟪F uStar, uSeq k - uStar⟫_ℝ) / S_w) = ∑ k ∈ Finset.Icc 1 K,
              (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) * ⟪F uStar, uSeq k - uStar⟫_ℝ :=
            mul_div_cancel₀ _ hS_pos.ne'
          have h3 : S_w * ((∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              (blockSumEReal gBlock uStar).toReal) / S_w) = ∑ k ∈ Finset.Icc 1 K,
              (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) * (blockSumEReal gBlock uStar).toReal :=
            mul_div_cancel₀ _ hS_pos.ne'
          have hcomb : ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                ⟪F uStar, uSeq k - uStar⟫_ℝ +
              ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                (blockSumEReal gBlock (uSeq k)).toReal -
              ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                (blockSumEReal gBlock uStar).toReal =
              ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                (⟪F uStar, uSeq k - uStar⟫_ℝ + (blockSumEReal gBlock (uSeq k)).toReal -
                  (blockSumEReal gBlock uStar).toReal) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
        have hmul2 : S_w * (μ * Matrix.weightedNorm (concatDiag lam) (uHat - uStar) ^ 2) ≤
            ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              (μ * Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjen_norm hμ.le) hS_pos.le
          have hid : S_w * (μ * ((∑ k ∈ Finset.Icc 1 K,
              (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2) / S_w)) =
              ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
                (μ * Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2) := by
            rw [← mul_assoc, mul_comm S_w μ, mul_assoc μ S_w, mul_div_cancel₀ _ hS_pos.ne',
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
        have hcomb_rm : ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              (⟪F uStar, uSeq k - uStar⟫_ℝ + (blockSumEReal gBlock (uSeq k)).toReal -
                (blockSumEReal gBlock uStar).toReal) +
            ∑ k ∈ Finset.Icc 1 K, (aducaTheta ρ β (2 * μ) aSeq k * aSeq k) *
              (μ * Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2) ≤
            ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq k *
              meritFunc F (blockSumEReal gBlock) (aSeq k) (uSeq k) uStar := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k hk_mem ↦ ?_
          have hrm' := hrm; rw [isRestrictedStronglyMonotone_def] at hrm'
          have hrm_k := hrm' (uSeq k) (huSeq_g k hk_mem)
          rw [inner_sub_left] at hrm_k
          have hwa : 0 ≤ aducaTheta ρ β (2 * μ) aSeq k * aSeq k :=
            (mul_pos (hθ_pos k hk_mem) (ha_pos k)).le
          rw [meritFunc_def]
          have hstep := mul_le_mul_of_nonneg_left
            (by linarith : ⟪F uStar, uSeq k - uStar⟫_ℝ + (blockSumEReal gBlock (uSeq k)).toReal -
              (blockSumEReal gBlock uStar).toReal +
              μ * Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2 ≤
              ⟪F (uSeq k), uSeq k - uStar⟫_ℝ + (blockSumEReal gBlock (uSeq k)).toReal -
                (blockSumEReal gBlock uStar).toReal) hwa
          linarith
        dsimp only [gapVal]; rw [gmviGap_def, mul_add]; linarith
      have hmerit_sum_eq : ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq k *
            meritFunc F (blockSumEReal gBlock) (aSeq k) (uSeq k) uStar =
          ∑ k ∈ Finset.Icc 1 K, aducaTheta ρ β (2 * μ) aSeq k *
            meritFunc Fhat (blockSumEReal ghatBlock) (aSeq k)
              (aducaU lam Fhat ghatBlock β ρ (2 * μ) u₀ aSeq k) uStar := by
        refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
        congr 1
        have huk_g_dom := huSeq_g k hk_mem
        have hM_psd : (concatDiag lam).PosSemidef := (posDef_concatDiag hg.posDiag).posSemidef
        rw [← hu_eq, meritFunc_def, meritFunc_def]
        dsimp only [Fhat, ghatBlock]
        have hsum_sh : ∀ w : TotalVec d,
            blockSumEReal (shiftedBlockReg lam gBlock uStar μ) w =
              blockSumEReal gBlock w +
                ((μ * Matrix.weightedNorm (concatDiag lam) (w - uStar) ^ 2 : ℝ) : EReal) := by
          intro w; rw [blockSumEReal_def, blockSumEReal_def]
          simp only [shiftedBlockReg_def]
          rw [Finset.sum_add_distrib, weightedNorm_concatDiag_sq hg.posDiag, Finset.mul_sum]
          congr 1
          induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← EReal.coe_add]
            simp only [blockExtract_sub]
        rw [shiftedOp_def, inner_sub_left, real_inner_smul_left,
          show ⟪(concatDiag lam).toEuclideanLin (uSeq k - uStar), uSeq k - uStar⟫_ℝ =
            Matrix.weightedNorm (concatDiag lam) (uSeq k - uStar) ^ 2 by
              rw [Matrix.weightedNorm_sq_of_posSemidef hM_psd, real_inner_comm],
          hsum_sh (uSeq k), hsum_sh uStar,
          EReal.toReal_add huk_g_dom (hprop.ne_bot (uSeq k))
            (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
          EReal.toReal_coe, sub_self, Matrix.weightedNorm_zero, zero_pow (by norm_num), mul_zero,
          EReal.coe_zero, add_zero]
        ring
      linarith
  have hDistBound : aducaTheta ρ β (2 * μ) aSeq K *
      Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ^ 2 ≤ C_dist := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact theta_zero_dist_sq_le hsol_hat hghat hp ha₀_pos hInit
    · rw [hv_eq]
      dsimp only [C_dist]
      have hres := shifted_aduca_dist_contraction hsol hg hμ.le hrm hLip hp hStep hInit' hK
      rwa [ha0_eq] at hres
  have hgc := global_complexity_from_bounds (S := (Set.univ : Set Unit))
    (gap := gapVal)
    (distSq := Matrix.weightedNorm (concatDiag lam) (uStar - vSeq (K + 1)) ^ 2)
    (K := K) hp h2μ.le hG_hat.L_pos hG_hat.hatL_pos hLseq hhatLseq (by rwa [ha0_eq]) hRule
    hCdist_nn hε hGapBound hDistBound
  rw [ha0_eq] at hgc
  refine ⟨fun hK_m ↦ hgc.1 hK_m () (Set.mem_univ ()), fun hmin ↦ ?_⟩
  rcases hgc.2 h2μ hmin with hgap | hdist
  · exact Or.inl (hgap () (Set.mem_univ ()))
  · exact Or.inr (by rwa [Real.sqrt_sq (Matrix.weightedNorm_nonneg _ _)] at hdist)

end RestrictedStrongMonotonicityConvergence

end Papers.arxiv_2603_29128

end
