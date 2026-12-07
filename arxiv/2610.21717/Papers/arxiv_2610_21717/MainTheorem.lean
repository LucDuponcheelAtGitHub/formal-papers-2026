module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of
   Dimensionality", arXiv:2610.21717v1, https://arxiv.org/abs/2610.21717v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_21717.Complexity
public import Papers.arxiv_2610_21717.FractionalMoment

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Curse of Dimensionality Theorem and Numerical Integration Corollary

This module assembles the main intractability theorem for the $L\log L$-Luxemburg discrepancy with
nonnegative quadrature weights and equal quasi-Monte Carlo (QMC) weights, together with its
numerical-integration corollary on the anchored Sobolev–Orlicz space $\mathcal{F}_d$, in Lean with
standard axioms.

Specifically, for any normalized error threshold $\varepsilon \in (0, 1)$, we handle the
possibly unattained infimum in $\mathrm{disc}_{\Phi, +}(N, d)$ by perturbing to
$\varepsilon' = (1 + \varepsilon) / 2 \in (\varepsilon, 1)$: since
$\mathrm{disc}_{\Phi, +}(N_{\Phi, +}(\varepsilon, d), d) \le \varepsilon \, \mathrm{disc}_\Phi(0, d)
< \varepsilon' \, \mathrm{disc}_\Phi(0, d)$, there exists an admissible $N_{\Phi, +}(\varepsilon,
d)$-point rule with nonnegative weights whose $L\log L$-Luxemburg discrepancy is at most
$\varepsilon' \, \mathrm{disc}_\Phi(0, d)$. Applying the fractional-moment localization and
one-dimensional tensor-contraction lower bound at $\varepsilon'$ yields finite-dimension constants
$c_\varepsilon > 0$ and $d_0 \ge 1$ such that
$$N_{\Phi, \mathrm{qmc}}(\varepsilon, d) \ge N_{\Phi, +}(\varepsilon, d) \ge
  \frac{c_\varepsilon}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d$$
for every $d \ge d_0$, the asymptotic root lower bound
$$\liminf_{d \to \infty} N_{\Phi, +}(\varepsilon, d)^{1 / d} \ge \frac{3 + 2\sqrt{3}}{6}
  = 1.07735\ldots,$$
and the curse of dimensionality for both `infoComplexityNonneg` and `infoComplexityQMC`. Combining
this result with discrepancy–integration duality establishes the analogous exponential lower
bounds and curse of dimensionality for `integrationComplexityNonneg` on $\mathcal{F}_d$. Finally,
we verify non-tautology of `SuffersCurseOfDimensionality` against polynomial sample growth and
exhibit a concrete joint witness in dimension $d = 2$ inhabiting all localization, discrepancy, and
Sobolev–Orlicz duality hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2610_21717.curseBase`,
  `Papers.arxiv_2610_21717.curseBase_def`,
  `Papers.arxiv_2610_21717.curseBase_eq_inv_contractionConst_sq`,
  `Papers.arxiv_2610_21717.one_lt_curseBase`,
  `Papers.arxiv_2610_21717.curseBase_gt_107735`,
  `Papers.arxiv_2610_21717.curseBase_lt_107736`.
* `Papers.arxiv_2610_21717.explicit_infoComplexityNonneg_lower_bound`,
  `Papers.arxiv_2610_21717.exists_infoComplexity_lower_bound`,
  `Papers.arxiv_2610_21717.curseBase_le_liminf_infoComplexityNonneg`,
  `Papers.arxiv_2610_21717.curseBase_le_liminf_infoComplexityQMC`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_infoComplexityNonneg`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_infoComplexityQMC`.
* `Papers.arxiv_2610_21717.isBoundedUnder_le_integrationComplexityNonneg_root`,
  `Papers.arxiv_2610_21717.isCoboundedUnder_ge_integrationComplexityNonneg_root`,
  `Papers.arxiv_2610_21717.isBoundedUnder_ge_integrationComplexityNonneg_root`,
  `Papers.arxiv_2610_21717.exists_integrationComplexity_lower_bound`,
  `Papers.arxiv_2610_21717.curseBase_le_liminf_integrationComplexityNonneg`,
  `Papers.arxiv_2610_21717.suffersCurseOfDimensionality_integrationComplexityNonneg`.
* `Papers.arxiv_2610_21717.not_suffersCurseOfDimensionality_linear`,
  `Papers.arxiv_2610_21717.exists_intended_domain_witness_dim_two`.

## Source correspondence

Corresponds to `LlogLintractabilityv8.tex`:
* Section 2 (`\label{thm:main}`, `\label{eq:main-finite}`, lines 173–189) and Section 4 (Proof of
  `\ref{thm:main}`, lines 604–637): `curseBase`, `curseBase_eq_inv_contractionConst_sq`,
  `one_lt_curseBase`, `curseBase_gt_107735`, `curseBase_lt_107736`,
  `explicit_infoComplexityNonneg_lower_bound`, `exists_infoComplexity_lower_bound`,
  `curseBase_le_liminf_infoComplexityNonneg`, `curseBase_le_liminf_infoComplexityQMC`,
  `suffersCurseOfDimensionality_infoComplexityNonneg`,
  `suffersCurseOfDimensionality_infoComplexityQMC`.
* Section 2 (lines 193–198, integration corollary): `exists_integrationComplexity_lower_bound`,
  `curseBase_le_liminf_integrationComplexityNonneg`,
  `suffersCurseOfDimensionality_integrationComplexityNonneg`.
-/

public noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2610_21717

/-! ### Exponential Base Constant $\frac{3 + 2\sqrt{3}}{6} = 1.07735\ldots$ -/

/-- Exponential growth base $\frac{3 + 2\sqrt{3}}{6} = R^{-2}$ governing the dimension dependence
of the $L\log L$-Luxemburg information complexity for nonnegative quadrature weights. -/
def curseBase : ℝ := (3 + 2 * Real.sqrt 3) / 6

theorem curseBase_def : curseBase = (3 + 2 * Real.sqrt 3) / 6 := (rfl)

/-- Algebraic identification of `curseBase` with the reciprocal square $(R^2)^{-1}$ of the
one-dimensional fractional-moment contraction constant $R = \sqrt{4\sqrt{3} - 6}$. -/
theorem curseBase_eq_inv_contractionConst_sq : curseBase = (contractionConst ^ 2)⁻¹ := by
  rw [curseBase_def, inv_contractionConst_sq]

/-- Strict lower bound $1.07735 < \frac{3 + 2\sqrt{3}}{6}$ certifying the decimal expansion
$1.07735\ldots$ of `curseBase`. -/
theorem curseBase_gt_107735 : (1.07735 : ℝ) < curseBase := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hgt : (1.73205 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  rw [curseBase_def]
  linarith

/-- Strict upper bound $\frac{3 + 2\sqrt{3}}{6} < 1.07736$ certifying the decimal expansion
$1.07735\ldots$ of `curseBase`. -/
theorem curseBase_lt_107736 : curseBase < (1.07736 : ℝ) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 3 < (1.73208 : ℝ) := by nlinarith [Real.sqrt_nonneg 3]
  rw [curseBase_def]
  linarith

/-- Strict supercriticality $1 < \frac{3 + 2\sqrt{3}}{6}$ of `curseBase`. -/
theorem one_lt_curseBase : 1 < curseBase := by
  linarith [curseBase_gt_107735]

/-- Strict positivity $0 < \frac{3 + 2\sqrt{3}}{6}$ of `curseBase`. -/
theorem curseBase_pos : 0 < curseBase :=
  zero_lt_one.trans one_lt_curseBase

/-- Nonnegativity $0 \le \frac{3 + 2\sqrt{3}}{6}$ of `curseBase`. -/
theorem curseBase_nonneg : 0 ≤ curseBase :=
  curseBase_pos.le

/-! ### Unattained-Infimum Extraction and Root-Limit Helpers -/

/-- Extraction of a concrete admissible $N_{\Phi, +}(\varepsilon, d)$-point nonnegative-weight rule
at any slack threshold $\varepsilon' > \varepsilon$ ($\varepsilon > 0$): even when the infimum
defining $\mathrm{disc}_{\Phi, +}(N, d)$ is not attained, strict slack $\varepsilon < \varepsilon'$
yields $(\mathcal{P}, \mathcal{A})$ with $D_N^\Phi(\mathcal{P}, \mathcal{A}) \le \varepsilon' \,
\mathrm{disc}_\Phi(0, d)$. -/
private lemma exists_admissible_rule_at_infoComplexityNonneg {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : ε < ε') (d : ℕ) :
    ∃ (P : Fin (infoComplexityNonneg ε d) → Fin d → ℝ)
      (a : Fin (infoComplexityNonneg ε d) → ℝ),
      (∀ k, P k ∈ unitCube d) ∧ (∀ k, 0 ≤ a k) ∧
        luxemburgDiscrepancy P a ≤ ε' * initialDiscrepancy d := by
  set N : ℕ := infoComplexityNonneg ε d
  have hlt : minDiscrepancyNonneg N d < ε' * initialDiscrepancy d :=
    (minDiscrepancyNonneg_infoComplexityNonneg_le hε d).trans_lt
      (mul_lt_mul_of_pos_right hε' (initialDiscrepancy_pos d))
  rw [minDiscrepancyNonneg_def] at hlt
  obtain ⟨v, ⟨P, a, hP, ha, rfl⟩, hv_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_minDiscrepancyNonnegSet N d) hlt
  exact ⟨P, a, hP, ha, hv_lt.le⟩

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  set M : ℕ := Nat.ceil (max b 0 ^ 2)
  filter_upwards [Filter.eventually_ge_atTop M] with d hd
  have hm_nn : 0 ≤ max b 0 := le_max_right b 0
  have hsq : max b 0 ^ 2 ≤ (d : ℝ) :=
    (Nat.le_ceil (max b 0 ^ 2)).trans (by exact_mod_cast hd)
  calc b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq hm_nn).symm
    _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hsq

private lemma tendsto_log_natCast_div_atTop :
    Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun d : ℕ ↦ (2 : ℝ) / Real.sqrt (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    exact div_nonneg (Real.log_nonneg hd1) (zero_le_one.trans hd1)
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hs_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
    have hlog_sq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hd_pos.le]
      rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_le : Real.log (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc Real.log (d : ℝ) / (d : ℝ)
        ≤ (2 * Real.sqrt (d : ℝ)) / (d : ℝ) := by
          rw [hlog_sq]
          exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
      _ = (2 * Real.sqrt (d : ℝ)) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
          rw [Real.mul_self_sqrt hd_pos.le]
      _ = 2 / Real.sqrt (d : ℝ) := by
          field_simp [hs_pos.ne']

/-- Polynomial $d$-th root absorption: for any $c > 0$, $(c / d)^{1 / d} \to 1$ as $d \to \infty$.
-/
private lemma tendsto_const_div_natCast_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ ↦ (c / (d : ℝ)) ^ (1 / (d : ℝ))) atTop (𝓝 1) := by
  have hexp_arg : Tendsto
      (fun d : ℕ ↦ Real.log c / (d : ℝ) - Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
      tendsto_log_natCast_div_atTop
  have hexp := (Real.continuous_exp.tendsto 0).comp hexp_arg
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hdiv_pos : 0 < c / (d : ℝ) := div_pos hc hd_pos
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hdiv_pos, Real.log_div hc.ne' hd_pos.ne']
  congr 1
  ring

/-- General root-`liminf` bridge: if $u : \mathbb{N} \to \mathbb{R}$ has cobounded $d$-th roots
along `atTop` and eventually satisfies $(c / d) \beta^d \le u(d)$ with $c > 0$ and $\beta > 0$,
then $\beta \le \liminf_{d \to \infty} u(d)^{1 / d}$. -/
private lemma le_liminf_rpow_one_div_of_div_mul_pow_le {u : ℕ → ℝ} {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ u d ^ (1 / (d : ℝ))))
    (hbound : ∀ᶠ d : ℕ in Filter.atTop, c / (d : ℝ) * β ^ d ≤ u d) :
    β ≤ Filter.liminf (fun d : ℕ ↦ u d ^ (1 / (d : ℝ))) Filter.atTop := by
  let l : ℕ → ℝ := fun d ↦ (c / (d : ℝ)) ^ (1 / (d : ℝ)) * β
  have hl_tend : Tendsto l atTop (𝓝 β) := by
    simpa [l] using (tendsto_const_div_natCast_rpow_one_div_atTop hc).mul_const β
  have hl_le : ∀ᶠ d : ℕ in atTop, l d ≤ u d ^ (1 / (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbound] with d hd hbd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hcd_nn : 0 ≤ c / (d : ℝ) := (div_pos hc hd_pos).le
    have hβd_nn : 0 ≤ β ^ d := pow_nonneg hβ.le d
    calc l d
        = (c / (d : ℝ)) ^ (1 / (d : ℝ)) * (β ^ d) ^ (1 / (d : ℝ)) := by
          dsimp [l]
          rw [← Real.rpow_natCast β d, ← Real.rpow_mul hβ.le, mul_one_div_cancel hd_pos.ne',
            Real.rpow_one]
      _ = (c / (d : ℝ) * β ^ d) ^ (1 / (d : ℝ)) :=
          (Real.mul_rpow hcd_nn hβd_nn).symm
      _ ≤ u d ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hcd_nn hβd_nn) hbd (one_div_nonneg.2 hd_pos.le)
  by_contra hlt
  push Not at hlt
  set L : ℝ := Filter.liminf (fun d : ℕ ↦ u d ^ (1 / (d : ℝ))) Filter.atTop
  set b : ℝ := (L + β) / 2
  have hb_lt_β : b < β := by dsimp [b]; linarith
  have hL_lt_b : L < b := by dsimp [b]; linarith
  have hb_ev : ∀ᶠ d : ℕ in atTop, b ≤ u d ^ (1 / (d : ℝ)) := by
    filter_upwards [(tendsto_order.1 hl_tend).1 b hb_lt_β, hl_le] with d hbl hlu
    exact hbl.le.trans hlu
  have hb_le_L : b ≤ L := le_liminf_of_le hcobdd hb_ev
  linarith

/-! ### Main Curse of Dimensionality Theorem for $L\log L$-Luxemburg Discrepancy -/

/-- Explicit all-dimension lower bound on $N_{\Phi, +}(\varepsilon, d)$ via any slack parameter
$\varepsilon' \in (\varepsilon, 1)$ and localization parameters $\delta, \tau > 0$: for every
$d \in \mathbb{N}$,
$$\max\!\left(1 - e^{-I_\delta d} - \tau - \frac{\varepsilon' \alpha_d}{L_d(\varepsilon', \delta,
  \tau)},\, 0\right)^2 (1 + \kappa \varepsilon' \alpha_d)^{-1}
  \left(\frac{3 + 2\sqrt{3}}{6}\right)^d \le N_{\Phi, +}(\varepsilon, d).$$ -/
theorem explicit_infoComplexityNonneg_lower_bound {ε ε' δ τ : ℝ}
    (hε : 0 < ε) (hε' : ε' ∈ Set.Ioo ε 1) (hδ0 : 0 < δ) (hτ0 : 0 < τ) (d : ℕ) :
    (max (1 - Real.exp (-localizationRate δ * (d : ℝ)) - τ -
        ε' * scaledInitialDiscrepancy d / localizationScale ε' δ τ d) 0) ^ 2 *
        (1 + kappa * ε' * scaledInitialDiscrepancy d)⁻¹ *
        ((3 + 2 * Real.sqrt 3) / 6) ^ d ≤ (infoComplexityNonneg ε d : ℝ) := by
  obtain ⟨P, a, hP, ha, hdisc⟩ := exists_admissible_rule_at_infoComplexityNonneg hε hε'.1 d
  exact explicit_node_count_lower_bound ⟨hε.trans hε'.1, hε'.2⟩ hδ0 hτ0 hP ha hdisc

/-- **Finite-dimension exponential lower bound for $L\log L$-Luxemburg information complexity**:
for every $\varepsilon \in (0, 1)$, there exist constants $c > 0$ and $d_0 \in \mathbb{N}$
($1 \le d_0$) such that for every $d \ge d_0$,
$$\frac{c}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d \le N_{\Phi, +}(\varepsilon, d)
  \le N_{\Phi, \mathrm{qmc}}(\varepsilon, d).$$ -/
theorem exists_infoComplexity_lower_bound {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ d ≥ d₀,
        c / (d : ℝ) * ((3 + 2 * Real.sqrt 3) / 6) ^ d ≤ (infoComplexityNonneg ε d : ℝ) ∧
          infoComplexityNonneg ε d ≤ infoComplexityQMC ε d := by
  set ε' : ℝ := (1 + ε) / 2
  have hε_lt_ε' : ε < ε' := by dsimp [ε']; linarith [hε.2]
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hε.1.trans hε_lt_ε', by dsimp [ε']; linarith [hε.2]⟩
  obtain ⟨c, hc, d₀, hd₀, hnode⟩ := exists_node_count_lower_bound hε'_mem
  refine ⟨c, hc, d₀, hd₀, fun d hd ↦ ⟨?_, infoComplexityNonneg_le_infoComplexityQMC hε.1 d⟩⟩
  obtain ⟨P, a, hP, ha, hdisc⟩ := exists_admissible_rule_at_infoComplexityNonneg hε.1 hε_lt_ε' d
  exact hnode d hd (infoComplexityNonneg ε d) P a hP ha hdisc

/-- **Asymptotic root lower bound for nonnegative-weight $L\log L$-Luxemburg complexity**: for
every $\varepsilon \in (0, 1)$,
$$\frac{3 + 2\sqrt{3}}{6} \le \liminf_{d \to \infty} N_{\Phi, +}(\varepsilon, d)^{1 / d}.$$ -/
theorem curseBase_le_liminf_infoComplexityNonneg {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (3 + 2 * Real.sqrt 3) / 6 ≤
      Filter.liminf (fun d : ℕ ↦ (infoComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop := by
  obtain ⟨c, hc, d₀, _, hbd⟩ := exists_infoComplexity_lower_bound hε
  rw [← curseBase_def]
  exact le_liminf_rpow_one_div_of_div_mul_pow_le hc curseBase_pos
    (isCoboundedUnder_ge_infoComplexityNonneg_root hε.1)
    (Filter.eventually_atTop.2 ⟨d₀, fun d hd ↦ by rw [curseBase_def]; exact (hbd d hd).1⟩)

/-- **Asymptotic root lower bound for QMC $L\log L$-Luxemburg complexity**: for every
$\varepsilon \in (0, 1)$,
$$\frac{3 + 2\sqrt{3}}{6} \le
  \liminf_{d \to \infty} N_{\Phi, \mathrm{qmc}}(\varepsilon, d)^{1 / d}.$$ -/
theorem curseBase_le_liminf_infoComplexityQMC {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (3 + 2 * Real.sqrt 3) / 6 ≤
      Filter.liminf (fun d : ℕ ↦ (infoComplexityQMC ε d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop := by
  obtain ⟨c, hc, d₀, _, hbd⟩ := exists_infoComplexity_lower_bound hε
  rw [← curseBase_def]
  refine le_liminf_rpow_one_div_of_div_mul_pow_le hc curseBase_pos
    (isCoboundedUnder_ge_infoComplexityQMC_root hε.1)
    (Filter.eventually_atTop.2 ⟨d₀, fun d hd ↦ ?_⟩)
  rw [curseBase_def]
  exact (hbd d hd).1.trans (by exact_mod_cast (hbd d hd).2)

/-- **The $L\log L$-Luxemburg discrepancy with nonnegative quadrature weights suffers from the
curse of dimensionality.** -/
theorem suffersCurseOfDimensionality_infoComplexityNonneg :
    SuffersCurseOfDimensionality infoComplexityNonneg := by
  have hε₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, d₀, _, hbd⟩ := exists_infoComplexity_lower_bound hε₀
  have hβ : 1 < (3 + 2 * Real.sqrt 3) / 6 := by rw [← curseBase_def]; exact one_lt_curseBase
  exact suffersCurseOfDimensionality_of_anti_of_div_mul_pow_le
    (fun _ _ hε₁ hle _ d ↦ infoComplexityNonneg_anti hε₁ hle d)
    hε₀ hc hβ (Filter.eventually_atTop.2 ⟨d₀, fun d hd ↦ (hbd d hd).1⟩)

/-- **The classical equal-weight QMC $L\log L$-Luxemburg discrepancy suffers from the curse of
dimensionality.** -/
theorem suffersCurseOfDimensionality_infoComplexityQMC :
    SuffersCurseOfDimensionality infoComplexityQMC :=
  suffersCurseOfDimensionality_infoComplexityQMC_of_nonneg
    suffersCurseOfDimensionality_infoComplexityNonneg

/-! ### Numerical Integration in $\mathcal{F}_d$ with Nonnegative Weights -/

/-- Eventual upper boundedness of $d \mapsto N_{\mathrm{int}, +}(\varepsilon, d)^{1 / d}$ as
$d \to \infty$ for every $\varepsilon > 0$. -/
theorem isBoundedUnder_le_integrationComplexityNonneg_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun d : ℕ ↦ (integrationComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) := by
  refine (isBoundedUnder_le_infoComplexityNonneg_root hε).mono_le ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  rw [integrationComplexityNonneg_eq_infoComplexityNonneg hd]

/-- Coboundedness of $d \mapsto N_{\mathrm{int}, +}(\varepsilon, d)^{1 / d}$ under `(· ≥ ·)` along
`Filter.atTop` for $\varepsilon > 0$, guarding `Filter.liminf` on $\mathbb{R}$ against unbounded
junk values. -/
theorem isCoboundedUnder_ge_integrationComplexityNonneg_root {ε : ℝ} (hε : 0 < ε) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (integrationComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) :=
  (isBoundedUnder_le_integrationComplexityNonneg_root hε).isCoboundedUnder_ge

/-- Lower boundedness of $d \mapsto N_{\mathrm{int}, +}(\varepsilon, d)^{1 / d}$ under `(· ≥ ·)`
along `Filter.atTop`. -/
theorem isBoundedUnder_ge_integrationComplexityNonneg_root (ε : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun d : ℕ ↦ (integrationComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) :=
  isBoundedUnder_of
    ⟨0, fun d ↦ Real.rpow_nonneg (Nat.cast_nonneg (integrationComplexityNonneg ε d)) _⟩

/-- **Finite-dimension exponential lower bound for nonnegative-weight integration complexity on
$\mathcal{F}_d$**: for every $\varepsilon \in (0, 1)$, there exist $c > 0$ and $d_0 \in \mathbb{N}$
($1 \le d_0$) such that for every $d \ge d_0$,
$$\frac{c}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d \le N_{\mathrm{int}, +}(\varepsilon, d).$$ -/
theorem exists_integrationComplexity_lower_bound {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ d ≥ d₀,
        c / (d : ℝ) * ((3 + 2 * Real.sqrt 3) / 6) ^ d ≤ (integrationComplexityNonneg ε d : ℝ) := by
  obtain ⟨c, hc, d₀, hd₀, hbd⟩ := exists_infoComplexity_lower_bound hε
  refine ⟨c, hc, d₀, hd₀, fun d hd ↦ ?_⟩
  rw [integrationComplexityNonneg_eq_infoComplexityNonneg (hd₀.trans hd)]
  exact (hbd d hd).1

/-- **Asymptotic root lower bound for nonnegative-weight integration complexity on
$\mathcal{F}_d$**: for every $\varepsilon \in (0, 1)$,
$$\frac{3 + 2\sqrt{3}}{6} \le \liminf_{d \to \infty} N_{\mathrm{int}, +}(\varepsilon, d)^{1 / d}.$$
-/
theorem curseBase_le_liminf_integrationComplexityNonneg {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (3 + 2 * Real.sqrt 3) / 6 ≤
      Filter.liminf (fun d : ℕ ↦ (integrationComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ)))
        Filter.atTop := by
  have hcongr : (fun d : ℕ ↦ (integrationComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ))) =ᶠ[Filter.atTop]
      fun d : ℕ ↦ (infoComplexityNonneg ε d : ℝ) ^ (1 / (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [integrationComplexityNonneg_eq_infoComplexityNonneg hd]
  rw [Filter.liminf_congr hcongr]
  exact curseBase_le_liminf_infoComplexityNonneg hε

/-- **Numerical integration in the anchored Sobolev–Orlicz space $\mathcal{F}_d$ by linear rules
with nonnegative weights suffers from the curse of dimensionality.** -/
theorem suffersCurseOfDimensionality_integrationComplexityNonneg :
    SuffersCurseOfDimensionality integrationComplexityNonneg :=
  suffersCurseOfDimensionality_integrationComplexityNonneg_iff.2
    suffersCurseOfDimensionality_infoComplexityNonneg

/-! ### Non-Tautology and Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma quad_bernoulli_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ) :
    1 + (d : ℝ) * γ + (d : ℝ) * ((d : ℝ) - 1) / 2 * γ ^ 2 ≤ (1 + γ) ^ d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * γ ^ 3 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
        exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) zero_le_two)
          (pow_nonneg hγ 3)
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + γ)
    have hring : (1 + (n : ℝ) * γ + (n : ℝ) * ((n : ℝ) - 1) / 2 * γ ^ 2) * (1 + γ) =
        1 + ((n : ℝ) + 1) * γ + ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 * γ ^ 2 +
          (n : ℝ) * ((n : ℝ) - 1) / 2 * γ ^ 3 := by ring
    rw [pow_succ (1 + γ) n, Nat.cast_add, Nat.cast_one]
    linarith

/-- Negative non-tautology witness: a linear complexity profile $(\varepsilon, d) \mapsto d + 1$
does **not** satisfy `SuffersCurseOfDimensionality`. -/
theorem not_suffersCurseOfDimensionality_linear :
    ¬SuffersCurseOfDimensionality (fun _ d ↦ d + 1) := by
  intro h
  rcases suffersCurseOfDimensionality_iff.1 h with ⟨C, hC, γ, hγ, ε₀, hε₀, hall⟩
  have hfreq := hall (ε₀ / 2) ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩
  set d₁ : ℕ := max 2 (Nat.floor (8 / (C * γ ^ 2)) + 1)
  have hev : ∀ᶠ d : ℕ in Filter.atTop, ¬(C * (1 + γ) ^ d ≤ ((d + 1 : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop d₁] with d hd
    rw [not_le]
    have hd2 : 2 ≤ d := (le_max_left 2 _).trans hd
    have hd_ge_fl : Nat.floor (8 / (C * γ ^ 2)) + 1 ≤ d := (le_max_right 2 _).trans hd
    have hd_real2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd_pos : (0 : ℝ) < d := by linarith
    have hd_gt : 8 / (C * γ ^ 2) < (d : ℝ) :=
      (Nat.lt_floor_add_one (8 / (C * γ ^ 2))).trans_le (by exact_mod_cast hd_ge_fl)
    have hCγ_pos : 0 < C * γ ^ 2 := mul_pos hC (sq_pos_of_pos hγ)
    have hmul1 : 8 < (d : ℝ) * (C * γ ^ 2) := (div_lt_iff₀ hCγ_pos).1 hd_gt
    have hmul2 : 2 * (d : ℝ) < C * ((d : ℝ) ^ 2 * (γ ^ 2 / 4)) := by
      have hm := mul_lt_mul_of_pos_left hmul1 hd_pos
      linarith
    have hqb := quad_bernoulli_nonneg hγ.le d
    have hquad_le : (d : ℝ) ^ 2 * (γ ^ 2 / 4) ≤ (1 + γ) ^ d := by
      have hsub : (d : ℝ) / 2 ≤ (d : ℝ) - 1 := by linarith
      have hterm : (d : ℝ) ^ 2 * (γ ^ 2 / 4) ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 * γ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsub hd_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg γ) zero_le_two)
        linarith
      have h1dγ : 0 ≤ 1 + (d : ℝ) * γ := by positivity
      linarith
    calc ((d + 1 : ℕ) : ℝ)
        = (d : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * (d : ℝ) := by linarith
      _ < C * ((d : ℝ) ^ 2 * (γ ^ 2 / 4)) := hmul2
      _ ≤ C * (1 + γ) ^ d := mul_le_mul_of_nonneg_left hquad_le hC.le
  exact hfreq hev

/-- Joint intended-domain non-vacuity witness in dimension $d = 2$ at $\varepsilon = 1 / 2$:
simultaneously exhibits localization parameters $(\delta, \tau)$ satisfying
$0 < \delta < c_0 (1 - 1 / 2)$ and $0 < \tau < 1 - \frac{(1 / 2) c_0}{c_0 - \delta}$, a positive
node count $N \ge 1$ with nodes $\mathcal{P} \subseteq [0, 1]^2$ and nonnegative weights
$\mathcal{A}$ achieving $D_N^\Phi(\mathcal{P}, \mathcal{A}) \le \frac{1}{2} \mathrm{disc}_\Phi(0,
2)$, a nonzero function $f \in \mathcal{F}_2$, and exact discrepancy–integration duality
$e(Q_{\mathcal{P}, \mathcal{A}}; \mathcal{F}_2) = D_N^\Phi(\overline{\mathcal{P}}, \mathcal{A})$.
-/
theorem exists_intended_domain_witness_dim_two :
    ∃ (δ τ : ℝ) (N : ℕ) (P : Fin N → Fin 2 → ℝ) (a : Fin N → ℝ) (f : AnchoredSobolevOrlicz 2),
      0 < δ ∧
      δ < initialDiscrepancyConst * (1 - 1 / 2) ∧
      0 < τ ∧
      τ < 1 - (1 / 2) * initialDiscrepancyConst / (initialDiscrepancyConst - δ) ∧
      1 ≤ N ∧
      (∀ k, P k ∈ unitCube 2) ∧
      (∀ k, 0 ≤ a k) ∧
      luxemburgDiscrepancy P a ≤ (1 / 2) * initialDiscrepancy 2 ∧
      f ≠ 0 ∧
      worstCaseError P a = luxemburgDiscrepancy (reflectedPoints P) a := by
  have hc0_pos : 0 < initialDiscrepancyConst := initialDiscrepancyConst_pos
  set δ : ℝ := initialDiscrepancyConst * (1 - 1 / 2) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < initialDiscrepancyConst * (1 - 1 / 2) := by dsimp [δ]; linarith
  have hc0_sub_pos : 0 < initialDiscrepancyConst - δ := by dsimp [δ]; linarith
  have htau_ub_pos : 0 < 1 - (1 / 2) * initialDiscrepancyConst / (initialDiscrepancyConst - δ) := by
    rw [sub_pos, div_lt_one hc0_sub_pos]
    dsimp [δ]
    linarith
  set τ : ℝ := (1 - (1 / 2) * initialDiscrepancyConst / (initialDiscrepancyConst - δ)) / 2
  have hτ0 : 0 < τ := half_pos htau_ub_pos
  have hτ1 : τ < 1 - (1 / 2) * initialDiscrepancyConst / (initialDiscrepancyConst - δ) :=
    half_lt_self htau_ub_pos
  have hquarter_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have hquarter_lt_half : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨P, a, hP, ha, hdisc⟩ :=
    exists_admissible_rule_at_infoComplexityNonneg hquarter_pos hquarter_lt_half 2
  refine ⟨δ, τ, infoComplexityNonneg (1 / 4) 2, P, a, boxVolumeSobolev 2,
    hδ0, hδ1, hτ0, hτ1, one_le_infoComplexityNonneg hquarter_pos 2, hP, ha, hdisc,
    boxVolumeSobolev_ne_zero 2,
    worstCaseError_eq_luxemburgDiscrepancy_reflected (by omega) hP a⟩

end Papers.arxiv_2610_21717
