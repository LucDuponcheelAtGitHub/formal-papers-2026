module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Domb,
   "Why Self-Supervised Encoders Want to Be Normal", arXiv:2604.27743 (v2),
   https://arxiv.org/abs/2604.27743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Effective Dimension, Covering Numbers, and Scalar Gaussian Hellinger Bounds (`arXiv:2604.27743`)

Formalization of Appendix A (Proposition 4 and Example 4) of Yuval Domb,
*Why Self-Supervised Encoders Want to Be Normal* (`arXiv:2604.27743v2`), verified under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Covering numbers and effective dimension (Appendix A, Proposition 4)**:
  - `effectiveDim`: upper box-counting / Kolmogorov–Tikhomirov effective dimension built on
    Mathlib's canonical `Metric.coveringNumber`.
  - `coveringNumber_image_le`: covering-number contraction $N(L \delta, f(S)) \le N(\delta, S)$
    for any $L$-Lipschitz map $f$ on $S$.
  - `effectiveDim_image_le`, `effectiveDim_image_le_of_le`, and
    `effectiveDim_le_of_covering_bound`: geometric upper bound $d_{\mathrm{eff}}(f(S)) \le d_X$
    for Lipschitz images (Proposition 4).
- **Scalar Gaussian channel (Appendix A, Example 4)**:
  - `hellingerAffinity_gaussianReal_same_var`: exact Hellinger affinity
    $\exp(-(x_1 - x_2)^2 / (8\sigma^2))$ between equal-variance Gaussians
    $\mathcal{N}(x_1, \sigma^2)$ and $\mathcal{N}(x_2, \sigma^2)$ evaluated directly on
    `InformationTheory.hellingerAffinity` and `ProbabilityTheory.gaussianReal`.
  - `toReal_ehellingerSq_gaussianReal_same_var`: exact squared Hellinger distance
    $1 - \exp(-(x_1 - x_2)^2 / (8\sigma^2))$ via `InformationTheory.ehellingerSq`.
  - `toReal_ehellingerSq_gaussianReal_le` and `sqrt_ehellingerSq_gaussianReal_le`: squared
    Hellinger and Hellinger Lipschitz bounds with constant $L = 1 / (2\sqrt{2}\,\sigma)$.
  - `gaussianReal_injective_mean`: injectivity of the scalar Gaussian mean parameterization
    $x \mapsto \mathcal{N}(x, \sigma^2)$.

## Source correspondence

- `main.tex`:
  - Appendix A (`\label{app:eff_dim}`, `\eqref{eq:eff_dim_def}`,
    Example 4, lines 2387–2482).

## Formalization Notes

None in Appendix A.
-/

public section

namespace Papers.arxiv_2604_27743

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ENNReal

/-! ### Appendix A: Covering Numbers and Effective Dimension -/

/-- Kolmogorov–Tikhomirov effective dimension (upper box-counting dimension) of a subset $S$ of a
pseudo-metric space, built on Mathlib's canonical `Metric.coveringNumber`:
$\limsup_{\delta \to 0^+} \frac{\log N(\delta, S)}{\log(1 / \delta)}$ valued in `EReal`. -/
noncomputable def effectiveDim {α : Type*} [PseudoMetricSpace α] (S : Set α) : EReal :=
  Filter.limsup
    (fun δ : ℝ≥0 ↦
      if Metric.coveringNumber δ S = ⊤ then (⊤ : EReal)
      else ((Real.log ((Metric.coveringNumber δ S).toNat : ℝ) /
        Real.log (1 / (δ : ℝ)) : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional expansion of `effectiveDim`. -/
theorem effectiveDim_def {α : Type*} [PseudoMetricSpace α] (S : Set α) :
    effectiveDim S =
      Filter.limsup
        (fun δ : ℝ≥0 ↦
          if Metric.coveringNumber δ S = ⊤ then (⊤ : EReal)
          else ((Real.log ((Metric.coveringNumber δ S).toNat : ℝ) /
            Real.log (1 / (δ : ℝ)) : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) := by
  rfl

/-- Covering-number contraction under a Lipschitz map on $S$: if $f$ is $L$-Lipschitz on $S$, then
$N(L \delta, f(S)) \le N(\delta, S)$. -/
theorem coveringNumber_image_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {S : Set α} {L δ : ℝ≥0} (hf : LipschitzOnWith L f S) :
    Metric.coveringNumber (L * δ) (f '' S) ≤ Metric.coveringNumber δ S := by
  by_cases htop : Metric.coveringNumber δ S = ⊤
  · rw [htop]; exact le_top
  · rcases Metric.exists_set_encard_eq_coveringNumber htop with ⟨C, hCS, _, hCcov, hCcard⟩
    have hcov_img : Metric.IsCover (L * δ) (f '' S) (f '' C) := by
      rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hCcov ⊢
      rintro _ ⟨x, hxS, rfl⟩
      have hx := hCcov hxS
      rw [Set.mem_iUnion₂] at hx ⊢
      rcases hx with ⟨c, hcC, hxc⟩
      refine ⟨f c, Set.mem_image_of_mem f hcC, ?_⟩
      rw [Metric.mem_closedEBall] at hxc ⊢
      calc edist (f x) (f c)
          ≤ (L : ℝ≥0∞) * edist x c := hf hxS (hCS hcC)
        _ ≤ (L : ℝ≥0∞) * (δ : ℝ≥0∞) := by gcongr
        _ = ((L * δ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul L δ).symm
    calc Metric.coveringNumber (L * δ) (f '' S)
        ≤ (f '' C).encard := hcov_img.coveringNumber_le_encard (Set.image_mono hCS)
      _ ≤ C.encard := Set.encard_image_le f C
      _ = Metric.coveringNumber δ S := hCcard

/-- Helper: for a nonempty set $S$, `effectiveDim S` is nonnegative. -/
private theorem effectiveDim_nonneg_of_nonempty {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : S.Nonempty) :
    (0 : EReal) ≤ effectiveDim S := by
  rw [effectiveDim_def]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine Filter.Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from zero_lt_one)] with δ ⟨hδ_pos, hδ_lt⟩
  split_ifs with htop
  · exact le_top
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hcov_pos : 0 < Metric.coveringNumber δ S := Metric.coveringNumber_pos_iff.mpr hS
    have hnat_ge : 1 ≤ (Metric.coveringNumber δ S).toNat := by
      have hne0 : (Metric.coveringNumber δ S).toNat ≠ 0 := by
        intro h0
        have := ENat.toNat_eq_zero.mp h0
        rcases this with hzero | hinf
        · exact (ne_of_gt hcov_pos) hzero
        · exact htop hinf
      exact Nat.one_le_iff_ne_zero.mpr hne0
    have hreal_ge : (1 : ℝ) ≤ ((Metric.coveringNumber δ S).toNat : ℝ) := by exact_mod_cast hnat_ge
    have hδ_real_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ_pos
    have hδ_real_lt : (δ : ℝ) < 1 := NNReal.coe_lt_coe.mpr hδ_lt
    have hlog_den_pos : 0 < Real.log (1 / (δ : ℝ)) :=
      Real.log_pos ((one_lt_div hδ_real_pos).mpr hδ_real_lt)
    exact div_nonneg (Real.log_nonneg hreal_ge) (le_of_lt hlog_den_pos)

/-- Helper: `δ ↦ δ / L` sends `nhdsWithin 0 (Ioi 0)` into itself on `ℝ≥0` when `0 < L`. -/
private theorem tendsto_div_const_nhdsWithin_Ioi_nnreal {L : ℝ≥0} (hL : 0 < L) :
    Filter.Tendsto (fun δ : ℝ≥0 ↦ δ / L)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun δ : ℝ≥0 ↦ δ / L) := continuous_id.div_const L
    simpa [zero_div] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_pos hδ hL

/-- Helper: as $\delta \to 0^+$ in `ℝ≥0`, $\log(1 / \delta) \to +\infty$. -/
private theorem tendsto_log_one_div_atTop_nnreal :
    Filter.Tendsto (fun δ : ℝ≥0 ↦ Real.log (1 / (δ : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcoe : Filter.Tendsto (fun δ : ℝ≥0 ↦ (δ : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact NNReal.coe_pos.mpr hδ
  have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp (hinv.comp hcoe)

/-- Helper: the effective dimension of the empty set is $0$. -/
private theorem effectiveDim_empty {α : Type*} [PseudoMetricSpace α] :
    effectiveDim (∅ : Set α) = 0 := by
  rw [effectiveDim_def]
  have hzero :
      (fun δ : ℝ≥0 ↦
        if Metric.coveringNumber δ (∅ : Set α) = ⊤ then (⊤ : EReal)
        else ((Real.log ((Metric.coveringNumber δ (∅ : Set α)).toNat : ℝ) /
          Real.log (1 / (δ : ℝ)) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
    funext δ
    simp [Metric.coveringNumber_empty]
  rw [hzero, Filter.limsup_const]

/-- Geometric bound on effective dimension (Proposition 4): a Lipschitz
image cannot increase Kolmogorov–Tikhomirov effective dimension. -/
theorem effectiveDim_image_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {S : Set α} {L : ℝ≥0} (hL : 0 < L) (hf : LipschitzOnWith L f S) :
    effectiveDim (f '' S) ≤ effectiveDim S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [Set.image_empty, effectiveDim_empty, effectiveDim_empty]
  have hS_nonneg : (0 : EReal) ≤ effectiveDim S := effectiveDim_nonneg_of_nonempty hS
  induction h_val : effectiveDim S using EReal.rec with
  | top => exact le_top
  | bot =>
    exfalso
    rw [h_val] at hS_nonneg
    exact not_lt_of_ge hS_nonneg (EReal.bot_lt_coe 0)
  | coe r =>
    have h_eps : ∀ ε : ℝ, 0 < ε → effectiveDim (f '' S) ≤ ((r + ε : ℝ) : EReal) := by
      intro ε hε
      have hlt : effectiveDim S < ((r + ε / 2 : ℝ) : EReal) := by
        rw [h_val, EReal.coe_lt_coe_iff]
        linarith
      rw [effectiveDim_def] at hlt
      have hev_u := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      have hev_div := (tendsto_div_const_nhdsWithin_Ioi_nnreal hL).eventually hev_u
      have h_ratio_tendsto :
          Filter.Tendsto
            (fun δ : ℝ≥0 ↦ (r + ε / 2) * (1 + Real.log (L : ℝ) / Real.log (1 / (δ : ℝ))))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (r + ε / 2)) := by
        have hdiv0 :
            Filter.Tendsto (fun δ : ℝ≥0 ↦ Real.log (L : ℝ) / Real.log (1 / (δ : ℝ)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop_nnreal
        have hsum :
            Filter.Tendsto (fun δ : ℝ≥0 ↦ 1 + Real.log (L : ℝ) / Real.log (1 / (δ : ℝ)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
        simpa only [mul_one] using hsum.const_mul (r + ε / 2)
      have hev_bound :
          ∀ᶠ δ : ℝ≥0 in nhdsWithin 0 (Set.Ioi 0),
            (r + ε / 2) * (1 + Real.log (L : ℝ) / Real.log (1 / (δ : ℝ))) < r + ε :=
        h_ratio_tendsto.eventually (Iio_mem_nhds (by linarith))
      have hmin_pos : (0 : ℝ≥0) < min 1 L := lt_min zero_lt_one hL
      rw [effectiveDim_def]
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev_div, hev_bound, Ioo_mem_nhdsGT hmin_pos] with δ hδ_lt hδ_eps ⟨hδ0, hδm⟩
      have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδm (min_le_left _ _)
      have hδ_ltL : δ < L := lt_of_lt_of_le hδm (min_le_right _ _)
      have hδL_lt1 : δ / L < 1 := (div_lt_one hL).mpr hδ_ltL
      have hcov_ne_top : Metric.coveringNumber (δ / L) S ≠ ⊤ := by
        intro htop
        rw [ite_eq_left_iff.mpr fun h ↦ absurd htop h] at hδ_lt
        exact not_top_lt hδ_lt
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcov_ne_top, EReal.coe_lt_coe_iff] at hδ_lt
      have hcov_le : Metric.coveringNumber δ (f '' S) ≤ Metric.coveringNumber (δ / L) S := by
        have hmul : L * (δ / L) = δ := mul_div_cancel₀ δ (ne_of_gt hL)
        simpa [hmul] using coveringNumber_image_le (δ := δ / L) hf
      have himg_ne_top : Metric.coveringNumber δ (f '' S) ≠ ⊤ :=
        ne_top_of_le_ne_top hcov_ne_top hcov_le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h himg_ne_top, EReal.coe_le_coe_iff]
      have hnat_le :
          (Metric.coveringNumber δ (f '' S)).toNat ≤ (Metric.coveringNumber (δ / L) S).toNat :=
        ENat.toNat_le_toNat hcov_le hcov_ne_top
      have himg_pos : 0 < Metric.coveringNumber δ (f '' S) :=
        Metric.coveringNumber_pos_iff.mpr (hS.image f)
      have hnat_pos : 0 < (Metric.coveringNumber δ (f '' S)).toNat := by
        refine Nat.pos_of_ne_zero fun h0 ↦ ?_
        rcases ENat.toNat_eq_zero.mp h0 with hzero | hinf
        · exact (ne_of_gt himg_pos) hzero
        · exact himg_ne_top hinf
      have hreal_pos : (0 : ℝ) < ((Metric.coveringNumber δ (f '' S)).toNat : ℝ) := by
        exact_mod_cast hnat_pos
      have hreal_le :
          ((Metric.coveringNumber δ (f '' S)).toNat : ℝ) ≤
            ((Metric.coveringNumber (δ / L) S).toNat : ℝ) := by
        exact_mod_cast hnat_le
      have hδ_real_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ0
      have hL_real_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hlog_inv_pos : 0 < Real.log (1 / (δ : ℝ)) :=
        Real.log_pos ((one_lt_div hδ_real_pos).mpr (NNReal.coe_lt_coe.mpr hδ_lt1))
      have hlog_div_pos : 0 < Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) :=
        Real.log_pos ((one_lt_div (NNReal.coe_pos.mpr (div_pos hδ0 hL))).mpr
          (NNReal.coe_lt_coe.mpr hδL_lt1))
      have hlog_eq :
          Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) = Real.log (1 / (δ : ℝ)) + Real.log (L : ℝ) := by
        rw [NNReal.coe_div, one_div_div, div_eq_mul_inv, ← one_div,
          Real.log_mul (ne_of_gt hL_real_pos) (ne_of_gt (div_pos one_pos hδ_real_pos)), add_comm]
      have hratio_eq :
          Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) / Real.log (1 / (δ : ℝ)) =
            1 + Real.log (L : ℝ) / Real.log (1 / (δ : ℝ)) := by
        rw [hlog_eq, add_div, div_self (ne_of_gt hlog_inv_pos)]
      have hratio_pos : 0 < Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) / Real.log (1 / (δ : ℝ)) :=
        div_pos hlog_div_pos hlog_inv_pos
      calc Real.log ((Metric.coveringNumber δ (f '' S)).toNat : ℝ) / Real.log (1 / (δ : ℝ))
          ≤ Real.log ((Metric.coveringNumber (δ / L) S).toNat : ℝ) / Real.log (1 / (δ : ℝ)) :=
            div_le_div_of_nonneg_right (Real.log_le_log hreal_pos hreal_le) (le_of_lt hlog_inv_pos)
        _ = (Real.log ((Metric.coveringNumber (δ / L) S).toNat : ℝ) /
              Real.log (1 / ((δ / L : ℝ≥0) : ℝ))) *
              (Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) / Real.log (1 / (δ : ℝ))) := by
            field_simp [ne_of_gt hlog_div_pos, ne_of_gt hlog_inv_pos]
        _ ≤ (r + ε / 2) * (Real.log (1 / ((δ / L : ℝ≥0) : ℝ)) / Real.log (1 / (δ : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_of_lt hδ_lt) (le_of_lt hratio_pos)
        _ = (r + ε / 2) * (1 + Real.log (L : ℝ) / Real.log (1 / (δ : ℝ))) := by
            rw [hratio_eq]
        _ ≤ r + ε := le_of_lt hδ_eps
    induction h_img : effectiveDim (f '' S) using EReal.rec with
    | bot => exact bot_le
    | top =>
      exfalso
      have h1 := h_eps 1 one_pos
      rw [h_img, top_le_iff] at h1
      exact EReal.coe_ne_top (r + 1) h1
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      have hlt' : r < s := not_le.mp hlt
      have h2 := h_eps ((s - r) / 2) (by linarith)
      rw [h_img, EReal.coe_le_coe_iff] at h2
      linarith

/-- If `f` is $L$-Lipschitz on $S$ ($L > 0$) and $d_{\mathrm{eff}}(S) \le d_X$, then
$d_{\mathrm{eff}}(f(S)) \le d_X$. -/
theorem effectiveDim_image_le_of_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {S : Set α} {L : ℝ≥0} {d_X : ℝ} (hL : 0 < L)
    (hf : LipschitzOnWith L f S) (hd : effectiveDim S ≤ (d_X : EReal)) :
    effectiveDim (f '' S) ≤ (d_X : EReal) :=
  le_trans (effectiveDim_image_le hL hf) hd

/-- Upper bound on `effectiveDim S` from a polynomial covering-number growth bound
$N(\delta, S) \le C (1 / \delta)^{d_X}$ as $\delta \to 0^+$. -/
theorem effectiveDim_le_of_covering_bound {α : Type*} [PseudoMetricSpace α]
    {S : Set α} {C d_X : ℝ} (hC : 0 < C) (hd : 0 ≤ d_X)
    (hbound : ∀ᶠ δ : ℝ≥0 in nhdsWithin 0 (Set.Ioi 0),
      Metric.coveringNumber δ S ≠ ⊤ ∧
        ((Metric.coveringNumber δ S).toNat : ℝ) ≤ C * (1 / (δ : ℝ)) ^ d_X) :
    effectiveDim S ≤ (d_X : EReal) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [effectiveDim_empty, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact hd
  have h_eps : ∀ ε : ℝ, 0 < ε → effectiveDim S ≤ ((d_X + ε : ℝ) : EReal) := by
    intro ε hε
    have hdiv0 :
        Filter.Tendsto (fun δ : ℝ≥0 ↦ Real.log C / Real.log (1 / (δ : ℝ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop_nnreal
    have hev_log :
        ∀ᶠ δ : ℝ≥0 in nhdsWithin 0 (Set.Ioi 0),
          Real.log C / Real.log (1 / (δ : ℝ)) < ε :=
      hdiv0.eventually (Iio_mem_nhds hε)
    rw [effectiveDim_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hbound, hev_log, Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from zero_lt_one)] with
      δ ⟨hne_top, hNC⟩ hlogC ⟨hδ0, hδ1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_top, EReal.coe_le_coe_iff]
    have hcov_pos : 0 < Metric.coveringNumber δ S := Metric.coveringNumber_pos_iff.mpr hS
    have hnat_pos : 0 < (Metric.coveringNumber δ S).toNat := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      rcases ENat.toNat_eq_zero.mp h0 with hzero | hinf
      · exact (ne_of_gt hcov_pos) hzero
      · exact hne_top hinf
    have hreal_pos : (0 : ℝ) < ((Metric.coveringNumber δ S).toNat : ℝ) := by
      exact_mod_cast hnat_pos
    have hδ_real_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ0
    have hinv_pos : 0 < 1 / (δ : ℝ) := div_pos one_pos hδ_real_pos
    have hlog_inv_pos : 0 < Real.log (1 / (δ : ℝ)) :=
      Real.log_pos ((one_lt_div hδ_real_pos).mpr (NNReal.coe_lt_coe.mpr hδ1))
    have hlog_le :
        Real.log ((Metric.coveringNumber δ S).toNat : ℝ) ≤
          Real.log C + d_X * Real.log (1 / (δ : ℝ)) := by
      calc Real.log ((Metric.coveringNumber δ S).toNat : ℝ)
          ≤ Real.log (C * (1 / (δ : ℝ)) ^ d_X) := Real.log_le_log hreal_pos hNC
        _ = Real.log C + Real.log ((1 / (δ : ℝ)) ^ d_X) :=
            Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hinv_pos d_X))
        _ = Real.log C + d_X * Real.log (1 / (δ : ℝ)) := by
            rw [Real.log_rpow hinv_pos]
    calc Real.log ((Metric.coveringNumber δ S).toNat : ℝ) / Real.log (1 / (δ : ℝ))
        ≤ (Real.log C + d_X * Real.log (1 / (δ : ℝ))) / Real.log (1 / (δ : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le (le_of_lt hlog_inv_pos)
      _ = Real.log C / Real.log (1 / (δ : ℝ)) + d_X := by
          rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlog_inv_pos)]
      _ ≤ d_X + ε := by linarith
  induction h_val : effectiveDim S using EReal.rec with
  | bot => exact bot_le
  | top =>
    exfalso
    have h1 := h_eps 1 one_pos
    rw [h_val, top_le_iff] at h1
    exact EReal.coe_ne_top (d_X + 1) h1
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    have hlt' : d_X < r := not_le.mp hlt
    have h2 := h_eps ((r - d_X) / 2) (by linarith)
    rw [h_val, EReal.coe_le_coe_iff] at h2
    linarith

/-! ### Appendix A, Example 4: Scalar Gaussian Channel Hellinger Bounds -/

/-- Exact Hellinger affinity between two equal-variance scalar Gaussian distributions
$\mathcal{N}(x_1, \sigma^2)$ and $\mathcal{N}(x_2, \sigma^2)$ ($\sigma > 0$), computed directly
from `InformationTheory.hellingerAffinity` on `ProbabilityTheory.gaussianReal`. -/
theorem hellingerAffinity_gaussianReal_same_var (x₁ x₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    hellingerAffinity
        (gaussianReal x₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal x₂ ⟨σ ^ 2, sq_nonneg σ⟩) =
      Real.exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    have : σ ^ 2 = 0 := this
    exact (ne_of_gt hσ) (sq_eq_zero_iff.mp this)
  have h1 : gaussianReal x₁ v ≪ volume := gaussianReal_absolutelyContinuous x₁ hv
  have h2 : gaussianReal x₂ v ≪ volume := gaussianReal_absolutelyContinuous x₂ hv
  rw [hellingerAffinity_eq_integral_of_ac h1 h2]
  have hae :
      (fun y : ℝ ↦
        √(((gaussianReal x₁ v).rnDeriv volume y).toReal *
          ((gaussianReal x₂ v).rnDeriv volume y).toReal)) =ᵐ[volume]
      (fun y : ℝ ↦
        Real.exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2)) * gaussianPDFReal ((x₁ + x₂) / 2) v y) := by
    filter_upwards [rnDeriv_gaussianReal x₁ v, rnDeriv_gaussianReal x₂ v] with y hy1 hy2
    rw [hy1, hy2, toReal_gaussianPDF, toReal_gaussianPDF]
    rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianPDFReal_def]
    have hcoeff_nonneg : 0 ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    have hsq_alg :
        (-(y - x₁) ^ 2 / (2 * (v : ℝ)) + -(y - x₂) ^ 2 / (2 * (v : ℝ))) / 2 =
          -(x₁ - x₂) ^ 2 / (8 * σ ^ 2) + -(y - (x₁ + x₂) / 2) ^ 2 / (2 * (v : ℝ)) := by
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_coe]
      field_simp [ne_of_gt hσ]
      ring
    calc √(((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(y - x₁) ^ 2 / (2 * (v : ℝ)))) *
            ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(y - x₂) ^ 2 / (2 * (v : ℝ)))))
        = √(((√(2 * Real.pi * (v : ℝ)))⁻¹) ^ 2 *
            (Real.exp (-(y - x₁) ^ 2 / (2 * (v : ℝ)) + -(y - x₂) ^ 2 / (2 * (v : ℝ))))) := by
          congr 1
          rw [Real.exp_add]
          ring
      _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            √(Real.exp (-(y - x₁) ^ 2 / (2 * (v : ℝ)) + -(y - x₂) ^ 2 / (2 * (v : ℝ)))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nonneg]
      _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp ((-(y - x₁) ^ 2 / (2 * (v : ℝ)) + -(y - x₂) ^ 2 / (2 * (v : ℝ))) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul, mul_one_div]
      _ = (√(2 * Real.pi * (v : ℝ)))⁻¹ *
            (Real.exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2)) *
              Real.exp (-(y - (x₁ + x₂) / 2) ^ 2 / (2 * (v : ℝ)))) := by
          rw [hsq_alg, Real.exp_add]
      _ = Real.exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2)) *
            ((√(2 * Real.pi * (v : ℝ)))⁻¹ *
              Real.exp (-(y - (x₁ + x₂) / 2) ^ 2 / (2 * (v : ℝ)))) := by
          ring
  rw [integral_congr_ae hae, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Exact squared Hellinger distance $d_H^2(\mathcal{N}(x_1, \sigma^2), \mathcal{N}(x_2, \sigma^2))
= 1 - \exp(-(x_1 - x_2)^2 / (8\sigma^2))$ computed from `InformationTheory.ehellingerSq`. -/
theorem toReal_ehellingerSq_gaussianReal_same_var (x₁ x₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (ehellingerSq
        (gaussianReal x₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal x₂ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal =
      1 - Real.exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure (gaussianReal x₁ v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal x₁ v
  have : IsProbabilityMeasure (gaussianReal x₂ v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal x₂ v
  have htwo := two_mul_ehellingerSq_eq_ofReal_hellingerSq
    (μ := gaussianReal x₁ v) (ν := gaussianReal x₂ v)
  have hsq :
      hellingerSq (gaussianReal x₁ v) (gaussianReal x₂ v) =
        2 * (1 - hellingerAffinity (gaussianReal x₁ v) (gaussianReal x₂ v)) :=
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity (gaussianReal x₁ v) (gaussianReal x₂ v)
  have hnonneg :
      0 ≤ 1 - hellingerAffinity (gaussianReal x₁ v) (gaussianReal x₂ v) :=
    sub_nonneg.mpr (hellingerAffinity_le_one (gaussianReal x₁ v) (gaussianReal x₂ v))
  have hofReal :
      ENNReal.ofReal (hellingerSq (gaussianReal x₁ v) (gaussianReal x₂ v)) =
        2 * ENNReal.ofReal (1 - hellingerAffinity (gaussianReal x₁ v) (gaussianReal x₂ v)) := by
    rw [hsq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have heq :
      ehellingerSq (gaussianReal x₁ v) (gaussianReal x₂ v) =
        ENNReal.ofReal (1 - hellingerAffinity (gaussianReal x₁ v) (gaussianReal x₂ v)) := by
    rw [hofReal] at htwo
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp htwo
  rw [heq, ENNReal.toReal_ofReal hnonneg, hellingerAffinity_gaussianReal_same_var x₁ x₂ hσ]

/-- Upper bound $d_H^2(\mathcal{N}(x_1, \sigma^2), \mathcal{N}(x_2, \sigma^2)) \le
(x_1 - x_2)^2 / (8\sigma^2)$ for the scalar Gaussian channel ($\sigma > 0$). -/
theorem toReal_ehellingerSq_gaussianReal_le (x₁ x₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (ehellingerSq
        (gaussianReal x₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal x₂ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal ≤
      (x₁ - x₂) ^ 2 / (8 * σ ^ 2) := by
  rw [toReal_ehellingerSq_gaussianReal_same_var x₁ x₂ hσ]
  have hexp := Real.add_one_le_exp (-(x₁ - x₂) ^ 2 / (8 * σ ^ 2))
  have hneg : -(x₁ - x₂) ^ 2 / (8 * σ ^ 2) = -((x₁ - x₂) ^ 2 / (8 * σ ^ 2)) :=
    neg_div (8 * σ ^ 2) ((x₁ - x₂) ^ 2)
  linarith

/-- Hellinger Lipschitz bound $d_H(\mathcal{N}(x_1, \sigma^2), \mathcal{N}(x_2, \sigma^2)) \le
|x_1 - x_2| / (2\sqrt{2}\,\sigma)$ for the scalar Gaussian channel ($\sigma > 0$). -/
theorem sqrt_ehellingerSq_gaussianReal_le (x₁ x₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (ehellingerSq
        (gaussianReal x₁ ⟨σ ^ 2, sq_nonneg σ⟩)
        (gaussianReal x₂ ⟨σ ^ 2, sq_nonneg σ⟩)).toReal ≤
      |x₁ - x₂| / (2 * Real.sqrt 2 * σ) := by
  have hden_pos : 0 < 2 * Real.sqrt 2 * σ := by positivity
  have h_rhs :
      |x₁ - x₂| / (2 * Real.sqrt 2 * σ) = Real.sqrt ((x₁ - x₂) ^ 2 / (8 * σ ^ 2)) := by
    have h_nonneg : 0 ≤ |x₁ - x₂| / (2 * Real.sqrt 2 * σ) :=
      div_nonneg (abs_nonneg _) hden_pos.le
    rw [← Real.sqrt_sq h_nonneg]
    congr 1
    rw [div_pow, sq_abs]
    congr 1
    calc (2 * Real.sqrt 2 * σ) ^ 2
        = 4 * (Real.sqrt 2 ^ 2) * σ ^ 2 := by ring
      _ = 8 * σ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
  rw [h_rhs]
  exact Real.sqrt_le_sqrt (toReal_ehellingerSq_gaussianReal_le x₁ x₂ hσ)

/-- Injectivity of the mean parameterization $x \mapsto \mathcal{N}(x, \sigma^2)$ of the scalar
Gaussian predictive manifold $\mathcal{M}$. -/
theorem gaussianReal_injective_mean (σ : ℝ) :
    Function.Injective (fun x : ℝ ↦ gaussianReal x ⟨σ ^ 2, sq_nonneg σ⟩) := by
  intro x₁ x₂ h
  exact (gaussianReal_ext_iff.mp h).1

end Papers.arxiv_2604_27743
