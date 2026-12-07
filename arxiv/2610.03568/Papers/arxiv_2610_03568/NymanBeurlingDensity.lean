module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.NumberTheory.LSeries.Dirichlet
import Papers.arxiv_2610_03568.DirichletApproxInvZeta
import Papers.arxiv_2610_03568.NymanBeurlingKernels
import Papers.arxiv_2610_03568.NymanBeurlingMellin
import Papers.arxiv_2610_03568.ZetaGrowthUnderRH
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

/-!
# Nyman–Beurling–Báez-Duarte Density Theorem under the Riemann Hypothesis

This module formalizes the forward density theorem (Section 1, Equation (A) of Juan Manzur and
Waleed Noor, *"A Hardy-space operator acting on $\zeta$-zeros"*, `arXiv:2610.03568v1`): assuming
`RiemannHypothesis`, the Nyman–Beurling subspace
$\mathcal{N} = \mathrm{span}\{h_k : k \ge 2\}$ (`PaperLib.HardySpace.noorSpan`) is dense in
$H^2(\mathbb{D})$ (`noorSpan_closure_eq_top_of_riemannHypothesis`), yielding the full equivalence
`riemannHypothesis_iff_noorSpan_closure_eq_top` together with
`PaperLib.HardySpace.riemannHypothesis_of_noorSpan_topologicalClosure_eq_top`.

The proof proceeds via:
1. `exists_dirichlet_approx_invZeta` (`DirichletApproxInvZeta`): smoothed Dirichlet polynomial
   approximation to $1/\zeta(s)$ on $\mathrm{Re}\,s = 1/2 + \delta$ ($0 < \delta < 1/4$);
2. Mellin–Plancherel duality and dominated convergence as $\delta \to 0^+$ via
   `exists_norm_riemannZeta_div_shift_le_of_riemannHypothesis` and
   `RiemannHypothesis.exists_norm_riemannZeta_le_of_half_lt_re`, showing every orthogonal vector
   $g \in \overline{\mathcal{N}}^\perp$ is orthogonal to $e_{m+1}$ ($m \ge 0$) and to $h_2$,
   hence $g = 0$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2610_03568

private lemma mellin_indicator_Ioc_inv_nat {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ))) (fun _ ↦ (k : ℂ))) s =
      ((k : ℂ) * ((k : ℂ) ^ (-s) - (k : ℂ) ^ (-1 : ℂ)) + 1) / s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1k_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
  have h1k_ne : ((1 / (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1k_pos.ne'
  rw [mellin, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have heq : Set.indicator (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
        Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ))) (fun _ ↦ (k : ℂ)) t) =
      Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ))) (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) ^ (s - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (1 / (k : ℝ))
    · rw [Set.indicator_of_mem ht.1, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem ht]
      by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht, smul_zero]
      · rw [Set.indicator_of_notMem ht0]
  have hinv_cpow : ((1 / (k : ℝ) : ℝ) : ℂ) ^ s = (k : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero h1k_ne, Complex.cpow_def_of_ne_zero hk_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log h1k_pos.le, ← Complex.ofReal_log hk_pos.le,
      one_div, Real.log_inv, Complex.ofReal_neg]
    congr 1; ring
  have hk_inv : (k : ℂ) * (k : ℂ) ^ (-1 : ℂ) = 1 := by
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ hk_ne]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.integral_const_mul,
    ← intervalIntegral.integral_of_le h1k_pos.le,
    integral_cpow (Or.inl (by simp; linarith : -1 < (s - 1).re)),
    show s - 1 + 1 = s by ring, Complex.ofReal_zero, Complex.zero_cpow hs_ne, sub_zero,
    hinv_cpow, ← mul_div_assoc]
  congr 1
  rw [mul_sub, hk_inv, sub_add_cancel]

private lemma mellin_indicator_Ioc_stepBasis_succ (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (stepBasisFn (m + 1))) s =
      (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-1 : ℂ)) -
        ((m + 2 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) ^ (-s) - ((m + 2 : ℕ) : ℂ) ^ (-1 : ℂ))) / s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hm1_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) (by positivity)
  have hm2_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) (by positivity)
  rw [mellin, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have hsplit : Set.indicator (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • Set.indicator (Set.Ioc (0 : ℝ) 1) (stepBasisFn (m + 1)) t) =
      fun t : ℝ ↦
        Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) •
          Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ)))
            (fun _ ↦ ((m + 1 : ℕ) : ℂ)) u) t -
        Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) •
          Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ)))
            (fun _ ↦ ((m + 2 : ℕ) : ℂ)) u) t := by
    ext t
    by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht0, Set.indicator_of_mem ht0]
      by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem ht1, stepBasisFn_succ_apply, smul_eq_mul]
        by_cases hta : t ∈ Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ))
        · by_cases htb : t ∈ Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ))
          · simp only [Set.indicator_of_mem hta, Set.indicator_of_mem htb]; ring
          · simp only [Set.indicator_of_mem hta, Set.indicator_of_notMem htb, mul_zero, sub_zero]
        · by_cases htb : t ∈ Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ))
          · simp only [Set.indicator_of_notMem hta, Set.indicator_of_mem htb, mul_zero, zero_sub]
            ring
          · simp only [Set.indicator_of_notMem hta, Set.indicator_of_notMem htb, mul_zero, sub_self]
      · have hta : t ∉ Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ)) :=
          fun h ↦ ht1 ⟨h.1, h.2.trans hm1_le⟩
        have htb : t ∉ Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ)) :=
          fun h ↦ ht1 ⟨h.1, h.2.trans hm2_le⟩
        rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem hta,
          Set.indicator_of_notMem htb, smul_zero, sub_self]
    · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht0,
        Set.indicator_of_notMem ht0, sub_self]
  have hint_inv : ∀ k : ℕ, 1 ≤ k → Integrable (Set.indicator (Set.Ioi (0 : ℝ))
      (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) •
        Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ))) (fun _ ↦ (k : ℂ)) u)) volume := by
    intro k hk
    have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk)
    have heq : Set.indicator (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) •
        Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ))) (fun _ ↦ (k : ℂ)) u) =
        Set.indicator (Set.Ioc (0 : ℝ) (1 / (k : ℝ)))
          (fun u : ℝ ↦ (k : ℂ) * (u : ℂ) ^ (s - 1)) := by
      ext u
      by_cases hu : u ∈ Set.Ioc (0 : ℝ) (1 / (k : ℝ))
      · rw [Set.indicator_of_mem hu.1, Set.indicator_of_mem hu, Set.indicator_of_mem hu,
          smul_eq_mul, mul_comm]
      · rw [Set.indicator_of_notMem hu]
        by_cases hu0 : u ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu0, Set.indicator_of_notMem hu, smul_zero]
        · rw [Set.indicator_of_notMem hu0]
    rw [heq]
    exact ((intervalIntegral.intervalIntegrable_cpow'
      (by simp; linarith : -1 < (s - 1).re)).const_mul (k : ℂ)).1.integrable_indicator
      measurableSet_Ioc
  rw [hsplit, integral_sub (hint_inv (m + 1) (by omega)) (hint_inv (m + 2) (by omega)),
    MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_indicator measurableSet_Ioi, ← mellin, ← mellin,
    mellin_indicator_Ioc_inv_nat (by omega) hs, mellin_indicator_Ioc_inv_nat (by omega) hs]
  field_simp [hs_ne]; ring

private lemma ae_riemannZeta_critical_ne_zero (hRH : RiemannHypothesis) :
    ∀ᵐ y : ℝ ∂mellinVerticalMeasure, riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := by
  rw [MeasureTheory.ae_mellinVerticalMeasure_iff]
  let line : ℝ → ℂ := fun y ↦ ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  let S : Set ℝ := {y : ℝ | TauCeti.LFunctions.zetaEntireCompletion (line y) = 0}
  have hsub : {y : ℝ | riemannZeta (line y) = 0} ⊆ S := by
    intro y hy
    simp only [S, Set.mem_ofPred_eq] at hy ⊢
    have hline_ne1 : line y ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [line] at this
    have heven : ∀ n : ℕ, line y ≠ -(2 * n) := fun n h ↦ by
      have := congrArg Complex.re h; simp [line] at this; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta heven hline_ne1, hy, mul_zero]
  have hcount : S.Countable := by
    have han : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ := fun z _ ↦
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
    have hnot_zero : TauCeti.LFunctions.zetaEntireCompletion 2 ≠ 0 := by
      have heven2 : ∀ n : ℕ, (2 : ℂ) ≠ -(2 * n) := fun n h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg (α := ℝ) n)]
      rw [Complex.zetaEntireCompletion_eq_mul_riemannZeta heven2 (by norm_num)]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) ?_)
        (riemannZeta_ne_zero_of_half_lt_re hRH (by norm_num) (by norm_num))
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have hisol : ∀ y₀ : S, ∃ r : ℝ, 0 < r ∧ ∀ w ∈ S, dist w (y₀ : ℝ) < r → w = y₀ := by
      rintro ⟨y₀, _⟩
      by_contra hall; push Not at hall
      have hcont : ContinuousAt line y₀ := by fun_prop
      have hinj : Function.Injective line := fun a b h ↦ by
        have := congrArg Complex.im h; simpa [line] using this
      have hfreq : ∃ᶠ z in 𝓝[≠] (line y₀), TauCeti.LFunctions.zetaEntireCompletion z = 0 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hV)
        obtain ⟨w, hwS, hdist, hne⟩ := hall r hr
        exact ⟨line w, hVU ⟨hr_sub hdist, hinj.ne hne⟩, hwS⟩
      have heq0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ (line y₀)) hfreq
      exact hnot_zero (heq0 (Set.mem_univ (2 : ℂ)))
    choose r hr_pos hr_isol using hisol
    choose q hq_lo hq_hi using fun y : S ↦ exists_rat_btwn (lt_add_of_pos_right (y : ℝ) (hr_pos y))
    refine Function.Injective.countable (f := q) fun y₁ y₂ hq_eq ↦ ?_
    have hlt1 : (y₁ : ℝ) < (y₂ : ℝ) + r y₂ := (hq_lo y₁).trans (hq_eq ▸ hq_hi y₂)
    have hlt2 : (y₂ : ℝ) < (y₁ : ℝ) + r y₁ := (hq_lo y₂).trans (hq_eq.symm ▸ hq_hi y₁)
    by_cases hle : r y₁ ≤ r y₂
    · exact Subtype.ext
        (hr_isol y₂ y₁.1 y₁.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    · exact Subtype.ext
        ((hr_isol y₁ y₂.1 y₂.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).symm)
  exact measure_mono_null (fun y hy ↦ hsub (not_not.mp hy)) (hcount.measure_zero volume)

/-- Forward Nyman–Beurling–Báez-Duarte density theorem: if `RiemannHypothesis` holds, then the
closed Nyman–Beurling subspace $\overline{\mathcal{N}}$ is all of $H^2(\mathbb{D})$. -/
theorem noorSpan_closure_eq_top_of_riemannHypothesis (hRH : RiemannHypothesis) :
    PaperLib.HardySpace.noorSpan.topologicalClosure = ⊤ := by
  have horth_bot : ∀ g ∈ PaperLib.HardySpace.noorSpan.topologicalClosureᗮ, g = 0 := by
    intro g hg
    have hg_sub : g ∈ PaperLib.HardySpace.noorSpanᗮ := by
      intro x hx
      exact hg x (Submodule.le_topologicalClosure PaperLib.HardySpace.noorSpan hx)
    let u_g : UnitL2 := hardyToUnitL2ₗᵢ g
    let Φ := MeasureTheory.mellinPlancherelₗᵢ ℂ (1 / 2)
    let V : Lp ℂ 2 mellinVerticalMeasure := Φ (embedUnitL2 u_g)
    let s_y : ℝ → ℂ := fun y ↦ ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
    let Z : ℝ → ℂ := fun y ↦ riemannZeta (s_y y) / s_y y
    let p : ℕ → ℝ → ℂ := fun k y ↦ (k : ℂ) ^ (-s_y y) - (k : ℂ) ^ (-1 : ℂ)
    have hs_ne : ∀ y : ℝ, s_y y ≠ 0 := fun y h ↦ by
      have := congrArg Complex.re h; simp [s_y] at this
    have hs_ne1 : ∀ y : ℝ, s_y y ≠ 1 := fun y h ↦ by
      have := congrArg Complex.re h; simp [s_y] at this
    have hnb_orth : ∀ k : ℕ, 2 ≤ k →
        ∫ y : ℝ, starRingEnd ℂ (-Z y * p k y) *
          (V : ℝ → ℂ) y ∂mellinVerticalMeasure = 0 := by
      intro k hk
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have horth_g : ⟪(k : ℂ) • nbElem k, u_g⟫_ℂ = 0 := by
        rw [inner_nbElem_hardyToUnitL2ₗᵢ hk g, ← inner_conj_symm,
          (Submodule.mem_orthogonal' _ _).mp hg_sub _
            (PaperLib.HardySpace.noorLog_mem_noorSpan (by omega : 1 ≤ k)),
          map_zero]
      have horth_nb : ⟪nbElem k, u_g⟫_ℂ = 0 := by
        rw [inner_smul_left] at horth_g
        exact (mul_eq_zero.mp horth_g).resolve_left (star_ne_zero.mpr hk_ne)
      let fn_k : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (nbFn k)
      obtain ⟨hmem_k, hemb_k⟩ := embedUnitL2_nbElem_eq k
      have hconv_k : MellinConvergent fn_k ((1 / 2 : ℝ) : ℂ) :=
        mellinConvergent_indicator_Ioc_nbFn k
      have hinner_V : ⟪Φ (hmem_k.toLp fn_k), V⟫_ℂ = 0 := by
        rw [← hemb_k, inner_mellinPlancherelₗᵢ, inner_embedUnitL2, horth_nb]
      rw [L2.inner_def] at hinner_V
      refine (integral_congr_ae ?_).symm.trans hinner_V
      filter_upwards [coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hconv_k hmem_k]
        with y hy
      rw [hy, RCLike.inner_apply, mul_comm,
        mellin_indicator_Ioc_nbFn hk (by simp [s_y]) (hs_ne1 y)]
    have hpk_bd : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, ‖p k y‖ ≤ 2 := fun k hk y ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h1 : ‖(k : ℂ) ^ (-s_y y)‖ ≤ 1 := by
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hk) (by simp [s_y])
      have h2 : ‖(k : ℂ) ^ (-1 : ℂ)‖ ≤ 1 := by
        rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)
      exact (norm_sub_le _ _).trans (by linarith)
    have hZ_meas : Measurable Z := by
      have hs_diff : Differentiable ℝ s_y :=
        (Complex.ofRealCLM.differentiable.smul_const I).const_add _
      have hz_diff : Differentiable ℝ fun y : ℝ ↦ riemannZeta (s_y y) := fun y ↦
        ((differentiableAt_riemannZeta (hs_ne1 y)).restrictScalars ℝ).comp y (hs_diff y)
      exact hz_diff.continuous.measurable.div (by fun_prop)
    have hZ_mem : MemLp Z 2 mellinVerticalMeasure := memLp_zetaDivId
    let W : ℝ → ℂ := fun y ↦ starRingEnd ℂ (-Z y) * (V : ℝ → ℂ) y
    have hW_int : Integrable W mellinVerticalMeasure :=
      (hZ_mem.neg.star).integrable_mul (Lp.memLp V)
    have hs_pos : ∀ y : ℝ, (1 / 2 : ℝ) ≤ ‖s_y y‖ := fun y ↦ by
      simpa [s_y] using Complex.abs_re_le_norm (s_y y)
    have hnorm_s : ∀ y : ℝ, |y| + 6 ≤ 13 * ‖s_y y‖ := fun y ↦ by
      have him : |y| ≤ ‖s_y y‖ := by simpa [s_y] using Complex.abs_im_le_norm (s_y y)
      linarith [hs_pos y]
    obtain ⟨C_rat, hC_rat, hrat_bd⟩ :=
      exists_norm_riemannZeta_div_shift_le_of_riemannHypothesis hRH
    obtain ⟨C_tail, hC_tail, hζ_tail⟩ :=
      RiemannHypothesis.exists_norm_riemannZeta_le_of_half_lt_re hRH
        (by norm_num : (1 / 2 : ℝ) < 5 / 8) (by norm_num : (0 : ℝ) < 1 / 16)
    have hmid_cont : ContinuousOn
        (fun y : ℝ ↦ riemannZeta (((1 / 2 + 1 / 8 : ℝ) : ℂ) + (y : ℂ) * I))
        (Set.Icc (-2 : ℝ) 2) := by
      intro y _
      have hne1 : ((1 / 2 + 1 / 8 : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h
        simp at this
        norm_num at this
      have hline_diff :
          Differentiable ℝ fun u : ℝ ↦ ((1 / 2 + 1 / 8 : ℝ) : ℂ) + (u : ℂ) * I :=
        (Complex.ofRealCLM.differentiable.smul_const I).const_add _
      exact (((differentiableAt_riemannZeta hne1).restrictScalars ℝ).comp y
        (hline_diff y)).continuousAt.continuousWithinAt
    obtain ⟨C_mid, hC_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn hmid_cont
    let C_ζ : ℝ := max 1 (max C_mid C_tail)
    have hC_ζ : 0 < C_ζ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hζ_crit : ∀ y : ℝ, ‖riemannZeta (s_y y)‖ ≤ (C_rat * C_ζ) * (|y| + 6) ^ (1 / 8 : ℝ) := by
      intro y
      let z₁ : ℂ := ((1 / 2 + 1 / 8 : ℝ) : ℂ) + (y : ℂ) * I
      have hz₁_ne : riemannZeta z₁ ≠ 0 :=
        riemannZeta_ne_zero_of_half_lt_re hRH (by simp [z₁])
          (fun h ↦ by have := congrArg Complex.re h; simp [z₁] at this; norm_num at this)
      have h1 := hrat_bd (by norm_num : (0 : ℝ) < 1 / 8) le_rfl y
      have h2 : ‖riemannZeta z₁‖ ≤ C_ζ * (|y| + 6) ^ (1 / 16 : ℝ) := by
        by_cases hy2 : |y| ≤ 2
        · have hy_mem : y ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hy2
          have hpow1 : (1 : ℝ) ≤ (|y| + 6) ^ (1 / 16 : ℝ) :=
            Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
          calc ‖riemannZeta z₁‖ ≤ C_mid := hC_mid y hy_mem
            _ ≤ C_ζ := le_max_of_le_right (le_max_left _ _)
            _ ≤ C_ζ * (|y| + 6) ^ (1 / 16 : ℝ) :=
              le_mul_of_one_le_right hC_ζ.le hpow1
        · push Not at hy2
          have hz₁_re : 5 / 8 ≤ z₁.re := by
            rw [show z₁.re = 1 / 2 + 1 / 8 by simp [z₁]]
            norm_num
          have hz₁_im : 2 ≤ |z₁.im| := by
            rw [show z₁.im = y by simp [z₁]]
            exact hy2.le
          have htail := hζ_tail z₁ hz₁_re hz₁_im
          have him1 : |z₁.im| = |y| := by simp [z₁]
          rw [him1] at htail
          have hpow_le : |y| ^ (1 / 16 : ℝ) ≤ (|y| + 6) ^ (1 / 16 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg y) (by linarith) (by norm_num)
          have hC_le : C_tail ≤ C_ζ := le_max_of_le_right (le_max_right _ _)
          calc ‖riemannZeta z₁‖ ≤ C_tail * |y| ^ (1 / 16 : ℝ) := htail
            _ ≤ C_ζ * (|y| + 6) ^ (1 / 16 : ℝ) :=
              mul_le_mul hC_le hpow_le (Real.rpow_nonneg (abs_nonneg y) _) hC_ζ.le
      have h2_pow : (|y| + 2) ^ (1 / 16 : ℝ) ≤ (|y| + 6) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (by linarith [abs_nonneg y]) (by linarith) (by norm_num)
      have hdiv_eq : riemannZeta (s_y y) =
          (riemannZeta (s_y y) / riemannZeta z₁) * riemannZeta z₁ :=
        (div_mul_cancel₀ _ hz₁_ne).symm
      rw [hdiv_eq, norm_mul]
      calc ‖riemannZeta (s_y y) / riemannZeta z₁‖ * ‖riemannZeta z₁‖
          ≤ (C_rat * (|y| + 6) ^ (1 / 16 : ℝ)) * (C_ζ * (|y| + 6) ^ (1 / 16 : ℝ)) :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2_pow (by positivity))) h2
              (norm_nonneg _) (by positivity)
        _ = (C_rat * C_ζ) * ((|y| + 6) ^ (1 / 16 : ℝ) * (|y| + 6) ^ (1 / 16 : ℝ)) := by ring
        _ = (C_rat * C_ζ) * (|y| + 6) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add (by linarith [abs_nonneg y])]; norm_num
    have hZ_weight_mem : MemLp (fun y : ℝ ↦ (|y| + 6) ^ (1 / 16 : ℝ) * ‖Z y‖)
        2 mellinVerticalMeasure := by
      rw [MeasureTheory.memLp_two_mellinVerticalMeasure_iff]
      let C_w : ℝ := 13 * (C_rat * C_ζ)
      have hdom_mem : MemLp (fun y : ℝ ↦ C_w * (|y| + 6) ^ (-13 / 16 : ℝ)) 2 volume := by
        have hcont : Continuous fun y : ℝ ↦ C_w * (|y| + 6) ^ (-13 / 16 : ℝ) :=
          continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun y ↦
            Or.inl (by positivity : |y| + 6 ≠ 0))
        refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
        have hint_sq : Integrable
            (fun y : ℝ ↦ C_w ^ 2 * 37 ^ (13 / 16 : ℝ) * (1 + y ^ 2) ^ (-13 / 16 : ℝ)) volume := by
          simpa only [neg_div] using
            (TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 / 2 : ℝ) < 13 / 16)).const_mul
              (C_w ^ 2 * 37 ^ (13 / 16 : ℝ))
        refine hint_sq.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        have hy_sq : 1 + y ^ 2 ≤ 37 * (|y| + 6) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
        have hrpow_le : ((|y| + 6) ^ (-13 / 16 : ℝ)) ^ 2 ≤
            37 ^ (13 / 16 : ℝ) * (1 + y ^ 2) ^ (-13 / 16 : ℝ) := by
          have h1 : (37 * (|y| + 6) ^ 2) ^ (-13 / 16 : ℝ) ≤ (1 + y ^ 2) ^ (-13 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hy_sq (by norm_num)
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _)] at h1
          have heq2 : ((|y| + 6) ^ (-13 / 16 : ℝ)) ^ 2 = ((|y| + 6) ^ 2) ^ (-13 / 16 : ℝ) := by
            rw [← Real.rpow_natCast ((|y| + 6) ^ (-13 / 16 : ℝ)),
              ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (|y| + 6),
              ← Real.rpow_mul (by positivity), mul_comm]
          rw [heq2]
          calc ((|y| + 6) ^ 2) ^ (-13 / 16 : ℝ)
              = 37 ^ (13 / 16 : ℝ) *
                  (37 ^ (-13 / 16 : ℝ) * ((|y| + 6) ^ 2) ^ (-13 / 16 : ℝ)) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 37)]; norm_num
            _ ≤ 37 ^ (13 / 16 : ℝ) * (1 + y ^ 2) ^ (-13 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), mul_pow,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
      refine hdom_mem.mono'
        (((continuous_abs.add continuous_const).rpow_const fun y ↦
          Or.inl (by positivity : |y| + 6 ≠ 0)).aestronglyMeasurable.mul
          hZ_meas.norm.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      have hsy_pos : 0 < ‖s_y y‖ := by linarith [hs_pos y]
      have h6_pos : 0 < |y| + 6 := by linarith [abs_nonneg y]
      dsimp only [Z]
      rw [norm_div, Real.norm_of_nonneg (by positivity)]
      calc (|y| + 6) ^ (1 / 16 : ℝ) * (‖riemannZeta (s_y y)‖ / ‖s_y y‖)
          ≤ (|y| + 6) ^ (1 / 16 : ℝ) *
              (((C_rat * C_ζ) * (|y| + 6) ^ (1 / 8 : ℝ)) / ((|y| + 6) / 13)) := by
            gcongr
            · exact hζ_crit y
            · linarith [hnorm_s y]
        _ = C_w * ((|y| + 6) ^ (1 / 16 : ℝ) * (|y| + 6) ^ (1 / 8 : ℝ) * (|y| + 6)⁻¹) := by
            dsimp [C_w]; field_simp [h6_pos.ne']
        _ = C_w * (|y| + 6) ^ (-13 / 16 : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add h6_pos, ← Real.rpow_add h6_pos]; norm_num
    have hp_orth : ∀ k : ℕ, 1 ≤ k →
        ∫ y : ℝ, starRingEnd ℂ (-(p k y / s_y y)) * (V : ℝ → ℂ) y ∂mellinVerticalMeasure = 0 := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hp1 : ∀ y : ℝ, p 1 y = 0 := fun y ↦ by simp [p]
        simp [hp1]
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have horth_pk : ∀ r : ℕ, 1 ≤ r →
            ∫ y : ℝ, starRingEnd ℂ ((r : ℂ) ^ (-s_y y) * p k y) * W y
              ∂mellinVerticalMeasure = 0 := by
          intro r hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
          have halg : ∀ y : ℝ, (r : ℂ) ^ (-s_y y) * p k y =
              p (k * r) y - (1 / (k : ℂ)) * p r y := fun y ↦ by
            have hmul1 : (((k * r : ℕ) : ℂ) ^ (-s_y y)) =
                (k : ℂ) ^ (-s_y y) * (r : ℂ) ^ (-s_y y) := by
              rw [Nat.cast_mul, show (k : ℂ) = ((k : ℝ) : ℂ) by norm_num,
                show (r : ℂ) = ((r : ℝ) : ℂ) by norm_num,
                Complex.mul_cpow_ofReal_nonneg hk_pos.le hr_pos.le]
            have hmul2 : (((k * r : ℕ) : ℂ) ^ (-1 : ℂ)) = (1 / (k : ℂ)) * (r : ℂ) ^ (-1 : ℂ) := by
              rw [Nat.cast_mul, Complex.cpow_neg_one, Complex.cpow_neg_one, mul_inv]; ring
            dsimp only [p]; rw [hmul1, hmul2, Complex.cpow_neg_one]; ring
          have hint_m : ∀ m : ℕ, 1 ≤ m → Integrable
              (fun y : ℝ ↦ starRingEnd ℂ (-Z y * p m y) * (V : ℝ → ℂ) y)
              mellinVerticalMeasure := fun m hm ↦ by
            refine (hW_int.norm.const_mul 2).mono' ?_ (ae_of_all _ fun y ↦ ?_)
            · have hm_cont : Continuous fun y : ℝ ↦ p m y :=
                (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).sub
                  continuous_const
              exact ((Complex.continuous_conj.measurable.comp
                ((hZ_meas.neg).mul hm_cont.measurable)).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable V))
            · dsimp only [W]
              simp only [norm_mul, Complex.norm_conj, norm_neg]
              calc ‖Z y‖ * ‖p m y‖ * ‖(V : ℝ → ℂ) y‖
                  ≤ ‖Z y‖ * 2 * ‖(V : ℝ → ℂ) y‖ := by gcongr; exact hpk_bd m hm y
                _ = 2 * (‖Z y‖ * ‖(V : ℝ → ℂ) y‖) := by ring
          have heq_fn : (fun y : ℝ ↦ starRingEnd ℂ ((r : ℂ) ^ (-s_y y) * p k y) * W y) =
              fun y : ℝ ↦
                starRingEnd ℂ (-Z y * p (k * r) y) * (V : ℝ → ℂ) y -
                (1 / (k : ℂ)) * (starRingEnd ℂ (-Z y * p r y) * (V : ℝ → ℂ) y) := by
            ext y; rw [halg y]; dsimp only [W]
            simp only [map_sub, map_mul, map_div₀, map_one, Complex.conj_natCast]; ring
          have hkr2 : 2 ≤ k * r := by nlinarith
          rw [heq_fn, integral_sub (hint_m (k * r) (by omega)) ((hint_m r hr).const_mul _),
            integral_const_mul, hnb_orth (k * r) hkr2, zero_sub]
          rcases eq_or_ne r 1 with rfl | hr2
          · simp [p]
          · rw [hnb_orth r (by omega), mul_zero, neg_zero]
        let Wk : ℝ → ℂ := fun y ↦ starRingEnd ℂ (p k y) * W y
        have hWk_int : Integrable Wk mellinVerticalMeasure := by
          have hc : Continuous fun y : ℝ ↦ starRingEnd ℂ (p k y) :=
            Complex.continuous_conj.comp
              ((Continuous.const_cpow (by fun_prop) (Or.inl hk_ne)).sub continuous_const)
          refine (hW_int.norm.const_mul 2).mono'
            (hc.aestronglyMeasurable.mul hW_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
          dsimp only [Wk]; rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right (hpk_bd k hk y) (norm_nonneg _)
        have hWk_weight_int : Integrable (fun y : ℝ ↦ (|y| + 6) ^ (1 / 16 : ℝ) * ‖Wk y‖)
            mellinVerticalMeasure := by
          refine ((hZ_weight_mem.integrable_mul (Lp.memLp V).norm).const_mul 2).mono' ?_
            (ae_of_all _ fun y ↦ ?_)
          · exact (((continuous_abs.add continuous_const).rpow_const fun y ↦
              Or.inl (by positivity : |y| + 6 ≠ 0)).aestronglyMeasurable.mul
              hWk_int.norm.aestronglyMeasurable)
          · dsimp only [Pi.mul_apply, Wk, W]
            rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, Complex.norm_conj,
              Complex.norm_conj, norm_neg]
            calc (|y| + 6) ^ (1 / 16 : ℝ) * (‖p k y‖ * (‖Z y‖ * ‖(V : ℝ → ℂ) y‖))
                ≤ (|y| + 6) ^ (1 / 16 : ℝ) * (2 * (‖Z y‖ * ‖(V : ℝ → ℂ) y‖)) := by
                  gcongr; exact hpk_bd k hk y
              _ = 2 * ((|y| + 6) ^ (1 / 16 : ℝ) * ‖Z y‖ * ‖(V : ℝ → ℂ) y‖) := by ring
        have hinv_orth_k : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 8 →
            ∫ y : ℝ, starRingEnd ℂ (invZeta (((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I)) * Wk y
              ∂mellinVerticalMeasure = 0 := by
          intro δ hδ0 hδ1
          let s_δ : ℝ → ℂ := fun y ↦ ((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I
          obtain ⟨C_inv, _, hinv_sp⟩ :=
            exists_norm_invZeta_subpoly hRH hδ0 (by linarith : δ < 1 / 4)
          have hint_inv : Integrable (fun y : ℝ ↦ starRingEnd ℂ (invZeta (s_δ y)) * Wk y)
              mellinVerticalMeasure := by
            have hc : Continuous fun y : ℝ ↦ starRingEnd ℂ (invZeta (s_δ y)) :=
              Complex.continuous_conj.comp
                ((differentiableOn_invZeta hRH).continuousOn.comp_continuous (by fun_prop)
                  fun y ↦ by simp [s_δ]; linarith)
            refine (hWk_weight_int.const_mul C_inv).mono'
              (hc.aestronglyMeasurable.mul hWk_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
            have hb := hinv_sp (s_δ y) (by simp [s_δ]) (by simp [s_δ]; linarith)
            have him : |(s_δ y).im| = |y| := by simp [s_δ]
            rw [him] at hb
            rw [norm_mul, Complex.norm_conj]
            calc ‖invZeta (s_δ y)‖ * ‖Wk y‖ ≤ (C_inv * (|y| + 6) ^ (1 / 16 : ℝ)) * ‖Wk y‖ := by
                  gcongr
              _ = C_inv * ((|y| + 6) ^ (1 / 16 : ℝ) * ‖Wk y‖) := by ring
          refine norm_eq_zero.mp
            (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (norm_nonneg _))
          rw [zero_add]
          let IWk : ℝ := ∫ y : ℝ, (|y| + 6) ^ (1 / 16 : ℝ) * ‖Wk y‖ ∂mellinVerticalMeasure
          have hIWk_nn : 0 ≤ IWk := integral_nonneg fun _ ↦ by positivity
          obtain ⟨M, d, _, hd⟩ := exists_dirichlet_approx_invZeta hRH hδ0 (by linarith : δ < 1 / 4)
            (div_pos hη (by positivity : 0 < 2 * (IWk + 1)))
          let D_M : ℝ → ℂ := fun y ↦ ∑ r ∈ Finset.Icc 1 M, d r * (r : ℂ) ^ (-s_y y)
          have hD_orth : ∫ y : ℝ, starRingEnd ℂ (D_M y) * Wk y ∂mellinVerticalMeasure = 0 := by
            have heq : (fun y : ℝ ↦ starRingEnd ℂ (D_M y) * Wk y) =
                fun y : ℝ ↦ ∑ r ∈ Finset.Icc 1 M, starRingEnd ℂ (d r) *
                  (starRingEnd ℂ ((r : ℂ) ^ (-s_y y) * p k y) * W y) := by
              ext y; dsimp only [D_M, Wk]; rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [map_mul]; ring
            have hint_r : ∀ r ∈ Finset.Icc 1 M, Integrable
                (fun y : ℝ ↦ starRingEnd ℂ (d r) *
                  (starRingEnd ℂ ((r : ℂ) ^ (-s_y y) * p k y) * W y))
                mellinVerticalMeasure := by
              intro r hr
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have hcr : Continuous fun y : ℝ ↦ starRingEnd ℂ ((r : ℂ) ^ (-s_y y) * p k y) :=
                Complex.continuous_conj.comp
                  ((Continuous.const_cpow (by fun_prop)
                    (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).mul
                    ((Continuous.const_cpow (by fun_prop) (Or.inl hk_ne)).sub continuous_const))
              have hc_d : Continuous fun _ : ℝ ↦ starRingEnd ℂ (d r) := continuous_const
              refine Integrable.mono' (g := fun y : ℝ ↦ ‖d r‖ * 2 * ‖W y‖)
                (hW_int.norm.const_mul (‖d r‖ * 2))
                (hc_d.aestronglyMeasurable.mul
                  (hcr.aestronglyMeasurable.mul hW_int.aestronglyMeasurable))
                (ae_of_all _ fun y ↦ ?_)
              have h1 : ‖(r : ℂ) ^ (-s_y y)‖ ≤ 1 := by
                rw [show (r : ℂ) = ((r : ℝ) : ℂ) by norm_num,
                  Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hr1)]
                exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hr1) (by simp [s_y])
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_mul]
              calc ‖d r‖ * (‖(r : ℂ) ^ (-s_y y)‖ * ‖p k y‖ * ‖W y‖)
                  ≤ ‖d r‖ * (1 * 2 * ‖W y‖) := by gcongr; exact hpk_bd k hk y
                _ = ‖d r‖ * 2 * ‖W y‖ := by ring
            rw [heq, integral_finsetSum _ hint_r, Finset.sum_eq_zero fun r hr ↦ ?_]
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            rw [integral_const_mul (starRingEnd ℂ (d r)), horth_pk r hr1, mul_zero]
          have hD_int : Integrable (fun y : ℝ ↦ starRingEnd ℂ (D_M y) * Wk y)
              mellinVerticalMeasure := by
            have hsum_cont : Continuous fun y : ℝ ↦
                ∑ r ∈ Finset.Icc 1 M, d r * (r : ℂ) ^ (-s_y y) := by
              have hgen : ∀ s : Finset ℕ, (∀ r ∈ s, 1 ≤ r) →
                  Continuous fun y : ℝ ↦ ∑ r ∈ s, d r * (r : ℂ) ^ (-s_y y) := by
                intro s
                refine Finset.induction_on s ?_ ?_
                · intro _; simp only [Finset.sum_empty]; exact continuous_const
                · intro a s ha ih hsub
                  have ha1 : 1 ≤ a := hsub a (Finset.mem_insert_self a s)
                  have hs := ih fun r hr ↦ hsub r (Finset.mem_insert_of_mem hr)
                  simp_rw [Finset.sum_insert ha]
                  exact (continuous_const.mul (Continuous.const_cpow (by fun_prop)
                    (Or.inl (Nat.cast_ne_zero.mpr (by omega))))).add hs
              exact hgen _ fun _ hr ↦ (Finset.mem_Icc.mp hr).1
            have hc : Continuous fun y : ℝ ↦ starRingEnd ℂ (D_M y) :=
              Complex.continuous_conj.comp hsum_cont
            refine (hWk_int.norm.const_mul (∑ r ∈ Finset.Icc 1 M, ‖d r‖)).mono'
              (hc.aestronglyMeasurable.mul hWk_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
            rw [norm_mul, Complex.norm_conj]
            have hsum_le : ‖D_M y‖ ≤ ∑ r ∈ Finset.Icc 1 M, ‖d r‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
              have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
              have h1 : ‖(r : ℂ) ^ (-s_y y)‖ ≤ 1 := by
                rw [show (r : ℂ) = ((r : ℝ) : ℂ) by norm_num,
                  Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hr1)]
                exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hr1) (by simp [s_y])
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
            exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
          have hsub_eq : ∫ y : ℝ, starRingEnd ℂ (invZeta (s_δ y)) * Wk y ∂mellinVerticalMeasure =
              ∫ y : ℝ, starRingEnd ℂ (invZeta (s_δ y) - D_M y) * Wk y ∂mellinVerticalMeasure := by
            have hfn : (fun y : ℝ ↦ starRingEnd ℂ (invZeta (s_δ y) - D_M y) * Wk y) =
                fun y : ℝ ↦ starRingEnd ℂ (invZeta (s_δ y)) * Wk y -
                  starRingEnd ℂ (D_M y) * Wk y := by
              ext y; simp only [map_sub]; ring
            rw [hfn, integral_sub hint_inv hD_int, hD_orth, sub_zero]
          rw [hsub_eq]
          calc ‖∫ y : ℝ, starRingEnd ℂ (invZeta (s_δ y) - D_M y) * Wk y ∂mellinVerticalMeasure‖
              ≤ ∫ y : ℝ, ‖starRingEnd ℂ (invZeta (s_δ y) - D_M y) * Wk y‖ ∂mellinVerticalMeasure :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y : ℝ, (η / (2 * (IWk + 1))) *
                  ((|y| + 6) ^ (1 / 16 : ℝ) * ‖Wk y‖) ∂mellinVerticalMeasure := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (hWk_weight_int.const_mul _) (ae_of_all _ fun y ↦ ?_)
                dsimp only
                rw [norm_mul, Complex.norm_conj, norm_sub_rev]
                have hhd : ‖D_M y - invZeta (s_δ y)‖ ≤
                    (η / (2 * (IWk + 1))) * (|y| + 6) ^ (1 / 16 : ℝ) := by
                  have hD_eq : D_M y =
                      ∑ m ∈ Finset.Icc 1 M, d m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (y : ℂ) * I) := by
                    refine Finset.sum_congr rfl fun m _ ↦ ?_
                    congr 2; dsimp only [s_y]; push_cast; ring
                  rw [hD_eq]
                  exact (hd y).le
                calc ‖D_M y - invZeta (s_δ y)‖ * ‖Wk y‖
                    ≤ ((η / (2 * (IWk + 1))) * (|y| + 6) ^ (1 / 16 : ℝ)) * ‖Wk y‖ :=
                      mul_le_mul_of_nonneg_right hhd (norm_nonneg _)
                  _ = (η / (2 * (IWk + 1))) * ((|y| + 6) ^ (1 / 16 : ℝ) * ‖Wk y‖) := by ring
            _ = (η / (2 * (IWk + 1))) * IWk := integral_const_mul _ _
            _ ≤ η := le_of_lt (by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
                nlinarith)
        let seq : ℕ → ℝ → ℂ := fun n y ↦
          starRingEnd ℂ (-(riemannZeta (s_y y) /
            riemannZeta (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) *
            (p k y / s_y y)) * (V : ℝ → ℂ) y
        let lim_fn : ℝ → ℂ := fun y ↦ starRingEnd ℂ (-(p k y / s_y y)) * (V : ℝ → ℂ) y
        have hK_mem : MemLp (fun y : ℝ ↦ (12 * C_rat) * (|y| + 2) ^ (-15 / 16 : ℝ))
            2 mellinVerticalMeasure := by
          rw [MeasureTheory.memLp_two_mellinVerticalMeasure_iff]
          have hcont : Continuous fun y : ℝ ↦ (12 * C_rat) * (|y| + 2) ^ (-15 / 16 : ℝ) :=
            continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun y ↦
              Or.inl (by positivity : |y| + 2 ≠ 0))
          have hint : Integrable
              (fun y : ℝ ↦ ‖(12 * C_rat) * (|y| + 2) ^ (-15 / 16 : ℝ)‖ ^ 2) volume := by
            have hint_sq : Integrable
                (fun y : ℝ ↦ (12 * C_rat) ^ 2 * 6 ^ (15 / 16 : ℝ) * (1 + y ^ 2) ^ (-15 / 16 : ℝ))
                volume := by
              simpa only [neg_div] using
                (TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 / 2 : ℝ) < 15 / 16)).const_mul
                  ((12 * C_rat) ^ 2 * 6 ^ (15 / 16 : ℝ))
            refine hint_sq.mono' (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
            have hy_sq : 1 + y ^ 2 ≤ 6 * (|y| + 2) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
            have hrpow_le : ((|y| + 2) ^ (-15 / 16 : ℝ)) ^ 2 ≤
                6 ^ (15 / 16 : ℝ) * (1 + y ^ 2) ^ (-15 / 16 : ℝ) := by
              have h1 : (6 * (|y| + 2) ^ 2) ^ (-15 / 16 : ℝ) ≤ (1 + y ^ 2) ^ (-15 / 16 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hy_sq (by norm_num)
              rw [Real.mul_rpow (by norm_num) (sq_nonneg _)] at h1
              have heq2 : ((|y| + 2) ^ (-15 / 16 : ℝ)) ^ 2 = ((|y| + 2) ^ 2) ^ (-15 / 16 : ℝ) := by
                rw [← Real.rpow_natCast ((|y| + 2) ^ (-15 / 16 : ℝ)),
                  ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (|y| + 2),
                  ← Real.rpow_mul (by positivity), mul_comm]
              rw [heq2]
              calc ((|y| + 2) ^ 2) ^ (-15 / 16 : ℝ)
                  = 6 ^ (15 / 16 : ℝ) *
                      (6 ^ (-15 / 16 : ℝ) * ((|y| + 2) ^ 2) ^ (-15 / 16 : ℝ)) := by
                    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]; norm_num
                _ ≤ 6 ^ (15 / 16 : ℝ) * (1 + y ^ 2) ^ (-15 / 16 : ℝ) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
            rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), mul_pow,
              mul_assoc]
            exact mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
          exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint
        let bound : ℝ → ℝ := fun y ↦ ((12 * C_rat) * (|y| + 2) ^ (-15 / 16 : ℝ)) * ‖(V : ℝ → ℂ) y‖
        have hbound_int : Integrable bound mellinVerticalMeasure :=
          hK_mem.integrable_mul (Lp.memLp V).norm
        have hseq_eq : ∀ n : ℕ, ∫ y : ℝ, seq n y ∂mellinVerticalMeasure = 0 := by
          intro n
          let δn : ℝ := 1 / ((n + 16 : ℕ) : ℝ)
          have hδn0 : 0 < δn := by dsimp [δn]; positivity
          have hδn1 : δn ≤ 1 / 8 := by
            dsimp [δn]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (16 : ℝ) ≤ ((n + 16 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 16 ≤ n + 16)
            linarith
          have h0 := hinv_orth_k hδn0 hδn1
          refine Eq.trans ?_ h0
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          let s_δ : ℂ := ((1 / 2 + δn : ℝ) : ℂ) + (y : ℂ) * I
          have hsδ_ne1 : s_δ ≠ 1 := fun h ↦ by
            have := congrArg Complex.re h; simp [s_δ] at this; linarith
          dsimp only [seq, Wk, W, Z]
          have heq_s : ((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I = s_δ := rfl
          rw [heq_s, invZeta_of_ne_one hsδ_ne1]
          simp only [map_mul, map_neg, div_eq_mul_inv]
          ring
        have hlim_tendsto : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, seq n y ∂mellinVerticalMeasure)
            atTop (𝓝 (∫ y : ℝ, lim_fn y ∂mellinVerticalMeasure)) := by
          refine tendsto_integral_of_dominated_convergence bound
            (fun n ↦ ?_) hbound_int (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
          · have hs_diff : Differentiable ℝ s_y :=
              (Complex.ofRealCLM.differentiable.smul_const I).const_add _
            have h1_diff : Differentiable ℝ fun y : ℝ ↦ riemannZeta (s_y y) := fun y ↦
              ((differentiableAt_riemannZeta (hs_ne1 y)).restrictScalars ℝ).comp y (hs_diff y)
            let s_n : ℝ → ℂ := fun y ↦
              ((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I
            have hs_n : Differentiable ℝ s_n :=
              (Complex.ofRealCLM.differentiable.smul_const I).const_add _
            have h2_ne1 : ∀ y : ℝ, s_n y ≠ 1 := by
              intro y h
              have hre := congrArg Complex.re h
              simp only [s_n, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, Complex.one_re] at hre
              norm_num at hre
              have hle16 : (16 : ℝ) ≤ (n : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hinv_le : ((n : ℝ) + 16)⁻¹ ≤ 1 / 16 := by
                rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hle16
              linarith
            have h2_diff : Differentiable ℝ fun y : ℝ ↦ riemannZeta (s_n y) := fun y ↦
              ((differentiableAt_riemannZeta (h2_ne1 y)).restrictScalars ℝ).comp y (hs_n y)
            have h3 : Continuous fun y : ℝ ↦ p k y / s_y y :=
              (((Continuous.const_cpow (by fun_prop) (Or.inl hk_ne)).sub
                continuous_const).div (by fun_prop : Continuous s_y) hs_ne)
            have hζ_ne : ∀ y : ℝ,
                riemannZeta (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := by
              intro y
              refine riemannZeta_ne_zero_of_half_lt_re hRH ?_ (h2_ne1 y)
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero]
              have hpos : (0 : ℝ) < ((n + 16 : ℕ) : ℝ) := by positivity
              norm_num
              linarith [inv_pos.mpr hpos]
            have hc : Continuous fun y : ℝ ↦
                starRingEnd ℂ (-(riemannZeta (s_y y) /
                  riemannZeta (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) *
                  (p k y / s_y y)) :=
              Complex.continuous_conj.comp
                ((h1_diff.continuous.div h2_diff.continuous hζ_ne).neg.mul h3)
            exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable V)
          · let δn : ℝ := 1 / ((n + 16 : ℕ) : ℝ)
            have hδn0 : 0 < δn := by dsimp [δn]; positivity
            have hδn1 : δn ≤ 1 / 8 := by
              dsimp [δn]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (16 : ℝ) ≤ ((n + 16 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 16 ≤ n + 16)
              linarith
            have hrat := hrat_bd hδn0 hδn1 y
            have hsy_ge : (|y| + 2) / 6 ≤ ‖s_y y‖ := by
              have hre := hs_pos y
              have him : |y| ≤ ‖s_y y‖ := by simpa [s_y] using Complex.abs_im_le_norm (s_y y)
              linarith only [hre, him, abs_nonneg y]
            have hsy_pos : 0 < ‖s_y y‖ := by linarith [hs_pos y]
            have h2_pos : 0 < |y| + 2 := by linarith [abs_nonneg y]
            have hdiv_s : ‖p k y / s_y y‖ ≤ 12 * (|y| + 2) ^ (-1 : ℝ) := by
              rw [norm_div]
              calc ‖p k y‖ / ‖s_y y‖ ≤ 2 / ((|y| + 2) / 6) :=
                    div_le_div₀ (by norm_num) (hpk_bd k hk y) (by positivity) hsy_ge
                _ = 12 * (|y| + 2)⁻¹ := by field_simp [h2_pos.ne']; ring
                _ = 12 * (|y| + 2) ^ (-1 : ℝ) := by rw [← Real.rpow_neg_one]
            dsimp only [seq, bound]
            rw [norm_mul, Complex.norm_conj, norm_mul, norm_neg]
            have hprod_le : ‖riemannZeta (s_y y) /
                  riemannZeta (((1 / 2 + δn : ℝ) : ℂ) + (y : ℂ) * I)‖ *
                ‖p k y / s_y y‖ ≤ 12 * C_rat * (|y| + 2) ^ (-15 / 16 : ℝ) := by
              calc ‖riemannZeta (s_y y) /
                      riemannZeta (((1 / 2 + δn : ℝ) : ℂ) + (y : ℂ) * I)‖ *
                    ‖p k y / s_y y‖
                  ≤ (C_rat * (|y| + 2) ^ (1 / 16 : ℝ)) * (12 * (|y| + 2) ^ (-1 : ℝ)) :=
                    mul_le_mul hrat hdiv_s (norm_nonneg _) (by positivity)
                _ = 12 * C_rat * ((|y| + 2) ^ (1 / 16 : ℝ) * (|y| + 2) ^ (-1 : ℝ)) := by ring
                _ = 12 * C_rat * (|y| + 2) ^ (-15 / 16 : ℝ) := by
                    rw [← Real.rpow_add h2_pos]; norm_num
            exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
          · filter_upwards [ae_riemannZeta_critical_ne_zero hRH] with y hy0
            have hs_lim : Tendsto
                (fun n : ℕ ↦ ((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)
                atTop (𝓝 (s_y y)) := by
              have hinv_t : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 16 : ℕ) : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 16))
              have hre_t : Tendsto
                  (fun n : ℕ ↦ (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ)))
                  atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.continuousAt.tendsto.comp
                  (by simpa using tendsto_const_nhds.add hinv_t)
              simpa [s_y] using hre_t.add tendsto_const_nhds
            have hζ_lim : Tendsto
                (fun n : ℕ ↦ riemannZeta
                  (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I))
                atTop (𝓝 (riemannZeta (s_y y))) :=
              (differentiableAt_riemannZeta (hs_ne1 y)).continuousAt.tendsto.comp hs_lim
            have hq_lim : Tendsto
                (fun n : ℕ ↦ riemannZeta (s_y y) /
                  riemannZeta (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I))
                atTop (𝓝 1) := by
              have hd := (tendsto_const_nhds (x := riemannZeta (s_y y))).div hζ_lim hy0
              rw [div_self hy0] at hd
              exact hd
            have hprod_lim : Tendsto
                (fun n : ℕ ↦ -(riemannZeta (s_y y) /
                  riemannZeta (((1 / 2 + (1 / ((n + 16 : ℕ) : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) *
                  (p k y / s_y y))
                atTop (𝓝 (-(p k y / s_y y))) := by
              simpa using (hq_lim.neg.mul tendsto_const_nhds)
            exact ((Complex.continuous_conj.continuousAt.tendsto.comp hprod_lim).mul
              tendsto_const_nhds)
        simp_rw [hseq_eq] at hlim_tendsto
        exact tendsto_nhds_unique hlim_tendsto tendsto_const_nhds
    have horth_succ : ∀ m : ℕ, ⟪TauCeti.hardyBasis (m + 1), g⟫_ℂ = 0 := by
      have hmellin_half : mellinMeasure (1 / 2) = volume.restrict (Set.Ioi 0) := by
        rw [mellinMeasure_def]; norm_num [withDensity_one]
      intro m
      let fn_m : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (stepBasisFn (m + 1))
      have hmem_m : MemLp fn_m 2 (mellinMeasure (1 / 2)) := by
        rw [hmellin_half,
          memLp_indicator_iff_restrict
            (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1)).nullMeasurableSet,
          Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
        exact memLp_stepBasisFn (m + 1)
      have hconv_m : MellinConvergent fn_m ((1 / 2 : ℝ) : ℂ) := by
        let B_m : ℝ := ((m + 1 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ)
        have hint_rpow : IntegrableOn (fun t : ℝ ↦ B_m * t ^ (-1 / 2 : ℝ))
            (Set.Ioc (0 : ℝ) 1) volume :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -1 / 2)).1.const_mul B_m
        have hmem_vol : MemLp fn_m 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
          hmellin_half ▸ hmem_m
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ ↦ (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) • fn_m t)
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((Complex.continuous_ofReal.aemeasurable.pow_const _).aestronglyMeasurable).smul
            hmem_vol.aestronglyMeasurable
        refine (hint_rpow.integrable_indicator
          (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) 1))).integrableOn.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
        · have hstep_le : ‖stepBasisFn (m + 1) t‖ ≤ B_m := by
            rw [stepBasisFn_succ_apply]
            refine (norm_sub_le _ _).trans ?_
            have h1 : ‖Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ)))
                (fun _ ↦ ((m + 1 : ℕ) : ℂ)) t‖ ≤ ((m + 1 : ℕ) : ℝ) := by
              by_cases h : t ∈ Set.Ioc (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ))
              · rw [Set.indicator_of_mem h, Complex.norm_natCast]
              · rw [Set.indicator_of_notMem h, norm_zero]; positivity
            have h2 : ‖Set.indicator (Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ)))
                (fun _ ↦ ((m + 2 : ℕ) : ℂ)) t‖ ≤ ((m + 2 : ℕ) : ℝ) := by
              by_cases h : t ∈ Set.Ioc (0 : ℝ) (1 / ((m + 2 : ℕ) : ℝ))
              · rw [Set.indicator_of_mem h, Complex.norm_natCast]
              · rw [Set.indicator_of_notMem h, norm_zero]; positivity
            dsimp only [B_m]; linarith
          have hmul_le : ‖stepBasisFn (m + 1) t‖ * t ^ (-1 / 2 : ℝ) ≤ B_m * t ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hstep_le (Real.rpow_nonneg ht.le _)
          simp only [fn_m, Set.indicator_of_mem ht1, smul_eq_mul, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
            Complex.ofReal_re, Complex.one_re]
          have hexp_eq : (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) := by norm_num
          rw [hexp_eq, mul_comm]
          exact hmul_le
        · simp [fn_m, ht1]
      have hemb_m : embedUnitL2 (stepBasis (m + 1)) = hmem_m.toLp fn_m := by
        apply Lp.ext
        have hae_unit : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
            (stepBasis (m + 1) : ℝ → ℂ) t = stepBasisFn (m + 1) t :=
          (ae_restrict_iff' measurableSet_Ioc).mp (coeFn_stepBasis (m + 1))
        have hle : mellinMeasure (1 / 2) ≤ volume := hmellin_half ▸ Measure.restrict_le_self
        filter_upwards [coeFn_embedUnitL2 (stepBasis (m + 1)), hmem_m.coeFn_toLp,
          ae_mono hle hae_unit] with t h1 h2 h3
        rw [h1, h2]
        by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
        · simp [fn_m, ht, h3 ht]
        · simp [fn_m, ht]
      have hinner_m : ⟪TauCeti.hardyBasis (m + 1), g⟫_ℂ = ⟪Φ (hmem_m.toLp fn_m), V⟫_ℂ := by
        rw [← hemb_m, inner_mellinPlancherelₗᵢ, inner_embedUnitL2,
          ← hardyToUnitL2ₗᵢ_basis (m + 1), hardyToUnitL2ₗᵢ.inner_map_map]
      rw [hinner_m, L2.inner_def]
      have hae_m : ∫ y : ℝ, ⟪(Φ (hmem_m.toLp fn_m) : ℝ → ℂ) y, (V : ℝ → ℂ) y⟫_ℂ
          ∂mellinVerticalMeasure =
          ∫ y : ℝ, starRingEnd ℂ (mellin fn_m (s_y y)) * (V : ℝ → ℂ) y ∂mellinVerticalMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure hconv_m hmem_m]
          with y hy
        rw [hy, RCLike.inner_apply, mul_comm]
      have hsplit_int : ∫ y : ℝ, starRingEnd ℂ (mellin fn_m (s_y y)) * (V : ℝ → ℂ) y
          ∂mellinVerticalMeasure =
          -((m + 1 : ℕ) : ℂ) *
            (∫ y : ℝ, starRingEnd ℂ (-(p (m + 1) y / s_y y)) * (V : ℝ → ℂ) y
              ∂mellinVerticalMeasure) +
          ((m + 2 : ℕ) : ℂ) *
            (∫ y : ℝ, starRingEnd ℂ (-(p (m + 2) y / s_y y)) * (V : ℝ → ℂ) y
              ∂mellinVerticalMeasure) := by
        have hint_term : ∀ r : ℕ, 1 ≤ r → Integrable
            (fun y : ℝ ↦ starRingEnd ℂ (-(p r y / s_y y)) * (V : ℝ → ℂ) y)
            mellinVerticalMeasure := by
          intro r hr
          have hpr_mem : MemLp (fun y : ℝ ↦ -(p r y / s_y y)) 2 mellinVerticalMeasure := by
            rw [MeasureTheory.memLp_two_mellinVerticalMeasure_iff]
            have hc : Continuous fun y : ℝ ↦ -(p r y / s_y y) :=
              (((Continuous.const_cpow (by fun_prop)
                (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).sub continuous_const).div
                (by fun_prop : Continuous s_y) hs_ne).neg
            have hint_sq : Integrable (fun y : ℝ ↦ 144 * 6 * (1 + y ^ 2)⁻¹) volume :=
              integrable_inv_one_add_sq.const_mul _
            refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
              (hint_sq.mono' (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_))
            have hsy_ge : (|y| + 2) / 6 ≤ ‖s_y y‖ := by
              have hre := hs_pos y
              have him : |y| ≤ ‖s_y y‖ := by simpa [s_y] using Complex.abs_im_le_norm (s_y y)
              linarith only [hre, him, abs_nonneg y]
            have h2_pos : 0 < |y| + 2 := by linarith [abs_nonneg y]
            have hdiv : ‖-(p r y / s_y y)‖ ≤ 12 / (|y| + 2) := by
              rw [norm_neg, norm_div]
              calc ‖p r y‖ / ‖s_y y‖ ≤ 2 / ((|y| + 2) / 6) :=
                    div_le_div₀ (by norm_num) (hpk_bd r hr y) (by positivity) hsy_ge
                _ = 12 / (|y| + 2) := by field_simp [h2_pos.ne']; ring
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hy_sq : 1 + y ^ 2 ≤ 6 * (|y| + 2) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
            calc ‖-(p r y / s_y y)‖ ^ 2 ≤ (12 / (|y| + 2)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hdiv 2
              _ = 144 * ((|y| + 2) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
              _ ≤ 144 * (6 * (1 + y ^ 2)⁻¹) := by
                  gcongr
                  rw [inv_le_comm₀ (sq_pos_of_pos h2_pos) (by positivity), mul_inv, inv_inv]
                  linarith
              _ = 144 * 6 * (1 + y ^ 2)⁻¹ := by ring
          exact hpr_mem.star.integrable_mul (Lp.memLp V)
        have hfn_eq : (fun y : ℝ ↦ starRingEnd ℂ (mellin fn_m (s_y y)) * (V : ℝ → ℂ) y) =
            fun y : ℝ ↦
              -((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ (-(p (m + 1) y / s_y y)) * (V : ℝ → ℂ) y) +
              ((m + 2 : ℕ) : ℂ) * (starRingEnd ℂ (-(p (m + 2) y / s_y y)) * (V : ℝ → ℂ) y) := by
          ext y
          have hm1 := mellin_indicator_Ioc_stepBasis_succ m (s := s_y y)
            (by dsimp only [s_y]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]; norm_num)
          dsimp only [fn_m, p]
          rw [hm1]
          simp only [map_sub, map_mul, map_neg, div_eq_mul_inv, Complex.conj_natCast]
          ring
        rw [hfn_eq, integral_add ((hint_term (m + 1) (by omega)).const_mul _)
          ((hint_term (m + 2) (by omega)).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hae_m, hsplit_int, hp_orth (m + 1) (by omega), hp_orth (m + 2) (by omega),
        mul_zero, mul_zero, add_zero]
    have hg0 : g = TauCeti.hardyBasis.repr g 0 • TauCeti.hardyBasis 0 := by
      have hsingle : HasSum (fun n : ℕ ↦ TauCeti.hardyBasis.repr g n • TauCeti.hardyBasis n)
          (TauCeti.hardyBasis.repr g 0 • TauCeti.hardyBasis 0) := by
        refine hasSum_single 0 fun n hn ↦ ?_
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [HilbertBasis.repr_apply_apply, horth_succ m, zero_smul]
      exact (TauCeti.hardyBasis.hasSum_repr g).unique hsingle
    have horth_h2 : ⟪PaperLib.HardySpace.noorLog 2, g⟫_ℂ = 0 := by
      rw [← inner_conj_symm,
        (Submodule.mem_orthogonal' _ _).mp hg_sub _
          (PaperLib.HardySpace.noorLog_mem_noorSpan (by norm_num : 1 ≤ 2)),
        map_zero]
    rw [hg0, inner_smul_right, ← inner_conj_symm, ← HilbertBasis.repr_apply_apply,
      PaperLib.HardySpace.hardyBasis_repr_noorLog 2 0,
      PaperLib.HardySpace.noorLogCoeff_zero_right (by norm_num)] at horth_h2
    simp only [Nat.cast_ofNat, Complex.ofReal_neg, map_neg, Complex.conj_ofReal] at horth_h2
    have hlog_ne : (-((Real.log 2 : ℝ) : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne')
    have hc0 : TauCeti.hardyBasis.repr g 0 = 0 :=
      (mul_eq_zero.mp horth_h2).resolve_right hlog_ne
    rw [hg0, hc0, zero_smul]
  rw [← Submodule.orthogonal_orthogonal PaperLib.HardySpace.noorSpan.topologicalClosure,
    eq_top_iff]
  intro x _
  rw [Submodule.mem_orthogonal']
  intro g hg
  rw [horth_bot g hg, inner_zero_right]

/-- The Nyman–Beurling–Báez-Duarte criterion in `TauCeti.HardySpace`: `RiemannHypothesis` holds
if and only if $\overline{\mathcal{N}} = H^2(\mathbb{D})$. -/
theorem riemannHypothesis_iff_noorSpan_closure_eq_top :
    RiemannHypothesis ↔ PaperLib.HardySpace.noorSpan.topologicalClosure = ⊤ :=
  ⟨noorSpan_closure_eq_top_of_riemannHypothesis,
    PaperLib.HardySpace.riemannHypothesis_of_noorSpan_topologicalClosure_eq_top⟩

end Papers.arxiv_2610_03568

end
