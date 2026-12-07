module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Melnikov.AperiodicMelnikov
public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2604_24042.HamiltonianSkeleton
public import Papers.arxiv_2604_24042.MelnikovSplitting

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2604_24042.Model
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Melnikov Kernel Unimodality, Threshold Trichotomy, and Phase-Space Transport

Formalizes Section 5.2 and the threshold/unimodality analysis of Appendix A.2 of Stephen Wiggins,
*Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous
Kerr-Cat Qubit* (`arXiv:2604.24042v1`):

1. **Unimodality of `melnikovKernelG` (`Kerr_cat_qubit_Arxiv.tex:1515-1545`)**: evenness of
   `melnikovKernelGDeriv`, sign switch at `arcosh(√(3/2)) / (2 p₀)`, strict antitonicity of the
   normalized derivative ratio on `[0, ∞)`, `melnikovKernelGDeriv_zero_pos`, unique maximizer
   `melnikovPeakTime K p₀ σ > 0`, and global maximum `melnikovKernelMax K p₀ σ > 0`.
2. **`M_max`, `A_crit`, and zero-count trichotomy (`Kerr_cat_qubit_Arxiv.tex:1245-1295`)**:
   `kpoMelnikovMax`, `kpoCriticalAmplitude`, threshold equivalences, uniform negativity below
   `A_crit`, unique tangential zero at `A_crit`, two simple zeros above `A_crit` for `κ > 0`,
   unique simple zero at `t₀ = 0` when `κ = 0`, and detuning invariance.
3. **Malhotra–Wiggins bridge (`Kerr_cat_qubit_Arxiv.tex:1221-1261`)**: uniform separation below
   threshold (`kpo_gate_separated_of_lt_critical`), transversal crossing at any simple zero
   (`kpo_gate_transversal_at_simpleZero`), simultaneous two-crossing theorem above threshold
   (`kpo_gate_two_transversal_crossings_of_gt_critical`), and the undamped crossing
   (`kpo_gate_transversal_at_zero_dissipation`).

## Axiom scope

All sections (including Section 3 via `Dynamics.malhotraWiggins_aperiodic_melnikov_splitting`,
which is proved in `PaperLib.Dynamics.Melnikov.AperiodicMelnikov` under standard Lean axioms)
use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_24042

open Filter MeasureTheory Set Topology

/-! ### 1. Unimodality and Unique Global Maximum of `melnikovKernelG` -/

section MelnikovUnimodality

/-- Even symmetry `melnikovKernelGDeriv K p₀ σ (-t₀) = melnikovKernelGDeriv K p₀ σ t₀`. -/
theorem melnikovKernelGDeriv_neg (K p₀ σ t₀ : ℝ) :
    melnikovKernelGDeriv K p₀ σ (-t₀) = melnikovKernelGDeriv K p₀ σ t₀ := by
  rw [melnikovKernelGDeriv_apply, melnikovKernelGDeriv_apply, neg_sq]; congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [show (-t₀) * s / σ ^ 2 = -(t₀ * s / σ ^ 2) by ring, Real.cosh_neg]

private noncomputable def kernelSwitch (p₀ : ℝ) : ℝ :=
  Real.arcosh (Real.sqrt (3 / 2)) / (2 * p₀)

private noncomputable def kernelWeight (K p₀ σ s : ℝ) : ℝ :=
  Real.exp (-s ^ 2 / (2 * σ ^ 2)) *
    ((8 * p₀ ^ 3 / K) * (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))

private lemma one_lt_sqrt_three_halves : (1 : ℝ) < Real.sqrt (3 / 2) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma kernelSwitch_pos {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 < kernelSwitch p₀ :=
  div_pos (Real.arcosh_pos one_lt_sqrt_three_halves) (by linarith)

private lemma cosh_two_mul_kernelSwitch_sq {p₀ : ℝ} (hp₀ : 0 < p₀) :
    Real.cosh (2 * p₀ * kernelSwitch p₀) ^ 2 = 3 / 2 := by
  dsimp [kernelSwitch]
  rw [mul_div_cancel₀ _ (by linarith : 2 * p₀ ≠ 0),
    Real.cosh_arcosh one_lt_sqrt_three_halves.le, Real.sq_sqrt (by norm_num)]

private lemma kernelWeight_eq (K p₀ σ s : ℝ) :
    kernelWeight K p₀ σ s = Real.exp (-s ^ 2 / (2 * σ ^ 2)) * ((8 * p₀ ^ 3 / K) *
      ((3 - 2 * Real.cosh (2 * p₀ * s) ^ 2) / Real.cosh (2 * p₀ * s) ^ 4)) := by
  have hc : Real.cosh (2 * p₀ * s) ≠ 0 := (Real.cosh_pos _).ne'
  dsimp [kernelWeight]; field_simp [hc]

private lemma kernelWeight_pos_of_mem_Ioo {K p₀ σ s : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hs0 : 0 < s) (hsa : s < kernelSwitch p₀) :
    0 < kernelWeight K p₀ σ s := by
  have hcosh_lt : Real.cosh (2 * p₀ * s) < Real.cosh (2 * p₀ * kernelSwitch p₀) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by positivity),
      abs_of_pos (mul_pos (by positivity) (kernelSwitch_pos hp₀))]
    exact mul_lt_mul_of_pos_left hsa (by positivity)
  have hsq_lt : Real.cosh (2 * p₀ * s) ^ 2 < 3 / 2 :=
    (pow_lt_pow_left₀ hcosh_lt (Real.cosh_pos _).le two_ne_zero).trans_eq
      (cosh_two_mul_kernelSwitch_sq hp₀)
  rw [kernelWeight_eq]
  exact mul_pos (Real.exp_pos _)
    (mul_pos (by positivity) (div_pos (by linarith) (pow_pos (Real.cosh_pos _) 4)))

private lemma kernelWeight_neg_of_gt {K p₀ σ s : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hsa : kernelSwitch p₀ < s) :
    kernelWeight K p₀ σ s < 0 := by
  have ha := kernelSwitch_pos hp₀
  have hcosh_gt : Real.cosh (2 * p₀ * kernelSwitch p₀) < Real.cosh (2 * p₀ * s) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos (by positivity) ha),
      abs_of_pos (mul_pos (by positivity) (ha.trans hsa))]
    exact mul_lt_mul_of_pos_left hsa (by positivity)
  have hsq_gt : 3 / 2 < Real.cosh (2 * p₀ * s) ^ 2 :=
    (cosh_two_mul_kernelSwitch_sq hp₀).symm.trans_lt
      (pow_lt_pow_left₀ hcosh_gt (Real.cosh_pos _).le two_ne_zero)
  rw [kernelWeight_eq]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.cosh_pos _) 4)))

private lemma mul_tanh_lt_mul_tanh {u v t : ℝ} (hu : 0 < u) (huv : u < v) (ht : 0 < t) :
    u * Real.tanh (t * u) < v * Real.tanh (t * v) := by
  have hp : 0 < Real.tanh (t * u) := by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (mul_pos ht hu)
  exact (mul_lt_mul_of_pos_right huv hp).trans
    (mul_lt_mul_of_pos_left (Real.tanh_strictMono (mul_lt_mul_of_pos_left huv ht)) (hu.trans huv))

private lemma hasDerivAt_cosh_ratio (u v t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cosh (τ * u) / Real.cosh (τ * v))
      ((Real.cosh (t * u) / Real.cosh (t * v)) *
        (u * Real.tanh (t * u) - v * Real.tanh (t * v))) t := by
  have hu := (((hasDerivAt_id' t).mul_const u).congr_deriv (one_mul u)).cosh
  have hv := (((hasDerivAt_id' t).mul_const v).congr_deriv (one_mul v)).cosh
  convert hu.div hv (Real.cosh_pos _).ne' using 1
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos _).ne', (Real.cosh_pos _).ne']

private lemma continuous_cosh_ratio (u v : ℝ) :
    Continuous (fun τ : ℝ ↦ Real.cosh (τ * u) / Real.cosh (τ * v)) :=
  (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).div
    (Real.continuous_cosh.comp (continuous_id.mul continuous_const)) fun _ ↦ (Real.cosh_pos _).ne'

private lemma strictAntiOn_cosh_ratio {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    StrictAntiOn (fun t : ℝ ↦ Real.cosh (t * u) / Real.cosh (t * v)) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_cosh_ratio u v).continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht; rw [(hasDerivAt_cosh_ratio u v t).deriv]
    exact mul_neg_of_pos_of_neg (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (sub_neg.mpr (mul_tanh_lt_mul_tanh hu huv ht))

private lemma strictMonoOn_cosh_ratio {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    StrictMonoOn (fun t : ℝ ↦ Real.cosh (t * u) / Real.cosh (t * v)) (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_cosh_ratio u v).continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht; rw [(hasDerivAt_cosh_ratio u v t).deriv]
    exact mul_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (sub_pos.mpr (mul_tanh_lt_mul_tanh hv hvu ht))

private noncomputable def kernelRatioQ (K p₀ σ t₀ : ℝ) : ℝ :=
  melnikovKernelGDeriv K p₀ σ t₀ /
    (2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) * Real.cosh (t₀ * kernelSwitch p₀ / σ ^ 2))

private lemma kernelRatioQ_eq_integral (K p₀ σ t₀ : ℝ) :
    kernelRatioQ K p₀ σ t₀ =
      ∫ s in Set.Ioi (0 : ℝ),
        (Real.cosh (t₀ * s / σ ^ 2) / Real.cosh (t₀ * kernelSwitch p₀ / σ ^ 2)) *
          kernelWeight K p₀ σ s := by
  dsimp [kernelRatioQ]
  rw [melnikovKernelGDeriv_apply,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (Real.exp_pos _).ne'),
    div_eq_inv_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  dsimp [kernelWeight]; ring

private lemma kernelRatioQ_strictAntiOn {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    StrictAntiOn (kernelRatioQ K p₀ σ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  let a := kernelSwitch p₀
  have ha_pos : 0 < a := kernelSwitch_pos hp₀
  let F : ℝ → ℝ → ℝ := fun τ s ↦
    (Real.cosh (τ * s / σ ^ 2) / Real.cosh (τ * a / σ ^ 2)) * kernelWeight K p₀ σ s
  have hF_int : ∀ τ : ℝ, IntegrableOn (F τ) (Set.Ioi 0) volume := fun τ ↦ by
    rw [show F τ = fun s ↦ (1 / Real.cosh (τ * a / σ ^ 2)) * (Real.cosh (τ * s / σ ^ 2) *
        Real.exp (-s ^ 2 / (2 * σ ^ 2)) * ((8 * p₀ ^ 3 / K) *
          (3 / Real.cosh (2 * p₀ * s) ^ 4 - 2 / Real.cosh (2 * p₀ * s) ^ 2))) from
      funext fun s ↦ by dsimp [F, kernelWeight]; ring]
    exact (integrableOn_melnikovKernelGDeriv hK hp₀ hσ τ).const_mul _
  let D : ℝ → ℝ := fun s ↦ F t₁ s - F t₂ s
  have hratio_gt : ∀ s : ℝ, 0 < s → s < a →
      Real.cosh (t₂ * s / σ ^ 2) / Real.cosh (t₂ * a / σ ^ 2) <
        Real.cosh (t₁ * s / σ ^ 2) / Real.cosh (t₁ * a / σ ^ 2) := fun s hs hsa ↦ by
    simpa [mul_div_assoc] using strictAntiOn_cosh_ratio (div_pos hs (sq_pos_of_pos hσ))
      (div_lt_div_of_pos_right hsa (sq_pos_of_pos hσ)) ht₁ ht₂ hlt
  have hD_nonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ D s := fun s hs ↦ by
    have hs_pos : 0 < s := mem_Ioi.mp hs
    rcases lt_trichotomy s a with hsa | rfl | has
    · dsimp [D, F]; rw [← sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hratio_gt s hs_pos hsa).le)
        (kernelWeight_pos_of_mem_Ioo hK hp₀ hs_pos hsa).le
    · simp [D, F, div_self (Real.cosh_pos _).ne']
    · have hle : Real.cosh (t₁ * s / σ ^ 2) / Real.cosh (t₁ * a / σ ^ 2) ≤
          Real.cosh (t₂ * s / σ ^ 2) / Real.cosh (t₂ * a / σ ^ 2) := by
        simpa [mul_div_assoc] using (strictMonoOn_cosh_ratio (div_pos ha_pos (sq_pos_of_pos hσ))
          (div_lt_div_of_pos_right has (sq_pos_of_pos hσ)) ht₁ ht₂ hlt).le
      dsimp [D, F]; rw [← sub_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (kernelWeight_neg_of_gt hK hp₀ has).le
  have hD_pos : ∀ s ∈ Set.Ioo (0 : ℝ) a, 0 < D s := fun s hs ↦ by
    dsimp [D, F]; rw [← sub_mul]
    exact mul_pos (sub_pos.mpr (hratio_gt s hs.1 hs.2))
      (kernelWeight_pos_of_mem_Ioo hK hp₀ hs.1 hs.2)
  have hpos_int : 0 < ∫ s in Set.Ioi (0 : ℝ), D s := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hD_nonneg) ((hF_int t₁).sub (hF_int t₂))]
    exact (by simpa [Real.volume_Ioo] using ha_pos : 0 < volume (Set.Ioo (0 : ℝ) a)).trans_le
      (measure_mono fun s hs ↦ ⟨(hD_pos s hs).ne', hs.1⟩)
  rw [show ∫ s in Set.Ioi (0 : ℝ), D s = kernelRatioQ K p₀ σ t₁ - kernelRatioQ K p₀ σ t₂ by
    rw [kernelRatioQ_eq_integral, kernelRatioQ_eq_integral,
      ← MeasureTheory.integral_sub (hF_int t₁) (hF_int t₂)]] at hpos_int
  linarith

private lemma kernelRatioQ_pos_iff {K p₀ σ t₀ : ℝ} :
    (0 < kernelRatioQ K p₀ σ t₀ ↔ 0 < melnikovKernelGDeriv K p₀ σ t₀) ∧
    (kernelRatioQ K p₀ σ t₀ < 0 ↔ melnikovKernelGDeriv K p₀ σ t₀ < 0) ∧
    (kernelRatioQ K p₀ σ t₀ = 0 ↔ melnikovKernelGDeriv K p₀ σ t₀ = 0) := by
  have hden : 0 < 2 * Real.exp (-t₀ ^ 2 / (2 * σ ^ 2)) *
      Real.cosh (t₀ * kernelSwitch p₀ / σ ^ 2) := by positivity
  dsimp [kernelRatioQ]
  exact ⟨div_pos_iff_of_pos_right hden,
    ⟨fun h ↦ by by_contra hge; push Not at hge; exact h.not_ge (div_nonneg hge hden.le),
      fun h ↦ div_neg_of_neg_of_pos h hden⟩,
    div_eq_zero_iff.trans ⟨fun h ↦ h.resolve_right hden.ne', Or.inl⟩⟩

/-- Strict positivity `melnikovKernelGDeriv K p₀ σ 0 > 0` for `0 < K`, `0 < p₀`, `0 < σ`. -/
theorem melnikovKernelGDeriv_zero_pos {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    0 < melnikovKernelGDeriv K p₀ σ 0 := by
  by_contra hle; push Not at hle
  have hQ0 : kernelRatioQ K p₀ σ 0 ≤ 0 :=
    le_of_not_gt fun hgt ↦ absurd (kernelRatioQ_pos_iff.1.mp hgt) hle.not_gt
  have hderiv_neg : ∀ t > 0, melnikovKernelGDeriv K p₀ σ t < 0 := fun t ht ↦
    kernelRatioQ_pos_iff.2.1.mp ((kernelRatioQ_strictAntiOn hK hp₀ hσ le_rfl ht.le ht).trans_le hQ0)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (melnikovKernelG K p₀ σ)
    (melnikovKernelGDeriv K p₀ σ) zero_lt_one
    (fun t _ ↦ (hasDerivAt_melnikovKernelG hK hp₀ hσ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_melnikovKernelG hK hp₀ hσ t)
  rw [melnikovKernelG_zero, sub_zero, sub_zero, div_one] at hslope
  linarith [hderiv_neg c hc.1, melnikovKernelG_pos_of_pos hK hp₀ hσ zero_lt_one]

/-- Existence of `t_neg > 1` with `melnikovKernelGDeriv K p₀ σ t_neg < 0`. -/
theorem exists_gt_one_melnikovKernelGDeriv_neg {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    ∃ t_neg > 1, melnikovKernelGDeriv K p₀ σ t_neg < 0 := by
  have hG1 := melnikovKernelG_pos_of_pos hK hp₀ hσ zero_lt_one
  have hev : ∀ᶠ t in atTop, melnikovKernelG K p₀ σ t < melnikovKernelG K p₀ σ 1 :=
    (Metric.tendsto_nhds.mp (tendsto_melnikovKernelG_atTop hK hp₀ hσ)
      (melnikovKernelG K p₀ σ 1) hG1).mono fun t ht ↦ by
        rw [Real.dist_eq, sub_zero] at ht; exact (abs_lt.mp ht).2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  let T : ℝ := max T₁ 2
  have hT_gt : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_right T₁ 2)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (melnikovKernelG K p₀ σ)
    (melnikovKernelGDeriv K p₀ σ) hT_gt
    (fun t _ ↦ (hasDerivAt_melnikovKernelG hK hp₀ hσ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_melnikovKernelG hK hp₀ hσ t)
  refine ⟨c, hc.1, ?_⟩
  rw [hslope]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hT₁ T (le_max_left T₁ 2))) (sub_pos.mpr hT_gt)

private lemma continuous_kernelRatioQ {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Continuous (kernelRatioQ K p₀ σ) :=
  (continuous_melnikovKernelGDeriv hK hp₀ hσ).div
    ((continuous_const.mul (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))).mul
      (Real.continuous_cosh.comp ((continuous_id.mul continuous_const).div_const _)))
    fun _ ↦ by positivity

/-- Existence and uniqueness of the positive critical point `t_star > 0` of
`melnikovKernelGDeriv K p₀ σ`, together with its global sign structure on `[0, ∞)`. -/
theorem exists_unique_melnikovKernelGDeriv_zero_pos {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    ∃ t_star : ℝ, 0 < t_star ∧
      melnikovKernelGDeriv K p₀ σ t_star = 0 ∧
      (∀ t ∈ Set.Ico 0 t_star, 0 < melnikovKernelGDeriv K p₀ σ t) ∧
      (∀ t ∈ Set.Ioi t_star, melnikovKernelGDeriv K p₀ σ t < 0) ∧
      (∀ t : ℝ, 0 ≤ t → melnikovKernelGDeriv K p₀ σ t = 0 → t = t_star) := by
  obtain ⟨t_neg, ht_neg_gt, ht_neg⟩ := exists_gt_one_melnikovKernelGDeriv_neg hK hp₀ hσ
  have hQ0 := kernelRatioQ_pos_iff.1.mpr (melnikovKernelGDeriv_zero_pos hK hp₀ hσ)
  have hQt := kernelRatioQ_pos_iff.2.1.mpr ht_neg
  obtain ⟨t_star, ht_mem, hQ_star⟩ := intermediate_value_Icc' (zero_lt_one.trans ht_neg_gt).le
    (continuous_kernelRatioQ hK hp₀ hσ).continuousOn ⟨hQt.le, hQ0.le⟩
  have ht_star_pos : 0 < t_star :=
    lt_of_le_of_ne ht_mem.1 fun h0 ↦ by rw [← h0] at hQ_star; linarith
  have hpos_Ico : ∀ t ∈ Set.Ico 0 t_star, 0 < melnikovKernelGDeriv K p₀ σ t := fun t ht ↦ by
    have hQt' := kernelRatioQ_strictAntiOn hK hp₀ hσ ht.1 ht_star_pos.le ht.2
    rw [hQ_star] at hQt'; exact kernelRatioQ_pos_iff.1.mp hQt'
  have hneg_Ioi : ∀ t ∈ Set.Ioi t_star, melnikovKernelGDeriv K p₀ σ t < 0 := fun t ht ↦ by
    have hQt' := kernelRatioQ_strictAntiOn hK hp₀ hσ ht_star_pos.le (ht_star_pos.trans ht).le ht
    rw [hQ_star] at hQt'; exact kernelRatioQ_pos_iff.2.1.mp hQt'
  refine ⟨t_star, ht_star_pos, kernelRatioQ_pos_iff.2.2.mp hQ_star, hpos_Ico, hneg_Ioi,
    fun t ht hz ↦ (lt_trichotomy t t_star).elim (fun hlt ↦ absurd hz (hpos_Ico t ⟨ht, hlt⟩).ne')
      fun h ↦ h.elim id fun hgt ↦ absurd hz (hneg_Ioi t hgt).ne⟩

/-- Unique positive peak time `t_star > 0` maximizing `melnikovKernelG K p₀ σ`. -/
noncomputable def melnikovPeakTime (K p₀ σ : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < p₀ ∧ 0 < σ then
    (exists_unique_melnikovKernelGDeriv_zero_pos h.1 h.2.1 h.2.2).choose
  else 0

/-- Defining equation for `melnikovPeakTime`. -/
theorem melnikovPeakTime_def (K p₀ σ : ℝ) :
    melnikovPeakTime K p₀ σ = if h : 0 < K ∧ 0 < p₀ ∧ 0 < σ then
      (exists_unique_melnikovKernelGDeriv_zero_pos h.1 h.2.1 h.2.2).choose else 0 := by
  unfold melnikovPeakTime; rfl

/-- Strict positivity `0 < melnikovPeakTime K p₀ σ` for `0 < K`, `0 < p₀`, `0 < σ`. -/
theorem melnikovPeakTime_pos {K p₀ σ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    0 < melnikovPeakTime K p₀ σ := by
  simp only [melnikovPeakTime_def, hK, hp₀, hσ, and_self, ↓reduceDIte]
  exact (exists_unique_melnikovKernelGDeriv_zero_pos hK hp₀ hσ).choose_spec.1

/-- Critical-point condition `melnikovKernelGDeriv K p₀ σ (melnikovPeakTime K p₀ σ) = 0`. -/
theorem melnikovKernelGDeriv_melnikovPeakTime {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    melnikovKernelGDeriv K p₀ σ (melnikovPeakTime K p₀ σ) = 0 := by
  simp only [melnikovPeakTime_def, hK, hp₀, hσ, and_self, ↓reduceDIte]
  exact (exists_unique_melnikovKernelGDeriv_zero_pos hK hp₀ hσ).choose_spec.2.1

/-- Uniqueness of the nonnegative critical point of `melnikovKernelGDeriv`. -/
theorem melnikovPeakTime_eq_of_zero {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t)
    (hzero : melnikovKernelGDeriv K p₀ σ t = 0) : t = melnikovPeakTime K p₀ σ := by
  simp only [melnikovPeakTime_def, hK, hp₀, hσ, and_self, ↓reduceDIte]
  exact (exists_unique_melnikovKernelGDeriv_zero_pos hK hp₀ hσ).choose_spec.2.2.2.2 t ht hzero

/-- Positivity of `melnikovKernelGDeriv` on `[0, melnikovPeakTime K p₀ σ)`. -/
theorem melnikovKernelGDeriv_pos_of_mem_Ico {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (melnikovPeakTime K p₀ σ)) : 0 < melnikovKernelGDeriv K p₀ σ t := by
  simp only [melnikovPeakTime_def, hK, hp₀, hσ, and_self, ↓reduceDIte] at ht
  exact (exists_unique_melnikovKernelGDeriv_zero_pos hK hp₀ hσ).choose_spec.2.2.1 t ht

/-- Negativity of `melnikovKernelGDeriv` on `(melnikovPeakTime K p₀ σ, ∞)`. -/
theorem melnikovKernelGDeriv_neg_of_gt {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) {t : ℝ}
    (ht : melnikovPeakTime K p₀ σ < t) : melnikovKernelGDeriv K p₀ σ t < 0 := by
  simp only [melnikovPeakTime_def, hK, hp₀, hσ, and_self, ↓reduceDIte] at ht
  exact (exists_unique_melnikovKernelGDeriv_zero_pos hK hp₀ hσ).choose_spec.2.2.2.1 t ht

/-- `melnikovKernelG K p₀ σ` is strictly increasing on `[0, melnikovPeakTime K p₀ σ]`. -/
theorem melnikovKernelG_strictMonoOn_Icc {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    StrictMonoOn (melnikovKernelG K p₀ σ) (Set.Icc 0 (melnikovPeakTime K p₀ σ)) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 (melnikovPeakTime K p₀ σ))
    (fun t _ ↦ (hasDerivAt_melnikovKernelG hK hp₀ hσ t).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hasDerivAt_melnikovKernelG hK hp₀ hσ t).deriv]
      exact melnikovKernelGDeriv_pos_of_mem_Ico hK hp₀ hσ ⟨ht.1.le, ht.2⟩

/-- `melnikovKernelG K p₀ σ` is strictly decreasing on `[melnikovPeakTime K p₀ σ, ∞)`. -/
theorem melnikovKernelG_strictAntiOn_Ici {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    StrictAntiOn (melnikovKernelG K p₀ σ) (Set.Ici (melnikovPeakTime K p₀ σ)) :=
  strictAntiOn_of_deriv_neg (convex_Ici (melnikovPeakTime K p₀ σ))
    (fun t _ ↦ (hasDerivAt_melnikovKernelG hK hp₀ hσ t).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hasDerivAt_melnikovKernelG hK hp₀ hσ t).deriv]
      exact melnikovKernelGDeriv_neg_of_gt hK hp₀ hσ ht

/-- Global maximum `G_max(K, p₀, σ) = melnikovKernelG K p₀ σ (melnikovPeakTime K p₀ σ)`. -/
noncomputable def melnikovKernelMax (K p₀ σ : ℝ) : ℝ :=
  melnikovKernelG K p₀ σ (melnikovPeakTime K p₀ σ)

/-- Defining function equation for `melnikovKernelMax`. -/
theorem melnikovKernelMax_def (K p₀ : ℝ) :
    melnikovKernelMax K p₀ = fun σ ↦ melnikovKernelG K p₀ σ (melnikovPeakTime K p₀ σ) := by
  unfold melnikovKernelMax; rfl

/-- Applied evaluation formula for `melnikovKernelMax`. -/
theorem melnikovKernelMax_apply (K p₀ σ : ℝ) :
    melnikovKernelMax K p₀ σ = melnikovKernelG K p₀ σ (melnikovPeakTime K p₀ σ) := by
  unfold melnikovKernelMax; rfl

/-- Strict positivity `0 < melnikovKernelMax K p₀ σ` for `0 < K`, `0 < p₀`, `0 < σ`. -/
theorem melnikovKernelMax_pos {K p₀ σ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    0 < melnikovKernelMax K p₀ σ :=
  melnikovKernelMax_apply K p₀ σ ▸ melnikovKernelG_pos_of_pos hK hp₀ hσ
    (melnikovPeakTime_pos hK hp₀ hσ)

/-- Global upper bound `melnikovKernelG K p₀ σ t₀ ≤ melnikovKernelMax K p₀ σ` for all `t₀`. -/
theorem melnikovKernelG_le_melnikovKernelMax {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (t₀ : ℝ) :
    melnikovKernelG K p₀ σ t₀ ≤ melnikovKernelMax K p₀ σ := by
  rw [melnikovKernelMax_apply]
  have ht_star := melnikovPeakTime_pos hK hp₀ hσ
  have hmax := melnikovKernelG_pos_of_pos hK hp₀ hσ ht_star
  rcases le_or_gt t₀ 0 with ht0 | ht0
  · exact eq_or_lt_of_le ht0 |>.elim (fun h ↦ by rw [h, melnikovKernelG_zero]; exact hmax.le)
      fun h ↦ ((melnikovKernelG_neg_of_neg hK hp₀ hσ h).trans hmax).le
  · rcases le_or_gt t₀ (melnikovPeakTime K p₀ σ) with hle | hgt
    · exact (melnikovKernelG_strictMonoOn_Icc hK hp₀ hσ).monotoneOn
        ⟨ht0.le, hle⟩ ⟨ht_star.le, le_rfl⟩ hle
    · exact (melnikovKernelG_strictAntiOn_Ici hK hp₀ hσ le_rfl hgt.le hgt).le

/-- Uniqueness of the global maximizer:
`melnikovKernelG K p₀ σ t₀ = melnikovKernelMax K p₀ σ ↔ t₀ = melnikovPeakTime K p₀ σ`. -/
theorem melnikovKernelG_eq_melnikovKernelMax_iff {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (t₀ : ℝ) :
    melnikovKernelG K p₀ σ t₀ = melnikovKernelMax K p₀ σ ↔ t₀ = melnikovPeakTime K p₀ σ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, melnikovKernelMax_apply]⟩
  rw [melnikovKernelMax_apply] at heq
  have ht_star := melnikovPeakTime_pos hK hp₀ hσ
  have hmax := melnikovKernelG_pos_of_pos hK hp₀ hσ ht_star
  rcases le_or_gt t₀ 0 with ht0 | ht0
  · rcases eq_or_lt_of_le ht0 with rfl | ht_neg
    · rw [melnikovKernelG_zero] at heq; linarith
    · linarith [melnikovKernelG_neg_of_neg hK hp₀ hσ ht_neg]
  · rcases lt_trichotomy t₀ (melnikovPeakTime K p₀ σ) with hlt | rfl | hgt
    · exact absurd heq (melnikovKernelG_strictMonoOn_Icc hK hp₀ hσ ⟨ht0.le, hlt.le⟩
        ⟨ht_star.le, le_rfl⟩ hlt).ne
    · rfl
    · linarith [melnikovKernelG_strictAntiOn_Ici hK hp₀ hσ le_rfl hgt.le hgt]

end MelnikovUnimodality

/-! ### 2. `M_max`, Critical Amplitude `A_crit`, and Zero-Count Trichotomy -/

section ThresholdTrichotomy

/-- Global maximum `M_max(A, σ) = A * G_max(K, p₀, σ) - κ * A_lobe` (Eq. (38)). -/
noncomputable def kpoMelnikovMax (K p₀ κ A σ : ℝ) : ℝ :=
  A * melnikovKernelMax K p₀ σ - κ * canonicalLobeArea K p₀

/-- Defining function equation for `kpoMelnikovMax`. -/
theorem kpoMelnikovMax_def (K p₀ κ A : ℝ) :
    kpoMelnikovMax K p₀ κ A = fun σ ↦
      A * melnikovKernelMax K p₀ σ - κ * canonicalLobeArea K p₀ := by unfold kpoMelnikovMax; rfl

/-- Applied evaluation formula for `kpoMelnikovMax`. -/
@[simp] theorem kpoMelnikovMax_apply (K p₀ κ A σ : ℝ) :
    kpoMelnikovMax K p₀ κ A σ = A * melnikovKernelMax K p₀ σ - κ * canonicalLobeArea K p₀ := by
  unfold kpoMelnikovMax; rfl

/-- Leading-order critical gate amplitude `A_crit(σ) = κ * A_lobe / G_max(K, p₀, σ)`. -/
noncomputable def kpoCriticalAmplitude (K p₀ κ σ : ℝ) : ℝ :=
  κ * canonicalLobeArea K p₀ / melnikovKernelMax K p₀ σ

/-- Defining function equation for `kpoCriticalAmplitude`. -/
theorem kpoCriticalAmplitude_def (K p₀ κ : ℝ) :
    kpoCriticalAmplitude K p₀ κ = fun σ ↦
      κ * canonicalLobeArea K p₀ / melnikovKernelMax K p₀ σ := by
  unfold kpoCriticalAmplitude; rfl

/-- Applied evaluation formula for `kpoCriticalAmplitude`. -/
@[simp] theorem kpoCriticalAmplitude_apply (K p₀ κ σ : ℝ) :
    kpoCriticalAmplitude K p₀ κ σ = κ * canonicalLobeArea K p₀ / melnikovKernelMax K p₀ σ := by
  unfold kpoCriticalAmplitude; rfl

/-- Global upper bound on the KPO gate Melnikov function when `0 ≤ A`. -/
theorem aperiodicMelnikov_kpoGatePerturbation_le_max (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hA : 0 ≤ A) (t₀ : ℝ) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ ≤
      kpoMelnikovMax K p₀ κ A σ := by
  rw [aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ.ne' t₀, kpoMelnikovMax_apply]
  have hle := melnikovKernelG_le_melnikovKernelMax hK hp₀ hσ t₀; gcongr

/-- Exact attainment of `kpoMelnikovMax` at `t₀ = melnikovPeakTime K p₀ σ`. -/
theorem kpoMelnikovMax_attained (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ)
        (melnikovPeakTime K p₀ σ) =
      kpoMelnikovMax K p₀ κ A σ := by
  rw [aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ.ne' (melnikovPeakTime K p₀ σ),
    kpoMelnikovMax_apply, melnikovKernelMax_apply]

/-- Strict positivity of `kpoCriticalAmplitude` when `0 < K`, `0 < p₀`, `0 < σ`, `0 < κ`. -/
theorem kpoCriticalAmplitude_pos {K p₀ κ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 < κ) :
    0 < kpoCriticalAmplitude K p₀ κ σ := by
  rw [kpoCriticalAmplitude_apply]
  exact div_pos (mul_pos hκ (canonicalLobeArea_pos hK hp₀)) (melnikovKernelMax_pos hK hp₀ hσ)

/-- Linearity of `kpoCriticalAmplitude` in the single-photon dissipation rate `κ`. -/
theorem kpoCriticalAmplitude_linear_kappa (K p₀ c κ σ : ℝ) :
    kpoCriticalAmplitude K p₀ (c * κ) σ = c * kpoCriticalAmplitude K p₀ κ σ := by
  rw [kpoCriticalAmplitude_apply, kpoCriticalAmplitude_apply]; ring

/-- `kpoMelnikovMax K p₀ κ A σ < 0 ↔ A < kpoCriticalAmplitude K p₀ κ σ`. -/
theorem kpoMelnikovMax_lt_zero_iff {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (κ A : ℝ) :
    kpoMelnikovMax K p₀ κ A σ < 0 ↔ A < kpoCriticalAmplitude K p₀ κ σ := by
  rw [kpoMelnikovMax_apply, kpoCriticalAmplitude_apply, sub_neg,
    lt_div_iff₀ (melnikovKernelMax_pos hK hp₀ hσ)]

/-- `kpoMelnikovMax K p₀ κ A σ = 0 ↔ A = kpoCriticalAmplitude K p₀ κ σ`. -/
theorem kpoMelnikovMax_eq_zero_iff {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (κ A : ℝ) :
    kpoMelnikovMax K p₀ κ A σ = 0 ↔ A = kpoCriticalAmplitude K p₀ κ σ := by
  rw [kpoMelnikovMax_apply, kpoCriticalAmplitude_apply, sub_eq_zero,
    eq_div_iff (melnikovKernelMax_pos hK hp₀ hσ).ne']

/-- `0 < kpoMelnikovMax K p₀ κ A σ ↔ kpoCriticalAmplitude K p₀ κ σ < A`. -/
theorem kpoMelnikovMax_gt_zero_iff {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (κ A : ℝ) :
    0 < kpoMelnikovMax K p₀ κ A σ ↔ kpoCriticalAmplitude K p₀ κ σ < A := by
  rw [kpoMelnikovMax_apply, kpoCriticalAmplitude_apply, sub_pos,
    div_lt_iff₀ (melnikovKernelMax_pos hK hp₀ hσ)]

/-- Exact `t₀`-derivative of `Dynamics.aperiodicMelnikov` along the KPO gate perturbation. -/
theorem hasDerivAt_aperiodicMelnikov_kpoGatePerturbation (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (t₀ : ℝ) :
    HasDerivAt
      (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ))
      (A * melnikovKernelGDeriv K p₀ σ t₀) t₀ := by
  rw [show Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) =
      fun τ ↦ A * melnikovKernelG K p₀ σ τ - κ * canonicalLobeArea K p₀ from
    funext fun τ ↦ aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ.ne' τ]
  exact ((hasDerivAt_melnikovKernelG hK hp₀ hσ t₀).const_mul A).sub_const
    (κ * canonicalLobeArea K p₀)

/-- Sub-threshold regime (`A < A_crit`): `M` is bounded by `kpoMelnikovMax < 0` and zero-free. -/
theorem kpo_melnikov_no_zeros_of_lt_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (_hκ : 0 < κ) (hA : 0 < A)
    (hA_lt : A < kpoCriticalAmplitude K p₀ κ σ) :
    ∀ t₀ : ℝ,
      Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ ≤
          kpoMelnikovMax K p₀ κ A σ ∧
        Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ <
          0 := fun t₀ ↦
  let hle := aperiodicMelnikov_kpoGatePerturbation_le_max κ Δ A hK hp₀ hσ hA.le t₀
  ⟨hle, hle.trans_lt ((kpoMelnikovMax_lt_zero_iff hK hp₀ hσ κ A).mpr hA_lt)⟩

/-- Critical threshold (`A = A_crit`, `κ > 0`): unique tangential zero at `melnikovPeakTime`. -/
theorem kpo_melnikov_unique_tangential_zero_of_eq_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 < κ)
    (hA_eq : A = kpoCriticalAmplitude K p₀ κ σ) :
    (∀ t₀ : ℝ,
      Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
          0 ↔
        t₀ = melnikovPeakTime K p₀ σ) ∧
      HasDerivAt
        (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ))
        0 (melnikovPeakTime K p₀ σ) := by
  have hA_pos : 0 < A := hA_eq ▸ kpoCriticalAmplitude_pos hK hp₀ hσ hκ
  have hcrit_eq : κ * canonicalLobeArea K p₀ = A * melnikovKernelMax K p₀ σ := by
    have h0 := (kpoMelnikovMax_eq_zero_iff hK hp₀ hσ κ A).mpr hA_eq
    rw [kpoMelnikovMax_apply] at h0; linarith
  refine ⟨fun t₀ ↦ ?_, ?_⟩
  · rw [aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ.ne' t₀, hcrit_eq, ← mul_sub,
      mul_eq_zero, or_iff_right hA_pos.ne', sub_eq_zero,
      melnikovKernelG_eq_melnikovKernelMax_iff hK hp₀ hσ]
  · have hd := hasDerivAt_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ
      (melnikovPeakTime K p₀ σ)
    rwa [melnikovKernelGDeriv_melnikovPeakTime hK hp₀ hσ, mul_zero] at hd

/-- Super-threshold dissipative regime (`κ > 0`, `A > A_crit`): exact two simple zeros
`0 < t₁ < melnikovPeakTime K p₀ σ < t₂` with `M'(t₁) > 0` and `M'(t₂) < 0`. -/
theorem kpo_melnikov_two_simple_zeros_of_gt_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 < κ)
    (hA_gt : kpoCriticalAmplitude K p₀ κ σ < A) :
    ∃ t₁ ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ),
      ∃ t₂ ∈ Set.Ioi (melnikovPeakTime K p₀ σ),
        Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
            (kpoGatePerturbation κ Δ A σ) t₁ = 0 ∧
          HasDerivAt
            (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
              (kpoGatePerturbation κ Δ A σ))
            (A * melnikovKernelGDeriv K p₀ σ t₁) t₁ ∧
          0 < A * melnikovKernelGDeriv K p₀ σ t₁ ∧
          Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
            (kpoGatePerturbation κ Δ A σ) t₂ = 0 ∧
          HasDerivAt
            (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
              (kpoGatePerturbation κ Δ A σ))
            (A * melnikovKernelGDeriv K p₀ σ t₂) t₂ ∧
          A * melnikovKernelGDeriv K p₀ σ t₂ < 0 ∧
          (∀ t₀ : ℝ,
            Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
                (kpoGatePerturbation κ Δ A σ) t₀ = 0 ↔
              t₀ = t₁ ∨ t₀ = t₂) ∧
          (∀ t ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ),
            Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
                (kpoGatePerturbation κ Δ A σ) t = 0 →
              t = t₁) ∧
          (∀ t ∈ Set.Ioi (melnikovPeakTime K p₀ σ),
            Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
                (kpoGatePerturbation κ Δ A σ) t = 0 →
              t = t₂) := by
  let M := Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ)
  have hA_pos : 0 < A := (kpoCriticalAmplitude_pos hK hp₀ hσ hκ).trans hA_gt
  have hmax_pos := (kpoMelnikovMax_gt_zero_iff hK hp₀ hσ κ A).mpr hA_gt
  have hlobe_pos : 0 < κ * canonicalLobeArea K p₀ := mul_pos hκ (canonicalLobeArea_pos hK hp₀)
  have ht_star := melnikovPeakTime_pos hK hp₀ hσ
  have hM_eq : ∀ t, M t = A * melnikovKernelG K p₀ σ t - κ * canonicalLobeArea K p₀ :=
    fun t ↦ aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ.ne' t
  have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ t).continuousAt
  have hM0 : M 0 < 0 := by rw [hM_eq, melnikovKernelG_zero]; linarith
  have hMstar : 0 < M (melnikovPeakTime K p₀ σ) := by
    change 0 < Dynamics.aperiodicMelnikov _ _ _; rwa [kpoMelnikovMax_attained κ Δ A hK hp₀ hσ]
  have hM_mono : StrictMonoOn M (Set.Icc 0 (melnikovPeakTime K p₀ σ)) := fun x hx y hy hxy ↦ by
    rw [hM_eq, hM_eq]; nlinarith [melnikovKernelG_strictMonoOn_Icc hK hp₀ hσ hx hy hxy]
  have hM_anti : StrictAntiOn M (Set.Ici (melnikovPeakTime K p₀ σ)) := fun x hx y hy hxy ↦ by
    rw [hM_eq, hM_eq]; nlinarith [melnikovKernelG_strictAntiOn_Ici hK hp₀ hσ hx hy hxy]
  obtain ⟨t₁, ht₁_mem, ht₁_zero⟩ :=
    intermediate_value_Icc ht_star.le hM_cont.continuousOn ⟨hM0.le, hMstar.le⟩
  have ht₁_Ioo : t₁ ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ) :=
    ⟨lt_of_le_of_ne ht₁_mem.1 fun h ↦ by rw [← h] at ht₁_zero; linarith,
      lt_of_le_of_ne ht₁_mem.2 fun h ↦ by rw [h] at ht₁_zero; linarith⟩
  have hM_lim : Tendsto M atTop (𝓝 (-(κ * canonicalLobeArea K p₀))) := by
    simpa [mul_zero, zero_sub] using
      (((tendsto_melnikovKernelG_atTop hK hp₀ hσ).const_mul A).sub_const _).congr
        fun t ↦ (hM_eq t).symm
  have hev_neg : ∀ᶠ t in atTop, M t < 0 :=
    (Metric.tendsto_nhds.mp hM_lim (κ * canonicalLobeArea K p₀) hlobe_pos).mono fun t ht ↦ by
      rw [Real.dist_eq] at ht; linarith [(abs_lt.mp ht).2]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev_neg
  let T : ℝ := max T₁ (melnikovPeakTime K p₀ σ + 1)
  have hT_gt : melnikovPeakTime K p₀ σ < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc' hT_gt.le hM_cont.continuousOn
    ⟨(hT₁ T (le_max_left _ _)).le, hMstar.le⟩
  have ht₂_Ioi : t₂ ∈ Set.Ioi (melnikovPeakTime K p₀ σ) :=
    lt_of_le_of_ne ht₂_mem.1 fun h ↦ by rw [← h] at ht₂_zero; linarith
  have huniq₁ : ∀ t ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ), M t = 0 → t = t₁ := fun t ht hMt ↦
    hM_mono.injOn ⟨ht.1.le, ht.2.le⟩ ht₁_mem (hMt.trans ht₁_zero.symm)
  have huniq₂ : ∀ t ∈ Set.Ioi (melnikovPeakTime K p₀ σ), M t = 0 → t = t₂ := fun t ht hMt ↦
    hM_anti.injOn ht.le ht₂_Ioi.le (hMt.trans ht₂_zero.symm)
  refine ⟨t₁, ht₁_Ioo, t₂, ht₂_Ioi, ht₁_zero,
    hasDerivAt_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ t₁,
    mul_pos hA_pos (melnikovKernelGDeriv_pos_of_mem_Ico hK hp₀ hσ ⟨ht₁_Ioo.1.le, ht₁_Ioo.2⟩),
    ht₂_zero, hasDerivAt_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ t₂,
    mul_neg_of_pos_of_neg hA_pos (melnikovKernelGDeriv_neg_of_gt hK hp₀ hσ ht₂_Ioi),
    fun t₀ ↦ ⟨fun hMt₀ ↦ ?_, ?_⟩, huniq₁, huniq₂⟩
  · change M t₀ = 0 at hMt₀
    rcases le_or_gt t₀ 0 with ht0 | ht0
    · rw [hM_eq] at hMt₀
      have hG := eq_or_lt_of_le ht0 |>.elim (fun h ↦ h ▸ (melnikovKernelG_zero K p₀ σ).le)
        fun h ↦ (melnikovKernelG_neg_of_neg hK hp₀ hσ h).le
      exfalso; nlinarith
    · rcases lt_trichotomy t₀ (melnikovPeakTime K p₀ σ) with hlt | rfl | hgt
      · exact Or.inl (huniq₁ t₀ ⟨ht0, hlt⟩ hMt₀)
      · exact absurd hMt₀ hMstar.ne'
      · exact Or.inr (huniq₂ t₀ hgt hMt₀)
  · rintro (rfl | rfl) <;> assumption

/-- Undamped limit (`κ = 0`, `A > 0`): `kpoMelnikovMax > 0` and unique simple zero at `t₀ = 0`. -/
theorem kpo_melnikov_zero_dissipation_always_splits (Δ : ℝ) {K p₀ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hA : 0 < A) :
    0 < kpoMelnikovMax K p₀ 0 A σ ∧
      (∀ t₀ : ℝ,
        Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation 0 Δ A σ) t₀ =
            0 ↔
          t₀ = 0) ∧
      HasDerivAt
        (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation 0 Δ A σ))
        (A * melnikovKernelGDeriv K p₀ σ 0) 0 ∧
      0 < A * melnikovKernelGDeriv K p₀ σ 0 := by
  refine ⟨?_, fun t₀ ↦ ?_, hasDerivAt_aperiodicMelnikov_kpoGatePerturbation 0 Δ A hK hp₀ hσ 0,
    mul_pos hA (melnikovKernelGDeriv_zero_pos hK hp₀ hσ)⟩
  · rw [kpoMelnikovMax_apply, zero_mul, sub_zero]
    exact mul_pos hA (melnikovKernelMax_pos hK hp₀ hσ)
  · rw [aperiodicMelnikov_kpoGatePerturbation 0 Δ A hK hp₀ hσ.ne' t₀, zero_mul, sub_zero,
      mul_eq_zero, or_iff_right hA.ne']
    refine ⟨fun hG ↦ ?_, fun h ↦ h ▸ melnikovKernelG_zero K p₀ σ⟩
    rcases lt_trichotomy t₀ 0 with hlt | rfl | hgt
    · exact absurd hG (melnikovKernelG_neg_of_neg hK hp₀ hσ hlt).ne
    · rfl
    · exact absurd hG (melnikovKernelG_pos_of_pos hK hp₀ hσ hgt).ne'

/-- Super-threshold regime (`0 ≤ κ`, `A > A_crit`): `M_max > 0` yields at least one simple zero
(`Kerr_cat_qubit_Arxiv.tex:1258-1259`). -/
theorem kpo_melnikov_exists_simpleZero_of_gt_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 ≤ κ)
    (hA_gt : kpoCriticalAmplitude K p₀ κ σ < A) :
    0 < kpoMelnikovMax K p₀ κ A σ ∧
      ∃ t₀ d : ℝ,
        Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ =
            0 ∧
          HasDerivAt
            (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
              (kpoGatePerturbation κ Δ A σ)) d t₀ ∧
          d ≠ 0 := by
  have hmax := (kpoMelnikovMax_gt_zero_iff hK hp₀ hσ κ A).mpr hA_gt
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · obtain ⟨_, hzero, hd, hd_pos⟩ := kpo_melnikov_zero_dissipation_always_splits Δ hK hp₀ hσ
      (by simpa [kpoCriticalAmplitude_apply] using hA_gt)
    exact ⟨hmax, 0, A * melnikovKernelGDeriv K p₀ σ 0, (hzero 0).mpr rfl, hd, hd_pos.ne'⟩
  · obtain ⟨t₁, _, _, _, ht₁_zero, hd₁, hd₁_pos, _⟩ :=
      kpo_melnikov_two_simple_zeros_of_gt_critical Δ hK hp₀ hσ hκ_pos hA_gt
    exact ⟨hmax, t₁, A * melnikovKernelGDeriv K p₀ σ t₁, ht₁_zero, hd₁, hd₁_pos.ne'⟩

/-- First-order detuning invariance of the KPO gate Melnikov integral. -/
theorem kpo_melnikov_detuning_invariant (κ Δ₁ Δ₂ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : σ ≠ 0) (t₀ : ℝ) :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ₁ A σ) t₀ =
      Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ₂ A σ) t₀ := by
  rw [aperiodicMelnikov_kpoGatePerturbation κ Δ₁ A hK hp₀ hσ t₀,
    aperiodicMelnikov_kpoGatePerturbation κ Δ₂ A hK hp₀ hσ t₀]

end ThresholdTrichotomy

/-! ### 3. Malhotra–Wiggins Transport and Separation Bridge Theorems -/

section MalhotraWigginsBridge

private lemma kpo_gate_splitting_hypotheses (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    let H := effectiveHamiltonian 0 K p₀
    let U := Metric.ball (0, 0) (Real.sqrt (2 * p₀ / K) + 2)
    let V := Metric.ball (0, 0) (Real.sqrt (2 * p₀ / K) + 3)
    IsOpen U ∧ Bornology.IsBounded U ∧ IsOpen V ∧ closure U ⊆ V ∧ ContDiffOn ℝ 3 H V ∧
      Metric.closedBall (0, 0) (1 : ℝ) ⊆ U ∧
      (∀ t : ℝ, Metric.closedBall (canonicalHomoclinic K p₀ t) (1 : ℝ) ⊆ U) ∧
      Dynamics.IsPlanarHyperbolicSaddle (TauCeti.stdSymplecticForm.hamiltonianVectorField H)
        (0, 0) ∧
      Dynamics.IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) (0, 0)
        (canonicalHomoclinic K p₀) ∧
      TauCeti.stdSymplecticForm.hamiltonianVectorField H (canonicalHomoclinic K p₀ 0) ≠ 0 ∧
      ContDiffOn ℝ 2 (Function.uncurry (kpoGatePerturbation κ Δ A σ)) (Set.univ ×ˢ V) ∧
      ∃ M_g ≥ 0, (∀ t : ℝ, ∀ u ∈ U, ‖kpoGatePerturbation κ Δ A σ t u‖ ≤ M_g) ∧
        (∀ t : ℝ, ∀ u ∈ U,
          ‖fderiv ℝ (Function.uncurry (kpoGatePerturbation κ Δ A σ)) (t, u)‖ ≤ M_g) ∧
        (∀ t : ℝ, ∀ u ∈ U,
          ‖fderiv ℝ (fderiv ℝ (Function.uncurry (kpoGatePerturbation κ Δ A σ))) (t, u)‖ ≤
            M_g) := by
  intro H U V
  obtain ⟨M_g, hMg_nn, hMg_bd⟩ := exists_bound_kpoGatePerturbation κ Δ A hσ.ne'
    (Real.sqrt (2 * p₀ / K) + 2) (by positivity)
  have hu_norm : ∀ u ∈ U, ‖u‖ ≤ Real.sqrt (2 * p₀ / K) + 2 := fun u hu ↦ by
    rw [Metric.mem_ball, show (0, 0) = (0 : ℝ × ℝ) from rfl, dist_zero_right] at hu
    exact hu.le
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.isOpen_ball,
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)),
    (contDiff_effectiveHamiltonian 0 K p₀).of_le le_top |>.contDiffOn,
    Metric.closedBall_subset_ball (by linarith [Real.sqrt_nonneg (2 * p₀ / K)]),
    fun t ↦ by
      have h := canonicalHomoclinic_closedBall_subset_ball (δ₀ := 1) hK hp₀.le t
      rwa [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at h,
    isPlanarHyperbolicSaddle_effectiveHamiltonian_zero (Δ := 0) (K := K) (p₀ := p₀)
      (by simpa using hp₀),
    isHomoclinicOrbit_canonicalHomoclinic hK hp₀, canonicalHomoclinic_nonzero_vel_zero hK hp₀,
    (contDiff_kpoGatePerturbation κ Δ A σ).of_le le_top |>.contDiffOn, M_g, hMg_nn,
    fun t u hu ↦ (hMg_bd t u (hu_norm u hu)).1, fun t u hu ↦ (hMg_bd t u (hu_norm u hu)).2.1,
    fun t u hu ↦ (hMg_bd t u (hu_norm u hu)).2.2⟩

/-- Uniform manifold separation below threshold (`0 < A < A_crit`): for all sufficiently small
`ε > 0`, the perturbed saddle `γ_ε ε` persists and the primary unstable/stable sheets remain
uniformly separated (`d_u ε t₀ < d_s ε t₀`) across all `t₀ : ℝ`. -/
theorem kpo_gate_separated_of_lt_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 < κ) (hA : 0 < A)
    (hA_lt : A < kpoCriticalAmplitude K p₀ κ σ) :
    ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
        Dynamics.IsPerturbedHyperbolicSaddle
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
          (kpoGatePerturbation κ Δ A σ) (0, 0) r₀ C ε (γ_ε ε) ∧
        (∀ t₀ : ℝ, Dynamics.IsPrimaryUnstableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
          (kpoGatePerturbation κ Δ A σ) (canonicalHomoclinic K p₀)
          (Dynamics.normalCrossSectionDir
            (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
            (canonicalHomoclinic K p₀))
          (γ_ε ε) r₀ C_dec α ε t₀ (d_u ε t₀)) ∧
        (∀ t₀ : ℝ, Dynamics.IsPrimaryStableCrossing
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
          (kpoGatePerturbation κ Δ A σ) (canonicalHomoclinic K p₀)
          (Dynamics.normalCrossSectionDir
            (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
            (canonicalHomoclinic K p₀))
          (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
        (∀ t₀ : ℝ, d_u ε t₀ < d_s ε t₀ ∧ d_u ε t₀ ≠ d_s ε t₀) := by
  obtain ⟨hU_open, hU_bdd, hV_open, hUV, hH, hp₀_mem, hu_mem, hsaddle, hhom, hne,
    hg_smooth, M_g, hMg, hg_bd, hg_d1, hg_d2⟩ := kpo_gate_splitting_hypotheses κ Δ A hK hp₀ hσ
  have hno := kpo_melnikov_no_zeros_of_lt_critical Δ hK hp₀ hσ hκ hA hA_lt
  refine Dynamics.aperiodic_melnikov_separated_of_neg_sup hU_open hU_bdd hV_open hUV hH
    zero_lt_one hp₀_mem hu_mem hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
    ⟨-kpoMelnikovMax K p₀ κ A σ, neg_pos.mpr ((kpoMelnikovMax_lt_zero_iff hK hp₀ hσ κ A).mpr hA_lt),
      fun t₀ ↦ by simpa only [neg_neg] using (hno t₀).1⟩

private lemma continuous_deriv_aperiodicMelnikov_kpoGatePerturbation (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) :
    Continuous
      (deriv (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
        (kpoGatePerturbation κ Δ A σ))) :=
  (continuous_const.mul (continuous_melnikovKernelGDeriv hK hp₀ hσ)).congr fun τ ↦
    (hasDerivAt_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ τ).deriv.symm

/-- Transversal homoclinic intersection and global perturbed homoclinic orbit at any simple zero
`(t₀, d)` (`d ≠ 0`) of the KPO gate Melnikov function. -/
theorem kpo_gate_transversal_at_simpleZero (κ Δ A : ℝ) {K p₀ σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) {t₀ d : ℝ}
    (hM_zero :
      Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ) t₀ = 0)
    (hM_deriv :
      HasDerivAt
        (Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀) (kpoGatePerturbation κ Δ A σ))
        d t₀)
    (hd : d ≠ 0) :
    ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0, ∃ C_t > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
        Dynamics.IsPerturbedHyperbolicSaddle
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
          (kpoGatePerturbation κ Δ A σ) (0, 0) r₀ C ε (γ_ε ε) ∧
        ∃ t_ε : ℝ, |t_ε - t₀| ≤ C_t * ε ∧
          d_u ε t_ε = d_s ε t_ε ∧
          deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε ≠ 0 ∧
          ∃ ψ : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt ψ
              (TauCeti.stdSymplecticForm.hamiltonianVectorField
                (effectiveHamiltonian 0 K p₀) (ψ t) +
                ε • kpoGatePerturbation κ Δ A σ t (ψ t)) t) ∧
            ψ t_ε = canonicalHomoclinic K p₀ 0 +
              d_u ε t_ε • Dynamics.normalCrossSectionDir
                (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
                (canonicalHomoclinic K p₀) ∧
            (∀ t : ℝ, ‖ψ t - canonicalHomoclinic K p₀ (t - t_ε)‖ ≤ r₀) ∧
            (∀ t ≤ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε))) ∧
            (∀ t ≥ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε))) := by
  obtain ⟨hU_open, hU_bdd, hV_open, hUV, hH, hp₀_mem, hu_mem, hsaddle, hhom, hne,
    hg_smooth, M_g, hMg, hg_bd, hg_d1, hg_d2⟩ := kpo_gate_splitting_hypotheses κ Δ A hK hp₀ hσ
  exact Dynamics.aperiodic_melnikov_transversal_of_simpleZero hU_open hU_bdd hV_open hUV hH
    zero_lt_one hp₀_mem hu_mem hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
    hM_zero hM_deriv hd
    ((continuous_deriv_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ).continuousAt)

private lemma lift_simpleZero_from_splitting
    {f : ℝ × ℝ → ℝ × ℝ} {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {p₀_eq : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ}
    {ε₀ r₀ C C_dec α : ℝ} {γ_ε : ℝ → ℝ → ℝ × ℝ} {d_u d_s : ℝ → ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hC : 0 < C) (hne : f (u_h 0) ≠ 0)
    (hsplit : ∀ ε ∈ Set.Ioo 0 ε₀,
      Dynamics.IsPerturbedHyperbolicSaddle f g p₀_eq r₀ C ε (γ_ε ε) ∧
      (∀ t₀ : ℝ, Dynamics.IsPrimaryUnstableCrossing f g u_h
        (Dynamics.normalCrossSectionDir f u_h) (γ_ε ε) r₀ C_dec α ε t₀ (d_u ε t₀)) ∧
      (∀ t₀ : ℝ, Dynamics.IsPrimaryStableCrossing f g u_h
        (Dynamics.normalCrossSectionDir f u_h) (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
      (∀ t₀ : ℝ, DifferentiableAt ℝ (fun τ ↦ d_u ε τ - d_s ε τ) t₀ ∧
        |d_u ε t₀ - d_s ε t₀ - ε * Dynamics.aperiodicMelnikov u_h g t₀ /
          Dynamics.euclidNorm2D (f (u_h 0))| ≤ C * ε ^ 2 ∧
        |deriv (fun τ ↦ d_u ε τ - d_s ε τ) t₀ - ε * deriv (Dynamics.aperiodicMelnikov u_h g) t₀ /
          Dynamics.euclidNorm2D (f (u_h 0))| ≤ C * ε ^ 2))
    {t₀ d : ℝ} (hM_zero : Dynamics.aperiodicMelnikov u_h g t₀ = 0)
    (hM_deriv : HasDerivAt (Dynamics.aperiodicMelnikov u_h g) d t₀) (hd : d ≠ 0)
    (hM_cont : ContinuousAt (deriv (Dynamics.aperiodicMelnikov u_h g)) t₀) :
    ∃ ε₁ > 0, ∃ C_t > 0, ε₁ ≤ ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₁,
      ∃ t_ε : ℝ, |t_ε - t₀| ≤ C_t * ε ∧ d_u ε t_ε = d_s ε t_ε ∧
        deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε ≠ 0 ∧
        ∃ ψ : ℝ → ℝ × ℝ, (∀ t : ℝ, HasDerivAt ψ (f (ψ t) + ε • g t (ψ t)) t) ∧
          ψ t_ε = u_h 0 + d_u ε t_ε • Dynamics.normalCrossSectionDir f u_h ∧
          (∀ t : ℝ, ‖ψ t - u_h (t - t_ε)‖ ≤ r₀) ∧
          (∀ t ≤ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε))) ∧
          (∀ t ≥ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε))) := by
  let N₀ := Dynamics.euclidNorm2D (f (u_h 0))
  let M := Dynamics.aperiodicMelnikov u_h g
  have hN₀ : 0 < N₀ := (Dynamics.euclidNorm2D_pos_iff (f (u_h 0))).2 hne
  obtain ⟨δ_d, hδ_d, hball_d⟩ := Metric.mem_nhdsWithin_iff.1
    (Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hM_deriv) (|d| / 2)
      (half_pos (abs_pos.2 hd)))
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.continuousAt_iff.1 hM_cont (|d| / 2)
    (half_pos (abs_pos.2 hd))
  let δ : ℝ := min (δ_d / 2) (δ_c / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ_d) (half_pos hδ_c)
  have hval_bd : ∀ v : ℝ, v ≠ 0 → |v| < δ_d → |M (t₀ + v) - d * v| < (|d| / 2) * |v| :=
    fun v hv0 hv_lt ↦ by
      have hb : dist (slope M t₀ (t₀ + v)) d < |d| / 2 := hball_d
        ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hv_lt), by simp [hv0]⟩
      have hM0 : M t₀ = 0 := hM_zero
      rw [slope_def_field, Real.dist_eq, add_sub_cancel_left, hM0, sub_zero,
        show M (t₀ + v) / v - d = (M (t₀ + v) - d * v) / v by field_simp [hv0], abs_div] at hb
      exact (div_lt_iff₀ (abs_pos.2 hv0)).1 hb
  have h_lin_bd : ∀ u : ℝ, 0 < u → u ≤ δ →
      M (t₀ - u) * M (t₀ + u) < 0 ∧ (|d| / 2) * u < min |M (t₀ - u)| |M (t₀ + u)| := by
    intro u hu hu_le
    have hu_lt : u < δ_d := hu_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_d))
    have hp := hval_bd u hu.ne' (by rwa [abs_of_pos hu])
    have hm := hval_bd (-u) (neg_ne_zero.2 hu.ne') (by rwa [abs_neg, abs_of_pos hu])
    rw [abs_of_pos hu] at hp; rw [abs_neg, abs_of_pos hu, ← sub_eq_add_neg, mul_neg] at hm
    have hp1 := abs_sub_abs_le_abs_sub (d * u) (M (t₀ + u))
    have hm1 := abs_sub_abs_le_abs_sub (-(d * u)) (M (t₀ - u))
    rw [abs_sub_comm, abs_mul, abs_of_pos hu] at hp1
    rw [abs_sub_comm, abs_neg, abs_mul, abs_of_pos hu] at hm1
    refine ⟨?_, lt_min (by linarith only [hm, hm1]) (by linarith only [hp, hp1])⟩
    rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
    · rw [abs_of_neg hd_neg] at hp hm
      exact mul_neg_of_pos_of_neg (by nlinarith only [hu, hd_neg, (abs_lt.1 hm).1])
        (by nlinarith only [hu, hd_neg, (abs_lt.1 hp).2])
    · rw [abs_of_pos hd_pos] at hp hm
      exact mul_neg_of_neg_of_pos (by nlinarith only [hu, hd_pos, (abs_lt.1 hm).2])
        (by nlinarith only [hu, hd_pos, (abs_lt.1 hp).1])
  let C_t : ℝ := 4 * C * N₀ / |d| + 1
  have hC_t : 0 < C_t := by positivity
  let ε₁ : ℝ := min ε₀ (min (δ / C_t) (|d| / (4 * C * N₀ + 1)))
  refine ⟨ε₁, lt_min hε₀ (lt_min (div_pos hδ hC_t) (div_pos (abs_pos.2 hd) (by positivity))),
    C_t, hC_t, min_le_left _ _, fun ε hε ↦ ?_⟩
  obtain ⟨_, hu_cross, hs_cross, hdiff_bd⟩ := hsplit ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  let u : ℝ := C_t * ε
  have hu_pos : 0 < u := mul_pos hC_t hε.1
  have hu_le : u ≤ δ :=
    ((mul_lt_mul_of_pos_left (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      hC_t).trans_eq (mul_div_cancel₀ _ hC_t.ne')).le
  obtain ⟨hM_opp, hM_mag⟩ := h_lin_bd u hu_pos hu_le
  have hstrict : C * ε ^ 2 < min |ε * M (t₀ - u) / N₀| |ε * M (t₀ + u) / N₀| := by
    have h1 : C * ε ^ 2 < ε * ((|d| / 2) * u) / N₀ := by
      have hlt : C < (|d| / (2 * N₀)) * C_t := by
        rw [show (|d| / (2 * N₀)) * C_t = 2 * C + |d| / (2 * N₀) by
          dsimp [C_t]; field_simp [abs_pos.2 hd, hN₀.ne']; ring]
        linarith only [div_pos (abs_pos.2 hd) (by positivity : 0 < 2 * N₀), hC]
      rw [show ε * ((|d| / 2) * u) / N₀ = (|d| / (2 * N₀)) * C_t * ε * ε by dsimp [u]; ring]
      nlinarith only [mul_lt_mul_of_pos_right hlt hε.1, hε.1]
    refine h1.trans (lt_min ?_ ?_) <;> rw [abs_div, abs_mul, abs_of_pos hε.1, abs_of_pos hN₀] <;>
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hM_mag.trans_le
        (by first | exact min_le_left _ _ | exact min_le_right _ _)) hε.1) hN₀
  let Δfn : ℝ → ℝ := fun τ ↦ d_u ε τ - d_s ε τ
  have hΔ_cont : ContinuousOn Δfn (Set.Icc (t₀ - u) (t₀ + u)) :=
    (continuous_iff_continuousAt.2 fun τ ↦ (hdiff_bd τ).1.continuousAt).continuousOn
  have h_opp_Δ : Δfn (t₀ - u) * Δfn (t₀ + u) < 0 := by
    have hm_lt := hstrict.trans_le (min_le_left _ _)
    have hp_lt := hstrict.trans_le (min_le_right _ _)
    rcases mul_neg_iff.1 hM_opp with ⟨hMa, hMb⟩ | ⟨hMa, hMb⟩
    · rw [abs_of_pos (div_pos (mul_pos hε.1 hMa) hN₀)] at hm_lt
      rw [abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε.1 hMb) hN₀)] at hp_lt
      exact mul_neg_of_pos_of_neg (by linarith only [(abs_le.1 (hdiff_bd (t₀ - u)).2.1).1, hm_lt])
        (by linarith only [(abs_le.1 (hdiff_bd (t₀ + u)).2.1).2, hp_lt])
    · rw [abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε.1 hMa) hN₀)] at hm_lt
      rw [abs_of_pos (div_pos (mul_pos hε.1 hMb) hN₀)] at hp_lt
      exact mul_neg_of_neg_of_pos (by linarith only [(abs_le.1 (hdiff_bd (t₀ - u)).2.1).2, hm_lt])
        (by linarith only [(abs_le.1 (hdiff_bd (t₀ + u)).2.1).1, hp_lt])
  obtain ⟨t_ε, ht_mem, ht_zero⟩ : ∃ t_ε ∈ Set.Icc (t₀ - u) (t₀ + u), Δfn t_ε = 0 :=
    mul_neg_iff.1 h_opp_Δ |>.elim
      (fun h ↦ intermediate_value_Icc' (by linarith only [hu_pos]) hΔ_cont ⟨h.2.le, h.1.le⟩)
      (fun h ↦ intermediate_value_Icc (by linarith only [hu_pos]) hΔ_cont ⟨h.1.le, h.2.le⟩)
  have ht_dist : |t_ε - t₀| ≤ C_t * ε :=
    abs_le.2 ⟨by linarith only [ht_mem.1], by linarith only [ht_mem.2]⟩
  have hdeq : d_u ε t_ε = d_s ε t_ε := sub_eq_zero.1 ht_zero
  have hderiv_ne : deriv Δfn t_ε ≠ 0 := by
    have h1 := hball_c (by
      rw [Real.dist_eq]
      exact (ht_dist.trans (hu_le.trans (min_le_right _ _))).trans_lt (half_lt_self hδ_c))
    rw [Real.dist_eq, hM_deriv.deriv] at h1
    have hM_low : |d| / 2 < |deriv M t_ε| := by
      have htri := abs_sub_abs_le_abs_sub d (deriv M t_ε); rw [abs_sub_comm] at htri
      linarith only [h1, htri]
    have hε_small : ε < |d| / (4 * C * N₀ + 1) :=
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity : 0 < 4 * C * N₀ + 1)] at hε_small
    have h_err_lt : C * ε ^ 2 < |ε * deriv M t_ε / N₀| := by
      rw [abs_div, abs_mul, abs_of_pos hε.1, abs_of_pos hN₀, lt_div_iff₀ hN₀]
      nlinarith only [hε_small, hM_low, hε.1, hC, hN₀, abs_pos.2 hd]
    have htri := abs_sub_abs_le_abs_sub (ε * deriv M t_ε / N₀) (deriv Δfn t_ε)
    rw [abs_sub_comm] at htri
    exact abs_pos.1 (by linarith only [(hdiff_bd t_ε).2.2, h_err_lt, htri])
  obtain ⟨ψ, hψ⟩ := Dynamics.exists_perturbedHomoclinic_of_crossing_eq (hu_cross t_ε)
    (hdeq ▸ hs_cross t_ε)
  exact ⟨t_ε, ht_dist, hdeq, hderiv_ne, ψ, hψ⟩

/-- Super-threshold transport regime (`κ > 0`, `A > A_crit`): applying
`Dynamics.malhotraWiggins_aperiodic_melnikov_splitting` once produces a single perturbed saddle
`γ_ε` and single splitting pair `(d_u, d_s)` for which both simple zeros
`0 < t₁ < melnikovPeakTime K p₀ σ < t₂` lift simultaneously to two distinct transversal
homoclinic crossings `0 < t_ε₁ < melnikovPeakTime K p₀ σ < t_ε₂` and two global perturbed
homoclinic orbits `ψ₁, ψ₂` asymptotic to `γ_ε ε` in both time directions. -/
theorem kpo_gate_two_transversal_crossings_of_gt_critical (Δ : ℝ) {K p₀ κ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hκ : 0 < κ)
    (hA_gt : kpoCriticalAmplitude K p₀ κ σ < A) :
    ∃ t₁ ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ),
      ∃ t₂ ∈ Set.Ioi (melnikovPeakTime K p₀ σ),
        Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
            (kpoGatePerturbation κ Δ A σ) t₁ = 0 ∧
          Dynamics.aperiodicMelnikov (canonicalHomoclinic K p₀)
            (kpoGatePerturbation κ Δ A σ) t₂ = 0 ∧
          ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0, ∃ C_t > 0,
            ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
              Dynamics.IsPerturbedHyperbolicSaddle
                (TauCeti.stdSymplecticForm.hamiltonianVectorField
                  (effectiveHamiltonian 0 K p₀))
                (kpoGatePerturbation κ Δ A σ) (0, 0) r₀ C ε (γ_ε ε) ∧
              ∃ t_ε₁ ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ),
                ∃ t_ε₂ ∈ Set.Ioi (melnikovPeakTime K p₀ σ),
                  t_ε₁ < t_ε₂ ∧ |t_ε₁ - t₁| ≤ C_t * ε ∧ |t_ε₂ - t₂| ≤ C_t * ε ∧
                  d_u ε t_ε₁ = d_s ε t_ε₁ ∧ d_u ε t_ε₂ = d_s ε t_ε₂ ∧
                  deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε₁ ≠ 0 ∧
                  deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε₂ ≠ 0 ∧
                  (∃ ψ₁ : ℝ → ℝ × ℝ,
                    (∀ t : ℝ, HasDerivAt ψ₁
                      (TauCeti.stdSymplecticForm.hamiltonianVectorField
                        (effectiveHamiltonian 0 K p₀) (ψ₁ t) +
                        ε • kpoGatePerturbation κ Δ A σ t (ψ₁ t)) t) ∧
                    ψ₁ t_ε₁ = canonicalHomoclinic K p₀ 0 +
                      d_u ε t_ε₁ • Dynamics.normalCrossSectionDir
                        (TauCeti.stdSymplecticForm.hamiltonianVectorField
                          (effectiveHamiltonian 0 K p₀))
                        (canonicalHomoclinic K p₀) ∧
                    (∀ t : ℝ, ‖ψ₁ t - canonicalHomoclinic K p₀ (t - t_ε₁)‖ ≤ r₀) ∧
                    (∀ t ≤ t_ε₁, ‖ψ₁ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε₁))) ∧
                    (∀ t ≥ t_ε₁, ‖ψ₁ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε₁)))) ∧
                  (∃ ψ₂ : ℝ → ℝ × ℝ,
                    (∀ t : ℝ, HasDerivAt ψ₂
                      (TauCeti.stdSymplecticForm.hamiltonianVectorField
                        (effectiveHamiltonian 0 K p₀) (ψ₂ t) +
                        ε • kpoGatePerturbation κ Δ A σ t (ψ₂ t)) t) ∧
                    ψ₂ t_ε₂ = canonicalHomoclinic K p₀ 0 +
                      d_u ε t_ε₂ • Dynamics.normalCrossSectionDir
                        (TauCeti.stdSymplecticForm.hamiltonianVectorField
                          (effectiveHamiltonian 0 K p₀))
                        (canonicalHomoclinic K p₀) ∧
                    (∀ t : ℝ, ‖ψ₂ t - canonicalHomoclinic K p₀ (t - t_ε₂)‖ ≤ r₀) ∧
                    (∀ t ≤ t_ε₂, ‖ψ₂ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε₂))) ∧
                    (∀ t ≥ t_ε₂, ‖ψ₂ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε₂)))) := by
  obtain ⟨t₁, ht₁_Ioo, t₂, ht₂_Ioi, ht₁_zero, hd₁, hd₁_pos, ht₂_zero, hd₂, hd₂_neg, _⟩ :=
    kpo_melnikov_two_simple_zeros_of_gt_critical Δ hK hp₀ hσ hκ hA_gt
  obtain ⟨hU_open, hU_bdd, hV_open, hUV, hH, hp₀_mem, hu_mem, hsaddle, hhom, hne,
    hg_smooth, M_g, hMg, hg_bd, hg_d1, hg_d2⟩ := kpo_gate_splitting_hypotheses κ Δ A hK hp₀ hσ
  obtain ⟨ε₀, hε₀, r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, γ_ε, d_u, d_s, hsplit⟩ :=
    Dynamics.malhotraWiggins_aperiodic_melnikov_splitting hU_open hU_bdd hV_open hUV hH
      zero_lt_one hp₀_mem hu_mem hsaddle hhom hne hg_smooth hMg hg_bd hg_d1 hg_d2
  have hM_cont := continuous_deriv_aperiodicMelnikov_kpoGatePerturbation κ Δ A hK hp₀ hσ
  obtain ⟨ε₁a, hε₁a, C_t1, hC_t1, hε₁a_le, hlift₁⟩ :=
    lift_simpleZero_from_splitting hε₀ hC hne hsplit ht₁_zero hd₁ hd₁_pos.ne' hM_cont.continuousAt
  obtain ⟨ε₁b, hε₁b, C_t2, _, _, hlift₂⟩ :=
    lift_simpleZero_from_splitting hε₀ hC hne hsplit ht₂_zero hd₂ hd₂_neg.ne hM_cont.continuousAt
  let C_t : ℝ := max C_t1 C_t2
  have hC_t : 0 < C_t := hC_t1.trans_le (le_max_left _ _)
  let η : ℝ := min t₁ (min (melnikovPeakTime K p₀ σ - t₁) (t₂ - melnikovPeakTime K p₀ σ))
  have hη : 0 < η :=
    lt_min ht₁_Ioo.1 (lt_min (sub_pos.mpr ht₁_Ioo.2) (sub_pos.mpr (mem_Ioi.mp ht₂_Ioi)))
  let ε₁ : ℝ := min (min ε₁a ε₁b) (η / (2 * C_t))
  refine ⟨t₁, ht₁_Ioo, t₂, ht₂_Ioi, ht₁_zero, ht₂_zero,
    ε₁, lt_min (lt_min hε₁a hε₁b) (div_pos hη (by positivity)),
    r₀, hr₀, C, hC, C_dec, hC_dec, α, hα, C_t, hC_t, γ_ε, d_u, d_s, fun ε hε ↦ ?_⟩
  have hε_a : ε < ε₁a := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨t_ε₁, htε₁_dist, hdeq₁, hdne₁, hψ₁⟩ := hlift₁ ε ⟨hε.1, hε_a⟩
  obtain ⟨t_ε₂, htε₂_dist, hdeq₂, hdne₂, hψ₂⟩ :=
    hlift₂ ε ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hCt_bd : C_t * ε < η / 2 :=
    (mul_lt_mul_of_pos_left (hε.2.trans_le (min_le_right _ _)) hC_t).trans_eq <| by
      field_simp [hC_t.ne']
  have htε₁_bd : |t_ε₁ - t₁| ≤ C_t * ε :=
    htε₁_dist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
  have htε₂_bd : |t_ε₂ - t₂| ≤ C_t * ε :=
    htε₂_dist.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le)
  have h1 := abs_lt.mp (htε₁_bd.trans_lt (hCt_bd.trans (half_lt_self hη)))
  have h2 := abs_lt.mp (htε₂_bd.trans_lt (hCt_bd.trans (half_lt_self hη)))
  have htε₁_Ioo : t_ε₁ ∈ Set.Ioo 0 (melnikovPeakTime K p₀ σ) := ⟨
    by linarith [h1.1, (min_le_left _ _ : η ≤ t₁)],
    by linarith [h1.2, ((min_le_right _ _).trans (min_le_left _ _) : η ≤ _ - t₁)]⟩
  have htε₂_Ioi : t_ε₂ ∈ Set.Ioi (melnikovPeakTime K p₀ σ) := mem_Ioi.mpr <| by
    linarith [h2.1, ((min_le_right _ _).trans (min_le_right _ _) : η ≤ t₂ - _)]
  exact ⟨(hsplit ε ⟨hε.1, hε_a.trans_le hε₁a_le⟩).1, t_ε₁, htε₁_Ioo, t_ε₂, htε₂_Ioi,
    htε₁_Ioo.2.trans htε₂_Ioi, htε₁_bd, htε₂_bd, hdeq₁, hdeq₂, hdne₁, hdne₂, hψ₁, hψ₂⟩

/-- Undamped limit (`κ = 0`, `A > 0`): the unique simple zero at `t₀ = 0` yields a transversal
homoclinic crossing `t_ε = O(ε)` and a global perturbed homoclinic orbit asymptotic to `γ_ε ε`
in both time directions. -/
theorem kpo_gate_transversal_at_zero_dissipation (Δ : ℝ) {K p₀ A σ : ℝ}
    (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ) (hA : 0 < A) :
    ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0, ∃ C_t > 0,
      ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
        Dynamics.IsPerturbedHyperbolicSaddle
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
          (kpoGatePerturbation 0 Δ A σ) (0, 0) r₀ C ε (γ_ε ε) ∧
        ∃ t_ε : ℝ, |t_ε| ≤ C_t * ε ∧
          d_u ε t_ε = d_s ε t_ε ∧
          deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε ≠ 0 ∧
          ∃ ψ : ℝ → ℝ × ℝ,
            (∀ t : ℝ, HasDerivAt ψ
              (TauCeti.stdSymplecticForm.hamiltonianVectorField
                (effectiveHamiltonian 0 K p₀) (ψ t) +
                ε • kpoGatePerturbation 0 Δ A σ t (ψ t)) t) ∧
            ψ t_ε = canonicalHomoclinic K p₀ 0 +
              d_u ε t_ε • Dynamics.normalCrossSectionDir
                (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 K p₀))
                (canonicalHomoclinic K p₀) ∧
            (∀ t : ℝ, ‖ψ t - canonicalHomoclinic K p₀ (t - t_ε)‖ ≤ r₀) ∧
            (∀ t ≤ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε))) ∧
            (∀ t ≥ t_ε, ‖ψ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε))) := by
  obtain ⟨_, hzero, hd, hd_pos⟩ := kpo_melnikov_zero_dissipation_always_splits Δ hK hp₀ hσ hA
  simpa only [sub_zero] using
    kpo_gate_transversal_at_simpleZero 0 Δ A hK hp₀ hσ ((hzero 0).mpr rfl) hd hd_pos.ne'

end MalhotraWigginsBridge

end Papers.arxiv_2604_24042

end
