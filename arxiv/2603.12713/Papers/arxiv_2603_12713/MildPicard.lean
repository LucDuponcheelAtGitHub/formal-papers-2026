module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, Shihan Ban,
   "From Microscopic Damage to Macroscopic Games: A Dimensionality Reduction of Stem Cell
   Homeostasis", arXiv:2603.12713, https://arxiv.org/abs/2603.12713. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12713.Characteristics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Mild Integral Formulation, Picard Contraction, and Local Well-Posedness

Formalization of the mild integral equations (`app:eq:mildP`, `app:eq:mildW`), the Picard
contraction estimate (`lem:contraction`, `app:eq:contract_est`), finite-horizon uniqueness,
and uniform-step local mild well-posedness for `arXiv:2603.12713`, inside
`namespace Papers.arxiv_2603_12713`.

## Main declarations

* `mildSourceP`, `mildRHS_P`, `mildRHS_W`, `IsMildSolOn`, `IsGlobalMildSol`: mild integral
  equations (`app:eq:mildP`, `app:eq:mildW`), congruence, cone preservation, continuity, and
  restriction lemmas.
* `nonnegHorizonBall`, `picardPairEval`, `picardMap`, `picardLipConst`,
  `picard_contraction_estimate`, `picardMap_mem_nonnegHorizonBall`,
  `exists_local_mildSol_uniform_step`, `eqOn_of_isMildSolOn`,
  `refHillCoeffs_local_mildSol_witness`: Picard operator on $\mathcal{X}_T$, explicit
  $C(T + T^2)$ contraction lemma (`lem:contraction`), uniform-step local mild existence,
  uniqueness on arbitrary finite horizons, and a concrete reference-parameter witness.

## Source correspondence

* `app:picard` (`app:eq:mildP`, `app:eq:mildW`): `mildSourceP`, `mildRHS_P`, `mildRHS_W`,
  `IsMildSolOn`, `IsGlobalMildSol`.
* `app:picard` (`lem:contraction`, `app:eq:contract_est`): `nonnegHorizonBall`, `picardMap`,
  `picardLipConst`, `picard_contraction_estimate`, `picardMap_mem_nonnegHorizonBall`,
  `exists_local_mildSol_uniform_step`, `eqOn_of_isMildSolOn`.
-/

public section

namespace Papers.arxiv_2603_12713

open MeasureTheory Set Filter
open scoped NNReal Topology

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]; exact this hb ha (le_of_not_ge hle)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hle)
  have h3 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h5 : 0 ≤ 1 - Real.exp (a - b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hle))
  have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr hle), hfac]
  exact (mul_le_mul h4 h3 h5 zero_le_one).trans (by linarith)

/-! ### Mild Equations and Solution Predicates -/

/-- Combined stem source term $\mathcal{B}_P[P](s) + \lambda_R(\bar P(s)) W(s)$ appearing in the
mild $P$-equation (`app:eq:mildP`). -/
noncomputable def mildSourceP (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : ℝ → DamageDensity) (s : ℝ) : DamageDensity :=
  birthP F K (P s) (W s) + F.«λR» (totalMass (P s)) • W s

/-- Definitional unfolding of `mildSourceP`. -/
theorem mildSourceP_def (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : ℝ → DamageDensity) (s : ℝ) :
    mildSourceP F K P W s = birthP F K (P s) (W s) + F.«λR» (totalMass (P s)) • W s := by rfl

/-- Evaluation lemma for `mildSourceP`. -/
@[simp, grind =]
theorem mildSourceP_apply (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (P W : ℝ → DamageDensity) (s : ℝ) :
    mildSourceP F K P W s = birthP F K (P s) (W s) + F.«λR» (totalMass (P s)) • W s := by rfl

/-- Right-hand side of the mild stem-compartment integral equation (`app:eq:mildP`). -/
noncomputable def mildRHS_P (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (vP : ℝ) (P₀ : DamageDensity)
    (P W : ℝ → DamageDensity) (t : ℝ) : DamageDensity :=
  Real.exp (-intFactorP F W 0 t) • charShift (vP * t) P₀ +
    ∫ s in (0 : ℝ)..t,
      Real.exp (-intFactorP F W s t) • charShift (vP * (t - s)) (mildSourceP F K P W s)

/-- Definitional unfolding of `mildRHS_P`. -/
theorem mildRHS_P_def (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (vP : ℝ) (P₀ : DamageDensity)
    (P W : ℝ → DamageDensity) (t : ℝ) :
    mildRHS_P F K vP P₀ P W t =
      Real.exp (-intFactorP F W 0 t) • charShift (vP * t) P₀ +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-intFactorP F W s t) •
            charShift (vP * (t - s)) (mildSourceP F K P W s) := by rfl

/-- Right-hand side of the mild TD-compartment integral equation (`app:eq:mildW`). -/
noncomputable def mildRHS_W (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (W₀ : DamageDensity)
    (P W : ℝ → DamageDensity) (t : ℝ) : DamageDensity :=
  Real.exp (-intFactorR F P 0 t) • dampedCharShift δ hvW t W₀ +
    ∫ s in (0 : ℝ)..t,
      Real.exp (-intFactorR F P s t) • dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s))

/-- Definitional unfolding of `mildRHS_W`. -/
theorem mildRHS_W_def (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (W₀ : DamageDensity)
    (P W : ℝ → DamageDensity) (t : ℝ) :
    mildRHS_W F K δ hvW W₀ P W t =
      Real.exp (-intFactorR F P 0 t) • dampedCharShift δ hvW t W₀ +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-intFactorR F P s t) •
            dampedCharShift δ hvW (t - s) (birthW F K (P s) (W s)) := by rfl

/-- Evaluating `mildRHS_P` at `t = 0` recovers the initial stem density `P₀`. -/
@[simp, grind =]
theorem mildRHS_P_zero (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (vP : ℝ) (P₀ : DamageDensity) (P W : ℝ → DamageDensity) :
    mildRHS_P F K vP P₀ P W 0 = P₀ := by simp [mildRHS_P_def]

/-- Evaluating `mildRHS_W` at `t = 0` recovers the initial TD density `W₀`. -/
@[simp, grind =]
theorem mildRHS_W_zero (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (W₀ : DamageDensity) (P W : ℝ → DamageDensity) :
    mildRHS_W F K δ hvW W₀ P W 0 = W₀ := by simp [mildRHS_W_def]

/-- `mildRHS_P` at `t ≥ 0` depends only on the values of `P` and `W` on `[0, t]`. -/
theorem mildRHS_P_congr {F : LineageFeedback} {K : InheritanceKernel}
    [IsBalancedInheritance K] {vP : ℝ} {P₀ : DamageDensity}
    {P₁ W₁ P₂ W₂ : ℝ → DamageDensity} {t : ℝ} (ht : 0 ≤ t)
    (hP : Set.EqOn P₁ P₂ (Set.Icc 0 t)) (hW : Set.EqOn W₁ W₂ (Set.Icc 0 t)) :
    mildRHS_P F K vP P₀ P₁ W₁ t = mildRHS_P F K vP P₀ P₂ W₂ t := by
  have hint_eq : ∀ s ∈ Set.Icc (0 : ℝ) t, intFactorP F W₁ s t = intFactorP F W₂ s t := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs.2] at hτ; rw [hW ⟨hs.1.trans hτ.1, hτ.2⟩]
  rw [mildRHS_P_def, mildRHS_P_def, hint_eq 0 ⟨le_rfl, ht⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [hint_eq s hs, mildSourceP_def, mildSourceP_def, hP hs, hW hs]

/-- `mildRHS_W` at `t ≥ 0` depends only on the values of `P` and `W` on `[0, t]`. -/
theorem mildRHS_W_congr {F : LineageFeedback} {K : InheritanceKernel}
    [IsBalancedInheritance K] {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) {W₀ : DamageDensity}
    {P₁ W₁ P₂ W₂ : ℝ → DamageDensity} {t : ℝ} (ht : 0 ≤ t)
    (hP : Set.EqOn P₁ P₂ (Set.Icc 0 t)) (hW : Set.EqOn W₁ W₂ (Set.Icc 0 t)) :
    mildRHS_W F K δ hvW W₀ P₁ W₁ t = mildRHS_W F K δ hvW W₀ P₂ W₂ t := by
  have hint_eq : ∀ s ∈ Set.Icc (0 : ℝ) t, intFactorR F P₁ s t = intFactorR F P₂ s t := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hs.2] at hτ; rw [hP ⟨hs.1.trans hτ.1, hτ.2⟩]
  rw [mildRHS_W_def, mildRHS_W_def, hint_eq 0 ⟨le_rfl, ht⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [hint_eq s hs, hP hs, hW hs]

private lemma continuousOn_intervalIntegral_pair {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, g τ) (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc 0 T hT τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hg_cont : Continuous (fun τ ↦ g (Set.projIcc 0 T hT τ)) :=
    hg.comp_continuous hproj fun _ ↦ Subtype.prop _
  have hprim := intervalIntegral.continuous_primitive
    (fun a b ↦ hg_cont.intervalIntegrable (μ := volume) a b) 0
  refine ((hprim.comp continuous_fst).sub (hprim.comp continuous_snd)).continuousOn.congr ?_
  intro ⟨t, s⟩ ⟨ht, hs⟩
  dsimp only [Function.comp_apply, Pi.sub_apply]
  have h1 : (∫ τ in s..t, g τ) = ∫ τ in s..t, g (Set.projIcc 0 T hT τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [Set.projIcc_of_mem hT (Set.uIcc_subset_Icc hs ht hτ)]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 s) (hg_cont.intervalIntegrable (μ := volume) s t)
  linarith

private lemma continuousOn_birthComb_comp {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {p q lam : ℝ → ℝ} (hp : ContinuousOn p (Set.Ici 0)) (hq : ContinuousOn q (Set.Ici 0))
    (hlam : ContinuousOn lam (Set.Ici 0)) {P W : ℝ → DamageDensity} {s : Set ℝ}
    (hP_cont : ContinuousOn P s) (hW_cont : ContinuousOn W s)
    (hW_nn : ∀ t ∈ s, IsNonnegDensity (W t)) :
    ContinuousOn (fun t ↦ (p (totalMass (W t)) * lam (totalMass (W t))) •
        (dilationCLM ha (P t) + dilationCLM hb (P t)) +
      (q (totalMass (W t)) * lam (totalMass (W t))) • dilationCLM hc (P t)) s := by
  have hmW := continuous_totalMass.comp_continuousOn hW_cont
  have hm : Set.MapsTo (fun t ↦ totalMass (W t)) s (Set.Ici 0) :=
    fun t ht ↦ totalMass_nonneg_of_isNonnegDensity (hW_nn t ht)
  exact (((hp.comp hmW hm).mul (hlam.comp hmW hm)).smul
      (((dilationCLM ha).continuous.comp_continuousOn hP_cont).add
        ((dilationCLM hb).continuous.comp_continuousOn hP_cont))).add
    (((hq.comp hmW hm).mul (hlam.comp hmW hm)).smul
      ((dilationCLM hc).continuous.comp_continuousOn hP_cont))

private lemma continuousOn_mildIntegrand_P {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K] {vP : ℝ}
    {P W : ℝ → DamageDensity} {T : ℝ} (hT : 0 ≤ T)
    (hP_cont : ContinuousOn P (Set.Icc 0 T)) (hW_cont : ContinuousOn W (Set.Icc 0 T))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-intFactorP F W p.2 p.1) •
        charShift (vP * (p.1 - p.2)) (mildSourceP F K P W p.2))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  have hlamP : ContinuousOn (fun τ ↦ F.«λP» (totalMass (W τ))) (Set.Icc 0 T) :=
    (IsStandingFeedback.«continuousOn_λP» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hW_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).2
  have hexp := Real.continuous_exp.comp_continuousOn
    (continuousOn_intervalIntegral_pair hT hlamP).neg
  have hbirth : ContinuousOn (fun t ↦ birthP F K (P t) (W t)) (Set.Icc 0 T) := by
    rw [show (fun t ↦ birthP F K (P t) (W t)) = _ from funext fun t ↦ birthP_def F K (P t) (W t)]
    exact continuousOn_birthComb_comp hK.α₁_pos hK.α₂_pos hK.γ₁_pos
      (IsStandingFeedback.continuousOn_p₁ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
      (IsStandingFeedback.«continuousOn_λP» (F := F)) hP_cont hW_cont fun t ht ↦ (hnn t ht).2
  have hR : ContinuousOn (fun t ↦ F.«λR» (totalMass (P t))) (Set.Icc 0 T) :=
    (IsStandingFeedback.«continuousOn_λR» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hP_cont)
      fun t ht ↦ totalMass_nonneg_of_isNonnegDensity (hnn t ht).1
  have hsrc : ContinuousOn (fun p : ℝ × ℝ ↦ mildSourceP F K P W p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (hbirth.add (hR.smul hW_cont)).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ vP * (p.1 - p.2)) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd)).continuousOn
  exact hexp.smul (Continuous.comp_continuousOn (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
    (f := fun p : ℝ × ℝ ↦ (vP * (p.1 - p.2), mildSourceP F K P W p.2))
    continuous_charShift (harg.prodMk hsrc))

private lemma continuousOn_mildIntegrand_W {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [hK : IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW)
    {P W : ℝ → DamageDensity} {T : ℝ} (hT : 0 ≤ T)
    (hP_cont : ContinuousOn P (Set.Icc 0 T)) (hW_cont : ContinuousOn W (Set.Icc 0 T))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-intFactorR F P p.2 p.1) •
        dampedCharShift δ hvW (p.1 - p.2) (birthW F K (P p.2) (W p.2)))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  have hlamR : ContinuousOn (fun τ ↦ F.«λR» (totalMass (P τ))) (Set.Icc 0 T) :=
    (IsStandingFeedback.«continuousOn_λR» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hP_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).1
  have hexp := Real.continuous_exp.comp_continuousOn
    (continuousOn_intervalIntegral_pair hT hlamR).neg
  have hbirth : ContinuousOn (fun t ↦ birthW F K (P t) (W t)) (Set.Icc 0 T) := by
    rw [show (fun t ↦ birthW F K (P t) (W t)) = _ from funext fun t ↦ birthW_def F K (P t) (W t)]
    exact continuousOn_birthComb_comp hK.β₁_pos hK.β₂_pos hK.γ₂_pos
      (IsStandingFeedback.continuousOn_p₂ (F := F)) (IsStandingFeedback.continuousOn_p₃ (F := F))
      (IsStandingFeedback.«continuousOn_λP» (F := F)) hP_cont hW_cont fun t ht ↦ (hnn t ht).2
  have hsrc : ContinuousOn (fun p : ℝ × ℝ ↦ birthW F K (P p.2) (W p.2))
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hbirth.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (continuous_fst.sub continuous_snd).continuousOn
  exact hexp.smul (Continuous.comp_continuousOn
    (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
    (f := fun p : ℝ × ℝ ↦ (p.1 - p.2, birthW F K (P p.2) (W p.2)))
    (continuous_dampedCharShift δ hvW) (harg.prodMk hsrc))

private lemma continuousOn_parametric_intervalIntegral {G : ℝ × ℝ → DamageDensity} {T : ℝ}
    (hT : 0 ≤ T) (hG : ContinuousOn G (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, G (t, s)) (Set.Icc 0 T) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hG
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hG
  set B' : ℝ := max B 0
  have hint : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ a ∈ Set.Icc (0 : ℝ) T, ∀ b ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s ↦ G (t, s)) volume a b := fun t ht a ha b hb ↦
    (hG.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨ht, Set.uIcc_subset_Icc ha hb hs⟩).intervalIntegrable
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨r₁, hr₁, huc'⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (T + 1))) (by positivity)
  set r₂ : ℝ := ε / (2 * (B' + 1))
  refine ⟨min r₁ r₂, lt_min hr₁ (by positivity), fun t ht hdist ↦ ?_⟩
  have h0m : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
  have hsplit : (∫ s in (0 : ℝ)..t, G (t, s)) - (∫ s in (0 : ℝ)..t₀, G (t₀, s)) =
      (∫ s in (0 : ℝ)..t₀, (G (t, s) - G (t₀, s))) + ∫ s in t₀..t, G (t, s) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint t ht 0 h0m t₀ ht₀) (hint t ht t₀ ht₀ t ht)
    rw [← hadd, intervalIntegral.integral_sub (hint t ht 0 h0m t₀ ht₀) (hint t₀ ht₀ 0 h0m t₀ ht₀)]
    abel
  have hterm1 : ‖∫ s in (0 : ℝ)..t₀, (G (t, s) - G (t₀, s))‖ ≤ ε / (2 * (T + 1)) * T := by
    have hle : ‖∫ s in (0 : ℝ)..t₀, (G (t, s) - G (t₀, s))‖ ≤ ε / (2 * (T + 1)) * |t₀ - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hsm := Set.uIcc_subset_Icc h0m ht₀ (Set.uIoc_subset_uIcc hs)
        have hdp : dist (t, s) (t₀, s) < r₁ := by
          simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
            lt_of_lt_of_le hdist (min_le_left _ _)
        exact (dist_eq_norm (G (t, s)) (G (t₀, s)) ▸
          huc' (t, s) ⟨ht, hsm⟩ (t₀, s) ⟨ht₀, hsm⟩ hdp).le
    rw [sub_zero, abs_of_nonneg ht₀.1] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left ht₀.2 (by positivity))
  have hterm2 : ‖∫ s in t₀..t, G (t, s)‖ ≤ B' * |t - t₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
      (hB (t, s) ⟨ht, Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs)⟩).trans (le_max_left _ _)
  have h1lt : ε / (2 * (T + 1)) * T < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  have hr2 : |t - t₀| < r₂ := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
  have h2lt : B' * |t - t₀| < ε / 2 := by
    have hr2_eq : (B' + 1) * r₂ = ε / 2 := by
      dsimp only [r₂]; field_simp [show B' + 1 ≠ 0 by positivity]
    nlinarith [mul_le_mul_of_nonneg_left hr2.le (le_max_right B 0)]
  rw [dist_eq_norm, hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- `mildRHS_P` preserves nonnegativity on `[0, t]` whenever `P₀, P, W` are nonnegative. -/
theorem isNonnegDensity_mildRHS_P {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K] {vP : ℝ}
    {P₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀)
    {P W : ℝ → DamageDensity} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Set.Icc 0 t)) (hW_cont : ContinuousOn W (Set.Icc 0 t))
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) t, IsNonnegDensity (P s) ∧ IsNonnegDensity (W s)) :
    IsNonnegDensity (mildRHS_P F K vP P₀ P W t) := by
  rw [mildRHS_P_def]
  refine ((isNonnegDensity_charShift (vP * t) hP₀).smul (Real.exp_pos _).le).add ?_
  have hint := ((continuousOn_mildIntegrand_P (F := F) (K := K) (vP := vP) ht hP_cont hW_cont
    hnn).comp (continuousOn_const.prodMk continuousOn_id)
    fun s hs ↦ ⟨Set.right_mem_Icc.mpr ht, hs⟩).intervalIntegrable_of_Icc (μ := volume) ht
  refine isNonnegDensity_intervalIntegral ht hint fun s hs ↦
    (isNonnegDensity_charShift _ ?_).smul (Real.exp_pos _).le
  exact (isNonnegDensity_birthP (hnn s hs).1 (hnn s hs).2).add ((hnn s hs).2.smul
    (IsStandingFeedback.«λR_nonneg» (F := F) _ (totalMass_nonneg_of_isNonnegDensity (hnn s hs).1)))

/-- `mildRHS_W` preserves nonnegativity on `[0, t]` whenever `W₀, P, W` are nonnegative. -/
theorem isNonnegDensity_mildRHS_W {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW)
    {W₀ : DamageDensity} (hW₀ : IsNonnegDensity W₀)
    {P W : ℝ → DamageDensity} {t : ℝ} (ht : 0 ≤ t)
    (hP_cont : ContinuousOn P (Set.Icc 0 t)) (hW_cont : ContinuousOn W (Set.Icc 0 t))
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) t, IsNonnegDensity (P s) ∧ IsNonnegDensity (W s)) :
    IsNonnegDensity (mildRHS_W F K δ hvW W₀ P W t) := by
  rw [mildRHS_W_def]
  refine ((isNonnegDensity_dampedCharShift δ hvW t hW₀).smul (Real.exp_pos _).le).add ?_
  have hint := ((continuousOn_mildIntegrand_W (F := F) (K := K) (δ := δ) hvW ht hP_cont hW_cont
    hnn).comp (continuousOn_const.prodMk continuousOn_id)
    fun s hs ↦ ⟨Set.right_mem_Icc.mpr ht, hs⟩).intervalIntegrable_of_Icc (μ := volume) ht
  exact isNonnegDensity_intervalIntegral ht hint fun s hs ↦
    (isNonnegDensity_dampedCharShift δ hvW _
      (isNonnegDensity_birthW (hnn s hs).1 (hnn s hs).2)).smul (Real.exp_pos _).le

/-- Continuity of `mildRHS_P` on `[0, T]` for continuous nonnegative trajectories `(P, W)`. -/
theorem continuousOn_mildRHS_P {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K] {vP : ℝ} (P₀ : DamageDensity)
    {P W : ℝ → DamageDensity} {T : ℝ} (hT : 0 ≤ T)
    (hP_cont : ContinuousOn P (Set.Icc 0 T)) (hW_cont : ContinuousOn W (Set.Icc 0 T))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (mildRHS_P F K vP P₀ P W) (Set.Icc 0 T) := by
  have hlamP : ContinuousOn (fun τ ↦ F.«λP» (totalMass (W τ))) (Set.Icc 0 T) :=
    (IsStandingFeedback.«continuousOn_λP» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hW_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).2
  have hexp0 : ContinuousOn (fun t : ℝ ↦ Real.exp (-intFactorP F W 0 t)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_intervalIntegral_pair hT hlamP).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, Set.left_mem_Icc.mpr hT⟩).neg
  have hsh0 : Continuous (fun t : ℝ ↦ charShift (vP * t) P₀) :=
    Continuous.comp (g := fun q : ℝ × DamageDensity ↦ charShift q.1 q.2)
      (f := fun t : ℝ ↦ (vP * t, P₀)) continuous_charShift
      ((continuous_const.mul continuous_id).prodMk continuous_const)
  exact (hexp0.smul hsh0.continuousOn).add (continuousOn_parametric_intervalIntegral hT
    (continuousOn_mildIntegrand_P (F := F) (K := K) (vP := vP) hT hP_cont hW_cont hnn))

/-- Continuity of `mildRHS_W` on `[0, T]` for continuous nonnegative trajectories `(P, W)`. -/
theorem continuousOn_mildRHS_W {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (W₀ : DamageDensity)
    {P W : ℝ → DamageDensity} {T : ℝ} (hT : 0 ≤ T)
    (hP_cont : ContinuousOn P (Set.Icc 0 T)) (hW_cont : ContinuousOn W (Set.Icc 0 T))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) :
    ContinuousOn (mildRHS_W F K δ hvW W₀ P W) (Set.Icc 0 T) := by
  have hlamR : ContinuousOn (fun τ ↦ F.«λR» (totalMass (P τ))) (Set.Icc 0 T) :=
    (IsStandingFeedback.«continuousOn_λR» (F := F)).comp
      (continuous_totalMass.comp_continuousOn hP_cont)
      fun τ hτ ↦ totalMass_nonneg_of_isNonnegDensity (hnn τ hτ).1
  have hexp0 : ContinuousOn (fun t : ℝ ↦ Real.exp (-intFactorR F P 0 t)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_intervalIntegral_pair hT hlamR).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, Set.left_mem_Icc.mpr hT⟩).neg
  have hsh0 : Continuous (fun t : ℝ ↦ dampedCharShift δ hvW t W₀) :=
    Continuous.comp (g := fun q : ℝ × DamageDensity ↦ dampedCharShift δ hvW q.1 q.2)
      (f := fun t : ℝ ↦ (t, W₀)) (continuous_dampedCharShift δ hvW)
      (continuous_id.prodMk continuous_const)
  exact (hexp0.smul hsh0.continuousOn).add (continuousOn_parametric_intervalIntegral hT
    (continuousOn_mildIntegrand_W (F := F) (K := K) (δ := δ) hvW hT hP_cont hW_cont hnn))

/-- Nonnegative mild solution of the damage-structured PDE system on `[0, T]`
(`subsec:wellposedness_setting`, `app:eq:mildP`, `app:eq:mildW`). -/
def IsMildSolOn (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (T : ℝ) (P W : ℝ → DamageDensity) : Prop :=
  ContinuousOn P (Set.Icc 0 T) ∧ ContinuousOn W (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t)

/-- Definitional unfolding of `IsMildSolOn`. -/
theorem isMildSolOn_def (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (T : ℝ) (P W : ℝ → DamageDensity) :
    IsMildSolOn F K δ hvW vP P₀ W₀ T P W ↔
      ContinuousOn P (Set.Icc 0 T) ∧ ContinuousOn W (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t) := Iff.rfl

/-- Characterization lemma for `IsMildSolOn`. -/
@[simp, grind =]
theorem isMildSolOn_iff (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (T : ℝ) (P W : ℝ → DamageDensity) :
    IsMildSolOn F K δ hvW vP P₀ W₀ T P W ↔
      ContinuousOn P (Set.Icc 0 T) ∧ ContinuousOn W (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t) := Iff.rfl

/-- Global nonnegative mild solution of the damage-structured PDE system on `[0, ∞)`. -/
def IsGlobalMildSol (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (P W : ℝ → DamageDensity) : Prop :=
  ContinuousOn P (Set.Ici 0) ∧ ContinuousOn W (Set.Ici 0) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t)

/-- Definitional unfolding of `IsGlobalMildSol`. -/
theorem isGlobalMildSol_def (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (P W : ℝ → DamageDensity) :
    IsGlobalMildSol F K δ hvW vP P₀ W₀ P W ↔
      ContinuousOn P (Set.Ici 0) ∧ ContinuousOn W (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t) := Iff.rfl

/-- Characterization lemma for `IsGlobalMildSol`. -/
@[simp, grind =]
theorem isGlobalMildSol_iff (F : LineageFeedback) (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) (P W : ℝ → DamageDensity) :
    IsGlobalMildSol F K δ hvW vP P₀ W₀ P W ↔
      ContinuousOn P (Set.Ici 0) ∧ ContinuousOn W (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNonnegDensity (P t) ∧ IsNonnegDensity (W t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        P t = mildRHS_P F K vP P₀ P W t ∧ W t = mildRHS_W F K δ hvW W₀ P W t) := Iff.rfl

/-- Restriction of a finite-horizon mild solution to any shorter interval `[0, T']`. -/
theorem IsMildSolOn.restrict {F : LineageFeedback} {K : InheritanceKernel}
    [IsBalancedInheritance K] {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW : ℝ} {hvW : 0 < vW} {vP : ℝ} {P₀ W₀ : DamageDensity} {T T' : ℝ}
    {P W : ℝ → DamageDensity}
    (h : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) (hT' : T' ≤ T) :
    IsMildSolOn F K δ hvW vP P₀ W₀ T' P W := by
  have hsub : Set.Icc (0 : ℝ) T' ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right hT'
  exact ⟨h.1.mono hsub, h.2.1.mono hsub, fun t ht ↦ h.2.2.1 t (hsub ht),
    fun t ht ↦ h.2.2.2 t (hsub ht)⟩

/-- Restriction of a global mild solution to any finite interval `[0, T]`. -/
theorem IsGlobalMildSol.restrict_Icc {F : LineageFeedback} {K : InheritanceKernel}
    [IsBalancedInheritance K] {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW : ℝ} {hvW : 0 < vW} {vP : ℝ} {P₀ W₀ : DamageDensity} {P W : ℝ → DamageDensity}
    (h : IsGlobalMildSol F K δ hvW vP P₀ W₀ P W) (T : ℝ) :
    IsMildSolOn F K δ hvW vP P₀ W₀ T P W := by
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun _ ht ↦ ht.1
  exact ⟨h.1.mono hsub, h.2.1.mono hsub, fun t ht ↦ h.2.2.1 t (hsub ht),
    fun t ht ↦ h.2.2.2 t (hsub ht)⟩

/-- Initial value recovery for a finite-horizon mild solution at `t = 0`. -/
theorem IsMildSolOn.at_zero {F : LineageFeedback} {K : InheritanceKernel}
    [IsBalancedInheritance K] {δ : ℝ → ℝ} [IsStandingDeathProfile δ]
    {vW : ℝ} {hvW : 0 < vW} {vP : ℝ} {P₀ W₀ : DamageDensity} {T : ℝ}
    {P W : ℝ → DamageDensity}
    (h : IsMildSolOn F K δ hvW vP P₀ W₀ T P W) (hT : 0 ≤ T) :
    P 0 = P₀ ∧ W 0 = W₀ := by
  simpa only [mildRHS_P_zero, mildRHS_W_zero] using h.2.2.2 0 (Set.left_mem_Icc.mpr hT)

/-! ### Picard Operator, Contraction Estimate, and Local Well-Posedness -/

/-- Nonnegative closed ball $\overline{\mathbb B}_+(0, R) \subset \mathcal X_T$ of continuous
nonnegative compartment trajectories with norm at most `R`. -/
def nonnegHorizonBall (T R : ℝ) : Set (HorizonStateSpace T) :=
  {u | ‖u‖ ≤ R ∧ ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd}

/-- Definitional unfolding of `nonnegHorizonBall`. -/
theorem nonnegHorizonBall_def (T R : ℝ) :
    nonnegHorizonBall T R =
      {u | ‖u‖ ≤ R ∧
        ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd} := by rfl

/-- Membership characterization for `nonnegHorizonBall`. -/
@[simp, grind =]
theorem mem_nonnegHorizonBall_iff {T R : ℝ} {u : HorizonStateSpace T} :
    u ∈ nonnegHorizonBall T R ↔
      ‖u‖ ≤ R ∧
        ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd := by
  rfl

/-- `nonnegHorizonBall T R` is closed in `HorizonStateSpace T`. -/
theorem isClosed_nonnegHorizonBall (T R : ℝ) : IsClosed (nonnegHorizonBall T R) := by
  have heq : nonnegHorizonBall T R =
      {u : HorizonStateSpace T | ‖u‖ ≤ R} ∩
        ⋂ t : Set.Icc (0 : ℝ) T,
          ({u : HorizonStateSpace T | IsNonnegDensity (u t).fst} ∩
            {u : HorizonStateSpace T | IsNonnegDensity (u t).snd}) := by
    ext u; simp [nonnegHorizonBall]
  rw [heq]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun t ↦ ?_)
  have hev : Continuous (fun u : HorizonStateSpace T ↦ (u t).ofLp) :=
    (WithLp.prod_continuous_ofLp 1 DamageDensity DamageDensity).comp (continuous_eval_const t)
  exact (isClosed_isNonnegDensity.preimage (continuous_fst.comp hev)).inter
    (isClosed_isNonnegDensity.preimage (continuous_snd.comp hev))

/-- `nonnegHorizonBall T R` is a complete subset of the Banach space `HorizonStateSpace T`. -/
theorem isComplete_nonnegHorizonBall (T R : ℝ) : IsComplete (nonnegHorizonBall T R) :=
  (isClosed_nonnegHorizonBall T R).isComplete

/-- The zero trajectory lies in `nonnegHorizonBall T R` whenever `0 ≤ R`. -/
theorem zero_mem_nonnegHorizonBall {T R : ℝ} (hR : 0 ≤ R) :
    (0 : HorizonStateSpace T) ∈ nonnegHorizonBall T R :=
  ⟨by simpa only [norm_zero] using hR, fun _ ↦ ⟨isNonnegDensity_zero, isNonnegDensity_zero⟩⟩

private lemma continuous_proj_components {T : ℝ} (hT : 0 ≤ T) (u : HorizonStateSpace T) :
    Continuous (fun s ↦ (u (Set.projIcc 0 T hT s)).fst) ∧
      Continuous (fun s ↦ (u (Set.projIcc 0 T hT s)).snd) := by
  have hproj : Continuous (Set.projIcc (0 : ℝ) T hT) := continuous_projIcc
  have h : Continuous (fun s ↦ (u (Set.projIcc 0 T hT s)).ofLp) :=
    (WithLp.prod_continuous_ofLp 1 DamageDensity DamageDensity).comp (u.continuous.comp hproj)
  exact ⟨continuous_fst.comp h, continuous_snd.comp h⟩

/-- Pointwise evaluation of the Picard integral pair $(\widetilde P, \widetilde W)$ on a
finite-horizon trajectory `u : HorizonStateSpace T`, extending `u` by `Set.projIcc`. -/
noncomputable def picardPairEval (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (vP : ℝ) (P₀ W₀ : DamageDensity)
    {T : ℝ} (hT : 0 ≤ T) (u : HorizonStateSpace T) (t : ℝ) : DamagePair :=
  WithLp.toLp 1
    (mildRHS_P F K vP P₀ (fun s ↦ (u (Set.projIcc 0 T hT s)).fst)
      (fun s ↦ (u (Set.projIcc 0 T hT s)).snd) t,
     mildRHS_W F K δ hvW W₀ (fun s ↦ (u (Set.projIcc 0 T hT s)).fst)
      (fun s ↦ (u (Set.projIcc 0 T hT s)).snd) t)

/-- Definitional unfolding of `picardPairEval`. -/
theorem picardPairEval_def (F : LineageFeedback) (K : InheritanceKernel)
    [IsBalancedInheritance K] (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
    {vW : ℝ} (hvW : 0 < vW) (vP : ℝ) (P₀ W₀ : DamageDensity)
    {T : ℝ} (hT : 0 ≤ T) (u : HorizonStateSpace T) (t : ℝ) :
    picardPairEval F K δ hvW vP P₀ W₀ hT u t =
      WithLp.toLp 1
        (mildRHS_P F K vP P₀ (fun s ↦ (u (Set.projIcc 0 T hT s)).fst)
          (fun s ↦ (u (Set.projIcc 0 T hT s)).snd) t,
         mildRHS_W F K δ hvW W₀ (fun s ↦ (u (Set.projIcc 0 T hT s)).fst)
          (fun s ↦ (u (Set.projIcc 0 T hT s)).snd) t) := by rfl

private lemma continuous_picardPairEval (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) {T : ℝ} (hT : 0 ≤ T) (u : HorizonStateSpace T)
    (hu : ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd) :
    Continuous (fun t : Set.Icc (0 : ℝ) T ↦ picardPairEval F K δ hvW vP P₀ W₀ hT u t.1) := by
  obtain ⟨hP, hW⟩ := continuous_proj_components hT u
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsNonnegDensity (u (Set.projIcc 0 T hT s)).fst ∧
      IsNonnegDensity (u (Set.projIcc 0 T hT s)).snd := fun s _ ↦ hu (Set.projIcc 0 T hT s)
  exact (WithLp.prod_continuous_toLp 1 DamageDensity DamageDensity).comp
    ((continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_mildRHS_P (F := F) (K := K) P₀ hT hP.continuousOn hW.continuousOn hnn)).prodMk
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_mildRHS_W (F := F) (K := K) (δ := δ) hvW W₀ hT hP.continuousOn
          hW.continuousOn hnn)))

/-- Picard operator $\Psi : \mathcal X_T \to \mathcal X_T$ (`app:eq:mildP`, `app:eq:mildW`).
On every nonnegative trajectory `u`, `picardMap` evaluates `mildRHS_P` and `mildRHS_W` verbatim
without clamping. -/
noncomputable def picardMap (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) {T : ℝ} (hT : 0 ≤ T)
    (u : HorizonStateSpace T) : HorizonStateSpace T := by
  classical
  exact if hu : ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd then
    ⟨fun t ↦ picardPairEval F K δ hvW vP P₀ W₀ hT u t.1,
      continuous_picardPairEval F K δ hvW vP P₀ W₀ hT u hu⟩
  else 0

/-- Evaluation of `picardMap` on any nonnegative trajectory recovers `picardPairEval` verbatim. -/
theorem picardMap_apply_of_nonneg (F : LineageFeedback) [IsStandingFeedback F]
    (K : InheritanceKernel) [IsBalancedInheritance K]
    (δ : ℝ → ℝ) [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    (P₀ W₀ : DamageDensity) {T : ℝ} (hT : 0 ≤ T) {u : HorizonStateSpace T}
    (hu : ∀ t : Set.Icc (0 : ℝ) T, IsNonnegDensity (u t).fst ∧ IsNonnegDensity (u t).snd)
    (t : Set.Icc (0 : ℝ) T) :
    picardMap F K δ hvW vP P₀ W₀ hT u t = picardPairEval F K δ hvW vP P₀ W₀ hT u t.1 := by
  dsimp only [picardMap]
  split_ifs
  rfl

/-- Explicit contraction constant $C(R)$ for Lemma `lem:contraction` (`app:eq:contract_est`),
depending only on `R`, the feedback bounds `M_P, M_R`, and Lipschitz constants `L₁, L₂, L_P, L_R`.
-/
noncomputable def picardLipConst (R M_P M_R : ℝ) (L₁ L₂ L_P L_R : ℝ≥0) : ℝ :=
  (4 * M_P + M_R + (4 * ((L₁ : ℝ) + (L₂ : ℝ)) * M_P + 7 * (L_P : ℝ) + 2 * (L_R : ℝ)) * R) +
    ((L_P : ℝ) * (2 * M_P + M_R) + (L_R : ℝ) * (2 * M_P)) * R

/-- Definitional unfolding of `picardLipConst`. -/
theorem picardLipConst_def (R M_P M_R : ℝ) (L₁ L₂ L_P L_R : ℝ≥0) :
    picardLipConst R M_P M_R L₁ L₂ L_P L_R =
      (4 * M_P + M_R + (4 * ((L₁ : ℝ) + (L₂ : ℝ)) * M_P + 7 * (L_P : ℝ) + 2 * (L_R : ℝ)) * R) +
        ((L_P : ℝ) * (2 * M_P + M_R) + (L_R : ℝ) * (2 * M_P)) * R := by rfl

/-- Nonnegativity of `picardLipConst` when `R, M_P, M_R ≥ 0`. -/
theorem picardLipConst_nonneg {R M_P M_R : ℝ} (hR : 0 ≤ R) (hMP : 0 ≤ M_P) (hMR : 0 ≤ M_R)
    (L₁ L₂ L_P L_R : ℝ≥0) : 0 ≤ picardLipConst R M_P M_R L₁ L₂ L_P L_R := by
  rw [picardLipConst_def]; positivity

private lemma intFactorP_nonneg {F : LineageFeedback} [IsStandingFeedback F]
    {W : ℝ → DamageDensity} {s t : ℝ} (hst : s ≤ t)
    (hnn : ∀ τ ∈ Set.Icc s t, IsNonnegDensity (W τ)) : 0 ≤ intFactorP F W s t :=
  intervalIntegral.integral_nonneg hst fun τ hτ ↦
    IsStandingFeedback.«λP_nonneg» (F := F) _ (totalMass_nonneg_of_isNonnegDensity (hnn τ hτ))

private lemma intFactorR_nonneg {F : LineageFeedback} [IsStandingFeedback F]
    {P : ℝ → DamageDensity} {s t : ℝ} (hst : s ≤ t)
    (hnn : ∀ τ ∈ Set.Icc s t, IsNonnegDensity (P τ)) : 0 ≤ intFactorR F P s t :=
  intervalIntegral.integral_nonneg hst fun τ hτ ↦
    IsStandingFeedback.«λR_nonneg» (F := F) _ (totalMass_nonneg_of_isNonnegDensity (hnn τ hτ))

private lemma norm_mildSourceP_le {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K] {M_P M_R R : ℝ}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hM_R : ∀ p ∈ Set.Ici (0 : ℝ), F.«λR» p ≤ M_R)
    {P W : ℝ → DamageDensity} {s : ℝ}
    (hPs_nn : IsNonnegDensity (P s)) (hWs_nn : IsNonnegDensity (W s))
    (hbd : ‖P s‖ + ‖W s‖ ≤ R) :
    ‖mildSourceP F K P W s‖ ≤ (2 * M_P + M_R) * R := by
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR0 : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  rw [mildSourceP_def]
  have h1 : ‖birthP F K (P s) (W s)‖ ≤ 2 * M_P * ‖P s‖ :=
    (norm_birthP_le (P s) hWs_nn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hM_P _ (totalMass_nonneg_of_isNonnegDensity hWs_nn)) zero_le_two) (norm_nonneg _))
  have h2 : ‖F.«λR» (totalMass (P s)) • W s‖ ≤ M_R * ‖W s‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (IsStandingFeedback.«λR_nonneg» (F := F) _
      (totalMass_nonneg_of_isNonnegDensity hPs_nn))]
    exact mul_le_mul_of_nonneg_right
      (hM_R _ (totalMass_nonneg_of_isNonnegDensity hPs_nn)) (norm_nonneg _)
  have hPs : ‖P s‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans hbd
  have hWs : ‖W s‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hbd
  exact (norm_add_le _ _).trans (by nlinarith)

private lemma norm_birthW_bound {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K] {M_P R : ℝ}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    {P W : ℝ → DamageDensity} {s : ℝ} (hWs_nn : IsNonnegDensity (W s))
    (hbd : ‖P s‖ + ‖W s‖ ≤ R) :
    ‖birthW F K (P s) (W s)‖ ≤ 2 * M_P * R := by
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hPs : ‖P s‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans hbd
  exact (norm_birthW_le (P s) hWs_nn).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (hM_P _ (totalMass_nonneg_of_isNonnegDensity hWs_nn)) zero_le_two) hPs (norm_nonneg _)
    (by positivity))

private lemma norm_mildBranch_le (S : ℝ → DamageDensity →L[ℝ] DamageDensity)
    (hS : ∀ a f, ‖S a f‖ ≤ ‖f‖) (u₀ : DamageDensity) {e : ℝ → ℝ} {src : ℝ → DamageDensity}
    {t T B : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hB : 0 ≤ B)
    (he : ∀ s ∈ Set.Icc 0 t, 0 ≤ e s ∧ e s ≤ 1)
    (hsrc : ∀ s ∈ Set.Icc 0 t, ‖src s‖ ≤ B) :
    ‖e 0 • S t u₀ + ∫ s in (0 : ℝ)..t, e s • S (t - s) (src s)‖ ≤ ‖u₀‖ + B * T := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (he 0 ⟨le_rfl, ht0⟩).1]
    exact (mul_le_mul (he 0 ⟨le_rfl, ht0⟩).2 (hS t u₀) (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  · have hle : ‖∫ s in (0 : ℝ)..t, e s • S (t - s) (src s)‖ ≤ B * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hsm : s ∈ Set.Icc (0 : ℝ) t := Set.uIcc_of_le ht0 ▸ Set.uIoc_subset_uIcc hs
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (he s hsm).1]
        exact (mul_le_mul (he s hsm).2 ((hS _ _).trans (hsrc s hsm)) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul])
    rw [sub_zero, abs_of_nonneg ht0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left htT hB)

/-- Self-mapping of `nonnegHorizonBall T R` under `picardMap` whenever `‖P₀‖ + ‖W₀‖ ≤ R / 2` and
`T * (4 * M_P + M_R) ≤ 1 / 2` (in particular for `R = 2 * (‖P₀‖ + ‖W₀‖)`). -/
theorem picardMap_mem_nonnegHorizonBall {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    {P₀ W₀ : DamageDensity} (hP₀ : IsNonnegDensity P₀) (hW₀ : IsNonnegDensity W₀)
    {M_P M_R : ℝ}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hM_R : ∀ p ∈ Set.Ici (0 : ℝ), F.«λR» p ≤ M_R)
    {R T : ℝ} (hT : 0 ≤ T) (hM₀ : ‖P₀‖ + ‖W₀‖ ≤ R / 2)
    (hstep : T * (4 * M_P + M_R) ≤ 1 / 2)
    {u : HorizonStateSpace T} (hu : u ∈ nonnegHorizonBall T R) :
    picardMap F K δ hvW vP P₀ W₀ hT u ∈ nonnegHorizonBall T R := by
  have hR0 : 0 ≤ R := (norm_nonneg u).trans hu.1
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR0 : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  set P : ℝ → DamageDensity := fun s ↦ (u (Set.projIcc 0 T hT s)).fst
  set W : ℝ → DamageDensity := fun s ↦ (u (Set.projIcc 0 T hT s)).snd
  obtain ⟨hP_cont, hW_cont⟩ := continuous_proj_components hT u
  have hnn : ∀ s ∈ Set.Icc (0 : ℝ) T, IsNonnegDensity (P s) ∧ IsNonnegDensity (W s) :=
    fun s _ ↦ hu.2 (Set.projIcc 0 T hT s)
  have hnorm_u : ∀ s : ℝ, ‖P s‖ + ‖W s‖ ≤ R := fun s ↦
    (norm_fst_add_norm_snd_le u (Set.projIcc 0 T hT s)).trans hu.1
  refine ⟨(horizonStateSpace_norm_le_iff hT _).mpr fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [picardMap_apply_of_nonneg F K δ hvW vP P₀ W₀ hT hu.2 t]
    change ‖mildRHS_P F K vP P₀ P W t.1‖ + ‖mildRHS_W F K δ hvW W₀ P W t.1‖ ≤ R
    have hbdP : ‖mildRHS_P F K vP P₀ P W t.1‖ ≤ ‖P₀‖ + (2 * M_P + M_R) * R * T :=
      norm_mildBranch_le (fun a ↦ charShiftCLM (vP * a)) (fun _ _ ↦ norm_charShift_le _ _)
        P₀ t.2.1 t.2.2 (by positivity)
        (fun s hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (intFactorP_nonneg hs.2 fun τ hτ ↦ (hnn τ ⟨hs.1.trans hτ.1, hτ.2.trans t.2.2⟩).2))⟩)
        (fun s hs ↦ norm_mildSourceP_le hM_P hM_R (hnn s ⟨hs.1, hs.2.trans t.2.2⟩).1
          (hnn s ⟨hs.1, hs.2.trans t.2.2⟩).2 (hnorm_u s))
    have hbdW : ‖mildRHS_W F K δ hvW W₀ P W t.1‖ ≤ ‖W₀‖ + (2 * M_P) * R * T :=
      norm_mildBranch_le (fun a ↦ dampedCharShiftCLM δ hvW a)
        (fun _ _ ↦ norm_dampedCharShift_le δ hvW _ _) W₀ t.2.1 t.2.2 (by positivity)
        (fun s hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (intFactorR_nonneg hs.2 fun τ hτ ↦ (hnn τ ⟨hs.1.trans hτ.1, hτ.2.trans t.2.2⟩).1))⟩)
        (fun s hs ↦ norm_birthW_bound hM_P (hnn s ⟨hs.1, hs.2.trans t.2.2⟩).2 (hnorm_u s))
    have hsum : (2 * M_P + M_R) * R * T + (2 * M_P) * R * T = T * (4 * M_P + M_R) * R := by ring
    nlinarith [mul_le_mul_of_nonneg_right hstep hR0]
  · rw [picardMap_apply_of_nonneg F K δ hvW vP P₀ W₀ hT hu.2 t]
    have hsub : Set.Icc (0 : ℝ) t.1 ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right t.2.2
    exact ⟨isNonnegDensity_mildRHS_P hP₀ t.2.1 (hP_cont.continuousOn.mono hsub)
        (hW_cont.continuousOn.mono hsub) (fun s hs ↦ hnn s (hsub hs)),
      isNonnegDensity_mildRHS_W hvW hW₀ t.2.1 (hP_cont.continuousOn.mono hsub)
        (hW_cont.continuousOn.mono hsub) (fun s hs ↦ hnn s (hsub hs))⟩

private lemma abs_intFactor_sub_le_of_eqOn {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L g (Set.Ici 0)) {X₁ X₂ : ℝ → DamageDensity}
    {t₀ t₁ s t D : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht1 : t ≤ t₁) (hD0 : 0 ≤ D)
    (h1_cont : ContinuousOn X₁ (Set.Icc 0 t₁)) (h2_cont : ContinuousOn X₂ (Set.Icc 0 t₁))
    (hnn : ∀ τ ∈ Set.Icc (0 : ℝ) t₁, IsNonnegDensity (X₁ τ) ∧ IsNonnegDensity (X₂ τ))
    (ht₀_eq : t₀ = 0 ∨ Set.EqOn X₁ X₂ (Set.Icc 0 t₀))
    (hdiff : ∀ τ ∈ Set.Icc t₀ t₁, ‖X₁ τ - X₂ τ‖ ≤ D) :
    |(∫ τ in s..t, g (totalMass (X₁ τ))) - ∫ τ in s..t, g (totalMass (X₂ τ))| ≤
      (L : ℝ) * (t₁ - t₀) * D := by
  have hLD0 : 0 ≤ (L : ℝ) * D := mul_nonneg (NNReal.coe_nonneg L) hD0
  have hint : ∀ (X : ℝ → DamageDensity), ContinuousOn X (Set.Icc 0 t₁) →
      (∀ τ ∈ Set.Icc (0 : ℝ) t₁, IsNonnegDensity (X τ)) →
      ∀ a ∈ Set.Icc (0 : ℝ) t₁, ∀ b ∈ Set.Icc (0 : ℝ) t₁,
      IntervalIntegrable (fun τ ↦ g (totalMass (X τ))) volume a b := fun X hXc hXn a ha b hb ↦
    (hL.continuousOn.comp (continuous_totalMass.comp_continuousOn
      (hXc.mono (Set.uIcc_subset_Icc ha hb))) fun τ hτ ↦
        totalMass_nonneg_of_isNonnegDensity
          (hXn τ (Set.uIcc_subset_Icc ha hb hτ))).intervalIntegrable
  rw [← intervalIntegral.integral_sub
    (hint X₁ h1_cont (fun τ hτ ↦ (hnn τ hτ).1) s ⟨hs0, hst.trans ht1⟩ t ⟨hs0.trans hst, ht1⟩)
    (hint X₂ h2_cont (fun τ hτ ↦ (hnn τ hτ).2) s ⟨hs0, hst.trans ht1⟩ t ⟨hs0.trans hst, ht1⟩)]
  have hpt : ∀ τ ∈ Set.Icc t₀ t₁, |g (totalMass (X₁ τ)) - g (totalMass (X₂ τ))| ≤ (L : ℝ) * D := by
    intro τ hτ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) t₁ := ⟨ht₀.trans hτ.1, hτ.2⟩
    have hlip := hL.dist_le_mul _ (totalMass_nonneg_of_isNonnegDensity (hnn τ hτ').1) _
      (totalMass_nonneg_of_isNonnegDensity (hnn τ hτ').2)
    rw [Real.dist_eq, Real.dist_eq, ← totalMass_sub] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      ((abs_totalMass_le_norm _).trans (hdiff τ hτ)) (NNReal.coe_nonneg L))
  by_cases hst₀ : t₀ ≤ s
  · rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (C := (L : ℝ) * D) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        have hτ' := Set.uIcc_of_le hst ▸ Set.uIoc_subset_uIcc hτ
        exact hpt τ ⟨hst₀.trans hτ'.1, hτ'.2.trans ht1⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hle
    exact hle.trans (by nlinarith)
  · have hlt : s < t₀ := lt_of_not_ge hst₀
    have heq : Set.EqOn X₁ X₂ (Set.Icc 0 t₀) := ht₀_eq.resolve_left (ne_of_gt (hs0.trans_lt hlt))
    by_cases htt₀ : t ≤ t₀
    · have hz : (∫ τ in s..t, (g (totalMass (X₁ τ)) - g (totalMass (X₂ τ)))) = 0 := by
        rw [← intervalIntegral.integral_zero (a := s) (b := t) (μ := volume)]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hst] at hτ; rw [heq ⟨hs0.trans hτ.1, hτ.2.trans htt₀⟩, sub_self]
      rw [hz, abs_zero]; positivity
    · have htt₀' : t₀ ≤ t := le_of_not_ge htt₀
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hint X₁ h1_cont (fun τ hτ ↦ (hnn τ hτ).1) s ⟨hs0, hlt.le.trans ht₀₁⟩ t₀ ⟨ht₀, ht₀₁⟩).sub
          (hint X₂ h2_cont (fun τ hτ ↦ (hnn τ hτ).2) s ⟨hs0, hlt.le.trans ht₀₁⟩ t₀ ⟨ht₀, ht₀₁⟩))
        ((hint X₁ h1_cont (fun τ hτ ↦ (hnn τ hτ).1) t₀ ⟨ht₀, ht₀₁⟩ t ⟨ht₀.trans htt₀', ht1⟩).sub
          (hint X₂ h2_cont (fun τ hτ ↦ (hnn τ hτ).2) t₀ ⟨ht₀, ht₀₁⟩ t ⟨ht₀.trans htt₀', ht1⟩))
      have hz : (∫ τ in s..t₀, (g (totalMass (X₁ τ)) - g (totalMass (X₂ τ)))) = 0 := by
        rw [← intervalIntegral.integral_zero (a := s) (b := t₀) (μ := volume)]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hlt.le] at hτ; rw [heq ⟨hs0.trans hτ.1, hτ.2⟩, sub_self]
      rw [← hsplit, hz, zero_add, ← Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
        (C := (L : ℝ) * D) fun τ hτ ↦ by
          rw [Real.norm_eq_abs]
          have hτ' := Set.uIcc_of_le htt₀' ▸ Set.uIoc_subset_uIcc hτ
          exact hpt τ ⟨hτ'.1, hτ'.2.trans ht1⟩
      rw [abs_of_nonneg (sub_nonneg.mpr htt₀')] at hle
      exact hle.trans (by nlinarith)

private lemma norm_mildBranch_diff_le (S : ℝ → DamageDensity →L[ℝ] DamageDensity)
    (hS : ∀ a f, ‖S a f‖ ≤ ‖f‖) (u₀ : DamageDensity)
    {e₁ e₂ : ℝ → ℝ} {src₁ src₂ : ℝ → DamageDensity}
    {t₀ t E B C : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (hE : 0 ≤ E)
    (he_diff : ∀ s ∈ Set.Icc 0 t, |e₁ s - e₂ s| ≤ E)
    (he₂ : ∀ s ∈ Set.Icc 0 t, 0 ≤ e₂ s ∧ e₂ s ≤ 1)
    (hsrc₁ : ∀ s ∈ Set.Icc 0 t, ‖src₁ s‖ ≤ B)
    (ht₀_eq : t₀ = 0 ∨ Set.EqOn src₁ src₂ (Set.Icc 0 t₀))
    (hsrc_diff : ∀ s ∈ Set.Icc t₀ t, ‖src₁ s - src₂ s‖ ≤ C)
    (hint₁ : IntervalIntegrable (fun s ↦ e₁ s • S (t - s) (src₁ s)) volume 0 t)
    (hint₂ : IntervalIntegrable (fun s ↦ e₂ s • S (t - s) (src₂ s)) volume 0 t) :
    ‖(e₁ 0 • S t u₀ + ∫ s in (0 : ℝ)..t, e₁ s • S (t - s) (src₁ s)) -
      (e₂ 0 • S t u₀ + ∫ s in (0 : ℝ)..t, e₂ s • S (t - s) (src₂ s))‖ ≤
      E * ‖u₀‖ + E * B * t + C * (t - t₀) := by
  have ht0 : 0 ≤ t := ht₀.trans ht₀t
  have hsub1 : Set.uIcc (0 : ℝ) t₀ ⊆ Set.uIcc 0 t := by
    rw [Set.uIcc_of_le ht₀, Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_right ht₀t
  have hsub2 : Set.uIcc t₀ t ⊆ Set.uIcc (0 : ℝ) t := by
    rw [Set.uIcc_of_le ht₀t, Set.uIcc_of_le ht0]; exact Set.Icc_subset_Icc_left ht₀
  have hsplit : (e₁ 0 • S t u₀ + ∫ s in (0 : ℝ)..t, e₁ s • S (t - s) (src₁ s)) -
      (e₂ 0 • S t u₀ + ∫ s in (0 : ℝ)..t, e₂ s • S (t - s) (src₂ s)) =
      (e₁ 0 - e₂ 0) • S t u₀ +
        ((∫ s in (0 : ℝ)..t₀, (e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))) +
         ∫ s in t₀..t, (e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hint₁.mono_set hsub1).sub (hint₂.mono_set hsub1))
      ((hint₁.mono_set hsub2).sub (hint₂.mono_set hsub2))
    rw [hadj, intervalIntegral.integral_sub hint₁ hint₂, sub_smul]
    abel
  have hinit : ‖(e₁ 0 - e₂ 0) • S t u₀‖ ≤ E * ‖u₀‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (he_diff 0 ⟨le_rfl, ht0⟩) (hS t u₀) (norm_nonneg _) hE
  have hI1 : ‖∫ s in (0 : ℝ)..t₀,
      (e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))‖ ≤ E * B * t₀ := by
    rcases ht₀_eq with rfl | heq
    · simp
    · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t₀)
        (f := fun s ↦ e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))
        (C := E * B) fun s hs ↦ by
          have hsm : s ∈ Set.Icc (0 : ℝ) t₀ := Set.uIcc_of_le ht₀ ▸ Set.uIoc_subset_uIcc hs
          rw [← heq hsm, ← sub_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (he_diff s ⟨hsm.1, hsm.2.trans ht₀t⟩)
            ((hS _ _).trans (hsrc₁ s ⟨hsm.1, hsm.2.trans ht₀t⟩)) (norm_nonneg _) hE
      simpa only [sub_zero, abs_of_nonneg ht₀] using hle
  have hI2 : ‖∫ s in t₀..t,
      (e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))‖ ≤ (E * B + C) * (t - t₀) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t)
      (f := fun s ↦ e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s))
      (C := E * B + C) fun s hs ↦ by
        have hsm : s ∈ Set.Icc t₀ t := Set.uIcc_of_le ht₀t ▸ Set.uIoc_subset_uIcc hs
        have hs0 : s ∈ Set.Icc (0 : ℝ) t := ⟨ht₀.trans hsm.1, hsm.2⟩
        have hde : e₁ s • S (t - s) (src₁ s) - e₂ s • S (t - s) (src₂ s) =
            (e₁ s - e₂ s) • S (t - s) (src₁ s) + e₂ s • S (t - s) (src₁ s - src₂ s) := by
          rw [map_sub, sub_smul, smul_sub]; abel
        rw [hde]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (he_diff s hs0) ((hS _ _).trans (hsrc₁ s hs0)) (norm_nonneg _) hE
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (he₂ s hs0).1]
          exact (mul_le_mul (he₂ s hs0).2 ((hS _ _).trans (hsrc_diff s hsm)) (norm_nonneg _)
            zero_le_one).trans (by rw [one_mul])
    simpa only [abs_of_nonneg (sub_nonneg.mpr ht₀t)] using hle
  rw [hsplit]
  have hI := (norm_add_le _ _).trans (add_le_add hI1 hI2)
  have htot := (norm_add_le _ _).trans (add_le_add hinit hI)
  linarith

private lemma norm_mildRHS_diff_le_of_eqOn {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    {P₀ W₀ : DamageDensity} {M_P M_R : ℝ} {L₁ L₂ L_P L_R : ℝ≥0}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hM_R : ∀ p ∈ Set.Ici (0 : ℝ), F.«λR» p ≤ M_R)
    (hL₁ : LipschitzOnWith L₁ F.p₁ (Set.Ici 0)) (hL₂ : LipschitzOnWith L₂ F.p₂ (Set.Ici 0))
    (hLP : LipschitzOnWith L_P F.«λP» (Set.Ici 0)) (hLR : LipschitzOnWith L_R F.«λR» (Set.Ici 0))
    {R t₀ t₁ D : ℝ} (hR : ‖P₀‖ + ‖W₀‖ ≤ R) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (hD0 : 0 ≤ D)
    {P₁ W₁ P₂ W₂ : ℝ → DamageDensity}
    (h1P : ContinuousOn P₁ (Set.Icc 0 t₁)) (h1W : ContinuousOn W₁ (Set.Icc 0 t₁))
    (h2P : ContinuousOn P₂ (Set.Icc 0 t₁)) (h2W : ContinuousOn W₂ (Set.Icc 0 t₁))
    (hnn1 : ∀ s ∈ Set.Icc (0 : ℝ) t₁, IsNonnegDensity (P₁ s) ∧ IsNonnegDensity (W₁ s))
    (hnn2 : ∀ s ∈ Set.Icc (0 : ℝ) t₁, IsNonnegDensity (P₂ s) ∧ IsNonnegDensity (W₂ s))
    (hbd1 : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ‖P₁ s‖ + ‖W₁ s‖ ≤ R)
    (hbd2 : ∀ s ∈ Set.Icc (0 : ℝ) t₁, ‖P₂ s‖ + ‖W₂ s‖ ≤ R)
    (ht₀_eq : t₀ = 0 ∨ (Set.EqOn P₁ P₂ (Set.Icc 0 t₀) ∧ Set.EqOn W₁ W₂ (Set.Icc 0 t₀)))
    (hdiff : ∀ s ∈ Set.Icc t₀ t₁, ‖P₁ s - P₂ s‖ + ‖W₁ s - W₂ s‖ ≤ D)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    ‖mildRHS_P F K vP P₀ P₁ W₁ t - mildRHS_P F K vP P₀ P₂ W₂ t‖ +
      ‖mildRHS_W F K δ hvW W₀ P₁ W₁ t - mildRHS_W F K δ hvW W₀ P₂ W₂ t‖ ≤
      picardLipConst R M_P M_R L₁ L₂ L_P L_R * ((t₁ - t₀) + t₁ * (t₁ - t₀)) * D := by
  have ht0 : 0 ≤ t := ht₀.trans ht.1
  have ht1 : 0 ≤ t₁ := ht₀.trans ht₀₁
  have hR0 : 0 ≤ R := (add_nonneg (norm_nonneg P₀) (norm_nonneg W₀)).trans hR
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR0 : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  set C_SP : ℝ := 2 * M_P + M_R + ((3 * (L₁ : ℝ) + (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ) + (L_R : ℝ)) * R
  set C_SW : ℝ := 2 * M_P + (((L₁ : ℝ) + 3 * (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ)) * R
  have hC_SP0 : 0 ≤ C_SP := by dsimp only [C_SP]; positivity
  have hC_SW0 : 0 ≤ C_SW := by dsimp only [C_SW]; positivity
  have hP_br := norm_mildBranch_diff_le (fun a ↦ charShiftCLM (vP * a))
    (fun _ _ ↦ norm_charShift_le _ _) P₀
    (src₁ := fun s ↦ mildSourceP F K P₁ W₁ s) (src₂ := fun s ↦ mildSourceP F K P₂ W₂ s)
    (E := (L_P : ℝ) * (t₁ - t₀) * D) (B := (2 * M_P + M_R) * R) (C := C_SP * D)
    ht₀ ht.1 (by positivity)
    (fun s hs ↦ (abs_exp_neg_sub_le
      (intFactorP_nonneg hs.2 fun τ hτ ↦ (hnn1 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).2)
      (intFactorP_nonneg hs.2 fun τ hτ ↦ (hnn2 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).2)).trans
      (abs_intFactor_sub_le_of_eqOn hLP ht₀ ht₀₁ hs.1 hs.2 ht.2 hD0 h1W h2W
        (fun τ hτ ↦ ⟨(hnn1 τ hτ).2, (hnn2 τ hτ).2⟩) (ht₀_eq.imp_right And.right)
        (fun τ hτ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hdiff τ hτ))))
    (fun s hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intFactorP_nonneg hs.2 fun τ hτ ↦ (hnn2 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).2))⟩)
    (fun s hs ↦ norm_mildSourceP_le hM_P hM_R (hnn1 s ⟨hs.1, hs.2.trans ht.2⟩).1
      (hnn1 s ⟨hs.1, hs.2.trans ht.2⟩).2 (hbd1 s ⟨hs.1, hs.2.trans ht.2⟩))
    (ht₀_eq.imp_right fun h s hs ↦ by
      dsimp only; rw [mildSourceP_def, mildSourceP_def, h.1 hs, h.2 hs])
    (fun s hs ↦ by
      have hs1 : s ∈ Set.Icc (0 : ℝ) t₁ := ⟨ht₀.trans hs.1, hs.2.trans ht.2⟩
      have hs01 : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hP2R : ‖P₂ s‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd2 s hs1)
      have hW1R : ‖W₁ s‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbd1 s hs1)
      have hPd : ‖P₁ s - P₂ s‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg _)).trans (hdiff s hs01)
      have hWd : ‖W₁ s - W₂ s‖ ≤ D := (le_add_of_nonneg_left (norm_nonneg _)).trans (hdiff s hs01)
      have hb := norm_birthP_sub_le (K := K) hM_P hL₁ hL₂ hLP (P₁ s) (P₂ s)
        (hnn1 s hs1).2 (hnn2 s hs1).2
      have hlip := hLR.dist_le_mul _ (totalMass_nonneg_of_isNonnegDensity (hnn1 s hs1).1) _
        (totalMass_nonneg_of_isNonnegDensity (hnn2 s hs1).1)
      rw [Real.dist_eq, Real.dist_eq, ← totalMass_sub] at hlip
      have hr : ‖F.«λR» (totalMass (P₁ s)) • W₁ s - F.«λR» (totalMass (P₂ s)) • W₂ s‖ ≤
          ((L_R : ℝ) * R + M_R) * D := by
        rw [show F.«λR» (totalMass (P₁ s)) • W₁ s - F.«λR» (totalMass (P₂ s)) • W₂ s =
            (F.«λR» (totalMass (P₁ s)) - F.«λR» (totalMass (P₂ s))) • W₁ s +
              F.«λR» (totalMass (P₂ s)) • (W₁ s - W₂ s) by rw [sub_smul, smul_sub]; abel]
        have hr1 : ‖(F.«λR» (totalMass (P₁ s)) - F.«λR» (totalMass (P₂ s))) • W₁ s‖ ≤
            (L_R : ℝ) * D * R := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left
            ((abs_totalMass_le_norm _).trans hPd) (NNReal.coe_nonneg L_R))) hW1R (norm_nonneg _)
            (by positivity)
        have hr2 : ‖F.«λR» (totalMass (P₂ s)) • (W₁ s - W₂ s)‖ ≤ M_R * D := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (IsStandingFeedback.«λR_nonneg» (F := F)
            _ (totalMass_nonneg_of_isNonnegDensity (hnn2 s hs1).1))]
          exact mul_le_mul (hM_R _ (totalMass_nonneg_of_isNonnegDensity (hnn2 s hs1).1)) hWd
            (norm_nonneg _) hMR0
        exact (norm_add_le _ _).trans (by linarith)
      rw [mildSourceP_def, mildSourceP_def, show (birthP F K (P₁ s) (W₁ s) +
          F.«λR» (totalMass (P₁ s)) • W₁ s) - (birthP F K (P₂ s) (W₂ s) +
          F.«λR» (totalMass (P₂ s)) • W₂ s) = (birthP F K (P₁ s) (W₁ s) -
          birthP F K (P₂ s) (W₂ s)) + (F.«λR» (totalMass (P₁ s)) • W₁ s -
          F.«λR» (totalMass (P₂ s)) • W₂ s) by abel]
      have hc1 : 0 ≤ (3 * (L₁ : ℝ) + (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ) := by positivity
      have hPW : ‖P₂ s‖ * ‖W₁ s - W₂ s‖ ≤ R * D := mul_le_mul hP2R hWd (norm_nonneg _) hR0
      exact (norm_add_le _ _).trans (by dsimp only [C_SP]; nlinarith))
    (((continuousOn_mildIntegrand_P (F := F) (K := K) (vP := vP) ht1 h1P h1W hnn1).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨⟨ht0, ht.2⟩, Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht0 ▸ hs)⟩).intervalIntegrable)
    (((continuousOn_mildIntegrand_P (F := F) (K := K) (vP := vP) ht1 h2P h2W hnn2).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨⟨ht0, ht.2⟩, Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht0 ▸ hs)⟩).intervalIntegrable)
  have hW_br := norm_mildBranch_diff_le (fun a ↦ dampedCharShiftCLM δ hvW a)
    (fun _ _ ↦ norm_dampedCharShift_le δ hvW _ _) W₀
    (src₁ := fun s ↦ birthW F K (P₁ s) (W₁ s)) (src₂ := fun s ↦ birthW F K (P₂ s) (W₂ s))
    (E := (L_R : ℝ) * (t₁ - t₀) * D) (B := 2 * M_P * R) (C := C_SW * D)
    ht₀ ht.1 (by positivity)
    (fun s hs ↦ (abs_exp_neg_sub_le
      (intFactorR_nonneg hs.2 fun τ hτ ↦ (hnn1 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).1)
      (intFactorR_nonneg hs.2 fun τ hτ ↦ (hnn2 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).1)).trans
      (abs_intFactor_sub_le_of_eqOn hLR ht₀ ht₀₁ hs.1 hs.2 ht.2 hD0 h1P h2P
        (fun τ hτ ↦ ⟨(hnn1 τ hτ).1, (hnn2 τ hτ).1⟩) (ht₀_eq.imp_right And.left)
        (fun τ hτ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hdiff τ hτ))))
    (fun s hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intFactorR_nonneg hs.2 fun τ hτ ↦ (hnn2 τ ⟨hs.1.trans hτ.1, hτ.2.trans ht.2⟩).1))⟩)
    (fun s hs ↦ norm_birthW_bound hM_P (hnn1 s ⟨hs.1, hs.2.trans ht.2⟩).2
      (hbd1 s ⟨hs.1, hs.2.trans ht.2⟩))
    (ht₀_eq.imp_right fun h s hs ↦ by dsimp only; rw [h.1 hs, h.2 hs])
    (fun s hs ↦ by
      have hs1 : s ∈ Set.Icc (0 : ℝ) t₁ := ⟨ht₀.trans hs.1, hs.2.trans ht.2⟩
      have hs01 : s ∈ Set.Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
      have hP2R : ‖P₂ s‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans (hbd2 s hs1)
      have hPd : ‖P₁ s - P₂ s‖ ≤ D := (le_add_of_nonneg_right (norm_nonneg _)).trans (hdiff s hs01)
      have hWd : ‖W₁ s - W₂ s‖ ≤ D := (le_add_of_nonneg_left (norm_nonneg _)).trans (hdiff s hs01)
      have hb := norm_birthW_sub_le (K := K) hM_P hL₁ hL₂ hLP (P₁ s) (P₂ s)
        (hnn1 s hs1).2 (hnn2 s hs1).2
      have hc1 : 0 ≤ ((L₁ : ℝ) + 3 * (L₂ : ℝ)) * M_P + 3 * (L_P : ℝ) := by positivity
      have hPW : ‖P₂ s‖ * ‖W₁ s - W₂ s‖ ≤ R * D := mul_le_mul hP2R hWd (norm_nonneg _) hR0
      dsimp only [C_SW]; nlinarith)
    (((continuousOn_mildIntegrand_W (F := F) (K := K) (δ := δ) hvW ht1 h1P h1W hnn1).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨⟨ht0, ht.2⟩, Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht0 ▸ hs)⟩).intervalIntegrable)
    (((continuousOn_mildIntegrand_W (F := F) (K := K) (δ := δ) hvW ht1 h2P h2W hnn2).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨⟨ht0, ht.2⟩, Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht0 ▸ hs)⟩).intervalIntegrable)
  have hP0R : ‖P₀‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg W₀)).trans hR
  have hW0R : ‖W₀‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg P₀)).trans hR
  have hdt : t - t₀ ≤ t₁ - t₀ := sub_le_sub_right ht.2 t₀
  have hdt0 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht₀₁
  set A : ℝ := 4 * M_P + M_R + (4 * ((L₁ : ℝ) + (L₂ : ℝ)) * M_P + 7 * (L_P : ℝ) + 2 * (L_R : ℝ)) * R
  set B : ℝ := ((L_P : ℝ) * (2 * M_P + M_R) + (L_R : ℝ) * (2 * M_P)) * R
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hA_eq : (L_P : ℝ) * R + C_SP + ((L_R : ℝ) * R + C_SW) = A := by
    dsimp only [A, C_SP, C_SW]; ring
  change ‖mildRHS_P F K vP P₀ P₁ W₁ t - mildRHS_P F K vP P₀ P₂ W₂ t‖ ≤ _ at hP_br
  change ‖mildRHS_W F K δ hvW W₀ P₁ W₁ t - mildRHS_W F K δ hvW W₀ P₂ W₂ t‖ ≤ _ at hW_br
  rw [show picardLipConst R M_P M_R L₁ L₂ L_P L_R = A + B from rfl]
  nlinarith [mul_le_mul_of_nonneg_left hP0R (show 0 ≤ (L_P : ℝ) * (t₁ - t₀) * D by positivity),
    mul_le_mul_of_nonneg_left hW0R (show 0 ≤ (L_R : ℝ) * (t₁ - t₀) * D by positivity),
    mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ (L_P : ℝ) * (t₁ - t₀) * D * ((2 * M_P + M_R) * R) by positivity),
    mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ (L_R : ℝ) * (t₁ - t₀) * D * (2 * M_P * R) by positivity),
    mul_le_mul_of_nonneg_left hdt (mul_nonneg hC_SP0 hD0),
    mul_le_mul_of_nonneg_left hdt (mul_nonneg hC_SW0 hD0),
    mul_nonneg hB0 (mul_nonneg hdt0 hD0), mul_nonneg hA0 (mul_nonneg (mul_nonneg ht1 hdt0) hD0)]

/-- Local Picard contraction estimate (`lem:contraction`, `app:eq:contract_est`): on the closed
nonnegative ball `nonnegHorizonBall T R` (with `‖P₀‖ + ‖W₀‖ ≤ R`, e.g. `R = 2 * (‖P₀‖ + ‖W₀‖)`),
`picardMap` has Lipschitz constant `picardLipConst R M_P M_R L₁ L₂ L_P L_R * (T + T ^ 2)`. -/
theorem picard_contraction_estimate {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
    {P₀ W₀ : DamageDensity} {M_P M_R : ℝ} {L₁ L₂ L_P L_R : ℝ≥0}
    (hM_P : ∀ w ∈ Set.Ici (0 : ℝ), F.«λP» w ≤ M_P)
    (hM_R : ∀ p ∈ Set.Ici (0 : ℝ), F.«λR» p ≤ M_R)
    (hL₁ : LipschitzOnWith L₁ F.p₁ (Set.Ici 0)) (hL₂ : LipschitzOnWith L₂ F.p₂ (Set.Ici 0))
    (hLP : LipschitzOnWith L_P F.«λP» (Set.Ici 0)) (hLR : LipschitzOnWith L_R F.«λR» (Set.Ici 0))
    {R : ℝ} (hR : ‖P₀‖ + ‖W₀‖ ≤ R) {T : ℝ} (hT : 0 ≤ T) {u₁ u₂ : HorizonStateSpace T}
    (hu₁ : u₁ ∈ nonnegHorizonBall T R) (hu₂ : u₂ ∈ nonnegHorizonBall T R) :
    ‖picardMap F K δ hvW vP P₀ W₀ hT u₁ - picardMap F K δ hvW vP P₀ W₀ hT u₂‖ ≤
      picardLipConst R M_P M_R L₁ L₂ L_P L_R * (T + T ^ 2) * ‖u₁ - u₂‖ := by
  refine (horizonStateSpace_norm_le_iff hT _).mpr fun t ↦ ?_
  change ‖((picardMap F K δ hvW vP P₀ W₀ hT u₁ t) - (picardMap F K δ hvW vP P₀ W₀ hT u₂ t)).fst‖ +
      ‖((picardMap F K δ hvW vP P₀ W₀ hT u₁ t) - (picardMap F K δ hvW vP P₀ W₀ hT u₂ t)).snd‖ ≤ _
  rw [picardMap_apply_of_nonneg F K δ hvW vP P₀ W₀ hT hu₁.2 t,
    picardMap_apply_of_nonneg F K δ hvW vP P₀ W₀ hT hu₂.2 t]
  obtain ⟨h1P, h1W⟩ := continuous_proj_components hT u₁
  obtain ⟨h2P, h2W⟩ := continuous_proj_components hT u₂
  have hbound := norm_mildRHS_diff_le_of_eqOn (F := F) (K := K) (δ := δ) hvW vP hM_P hM_R hL₁ hL₂
    hLP hLR hR le_rfl hT (norm_nonneg (u₁ - u₂)) h1P.continuousOn h1W.continuousOn h2P.continuousOn
    h2W.continuousOn (fun s _ ↦ hu₁.2 (Set.projIcc 0 T hT s))
    (fun s _ ↦ hu₂.2 (Set.projIcc 0 T hT s))
    (fun s _ ↦ (norm_fst_add_norm_snd_le u₁ _).trans hu₁.1)
    (fun s _ ↦ (norm_fst_add_norm_snd_le u₂ _).trans hu₂.1) (Or.inl rfl)
    (fun s _ ↦ norm_fst_add_norm_snd_le (u₁ - u₂) (Set.projIcc 0 T hT s)) t.2
  rw [picardPairEval_def, picardPairEval_def]
  simpa only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    show (T - 0) + T * (T - 0) = T + T ^ 2 by ring] using hbound

/-- Uniqueness of finite-horizon nonnegative mild solutions on any interval `[0, T]` with the
same initial data `(P₀, W₀)`. -/
theorem eqOn_of_isMildSolOn {F : LineageFeedback} [IsStandingFeedback F]
    {K : InheritanceKernel} [IsBalancedInheritance K]
    {δ : ℝ → ℝ} [IsStandingDeathProfile δ] {vW : ℝ} (hvW : 0 < vW) {vP : ℝ}
    {P₀ W₀ : DamageDensity} {T : ℝ} {P₁ W₁ P₂ W₂ : ℝ → DamageDensity}
    (h1 : IsMildSolOn F K δ hvW vP P₀ W₀ T P₁ W₁)
    (h2 : IsMildSolOn F K δ hvW vP P₀ W₀ T P₂ W₂) :
    Set.EqOn P₁ P₂ (Set.Icc 0 T) ∧ Set.EqOn W₁ W₂ (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hTneg | hT
  · rw [Set.Icc_eq_empty_of_lt hTneg]; exact ⟨Set.eqOn_empty _ _, Set.eqOn_empty _ _⟩
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  obtain ⟨M_R, hM_R⟩ := IsStandingFeedback.«bdd_λR» (F := F)
  obtain ⟨L₁, hL₁⟩ := IsStandingFeedback.lip_p₁ (F := F)
  obtain ⟨L₂, hL₂⟩ := IsStandingFeedback.lip_p₂ (F := F)
  obtain ⟨L_P, hLP⟩ := IsStandingFeedback.«lip_λP» (F := F)
  obtain ⟨L_R, hLR⟩ := IsStandingFeedback.«lip_λR» (F := F)
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR0 : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h1.1.norm.add h1.2.1.norm)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (h2.1.norm.add h2.2.1.norm)
  set R : ℝ := max (‖P₀‖ + ‖W₀‖) (max R₁ R₂)
  have hR0 : 0 ≤ R := (add_nonneg (norm_nonneg P₀) (norm_nonneg W₀)).trans (le_max_left _ _)
  have hbd1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖P₁ s‖ + ‖W₁ s‖ ≤ R := fun s hs ↦ by
    have h := hR₁ s hs
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      at h
    exact h.trans ((le_max_left R₁ R₂).trans (le_max_right _ _))
  have hbd2 : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖P₂ s‖ + ‖W₂ s‖ ≤ R := fun s hs ↦ by
    have h := hR₂ s hs
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      at h
    exact h.trans ((le_max_right R₁ R₂).trans (le_max_right _ _))
  set C : ℝ := picardLipConst R M_P M_R L₁ L₂ L_P L_R
  have hC0 : 0 ≤ C := picardLipConst_nonneg hR0 hMP0 hMR0 L₁ L₂ L_P L_R
  set step : ℝ := 1 / (2 * C * (1 + T) + 1)
  have hstep_pos : 0 < step := by positivity
  have hstep_contr : C * (step + T * step) ≤ 1 / 2 := by
    have hden : 0 < 2 * C * (1 + T) + 1 := by positivity
    rw [show C * (step + T * step) = C * (1 + T) / (2 * C * (1 + T) + 1) by dsimp only [step]; ring,
      div_le_div_iff₀ hden zero_lt_two]
    nlinarith
  have hstep_ind : ∀ k : ℕ,
      Set.EqOn P₁ P₂ (Set.Icc 0 (min ((k : ℝ) * step) T)) ∧
      Set.EqOn W₁ W₂ (Set.Icc 0 (min ((k : ℝ) * step) T)) := by
    intro k; induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_left hT]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;>
        (have hs0 : s = 0 := le_antisymm hs.2 hs.1
         rw [hs0]; first | exact (h1.at_zero hT).1.trans (h2.at_zero hT).1.symm
                         | exact (h1.at_zero hT).2.trans (h2.at_zero hT).2.symm)
    | succ k ih =>
      set t₀ : ℝ := min ((k : ℝ) * step) T
      set t₁ : ℝ := min (((k + 1 : ℕ) : ℝ) * step) T
      have ht₀ : 0 ≤ t₀ := le_min (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le) hT
      have ht₀₁ : t₀ ≤ t₁ := min_le_min_right T (by push_cast; nlinarith)
      have ht₁T : t₁ ≤ T := min_le_right _ _
      have hdt : t₁ - t₀ ≤ step := by
        rcases le_total ((k : ℝ) * step) T with hle | hge
        · rw [show t₀ = (k : ℝ) * step from min_eq_left hle]
          have : t₁ ≤ ((k + 1 : ℕ) : ℝ) * step := min_le_left _ _
          push_cast at this; linarith
        · rw [show t₀ = T from min_eq_right hge,
            show t₁ = T from min_eq_right (hge.trans (by push_cast; nlinarith)), sub_self]
          exact hstep_pos.le
      have hsub1 : Set.Icc (0 : ℝ) t₁ ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc_right ht₁T
      have hsub01 : Set.Icc t₀ t₁ ⊆ Set.Icc (0 : ℝ) T :=
        fun _ hs ↦ ⟨ht₀.trans hs.1, hs.2.trans ht₁T⟩
      obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht₀₁)
        (((h1.1.mono hsub01).sub (h2.1.mono hsub01)).norm.add
          ((h1.2.1.mono hsub01).sub (h2.2.1.mono hsub01)).norm)
      set D : ℝ := ‖P₁ tm - P₂ tm‖ + ‖W₁ tm - W₂ tm‖
      have hD0 : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hmax_le : ∀ s ∈ Set.Icc t₀ t₁, ‖P₁ s - P₂ s‖ + ‖W₁ s - W₂ s‖ ≤ D := fun s hs ↦ by
        have h : ((fun x ↦ ‖(P₁ - P₂) x‖) + fun x ↦ ‖(W₁ - W₂) x‖) s ≤
            ((fun x ↦ ‖(P₁ - P₂) x‖) + fun x ↦ ‖(W₁ - W₂) x‖) tm := hmax hs
        exact h
      have hdiff_le := norm_mildRHS_diff_le_of_eqOn (F := F) (K := K) (δ := δ) hvW vP hM_P hM_R
        hL₁ hL₂ hLP hLR (le_max_left _ _) ht₀ ht₀₁ hD0 (h1.1.mono hsub1) (h1.2.1.mono hsub1)
        (h2.1.mono hsub1) (h2.2.1.mono hsub1) (fun s hs ↦ h1.2.2.1 s (hsub1 hs))
        (fun s hs ↦ h2.2.2.1 s (hsub1 hs)) (fun s hs ↦ hbd1 s (hsub1 hs))
        (fun s hs ↦ hbd2 s (hsub1 hs)) (Or.inr ih) hmax_le htm
      have htmT : tm ∈ Set.Icc (0 : ℝ) T := hsub01 htm
      rw [← (h1.2.2.2 tm htmT).1, ← (h2.2.2.2 tm htmT).1,
        ← (h1.2.2.2 tm htmT).2, ← (h2.2.2.2 tm htmT).2] at hdiff_le
      have hsmall : C * ((t₁ - t₀) + t₁ * (t₁ - t₀)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by nlinarith) hC0).trans hstep_contr
      have hD_zero : D = 0 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hD0]
      refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;>
        (by_cases hst₀ : s ≤ t₀
         · first | exact ih.1 ⟨hs.1, hst₀⟩ | exact ih.2 ⟨hs.1, hst₀⟩
         · have hle0 : ‖P₁ s - P₂ s‖ + ‖W₁ s - W₂ s‖ ≤ 0 :=
             (hmax_le s ⟨le_of_not_ge hst₀, hs.2⟩).trans hD_zero.le
           first
             | exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
                 ((le_add_of_nonneg_right (norm_nonneg _)).trans hle0) (norm_nonneg _)))
             | exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
                 ((le_add_of_nonneg_left (norm_nonneg _)).trans hle0) (norm_nonneg _))))
  obtain ⟨N, hN⟩ := exists_nat_gt (T / step)
  simpa only [min_eq_right ((div_lt_iff₀ hstep_pos).mp hN).le] using hstep_ind N

/-- Uniform-step local existence and uniqueness of nonnegative mild solutions: given `F` and
`M_max ≥ 0`, there exists `τ > 0` depending only on `F` and `M_max` (independent of `K`, `δ`,
`vW`, `vP`, and initial data with `‖P₀‖ + ‖W₀‖ ≤ M_max`) such that for every `0 ≤ T ≤ τ`, a
unique nonnegative mild solution exists on `[0, T]`. -/
theorem exists_local_mildSol_uniform_step (F : LineageFeedback) [IsStandingFeedback F]
    {M_max : ℝ} (hM_max : 0 ≤ M_max) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (K : InheritanceKernel) [IsBalancedInheritance K]
        (δ : ℝ → ℝ) [IsStandingDeathProfile δ]
        {vW : ℝ} (hvW : 0 < vW) (vP : ℝ)
        {P₀ W₀ : DamageDensity},
        IsNonnegDensity P₀ → IsNonnegDensity W₀ → ‖P₀‖ + ‖W₀‖ ≤ M_max →
        ∀ {T : ℝ}, 0 ≤ T → T ≤ τ →
          ∃ P W : ℝ → DamageDensity,
            IsMildSolOn F K δ hvW vP P₀ W₀ T P W ∧
            (∀ P' W' : ℝ → DamageDensity,
              IsMildSolOn F K δ hvW vP P₀ W₀ T P' W' →
              Set.EqOn P' P (Set.Icc 0 T) ∧ Set.EqOn W' W (Set.Icc 0 T)) := by
  obtain ⟨M_P, hM_P⟩ := IsStandingFeedback.«bdd_λP» (F := F)
  obtain ⟨M_R, hM_R⟩ := IsStandingFeedback.«bdd_λR» (F := F)
  obtain ⟨L₁, hL₁⟩ := IsStandingFeedback.lip_p₁ (F := F)
  obtain ⟨L₂, hL₂⟩ := IsStandingFeedback.lip_p₂ (F := F)
  obtain ⟨L_P, hLP⟩ := IsStandingFeedback.«lip_λP» (F := F)
  obtain ⟨L_R, hLR⟩ := IsStandingFeedback.«lip_λR» (F := F)
  have hMP0 : 0 ≤ M_P := (IsStandingFeedback.«λP_nonneg» (F := F) 0 le_rfl).trans (hM_P 0 le_rfl)
  have hMR0 : 0 ≤ M_R := (IsStandingFeedback.«λR_nonneg» (F := F) 0 le_rfl).trans (hM_R 0 le_rfl)
  set R : ℝ := 2 * M_max
  have hR0 : 0 ≤ R := by positivity
  set C : ℝ := picardLipConst R M_P M_R L₁ L₂ L_P L_R
  have hC0 : 0 ≤ C := picardLipConst_nonneg hR0 hMP0 hMR0 L₁ L₂ L_P L_R
  set τ : ℝ := min (1 / (2 * (4 * M_P + M_R) + 1)) (min 1 (1 / (4 * C + 1)))
  refine ⟨τ, by positivity, fun K _ δ _ vW hvW vP P₀ W₀ hP₀ hW₀ hM₀ T hT hTτ ↦ ?_⟩
  have hstep : T * (4 * M_P + M_R) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right (hTτ.trans (min_le_left _ _))
      (by positivity : 0 ≤ 4 * M_P + M_R)
    rw [one_div_mul_eq_div] at h1
    exact h1.trans ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith))
  have hcontr_val : C * (T + T ^ 2) ≤ 1 / 2 := by
    have hT1 : T ≤ 1 := hTτ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hTC : T ≤ 1 / (4 * C + 1) := hTτ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : C * (T + T ^ 2) ≤ (2 * C) / (4 * C + 1) := by
      have h2 := mul_le_mul_of_nonneg_left
        ((show T + T ^ 2 ≤ 2 * T by nlinarith).trans (mul_le_mul_of_nonneg_left hTC zero_le_two))
        hC0
      simpa only [mul_one_div, show C * (2 / (4 * C + 1)) = 2 * C / (4 * C + 1) by ring] using h2
    exact h1.trans ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith))
  have hmaps : Set.MapsTo (picardMap F K δ hvW vP P₀ W₀ hT)
      (nonnegHorizonBall T R) (nonnegHorizonBall T R) := fun u hu ↦
    picardMap_mem_nonnegHorizonBall hvW vP hP₀ hW₀ hM_P hM_R hT (by linarith) hstep hu
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict (picardMap F K δ hvW vP P₀ W₀ hT)
        (nonnegHorizonBall T R) (nonnegHorizonBall T R)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    change dist (picardMap F K δ hvW vP P₀ W₀ hT u₁.1) (picardMap F K δ hvW vP P₀ W₀ hT u₂.1) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist u₁.1 u₂.1
    rw [dist_eq_norm, dist_eq_norm]
    exact (picard_contraction_estimate hvW vP hM_P hM_R hL₁ hL₂ hLP hLR
      (by linarith) hT u₁.2 u₂.2).trans
      (mul_le_mul_of_nonneg_right (by simpa using hcontr_val) (norm_nonneg _))
  obtain ⟨u, hu_mem, hu_fix, _, _⟩ := hcontr.exists_fixedPoint' (isComplete_nonnegHorizonBall T R)
    hmaps (zero_mem_nonnegHorizonBall hR0) (edist_ne_top _ _)
  obtain ⟨hP_cont, hW_cont⟩ := continuous_proj_components hT u
  set P : ℝ → DamageDensity := fun s ↦ (u (Set.projIcc 0 T hT s)).fst
  set W : ℝ → DamageDensity := fun s ↦ (u (Set.projIcc 0 T hT s)).snd
  have hsol : IsMildSolOn F K δ hvW vP P₀ W₀ T P W := by
    refine ⟨hP_cont.continuousOn, hW_cont.continuousOn,
      fun t _ ↦ hu_mem.2 (Set.projIcc 0 T hT t), fun t ht ↦ ?_⟩
    have hpt : picardMap F K δ hvW vP P₀ W₀ hT u ⟨t, ht⟩ = u ⟨t, ht⟩ :=
      congrArg (fun f : HorizonStateSpace T ↦ f ⟨t, ht⟩) hu_fix
    rw [picardMap_apply_of_nonneg F K δ hvW vP P₀ W₀ hT hu_mem.2 ⟨t, ht⟩] at hpt
    have hP_eq : P t = (u ⟨t, ht⟩).fst := by simp only [P, Set.projIcc_of_mem hT ht]
    have hW_eq : W t = (u ⟨t, ht⟩).snd := by simp only [W, Set.projIcc_of_mem hT ht]
    exact ⟨by rw [hP_eq, ← hpt]; rfl, by rw [hW_eq, ← hpt]; rfl⟩
  exact ⟨P, W, hsol, fun P' W' hsol' ↦ eqOn_of_isMildSolOn hvW hsol' hsol⟩

/-- Concrete non-vacuous local mild-solution witness on the reference Hill parameterization
`refHillCoeffs`, symmetric inheritance kernel `symmInheritanceKernel`, uniform death rate
`refDelta`, unit speeds `vP = vW = 1`, and nontrivial initial densities `unitIntervalDensity`. -/
theorem refHillCoeffs_local_mildSol_witness :
    ∃ T : ℝ, 0 < T ∧ ∃ P W : ℝ → DamageDensity,
      IsMildSolOn refHillCoeffs.toFeedback symmInheritanceKernel (fun _ ↦ refDelta)
        zero_lt_one 1 unitIntervalDensity unitIntervalDensity T P W ∧
      P 0 = unitIntervalDensity ∧ W 0 = unitIntervalDensity := by
  obtain ⟨τ, hτ, hloc⟩ := exists_local_mildSol_uniform_step refHillCoeffs.toFeedback
    (M_max := 2) (by norm_num)
  have hM0 : ‖unitIntervalDensity‖ + ‖unitIntervalDensity‖ ≤ 2 := by
    rw [norm_unitIntervalDensity]; norm_num
  obtain ⟨P, W, hsol, _⟩ := hloc symmInheritanceKernel (fun _ ↦ refDelta) zero_lt_one 1
    isNonnegDensity_unitIntervalDensity isNonnegDensity_unitIntervalDensity hM0 hτ.le le_rfl
  exact ⟨τ, hτ, P, W, hsol, hsol.at_zero hτ.le⟩

attribute [nolint defsWithUnderscore]
  mildSourceP mildRHS_P mildRHS_W IsMildSolOn IsGlobalMildSol
  nonnegHorizonBall picardPairEval picardMap picardLipConst

end Papers.arxiv_2603_12713

