module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_23489.Defs
public import Papers.arxiv_2608_23489.SharpFront
public import Papers.arxiv_2608_23489.PerturbedOrbit
public import Papers.arxiv_2608_23489.PerturbedUniqueness

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp-to-Smooth Travelling Wave Transition, General Speeds, and Leading-Edge Decay

Global reparametrization of the perturbed heteroclinic orbit to a $C^\infty$ strictly decreasing
travelling-front solution of $u_t = (u^n u_x)_x + u(1 - u^n)$, Theorem 1 (`thm:1`), Remark 2
(general wave-speed perturbations $c_{\min} + \mu(\varepsilon)$), Remark 3 (regularity dichotomy
between $\varepsilon = 0$ and $\varepsilon > 0$), and Remark 4 (exact leading-edge center-manifold
decay $U' = -U/c + \mathcal{O}(U^{n+1})$ and $\lim_{\eta \to +\infty} U'(\eta) = 0$) from
Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Sections 1–2).

## Main declarations

- `Papers.arxiv_2608_23489.exists_smooth_monotone_front`
- `Papers.arxiv_2608_23489.exists_smooth_monotone_PDE_front`
- `Papers.arxiv_2608_23489.thm1_sharp_to_smooth_transition`
- `Papers.arxiv_2608_23489.exists_smooth_monotone_front_general_speed`
- `Papers.arxiv_2608_23489.tendsto_sharpFrontProfile_div_asymp_nhdsLT`
- `Papers.arxiv_2608_23489.regularity_dichotomy_sharp_vs_smooth`
- `Papers.arxiv_2608_23489.smoothFront_leadingEdge_decay`

## Source correspondence

- Section 1 (`\label{thm:1}`, lines 132–135): `exists_smooth_monotone_front`,
  `exists_smooth_monotone_PDE_front`, `thm1_sharp_to_smooth_transition`.
- Section 1 (Remark 2, lines 136–138): `exists_smooth_monotone_front_general_speed`.
- Section 2 (Remark 3, lines 170–180): `tendsto_sharpFrontProfile_div_asymp_nhdsLT`,
  `regularity_dichotomy_sharp_vs_smooth`.
- Section 2 (Remark 4, lines 197–205): `smoothFront_leadingEdge_decay`.

## Formalization Notes

Statement note on Theorem 1 (`arXiv:2608.23489v2`, line 133): see `SharpFront.lean` and
`README.md#formalization-notes`. Theorem `thm1_sharp_to_smooth_transition` pairs the smooth
monotone PDE fronts for $\varepsilon \in (0, \varepsilon_0)$ with the sharp-front disproof and
regularity dichotomy at $\varepsilon = 0$ ($c = c_{\min}$).
-/

public section

namespace Papers.arxiv_2608_23489

open Asymptotics Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Global Reparametrization and Existence of Smooth Monotone Fronts (Theorem 1) -/

private lemma eventually_le_of_deriv_le_neg_one {f : ℝ → ℝ} {η₀ M : ℝ}
    (hcont : Continuous f) (hdiff : ∀ η : ℝ, DifferentiableAt ℝ f η)
    (hstep : ∀ η : ℝ, η₀ ≤ η → M ≤ f η → deriv f η ≤ -1) :
    ∃ η₁ : ℝ, η₀ ≤ η₁ ∧ ∀ η : ℝ, η₁ ≤ η → f η ≤ M := by
  have hex : ∃ η₁ : ℝ, η₀ ≤ η₁ ∧ f η₁ ≤ M := by
    by_contra hnot
    push Not at hnot
    let η_end : ℝ := η₀ + max (f η₀ - M) 0 + 1
    have hlt : η₀ < η_end := by dsimp only [η_end]; linarith [le_max_right (f η₀ - M) 0]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt hcont.continuousOn
      fun t _ ↦ (hdiff t).differentiableWithinAt
    have hder : deriv f ξ ≤ -1 := hstep ξ hξ_mem.1.le (hnot ξ hξ_mem.1.le).le
    have hdiff_le : f η_end - f η₀ ≤ -(η_end - η₀) := by
      have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hξ_eq.symm ▸ hder)
      linarith
    have hbad : f η_end ≤ M - 1 := by
      have : f η₀ - M ≤ max (f η₀ - M) 0 := le_max_left _ _
      dsimp only [η_end] at hdiff_le ⊢; linarith
    linarith [hnot η_end hlt.le]
  obtain ⟨η₁, hη₁_ge, hf₁_le⟩ := hex
  refine ⟨η₁, hη₁_ge, fun η hη ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let T : Set ℝ := Icc η₁ η ∩ f ⁻¹' Iic M
  have hT_closed : IsClosed T :=
    hcont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tStar : ℝ := sSup T
  have htStar_mem : tStar ∈ T :=
    hT_closed.csSup_mem ⟨η₁, ⟨le_rfl, hη⟩, hf₁_le⟩ (bddAbove_Icc.mono inter_subset_left)
  have htStar_lt : tStar < η := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
    rw [heq] at htStar_mem; have : f η ≤ M := htStar_mem.2; linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f htStar_lt hcont.continuousOn
    fun t _ ↦ (hdiff t).differentiableWithinAt
  have hξ_not : ξ ∉ T := fun hT ↦
    not_le_of_gt hξ_mem.1 (le_csSup (bddAbove_Icc.mono inter_subset_left) hT)
  have hfξ_gt : M < f ξ := by
    by_contra hle
    exact hξ_not ⟨⟨htStar_mem.1.1.trans hξ_mem.1.le, hξ_mem.2.le⟩, not_lt.mp hle⟩
  have hder : deriv f ξ ≤ -1 :=
    hstep ξ (hη₁_ge.trans (htStar_mem.1.1.trans hξ_mem.1.le)) hfξ_gt.le
  have hpos : 0 < (f η - f tStar) / (η - tStar) :=
    div_pos (sub_pos.mpr (lt_of_le_of_lt htStar_mem.2 hgt)) (sub_pos.mpr htStar_lt)
  linarith

private lemma heteroclinic_upper_ratio_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℝ × ℝ} (hγ : IsHeteroclinicSolUW n ε γ)
    (hbnd : ∀ ξ : ℝ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n) :
    ∃ ξ₁ : ℝ, ∀ ξ : ℝ, ξ₁ ≤ ξ → minWaveSpeed n - (γ ξ).2 ≤ (4 / ε) * (γ ξ).1 ^ n := by
  have hpow : ∀ ξ : ℝ, (γ ξ).1 ^ (n - 1) * (γ ξ).1 = (γ ξ).1 ^ n := fun ξ ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  let q : ℝ → ℝ := fun ξ ↦ (minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n
  have hq_pos : ∀ ξ : ℝ, 0 < q ξ := fun ξ ↦
    div_pos (sub_pos.mpr (hbnd ξ).2.2) (pow_pos (hbnd ξ).1 n)
  have hq_deriv : ∀ ξ : ℝ,
      HasDerivAt q (-q ξ * ((γ ξ).2 + ε - (n : ℝ) * (minWaveSpeed n - (γ ξ).2)) +
        (1 - (γ ξ).1 ^ n)) ξ := fun ξ ↦ by
    have hic := hγ.isIntegralCurve ξ
    have hy_d := hasDerivAt_minWaveSpeed_sub_snd_pertPhaseField2D hic
    have hU_d := hasDerivAt_fst_pertPhaseField2D hic
    have hUn_d : HasDerivAt (fun t ↦ (γ t).1 ^ n)
        (-(n : ℝ) * (γ ξ).1 ^ n * (minWaveSpeed n - (γ ξ).2)) ξ := by
      refine (hU_d.fun_pow n).congr_deriv ?_
      calc
        (n : ℝ) * (γ ξ).1 ^ (n - 1) * ((γ ξ).1 * ((γ ξ).2 - minWaveSpeed n))
            = -(n : ℝ) * ((γ ξ).1 ^ (n - 1) * (γ ξ).1) * (minWaveSpeed n - (γ ξ).2) := by ring
        _ = -(n : ℝ) * (γ ξ).1 ^ n * (minWaveSpeed n - (γ ξ).2) := by rw [hpow]
    have hq_d := hy_d.div hUn_d (pow_ne_zero n (hbnd ξ).1.ne')
    refine hq_d.congr_deriv ?_
    have hun_ne : (γ ξ).1 ^ n ≠ 0 := pow_ne_zero n (hbnd ξ).1.ne'
    dsimp only [q]
    field_simp [hun_ne]; ring
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun ξ ↦ (hq_deriv ξ).continuousAt
  have hW_lim : Tendsto (fun ξ ↦ (γ ξ).2) atTop (𝓝 (minWaveSpeed n)) := by
    simpa [equilQPlus_def, Function.comp_def] using
      (continuous_snd.tendsto (equilQPlus n)).comp hγ.tendsto_atTop
  have hy_lim : Tendsto (fun ξ ↦ (n : ℝ) * (minWaveSpeed n - (γ ξ).2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := minWaveSpeed n)).sub hW_lim)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hW_lim.eventually (lt_mem_nhds (minWaveSpeed_pos n)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (hy_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))
  let ξ₀ : ℝ := max M₁ M₂
  have hq_neg1 : ∀ ξ : ℝ, ξ₀ ≤ ξ → 4 / ε ≤ q ξ → deriv q ξ ≤ -1 := fun ξ hξ hq_ge ↦ by
    rw [(hq_deriv ξ).deriv]
    have hW_nn : 0 ≤ (γ ξ).2 := (hM₁ ξ ((le_max_left _ _).trans hξ)).le
    have hny_le : (n : ℝ) * (minWaveSpeed n - (γ ξ).2) ≤ ε / 2 :=
      (hM₂ ξ ((le_max_right _ _).trans hξ)).le
    have hfac : ε / 2 ≤ (γ ξ).2 + ε - (n : ℝ) * (minWaveSpeed n - (γ ξ).2) := by linarith
    have h1Un : 1 - (γ ξ).1 ^ n ≤ 1 := by linarith [pow_pos (hbnd ξ).1 n]
    have hmul : (4 / ε) * (ε / 2) ≤
        q ξ * ((γ ξ).2 + ε - (n : ℝ) * (minWaveSpeed n - (γ ξ).2)) :=
      mul_le_mul hq_ge hfac (by positivity) (hq_pos ξ).le
    have h42 : (4 / ε) * (ε / 2) = 2 := by field_simp; norm_num
    linarith
  obtain ⟨ξ₁, -, hq_le⟩ := eventually_le_of_deriv_le_neg_one hq_cont
    (fun ξ ↦ (hq_deriv ξ).differentiableAt) hq_neg1
  exact ⟨ξ₁, fun ξ hξ ↦ (div_le_iff₀ (pow_pos (hbnd ξ).1 n)).mp (hq_le ξ hξ)⟩

/-- Existence of a $C^\infty$ strictly decreasing travelling-front profile $U(\eta)$ of speed
$c = \frac{1}{\sqrt{1+n}} + \varepsilon$ for every $n \ge 1$ and $\varepsilon > 0$. -/
theorem exists_smooth_monotone_front {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℝ → ℝ, IsSmoothMonotoneFront n (pertWaveSpeed n ε) U := by
  obtain ⟨γ, hγ, hR⟩ := exists_perturbedHeteroclinicOrbit_of_pos hn hε
  have hbnd : ∀ ξ : ℝ, 0 < (γ ξ).1 ∧ (γ ξ).1 < 1 ∧ (γ ξ).2 < minWaveSpeed n := fun ξ ↦ by
    have h := hR ξ
    rw [inRegionR_iff] at h
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hγ_cont : Continuous γ := hγ.isIntegralCurve.continuous
  have hUn_cont : Continuous (fun ξ : ℝ ↦ (γ ξ).1 ^ n) := hγ_cont.fst.pow n
  let η_of_ξ : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (γ s).1 ^ n
  have hη_deriv : ∀ ξ : ℝ, HasDerivAt η_of_ξ ((γ ξ).1 ^ n) ξ := fun ξ ↦ by
    simpa [η_of_ξ] using intervalIntegral.integral_hasDerivAt_right
      (hUn_cont.intervalIntegrable 0 ξ) (hUn_cont.stronglyMeasurableAtFilter _ _)
      hUn_cont.continuousAt
  have hη_cont : Continuous η_of_ξ :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hη_deriv ξ).continuousAt
  have hη_strict : StrictMono η_of_ξ :=
    strictMono_of_deriv_pos fun ξ ↦ by rw [(hη_deriv ξ).deriv]; exact pow_pos (hbnd ξ).1 n
  have hη_bot : Tendsto η_of_ξ atBot atBot := by
    have hU_bot : Tendsto (fun ξ ↦ (γ ξ).1) atBot (𝓝 1) := by
      simpa [equilQMinus_def, Function.comp_def] using
        (continuous_fst.tendsto (equilQMinus n)).comp hγ.tendsto_atBot
    have hUn_bot : Tendsto (fun ξ ↦ (γ ξ).1 ^ n) atBot (𝓝 1) := by simpa using hU_bot.pow n
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.mp
      (hUn_bot.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hmono : MonotoneOn (fun ξ ↦ η_of_ξ ξ - (1 / 2 : ℝ) * ξ) (Iic M₀) := by
      have hd : ∀ ξ : ℝ, HasDerivAt (fun t ↦ η_of_ξ t - (1 / 2 : ℝ) * t) ((γ ξ).1 ^ n - 1 / 2) ξ :=
        fun ξ ↦ (hη_deriv ξ).fun_sub (((hasDerivAt_id ξ).const_mul (1 / 2)).congr_deriv (by ring))
      refine monotoneOn_of_deriv_nonneg (convex_Iic M₀)
        (fun ξ _ ↦ (hd ξ).continuousAt.continuousWithinAt)
        (fun ξ _ ↦ (hd ξ).differentiableAt.differentiableWithinAt)
        fun ξ hξ ↦ ?_
      rw [interior_Iic] at hξ
      rw [(hd ξ).deriv]
      linarith [hM₀ ξ hξ.le]
    have hbound : ∀ ξ ≤ M₀, η_of_ξ ξ ≤ η_of_ξ M₀ + (1 / 2 : ℝ) * (ξ - M₀) := fun ξ hξ ↦ by
      have hle := hmono hξ (le_rfl : M₀ ∈ Iic M₀) hξ
      linarith
    have hlim : Tendsto (fun ξ : ℝ ↦ η_of_ξ M₀ + (1 / 2 : ℝ) * (ξ - M₀)) atBot atBot :=
      tendsto_const_nhds.add_atBot
        (Tendsto.const_mul_atBot (by positivity) (tendsto_id.atBot_add tendsto_const_nhds))
    exact tendsto_atBot_mono' _ (eventually_atBot.mpr ⟨M₀, hbound⟩) hlim
  have hη_top : Tendsto η_of_ξ atTop atTop := by
    obtain ⟨ξ₁, hξ₁⟩ := heteroclinic_upper_ratio_bound hn hε hγ hbnd
    let invUn : ℝ → ℝ := fun ξ ↦ ((γ ξ).1 ^ n)⁻¹
    have hinv_deriv : ∀ ξ : ℝ,
        HasDerivAt invUn ((n : ℝ) * (minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n) ξ := fun ξ ↦ by
      have hpow : (γ ξ).1 ^ (n - 1) * (γ ξ).1 = (γ ξ).1 ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have hU_d := hasDerivAt_fst_pertPhaseField2D (hγ.isIntegralCurve ξ)
      have hUn_d : HasDerivAt (fun t ↦ (γ t).1 ^ n)
          (-(n : ℝ) * (γ ξ).1 ^ n * (minWaveSpeed n - (γ ξ).2)) ξ := by
        refine (hU_d.fun_pow n).congr_deriv ?_
        calc
          (n : ℝ) * (γ ξ).1 ^ (n - 1) * ((γ ξ).1 * ((γ ξ).2 - minWaveSpeed n))
              = -(n : ℝ) * ((γ ξ).1 ^ (n - 1) * (γ ξ).1) * (minWaveSpeed n - (γ ξ).2) := by ring
          _ = -(n : ℝ) * (γ ξ).1 ^ n * (minWaveSpeed n - (γ ξ).2) := by rw [hpow]
      refine (hUn_d.inv (pow_ne_zero n (hbnd ξ).1.ne')).congr_deriv ?_
      have hun_ne : (γ ξ).1 ^ n ≠ 0 := pow_ne_zero n (hbnd ξ).1.ne'
      field_simp [hun_ne]
    let B : ℝ := (n : ℝ) * (4 / ε)
    have hB_pos : 0 < B := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity
    let A : ℝ := invUn ξ₁
    have hA_pos : 0 < A := inv_pos.mpr (pow_pos (hbnd ξ₁).1 n)
    have hanti : AntitoneOn (fun ξ ↦ invUn ξ - B * (ξ - ξ₁)) (Ici ξ₁) := by
      have hd : ∀ ξ : ℝ,
          HasDerivAt (fun t ↦ invUn t - B * (t - ξ₁))
            ((n : ℝ) * (minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n - B) ξ := fun ξ ↦
        (hinv_deriv ξ).fun_sub
          ((((hasDerivAt_id ξ).sub_const ξ₁).const_mul B).congr_deriv (by ring))
      refine antitoneOn_of_deriv_nonpos (convex_Ici ξ₁)
        (fun ξ _ ↦ (hd ξ).continuousAt.continuousWithinAt)
        (fun ξ _ ↦ (hd ξ).differentiableAt.differentiableWithinAt)
        fun ξ hξ ↦ ?_
      rw [interior_Ici] at hξ
      rw [(hd ξ).deriv]
      have hq := (div_le_iff₀ (pow_pos (hbnd ξ).1 n)).mpr (hξ₁ ξ hξ.le)
      have hnq : (n : ℝ) * (minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n ≤ B := by
        dsimp only [B]
        calc
          (n : ℝ) * (minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n
              = (n : ℝ) * ((minWaveSpeed n - (γ ξ).2) / (γ ξ).1 ^ n) := by ring
          _ ≤ (n : ℝ) * (4 / ε) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)
      linarith
    have hUn_lb : ∀ ξ : ℝ, ξ₁ ≤ ξ → 1 / (A + B * (ξ - ξ₁)) ≤ (γ ξ).1 ^ n := fun ξ hξ ↦ by
      have hle := hanti (le_rfl : ξ₁ ∈ Ici ξ₁) hξ hξ
      simp only [sub_self, mul_zero, sub_zero] at hle
      have hinv_le : ((γ ξ).1 ^ n)⁻¹ ≤ A + B * (ξ - ξ₁) := by
        dsimp only [invUn, A] at hle ⊢; linarith
      have hden_pos : 0 < A + B * (ξ - ξ₁) := by
        have : 0 ≤ B * (ξ - ξ₁) := mul_nonneg hB_pos.le (sub_nonneg.mpr hξ)
        linarith
      calc
        1 / (A + B * (ξ - ξ₁)) = (A + B * (ξ - ξ₁))⁻¹ := one_div _
        _ ≤ (((γ ξ).1 ^ n)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (pow_pos (hbnd ξ).1 n)) hinv_le
        _ = (γ ξ).1 ^ n := inv_inv _
    let L : ℝ → ℝ := fun ξ ↦ (1 / B) * Real.log (1 + (B / A) * (ξ - ξ₁))
    have hL_deriv : ∀ ξ : ℝ, ξ₁ ≤ ξ → HasDerivAt L (1 / (A + B * (ξ - ξ₁))) ξ := fun ξ hξ ↦ by
      have harg_pos : 0 < 1 + (B / A) * (ξ - ξ₁) := by
        have : 0 ≤ (B / A) * (ξ - ξ₁) := mul_nonneg (div_pos hB_pos hA_pos).le (sub_nonneg.mpr hξ)
        linarith
      have h_in : HasDerivAt (fun t : ℝ ↦ 1 + (B / A) * (t - ξ₁)) (B / A) ξ := by
        simpa using (((hasDerivAt_id ξ).sub_const ξ₁).const_mul (B / A)).const_add 1
      refine ((Real.hasDerivAt_log harg_pos.ne').scomp ξ h_in |>.const_mul (1 / B)).congr_deriv ?_
      rw [smul_eq_mul]
      field_simp [hB_pos.ne', hA_pos.ne', harg_pos.ne']
    have hη_L_mono : MonotoneOn (fun ξ ↦ η_of_ξ ξ - L ξ) (Ici ξ₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici ξ₁)
        (fun ξ hξ ↦ ((hη_deriv ξ).sub (hL_deriv ξ hξ)).continuousAt.continuousWithinAt)
        (fun ξ hξ ↦ ((hη_deriv ξ).sub
          (hL_deriv ξ (interior_subset hξ))).differentiableAt.differentiableWithinAt)
        fun ξ hξ ↦ ?_
      rw [interior_Ici] at hξ
      have hd : HasDerivAt (fun t ↦ η_of_ξ t - L t) ((γ ξ).1 ^ n - 1 / (A + B * (ξ - ξ₁))) ξ :=
        (hη_deriv ξ).sub (hL_deriv ξ hξ.le)
      rw [hd.deriv]
      linarith [hUn_lb ξ hξ.le]
    have hη_lb : ∀ ξ : ℝ, ξ₁ ≤ ξ → η_of_ξ ξ₁ + L ξ ≤ η_of_ξ ξ := fun ξ hξ ↦ by
      have hle := hη_L_mono (le_rfl : ξ₁ ∈ Ici ξ₁) hξ hξ
      have hL0 : L ξ₁ = 0 := by simp [L]
      linarith
    have hL_top : Tendsto L atTop atTop := by
      have harg : Tendsto (fun ξ : ℝ ↦ 1 + (B / A) * (ξ - ξ₁)) atTop atTop :=
        tendsto_const_nhds.add_atTop
          (Tendsto.const_mul_atTop (div_pos hB_pos hA_pos)
            (tendsto_id.atTop_add tendsto_const_nhds))
      exact Tendsto.const_mul_atTop (one_div_pos.mpr hB_pos) (Real.tendsto_log_atTop.comp harg)
    exact tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨ξ₁, hη_lb⟩)
      (tendsto_const_nhds.add_atTop hL_top)
  have hsurj : ∀ η : ℝ, ∃ ξ : ℝ, η_of_ξ ξ = η := fun η ↦ by
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hη_bot.eventually (eventually_le_atBot η))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hη_top.eventually (eventually_ge_atTop η))
    obtain ⟨ξ, -, hξ⟩ := intermediate_value_Icc min_le_max hη_cont.continuousOn
      ⟨ha (min a b) (min_le_left _ _), hb (max a b) (le_max_right _ _)⟩
    exact ⟨ξ, hξ⟩
  let ξ_of_η : ℝ → ℝ := fun η ↦ (hsurj η).choose
  have hξ_right : ∀ η : ℝ, η_of_ξ (ξ_of_η η) = η := fun η ↦ (hsurj η).choose_spec
  have hξ_strict : StrictMono ξ_of_η := fun η₁ η₂ hlt ↦
    hη_strict.lt_iff_lt.mp (by rwa [hξ_right η₁, hξ_right η₂])
  have hξ_cont : Continuous ξ_of_η := by
    rw [continuous_iff_continuousAt]
    intro η
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have ha_lt : η_of_ξ (ξ_of_η η - δ) < η := by
      calc
        η_of_ξ (ξ_of_η η - δ) < η_of_ξ (ξ_of_η η) := hη_strict (by linarith)
        _ = η := hξ_right η
    have hlt_b : η < η_of_ξ (ξ_of_η η + δ) := by
      calc
        η = η_of_ξ (ξ_of_η η) := (hξ_right η).symm
        _ < η_of_ξ (ξ_of_η η + δ) := hη_strict (by linarith)
    let r : ℝ := min (η - η_of_ξ (ξ_of_η η - δ)) (η_of_ξ (ξ_of_η η + δ) - η)
    refine ⟨r, lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hlt_b), fun y hy_dist ↦ ?_⟩
    rw [Real.dist_eq] at hy_dist ⊢
    rw [abs_lt] at hy_dist ⊢
    have h1 : η_of_ξ (ξ_of_η η - δ) < η_of_ξ (ξ_of_η y) := by
      rw [hξ_right y]
      linarith [min_le_left (η - η_of_ξ (ξ_of_η η - δ)) (η_of_ξ (ξ_of_η η + δ) - η)]
    have h2 : η_of_ξ (ξ_of_η y) < η_of_ξ (ξ_of_η η + δ) := by
      rw [hξ_right y]
      linarith [min_le_right (η - η_of_ξ (ξ_of_η η - δ)) (η_of_ξ (ξ_of_η η + δ) - η)]
    exact ⟨by linarith [hη_strict.lt_iff_lt.mp h1], by linarith [hη_strict.lt_iff_lt.mp h2]⟩
  have hξ_deriv : ∀ η : ℝ, HasDerivAt ξ_of_η (((γ (ξ_of_η η)).1 ^ n)⁻¹) η := fun η ↦
    (hη_deriv (ξ_of_η η)).of_local_left_inverse hξ_cont.continuousAt
      (pow_ne_zero n (hbnd (ξ_of_η η)).1.ne') (Eventually.of_forall hξ_right)
  have hξ_bot : Tendsto ξ_of_η atBot atBot := tendsto_atBot.mpr fun M ↦
    eventually_atBot.mpr ⟨η_of_ξ M, fun η hη ↦ hη_strict.le_iff_le.mp (by rwa [hξ_right])⟩
  have hξ_top : Tendsto ξ_of_η atTop atTop := tendsto_atTop.mpr fun M ↦
    eventually_atTop.mpr ⟨η_of_ξ M, fun η hη ↦ hη_strict.le_iff_le.mp (by rwa [hξ_right])⟩
  exact ⟨fun η ↦ (γ (ξ_of_η η)).1,
    hγ.isSmoothMonotoneFront_reparam hn (fun ξ ↦ ⟨(hbnd ξ).1, (hbnd ξ).2.1⟩)
      (fun ξ ↦ (hbnd ξ).2.2) hξ_deriv hξ_bot hξ_top⟩

/-- Existence of a $C^\infty$ strictly decreasing space-time travelling-front solution
`u(x, t) = U(x - c t)` of the degenerate Fisher–KPP PDE at speed `pertWaveSpeed n ε`
for every $n \ge 1$ and $\varepsilon > 0$. -/
theorem exists_smooth_monotone_PDE_front {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ → ℝ → ℝ, IsSmoothMonotonePDEFront n (pertWaveSpeed n ε) u := by
  obtain ⟨U, hU⟩ := exists_smooth_monotone_front hn hε
  exact ⟨fun x t ↦ U (x - pertWaveSpeed n ε * t), hU.isSmoothMonotonePDEFront⟩

/-- Sharp-to-smooth travelling wave transition for $u_t = (u^n u_x)_x + u(1 - u^n)$: for every
$n \ge 1$ there exists $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0)$
the PDE admits a $C^\infty$ strictly decreasing travelling-front solution connecting $1$ to $0$ at
wave speed $c = \frac{1}{\sqrt{1+n}} + \varepsilon$, whereas at the minimal speed $\varepsilon = 0$
($c = c_{\min}$) no smooth monotone PDE front exists and the sharp front `sharpFrontProfile n`
connects $1$ to $0$, satisfies the travelling-wave ODE away from $\eta = 0$, and fails to be
differentiable at $\eta = 0$. -/
theorem thm1_sharp_to_smooth_transition {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃ u : ℝ → ℝ → ℝ, IsSmoothMonotonePDEFront n (pertWaveSpeed n ε) u) ∧
      (¬ ∃ u : ℝ → ℝ → ℝ, IsSmoothMonotonePDEFront n (pertWaveSpeed n 0) u) ∧
      (Antitone (sharpFrontProfile n) ∧
        Tendsto (sharpFrontProfile n) atBot (𝓝 1) ∧
        Tendsto (sharpFrontProfile n) atTop (𝓝 0) ∧
        (∀ η : ℝ, η ≠ 0 →
          -minWaveSpeed n * deriv (sharpFrontProfile n) η =
            deriv (fun s ↦ sharpFrontProfile n s ^ n * deriv (sharpFrontProfile n) s) η +
              sharpFrontProfile n η * (1 - sharpFrontProfile n η ^ n)) ∧
        ¬ DifferentiableAt ℝ (sharpFrontProfile n) 0) := by
  refine ⟨1, zero_lt_one, fun _ hε ↦ exists_smooth_monotone_PDE_front hn hε.1, ?_, ?_⟩
  · rw [pertWaveSpeed_zero]
    exact not_exists_isSmoothMonotonePDEFront_minWaveSpeed hn
  · exact ⟨antitone_sharpFrontProfile hn, tendsto_sharpFrontProfile_atBot hn,
      tendsto_sharpFrontProfile_atTop n, fun _ hη ↦ sharpFrontProfile_ode_of_ne_zero hn hη,
      not_differentiableAt_sharpFrontProfile_zero hn⟩

/-! ### 2. General Speed Perturbations (Remark 2) and Regularity Dichotomy (Remark 3) -/

/-- General wave-speed perturbations above $c_{\min}$: for any $n \ge 1$ and any perturbation
$\mu(\varepsilon) \to 0^+$ as $\varepsilon \to 0^+$, there exists $\varepsilon_0 > 0$ such that
for all $\varepsilon \in (0, \varepsilon_0)$ the PDE admits a smooth monotone travelling front
with wave speed $c = \frac{1}{\sqrt{1+n}} + \mu(\varepsilon)$. -/
theorem exists_smooth_monotone_front_general_speed {n : ℕ} (hn : 1 ≤ n) {μ : ℝ → ℝ}
    (hμ : Tendsto μ (𝓝[>] 0) (𝓝[>] 0)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∃ u : ℝ → ℝ → ℝ, IsSmoothMonotonePDEFront n (minWaveSpeed n + μ ε) u := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hμ self_mem_nhdsWithin))
  refine ⟨r, hr_pos, fun ε hε ↦ exists_smooth_monotone_PDE_front hn (hr (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1)⟩

/-- Leading-edge asymptotic equivalence
$\lim_{\eta \to 0^-} \frac{U(\eta)}{(-n c_{\min} \eta)^{1/n}} = 1$ for the sharp front
`sharpFrontProfile n` when $n \ge 1$. -/
theorem tendsto_sharpFrontProfile_div_asymp_nhdsLT {n : ℕ} (hn : 1 ≤ n) :
    Tendsto
      (fun η : ℝ ↦ sharpFrontProfile n η / (-((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)))
      (𝓝[<] 0) (𝓝 1) := by
  let k : ℝ := (n : ℝ) * minWaveSpeed n
  have hk_pos : 0 < k := mul_pos (Nat.cast_pos.mpr hn) (minWaveSpeed_pos n)
  have hexp_slope : Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.exp_zero] using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
  have hmul_nhds : Tendsto (fun η : ℝ ↦ k * η) (𝓝[<] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun η : ℝ ↦ k * η) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
      exact (mul_neg_of_pos_of_neg hk_pos hη).ne
  have hratio : Tendsto (fun η : ℝ ↦ (1 - Real.exp (k * η)) / (-(k * η))) (𝓝[<] 0) (𝓝 1) := by
    refine (hexp_slope.comp hmul_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
    have hne : k * η ≠ 0 := (mul_neg_of_pos_of_neg hk_pos hη).ne
    simp only [Function.comp_def, slope_def_field, sub_zero, Real.exp_zero]
    field_simp [hne]; ring
  have hrpow : Tendsto
      (fun η : ℝ ↦ ((1 - Real.exp (k * η)) / (-(k * η))) ^ (1 / (n : ℝ))) (𝓝[<] 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) (1 / (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp
        hratio
  refine hrpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η < 0)
  have h1E_pos : 0 < 1 - Real.exp (k * η) := by
    linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk_pos hη)]
  have hden_pos : 0 < -(k * η) := neg_pos.mpr (mul_neg_of_pos_of_neg hk_pos hη)
  rw [Real.div_rpow h1E_pos.le hden_pos.le, ← sharpFrontProfile_of_neg n hη]

/-- Regularity dichotomy between sharp fronts at $\varepsilon = 0$ and smooth fronts for
$\varepsilon > 0$: at $\varepsilon = 0$, `sharpFrontProfile n` vanishes on $[0, \infty)$, satisfies
$U(\eta) \sim (-n c_{\min} \eta)^{1/n}$ as $\eta \to 0^-$, is globally Lipschitz ($C^{0,1}$) with
a jump discontinuity in $U'$ at $\eta = 0$ for $n = 1$, and has $U'(\eta) \to -\infty$ as
$\eta \to 0^-$ while remaining globally $C^{0, 1/n}$ for $n \ge 2$; by contrast, for every
$\varepsilon > 0$ smooth monotone fronts exist and every smooth monotone front is strictly positive
and $C^\infty$ on all of $\mathbb{R}$. -/
theorem regularity_dichotomy_sharp_vs_smooth {n : ℕ} (hn : 1 ≤ n) :
    ((∀ η : ℝ, 0 < sharpFrontProfile n η ↔ η < 0) ∧
      (∀ η : ℝ, 0 ≤ η → sharpFrontProfile n η = 0) ∧
      Tendsto
        (fun η : ℝ ↦ sharpFrontProfile n η / (-((n : ℝ) * minWaveSpeed n * η)) ^ (1 / (n : ℝ)))
        (𝓝[<] 0) (𝓝 1) ∧
      (LipschitzWith (⟨1 / √2, by positivity⟩ : ℝ≥0) (sharpFrontProfile 1) ∧
        Tendsto (deriv (sharpFrontProfile 1)) (𝓝[<] 0) (𝓝 (-1 / √2)) ∧
        Tendsto (deriv (sharpFrontProfile 1)) (𝓝[>] 0) (𝓝 0)) ∧
      (2 ≤ n → Tendsto (deriv (sharpFrontProfile n)) (𝓝[<] 0) atBot) ∧
      MemHolder (1 / (n : ℝ≥0)) (sharpFrontProfile n)) ∧
    (∀ ε : ℝ, 0 < ε →
      (∃ U : ℝ → ℝ, IsSmoothMonotoneFront n (pertWaveSpeed n ε) U) ∧
      (∀ U : ℝ → ℝ, IsSmoothMonotoneFront n (pertWaveSpeed n ε) U →
        (∀ η : ℝ, 0 < U η) ∧ ContDiff ℝ (⊤ : ℕ∞) U)) := by
  refine ⟨⟨fun _ ↦ sharpFrontProfile_pos_iff hn, fun _ hη ↦ sharpFrontProfile_of_nonneg n hη,
    tendsto_sharpFrontProfile_div_asymp_nhdsLT hn,
    ⟨lipschitzWith_sharpFrontProfile_one_exact, tendsto_deriv_sharpFrontProfile_one_nhdsLT,
      tendsto_deriv_sharpFrontProfile_one_nhdsGT⟩,
    fun hn2 ↦ tendsto_deriv_sharpFrontProfile_nhdsLT_atBot hn2,
    memHolder_sharpFrontProfile hn⟩,
    fun _ hε ↦ ⟨exists_smooth_monotone_front hn hε, fun _ hU ↦ ⟨hU.pos, hU.contDiff⟩⟩⟩

/-! ### 3. Leading-Edge Center-Manifold Decay of Smooth Fronts (Remark 4) -/

private lemma centerManifold_ratio_deriv_alg {n : ℕ} {c u v dv : ℝ}
    (hu : u ≠ 0) (hc : c ≠ 0) (hV : u * dv = -c * v - v ^ 2 - u * (1 - u)) :
    ((dv + (n : ℝ) / c * v) * u ^ 2 - (v + u / c) * (2 * (n : ℝ) * u * v)) / (u ^ 2) ^ 2 =
      (-((v + u / c) / u ^ 2) * (c + (v + u / c) - (2 + (n : ℝ)) / c * u + 2 * (n : ℝ) * v) +
        (1 - (1 + (n : ℝ)) / c ^ 2)) / u := by
  field_simp [hu, hc]
  linear_combination c ^ 2 * hV

/-- Leading-edge asymptotic decay of smooth monotone travelling fronts: for every $n \ge 1$,
$\varepsilon > 0$, and smooth monotone travelling front $U$ of speed
$c = \frac{1}{\sqrt{1+n}} + \varepsilon$, the flux variable $V = U^{n-1} U'$ satisfies
$V(\eta) = -U(\eta)^n / c + \mathcal{O}(U(\eta)^{2n})$ as $\eta \to +\infty$, consequently
$U'(\eta) = -U(\eta) / c + \mathcal{O}(U(\eta)^{n+1})$ as $\eta \to +\infty$, and hence
$\lim_{\eta \to +\infty} U'(\eta) = 0$. -/
theorem smoothFront_leadingEdge_decay {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {U : ℝ → ℝ} (hU : IsSmoothMonotoneFront n (pertWaveSpeed n ε) U) :
    (fun η : ℝ ↦ U η ^ (n - 1) * deriv U η + U η ^ n / pertWaveSpeed n ε)
      =O[atTop] (fun η : ℝ ↦ U η ^ (2 * n)) ∧
    (fun η : ℝ ↦ deriv U η + U η / pertWaveSpeed n ε)
      =O[atTop] (fun η : ℝ ↦ U η ^ (n + 1)) ∧
    Tendsto (deriv U) atTop (𝓝 0) := by
  let c : ℝ := pertWaveSpeed n ε
  have hc_pos : 0 < c := pertWaveSpeed_pos n hε.le
  let V : ℝ → ℝ := fun η ↦ U η ^ (n - 1) * deriv U η
  have hsing : IsSingularODESolOn n c U V univ :=
    (isSingularODESolOn_univ_iff hn).mpr ⟨hU.pos, hU.isTravellingWaveODESol, fun _ ↦ rfl⟩
  have hV_deriv_eq : ∀ η : ℝ,
      HasDerivAt V (deriv V η) η ∧
        U η ^ n * deriv V η = -c * V η - V η ^ 2 - U η ^ n * (1 - U η ^ n) := fun η ↦ by
    obtain ⟨v', hv', hv'_eq⟩ := hsing.2.2 η (mem_univ η)
    have hv_at : HasDerivAt V v' η := hv'.hasDerivAt univ_mem
    have hv_eq : v' = deriv V η := hv_at.deriv.symm
    exact ⟨hv_eq ▸ hv_at, hv_eq ▸ hv'_eq⟩
  have hV_cont : Continuous V :=
    continuous_iff_continuousAt.mpr fun η ↦ (hV_deriv_eq η).1.continuousAt
  have hU_diff : Differentiable ℝ U := hU.contDiff.differentiable (by decide)
  have hUn_deriv : ∀ η : ℝ, HasDerivAt (fun t ↦ U t ^ n) ((n : ℝ) * V η) η := fun η ↦ by
    refine ((hU_diff η).hasDerivAt.fun_pow n).congr_deriv ?_
    dsimp only [V]; ring
  have hUn_cont : Continuous (fun η ↦ U η ^ n) := hU_diff.continuous.pow n
  have hderivU_nonpos : ∀ η : ℝ, deriv U η ≤ 0 := fun η ↦ by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp (hU_diff η).hasDerivAt) ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ η)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hU.strictAnti hlt).le)
        (sub_neg.mpr hlt).le
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hU.strictAnti hgt).le)
        (sub_pos.mpr hgt).le
  have hV_nonpos : ∀ η : ℝ, V η ≤ 0 := fun η ↦
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hU.pos η).le _) (hderivU_nonpos η)
  have hV_gt_neg_c : ∀ η : ℝ, -c < V η := by
    intro η₀
    by_contra hle
    push Not at hle
    have hV_stay : ∀ η : ℝ, η₀ ≤ η → V η ≤ -c := by
      intro η hη
      by_contra hgt
      push Not at hgt
      let S : Set ℝ := Icc η₀ η ∩ V ⁻¹' Iic (-c)
      have hS_closed : IsClosed S :=
        hV_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      let tStar : ℝ := sSup S
      have htStar_mem : tStar ∈ S :=
        hS_closed.csSup_mem ⟨η₀, ⟨le_rfl, hη⟩, hle⟩ (bddAbove_Icc.mono inter_subset_left)
      have htStar_lt : tStar < η := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
        rw [heq] at htStar_mem; have : V η ≤ -c := htStar_mem.2; linarith
      have htStar_eq : V tStar = -c := by
        refine le_antisymm htStar_mem.2 ?_
        have hseq_lim : Tendsto (fun k : ℕ ↦ V (tStar + (η - tStar) / ((k : ℝ) + 2)))
            atTop (𝓝 (V tStar)) := by
          have ht : Tendsto (fun k : ℕ ↦ tStar + (η - tStar) / ((k : ℝ) + 2))
              atTop (𝓝 tStar) := by
            have h1 : Tendsto (fun k : ℕ ↦ (η - tStar) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.add h1
          exact (hV_cont.tendsto tStar).comp ht
        refine ge_of_tendsto' hseq_lim fun k ↦ ?_
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpos : 0 < (η - tStar) / ((k : ℝ) + 2) :=
          div_pos (sub_pos.mpr htStar_lt) (by positivity)
        have hlt : (η - tStar) / ((k : ℝ) + 2) < η - tStar :=
          div_lt_self (sub_pos.mpr htStar_lt) hk
        have hs_not : tStar + (η - tStar) / ((k : ℝ) + 2) ∉ S := fun hm ↦ by
          have h1 := le_csSup (bddAbove_Icc.mono inter_subset_left) hm
          linarith
        by_contra hV_lt; push Not at hV_lt
        exact hs_not ⟨⟨htStar_mem.1.1.trans (by linarith), by linarith⟩, hV_lt.le⟩
      have hderiv_neg : deriv V tStar < 0 := by
        have hUn_pos : 0 < U tStar ^ n := pow_pos (hU.pos tStar) n
        have hUn_lt1 : U tStar ^ n < 1 := pow_lt_one₀ (hU.pos tStar).le (hU.lt_one tStar) (by omega)
        have heq := (hV_deriv_eq tStar).2
        rw [htStar_eq] at heq
        have hmul_neg : U tStar ^ n * deriv V tStar < 0 := by nlinarith
        nlinarith [inv_pos.mpr hUn_pos]
      have hsl := (hasDerivAt_iff_tendsto_slope.mp (hV_deriv_eq tStar).1).eventually
        (gt_mem_nhds hderiv_neg)
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
      let s : ℝ := tStar + min (r / 2) ((η - tStar) / 2)
      have hs_gt : tStar < s := by
        dsimp only [s]; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))]
      have hs_lt : s < η := by dsimp only [s]; linarith [min_le_right (r / 2) ((η - tStar) / 2)]
      have hsl_neg : slope V tStar s < 0 := hr ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        dsimp only [s]; linarith [min_le_left (r / 2) ((η - tStar) / 2), hr_pos], hs_gt.ne'⟩
      rw [slope_def_field, htStar_eq, div_neg_iff] at hsl_neg
      have hVs_lt : V s < -c := by rcases hsl_neg with ⟨_, hden⟩ | ⟨hnum, _⟩ <;> linarith
      linarith [le_csSup (bddAbove_Icc.mono inter_subset_left)
        (⟨⟨htStar_mem.1.1.trans hs_gt.le, hs_lt.le⟩, hVs_lt.le⟩ : s ∈ S)]
    let η₁ : ℝ := η₀ + U η₀ ^ n / ((n : ℝ) * c) + 1
    have hlt : η₀ < η₁ := by
      have : 0 < U η₀ ^ n / ((n : ℝ) * c) :=
        div_pos (pow_pos (hU.pos η₀) n) (mul_pos (Nat.cast_pos.mpr hn) hc_pos)
      dsimp only [η₁]; linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun t ↦ U t ^ n) hlt hUn_cont.continuousOn
      fun t _ ↦ (hUn_deriv t).differentiableAt.differentiableWithinAt
    rw [(hUn_deriv ξ).deriv] at hξ_eq
    have hVξ : V ξ ≤ -c := hV_stay ξ hξ_mem.1.le
    have hslope_le : (U η₁ ^ n - U η₀ ^ n) / (η₁ - η₀) ≤ -(n : ℝ) * c := by
      rw [← hξ_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiff_le : U η₁ ^ n - U η₀ ^ n ≤ -(n : ℝ) * c * (η₁ - η₀) :=
      (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_le
    have hneg : U η₁ ^ n < 0 := by
      have h1 : -(n : ℝ) * c * (η₁ - η₀) = -U η₀ ^ n - (n : ℝ) * c := by
        have hnc : (n : ℝ) * c ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) hc_pos).ne'
        dsimp only [η₁]; field_simp [hnc]; ring
      nlinarith [mul_pos (Nat.cast_pos.mpr hn) hc_pos]
    linarith [pow_pos (hU.pos η₁) n]
  have hUn_top : Tendsto (fun η ↦ U η ^ n) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : n ≠ 0)] using hU.tendsto_atTop.pow n
  have hV_top : Tendsto V atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ₁ hδ₁
    let δ : ℝ := min (δ₁ / 2) (c / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hc_pos)
    have hδ_lt_c : δ ≤ c / 2 := min_le_right _ _
    obtain ⟨η₀, hη₀⟩ := eventually_atTop.mp
      (hUn_top.eventually (gt_mem_nhds (mul_pos hδ_pos (by linarith : 0 < c - δ))))
    have hex_close : ∃ η₁ : ℝ, η₀ ≤ η₁ ∧ -δ < V η₁ := by
      by_contra hnot
      push Not at hnot
      let η_end : ℝ := η₀ + U η₀ ^ n / ((n : ℝ) * δ) + 1
      have hlt : η₀ < η_end := by
        have : 0 < U η₀ ^ n / ((n : ℝ) * δ) :=
          div_pos (pow_pos (hU.pos η₀) n) (mul_pos (Nat.cast_pos.mpr hn) hδ_pos)
        dsimp only [η_end]; linarith
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun t ↦ U t ^ n) hlt hUn_cont.continuousOn
        fun t _ ↦ (hUn_deriv t).differentiableAt.differentiableWithinAt
      rw [(hUn_deriv ξ).deriv] at hξ_eq
      have hVξ : V ξ ≤ -δ := hnot ξ hξ_mem.1.le
      have hslope_le : (U η_end ^ n - U η₀ ^ n) / (η_end - η₀) ≤ -(n : ℝ) * δ := by
        rw [← hξ_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiff_le : U η_end ^ n - U η₀ ^ n ≤ -(n : ℝ) * δ * (η_end - η₀) :=
        (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_le
      have hneg : U η_end ^ n < 0 := by
        have h1 : -(n : ℝ) * δ * (η_end - η₀) = -U η₀ ^ n - (n : ℝ) * δ := by
          have hnδ : (n : ℝ) * δ ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn) hδ_pos).ne'
          dsimp only [η_end]; field_simp [hnδ]; ring
        nlinarith [mul_pos (Nat.cast_pos.mpr hn) hδ_pos]
      linarith [pow_pos (hU.pos η_end) n]
    obtain ⟨η₁, hη₁_ge, hV₁_gt⟩ := hex_close
    refine ⟨η₁, fun η hη ↦ ?_⟩
    have hV_ge : -δ ≤ V η := by
      by_contra hlt
      push Not at hlt
      let S : Set ℝ := Icc η₁ η ∩ V ⁻¹' Ici (-δ)
      have hS_closed : IsClosed S :=
        hV_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let tStar : ℝ := sSup S
      have htStar_mem : tStar ∈ S :=
        hS_closed.csSup_mem ⟨η₁, ⟨le_rfl, hη⟩, hV₁_gt.le⟩ (bddAbove_Icc.mono inter_subset_left)
      have htStar_lt : tStar < η := lt_of_le_of_ne htStar_mem.1.2 fun heq ↦ by
        rw [heq] at htStar_mem; have : -δ ≤ V η := htStar_mem.2; linarith
      have htStar_eq : V tStar = -δ := by
        refine le_antisymm ?_ htStar_mem.2
        have hseq_lim : Tendsto (fun k : ℕ ↦ V (tStar + (η - tStar) / ((k : ℝ) + 2)))
            atTop (𝓝 (V tStar)) := by
          have ht : Tendsto (fun k : ℕ ↦ tStar + (η - tStar) / ((k : ℝ) + 2))
              atTop (𝓝 tStar) := by
            have h1 : Tendsto (fun k : ℕ ↦ (η - tStar) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.add h1
          exact (hV_cont.tendsto tStar).comp ht
        refine le_of_tendsto' hseq_lim fun k ↦ ?_
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hpos : 0 < (η - tStar) / ((k : ℝ) + 2) :=
          div_pos (sub_pos.mpr htStar_lt) (by positivity)
        have hlt' : (η - tStar) / ((k : ℝ) + 2) < η - tStar :=
          div_lt_self (sub_pos.mpr htStar_lt) hk
        have hs_not : tStar + (η - tStar) / ((k : ℝ) + 2) ∉ S := fun hm ↦ by
          have h1 := le_csSup (bddAbove_Icc.mono inter_subset_left) hm
          linarith
        by_contra hV_gt; push Not at hV_gt
        exact hs_not ⟨⟨htStar_mem.1.1.trans (by linarith), by linarith⟩, hV_gt.le⟩
      have hderiv_pos : 0 < deriv V tStar := by
        have hUn_pos : 0 < U tStar ^ n := pow_pos (hU.pos tStar) n
        have hUn_lt_prod : U tStar ^ n < δ * (c - δ) := hη₀ tStar (hη₁_ge.trans htStar_mem.1.1)
        have h1Un_le1 : 1 - U tStar ^ n ≤ 1 := by linarith
        have hprod_lt : U tStar ^ n * (1 - U tStar ^ n) < δ * (c - δ) := by nlinarith
        have heq := (hV_deriv_eq tStar).2
        rw [htStar_eq] at heq
        have hmul_pos : 0 < U tStar ^ n * deriv V tStar := by linarith
        nlinarith [inv_pos.mpr hUn_pos]
      have hsl := (hasDerivAt_iff_tendsto_slope.mp (hV_deriv_eq tStar).1).eventually
        (lt_mem_nhds hderiv_pos)
      obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp hsl
      let s : ℝ := tStar + min (r / 2) ((η - tStar) / 2)
      have hs_gt : tStar < s := by
        dsimp only [s]; linarith [lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr htStar_lt))]
      have hs_lt : s < η := by dsimp only [s]; linarith [min_le_right (r / 2) ((η - tStar) / 2)]
      have hsl_pos : 0 < slope V tStar s := hr ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        dsimp only [s]; linarith [min_le_left (r / 2) ((η - tStar) / 2), hr_pos], hs_gt.ne'⟩
      rw [slope_def_field, htStar_eq, div_pos_iff] at hsl_pos
      have hVs_gt : -δ < V s := by rcases hsl_pos with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
      linarith [le_csSup (bddAbove_Icc.mono inter_subset_left)
        (⟨⟨htStar_mem.1.1.trans hs_gt.le, hs_lt.le⟩, hVs_gt.le⟩ : s ∈ S)]
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (hV_nonpos η)]
    have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
    linarith
  let R : ℝ → ℝ := fun η ↦ V η + U η ^ n / c
  let S : ℝ → ℝ := fun η ↦ R η / U η ^ (2 * n)
  let K₀ : ℝ := 1 - (1 + (n : ℝ)) / c ^ 2
  have hS_deriv : ∀ η : ℝ, HasDerivAt S
      ((-S η * (c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) + K₀) /
        U η ^ n) η := fun η ↦ by
    have hR_d : HasDerivAt R (deriv V η + (n : ℝ) / c * V η) η :=
      ((hV_deriv_eq η).1.add ((hUn_deriv η).div_const c)).congr_deriv (by ring)
    have hU2n_eq : (fun t ↦ U t ^ (2 * n)) = (fun t ↦ (U t ^ n) ^ 2) :=
      funext fun t ↦ by rw [mul_comm, pow_mul]
    have hU2n_d : HasDerivAt (fun t ↦ U t ^ (2 * n)) (2 * (n : ℝ) * U η ^ n * V η) η := by
      rw [hU2n_eq]
      exact ((hUn_deriv η).fun_pow 2).congr_deriv (by ring)
    have hSd := hR_d.div hU2n_d (pow_ne_zero (2 * n) (hU.pos η).ne')
    refine hSd.congr_deriv ?_
    have hun_ne : U η ^ n ≠ 0 := pow_ne_zero n (hU.pos η).ne'
    have hu2n_eq : U η ^ (2 * n) = (U η ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    dsimp only [S, R, K₀]
    rw [hu2n_eq]
    exact centerManifold_ratio_deriv_alg (n := n) hun_ne hc_pos.ne' (hV_deriv_eq η).2
  have hS_cont : Continuous S :=
    continuous_iff_continuousAt.mpr fun η ↦ (hS_deriv η).continuousAt
  have hR_top : Tendsto R atTop (𝓝 0) := by
    simpa [R] using hV_top.add (hUn_top.div_const c)
  have hcoeff_top : Tendsto
      (fun η ↦ c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x := c)).add hR_top).sub
      ((tendsto_const_nhds (x := (2 + (n : ℝ)) / c)).mul hUn_top)).add
      ((tendsto_const_nhds (x := 2 * (n : ℝ))).mul hV_top)
  obtain ⟨η₀, hη₀⟩ := eventually_atTop.mp
    (hcoeff_top.eventually (lt_mem_nhds (half_lt_self hc_pos)))
  let M : ℝ := 4 * (|K₀| + 1) / c
  have hM_pos : 0 < M := div_pos (by positivity) hc_pos
  have hS_pos_deriv : ∀ η : ℝ, η₀ ≤ η → M ≤ S η → deriv S η ≤ -1 := fun η hη hSM ↦ by
    rw [(hS_deriv η).deriv]
    have hUn_pos : 0 < U η ^ n := pow_pos (hU.pos η) n
    have hUn_lt1 : U η ^ n < 1 := pow_lt_one₀ (hU.pos η).le (hU.lt_one η) (by omega)
    have hcf : c / 2 ≤ c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η :=
      (hη₀ η hη).le
    have hmul : M * (c / 2) ≤ S η * (c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) :=
      mul_le_mul hSM hcf (by positivity) (by linarith)
    have hcM : M * (c / 2) = 2 * (|K₀| + 1) := by dsimp only [M]; field_simp [hc_pos.ne']; ring
    have hK₀ : K₀ ≤ |K₀| := le_abs_self K₀
    have hnum_le : -S η * (c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) + K₀ ≤
        -1 := by linarith [abs_nonneg K₀]
    exact (div_le_iff₀ hUn_pos).mpr (by nlinarith)
  have hS_neg_deriv : ∀ η : ℝ, η₀ ≤ η → S η ≤ -M → 1 ≤ deriv S η := fun η hη hSM ↦ by
    rw [(hS_deriv η).deriv]
    have hUn_pos : 0 < U η ^ n := pow_pos (hU.pos η) n
    have hUn_lt1 : U η ^ n < 1 := pow_lt_one₀ (hU.pos η).le (hU.lt_one η) (by omega)
    have hcf : c / 2 ≤ c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η :=
      (hη₀ η hη).le
    have hmul : M * (c / 2) ≤
        (-S η) * (c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) :=
      mul_le_mul (by linarith) hcf (by positivity) (by linarith)
    have hcM : M * (c / 2) = 2 * (|K₀| + 1) := by dsimp only [M]; field_simp [hc_pos.ne']; ring
    have hK₀ : -|K₀| ≤ K₀ := neg_abs_le K₀
    have hnum_ge : 1 ≤
        -S η * (c + R η - (2 + (n : ℝ)) / c * U η ^ n + 2 * (n : ℝ) * V η) + K₀ := by
      linarith [abs_nonneg K₀]
    exact (le_div_iff₀ hUn_pos).mpr (by nlinarith)
  obtain ⟨η₁, -, hS_le⟩ := eventually_le_of_deriv_le_neg_one (η₀ := η₀) (M := M) hS_cont
    (fun η ↦ (hS_deriv η).differentiableAt) hS_pos_deriv
  obtain ⟨η₂, -, hnegS_le⟩ := eventually_le_of_deriv_le_neg_one (η₀ := η₀) (M := M) hS_cont.neg
    (fun η ↦ (hS_deriv η).neg.differentiableAt) fun η hη hM ↦ by
      rw [(hS_deriv η).neg.deriv, ← (hS_deriv η).deriv]
      exact neg_le_neg (hS_neg_deriv η hη (by change M ≤ -S η at hM; linarith))
  have hS_ge : ∀ η : ℝ, η₂ ≤ η → -M ≤ S η := fun η hη ↦ by
    have h1 := hnegS_le η hη
    change -S η ≤ M at h1; linarith
  have hR_O : R =O[atTop] (fun η : ℝ ↦ U η ^ (2 * n)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨M, eventually_atTop.mpr ⟨max η₁ η₂, fun η hη ↦ ?_⟩⟩
    have hS_abs : |S η| ≤ M := abs_le.mpr
      ⟨hS_ge η ((le_max_right _ _).trans hη), hS_le η ((le_max_left _ _).trans hη)⟩
    have hU2n_nn : 0 ≤ U η ^ (2 * n) := pow_nonneg (hU.pos η).le _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hU2n_nn,
      show R η = S η * U η ^ (2 * n) by
        dsimp only [S]; exact (div_mul_cancel₀ _ (pow_ne_zero _ (hU.pos η).ne')).symm,
      abs_mul, abs_of_nonneg hU2n_nn]
    exact mul_le_mul_of_nonneg_right hS_abs hU2n_nn
  have hU'_O : (fun η : ℝ ↦ deriv U η + U η / c) =O[atTop] (fun η : ℝ ↦ U η ^ (n + 1)) := by
    rw [Asymptotics.isBigO_iff] at hR_O ⊢
    obtain ⟨C, hC⟩ := hR_O
    refine ⟨C, ?_⟩
    filter_upwards [hC] with η hη
    have hpos : 0 < U η := hU.pos η
    have hpow_ne : U η ^ (n - 1) ≠ 0 := pow_ne_zero _ hpos.ne'
    have hsplit1 : U η ^ (n - 1) * U η = U η ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hsplit2 : U η ^ (n - 1) * U η ^ (n + 1) = U η ^ (2 * n) := by
      rw [← pow_add, show (n - 1) + (n + 1) = 2 * n by omega]
    have heq_R : deriv U η + U η / c = R η / U η ^ (n - 1) := by
      dsimp only [R, V]
      field_simp [hpow_ne]
      calc
        (deriv U η * c + U η) * U η ^ (n - 1)
            = deriv U η * c * U η ^ (n - 1) + U η ^ (n - 1) * U η := by ring
        _ = deriv U η * c * U η ^ (n - 1) + U η ^ n := by rw [hsplit1]
    rw [heq_R, norm_div, Real.norm_of_nonneg (pow_nonneg hpos.le _)]
    rw [Real.norm_of_nonneg (pow_nonneg hpos.le _)] at hη
    rw [Real.norm_of_nonneg (pow_nonneg hpos.le _)]
    calc
      ‖R η‖ / U η ^ (n - 1) ≤ (C * U η ^ (2 * n)) / U η ^ (n - 1) :=
        div_le_div_of_nonneg_right hη (pow_nonneg hpos.le _)
      _ = C * U η ^ (n + 1) := by rw [← hsplit2]; field_simp [hpow_ne]
  have hU'_top : Tendsto (deriv U) atTop (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ deriv U η + U η / c) atTop (𝓝 0) := by
      refine hU'_O.trans_tendsto ?_
      simpa [zero_pow (by omega : n + 1 ≠ 0)] using hU.tendsto_atTop.pow (n + 1)
    have h2 : Tendsto (fun η : ℝ ↦ U η / c) atTop (𝓝 0) := by
      simpa using hU.tendsto_atTop.div_const c
    simpa using h1.sub h2
  exact ⟨hR_O, hU'_O, hU'_top⟩

end Papers.arxiv_2608_23489
