module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.SymmetricChamber

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import PaperLib.Analysis.ODE.Caratheodory

/-!
# Symmetric Chamber Exit and Universal Dead-Neuron Theorem (`arXiv:2608.04451`)

This module establishes `centralSmoothField_dead_chamber` (finite-time transverse exit of the
symmetric central-gate ODE onto the dead face, open neighborhood stability, Lipschitz hitting time,
and continuous stopped `TrajSpace` assignment) and proves `thm_app_dead` (`thm:app-dead`): every
Clarke trajectory (and the deterministic $\mathrm{ReLU}'(0)=0$ trajectory) starting in a positive
Gaussian-probability open neighborhood `U_dead ⊆ initActiveSet p` freezes at a nonzero non-pure
dead parameter configuration.

## Main declarations

* `centralSmoothField_dead_chamber`: reusable symmetric-chamber exit, Lipschitz hitting time, and
  continuous stopped Clarke trajectory map on an open neighborhood of `symmParam p s₀ B (-A₀) 0`.
* `thm_app_dead`: universal Clarke and deterministic dead-neuron counterexample theorem
  (`thm:app-dead`).

## Source correspondence

* `appendix.tex` (`\label{thm:app-dead}`, lines 40–55 and 823–920)
* `proof.tex` (`\label{proof::tranversely}`, `\label{proof::at T}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open VariationalAnalysis
open scoped InnerProductSpace NNReal ProbabilityTheory Topology

public section

section DeadNeuronTheorem

variable {p : ℕ} [NeZero p]

private lemma dead_chamber_base (hp5 : 5 ≤ p) {s₀ B A₀ : ℝ} (hs₀ : 0 < s₀) (hB : s₀ / 2 < B)
    (hA₀ : 0 < A₀) (hΓ : ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2 < A₀ ^ 2)
    {θ_b : ℝ → ParamSpace p} (hθb0 : θ_b 0 = symmParam p s₀ B (-A₀) 0)
    (hθbc : Continuous θ_b) (hθbd : ∀ t ≥ 0, HasDerivAt θ_b (centralSmoothField p (θ_b t)) t) :
    let Γ : ℝ := A₀ ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2
    ∃ T_b : ℝ, 0 < T_b ∧
      (∀ t ∈ Ico 0 T_b, 0 < preact p (θ_b t) 0 0) ∧
      preact p (θ_b T_b) 0 0 = 0 ∧
      AntitoneOn (fun t ↦ preact p (θ_b t) 0 0) (Icc 0 T_b) ∧
      (∀ t ∈ Icc 0 T_b, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_b t) a b ≤ s₀ / 2 - B) ∧
      0 < centeredNormSq p (θ_b T_b) ∧
      (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
        fourierEnergyFrac p ζ (θ_b T_b) = 2 / ((p : ℝ) - 1)) ∧
      preact p (centralSmoothField p (θ_b T_b)) 0 0 =
        -2 * (((p : ℝ) - 1) / (p : ℝ) ^ 3 * Real.sqrt Γ) ∧
      ((p : ℝ) - 1) / p * Real.sqrt Γ ≤ kinkSlope p 0 (wPart p (θ_b T_b)) := by
  intro Γ
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  have hΓ_pos : 0 < Γ := sub_pos.mpr hΓ
  let s_b : ℝ → ℝ := fun t ↦ preact p (θ_b t) 0 0
  let c₀ : ℝ := 2 * ((p : ℝ) - 1) / (p : ℝ) ^ 3 * Real.sqrt Γ
  have hc₀ : 0 < c₀ := by positivity
  let T_up : ℝ := s₀ / c₀
  have hT_up : 0 < T_up := div_pos hs₀ hc₀
  have hcross_props : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ s_b t) →
      (∀ t ∈ Icc 0 T, Real.sqrt Γ ≤ wPart p (θ_b t) 1 - wPart p (θ_b t) 0) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt s_b (-((2 : ℝ) / (p : ℝ) ^ 2 *
        (1 - 1 / (1 + ((p : ℝ) - 1) *
          Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)))) *
        (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) t) ∧
      (∀ t ∈ Icc 0 T, s_b t ≤ s₀ - c₀ * t) := by
    intro T hT hs_nn
    obtain ⟨hsym, hd, hinv⟩ := symm_along_centralSmoothField hp2 hT hθb0
      (fun t ht ↦ hθbd t ht.1) hs_nn
    have hg_ge : ∀ t ∈ Icc 0 T, Real.sqrt Γ ≤ wPart p (θ_b t) 1 - wPart p (θ_b t) 0 := by
      have hg_sq : ∀ t ∈ Icc 0 T, Γ ≤ (wPart p (θ_b t) 1 - wPart p (θ_b t) 0) ^ 2 := fun t ht ↦ by
        have hi := hinv t ht
        change _ = (0 - (-A₀)) ^ 2 - _ at hi
        rw [sub_neg_eq_add, zero_add] at hi
        nlinarith [sq_nonneg (s_b t), show 0 ≤ (p : ℝ) / (2 * ((p : ℝ) - 1)) by positivity]
      have hg_ne : ∀ t ∈ Icc 0 T, wPart p (θ_b t) 1 - wPart p (θ_b t) 0 ≠ 0 := fun t ht h0 ↦ by
        have := hg_sq t ht; rw [h0, sq, mul_zero] at this; linarith
      have hg_cont : ContinuousOn (fun t ↦ wPart p (θ_b t) 1 - wPart p (θ_b t) 0) (Icc 0 T) :=
        ((EuclideanSpace.proj 1).continuous.comp (wPart p).continuous |>.sub
          ((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous)).comp_continuousOn
          hθbc.continuousOn
      have hg_pos : ∀ t ∈ Icc 0 T, 0 < wPart p (θ_b t) 1 - wPart p (θ_b t) 0 := fun t ht ↦ by
        by_contra! hle
        have h0_pos : 0 < wPart p (θ_b 0) 1 - wPart p (θ_b 0) 0 := by
          rw [hθb0, wPart_symmParam]
          simpa [h1ne0] using hA₀
        obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht.1
          (hg_cont.mono (Icc_subset_Icc_right ht.2)) ⟨hle, h0_pos.le⟩
        exact hg_ne r ⟨hr.1, hr.2.trans ht.2⟩ hr0
      intro t ht; rw [← Real.sqrt_sq (hg_pos t ht).le]; exact Real.sqrt_le_sqrt (hg_sq t ht)
    have hsd : ∀ t ∈ Icc 0 T, HasDerivAt s_b (-((2 : ℝ) / (p : ℝ) ^ 2 *
        (1 - 1 / (1 + ((p : ℝ) - 1) *
          Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)))) *
        (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) t := fun t ht ↦ by
      refine (hd t ht).1.congr_deriv ?_; ring
    have hs_le : ∀ t ∈ Icc 0 T, s_b t ≤ s₀ - c₀ * t := by
      let φ : ℝ → ℝ := fun t ↦ s_b t + c₀ * t
      have hφd : ∀ t ∈ Icc 0 T, HasDerivAt φ (-((2 : ℝ) / (p : ℝ) ^ 2 *
          (1 - 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)))) *
          (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) + c₀) t := fun t ht ↦
        (hsd t ht).add ((hasDerivAt_id t).const_mul c₀ |>.congr_deriv (by simp))
      have hφ_nonpos : ∀ t ∈ Icc 0 T, -((2 : ℝ) / (p : ℝ) ^ 2 *
          (1 - 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)))) *
          (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) + c₀ ≤ 0 := fun t ht ↦ by
        have hgt := hg_ge t ht
        have hexp1 : 1 ≤ Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) :=
          Real.one_le_exp (mul_nonneg (hs_nn t ht) (le_trans (Real.sqrt_nonneg _) hgt))
        have hden : (p : ℝ) ≤ 1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) := by nlinarith
        have hpi : 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) ≤ 1 / (p : ℝ) :=
          one_div_le_one_div_of_le hp_pos hden
        have h1pi : ((p : ℝ) - 1) / p ≤ 1 - 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) := by
          have : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp [hp_pos.ne']
          linarith
        have h1pi_nn : 0 ≤ 1 - 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) :=
          le_trans (div_nonneg hp1_pos.le hp_pos.le) h1pi
        have hmul := mul_le_mul h1pi hgt (Real.sqrt_nonneg _) h1pi_nn
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) / (p : ℝ) ^ 2)
        have heq : (2 : ℝ) / (p : ℝ) ^ 2 * (((p : ℝ) - 1) / p * Real.sqrt Γ) = c₀ := by
          dsimp only [c₀]; ring
        linarith
      have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun t ht ↦ (hφd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hφd t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ hφ_nonpos t (interior_subset ht))
      intro t ht
      have h0 := hant ⟨le_rfl, hT⟩ ht ht.1
      have hφ0 : φ 0 = s₀ := by
        dsimp only [φ, s_b]
        rw [hθb0, preact_symmParam_zero_zero, mul_zero, add_zero]
      linarith
    exact ⟨hg_ge, hsd, hs_le⟩
  let S_hit : Set ℝ := {t : ℝ | 0 ≤ t ∧ s_b t ≤ 0}
  have hS_ne : S_hit.Nonempty := by
    by_contra hne
    have hs_pos_all : ∀ t ∈ Icc 0 (T_up + 1), 0 ≤ s_b t := fun t ht ↦
      le_of_not_ge (fun hle ↦ hne ⟨t, ht.1, hle⟩)
    have hs_le := (hcross_props (by positivity) hs_pos_all).2.2 (T_up + 1) ⟨by positivity, le_rfl⟩
    have hval : s₀ - c₀ * (T_up + 1) = -c₀ := by
      dsimp only [T_up]; field_simp [hc₀.ne']; ring
    linarith [hs_pos_all (T_up + 1) ⟨by positivity, le_rfl⟩]
  have hS_bdd : BddBelow S_hit := ⟨0, fun _ h ↦ h.1⟩
  let T_b : ℝ := sInf S_hit
  have hTb_nonneg : 0 ≤ T_b := le_csInf hS_ne fun _ h ↦ h.1
  have hs0_pos : s_b 0 = s₀ := by dsimp only [s_b]; rw [hθb0, preact_symmParam_zero_zero]
  have hs_pos_lt : ∀ t ∈ Ico 0 T_b, 0 < s_b t := fun t ht ↦ by
    by_contra! hle
    exact absurd (csInf_le hS_bdd ⟨ht.1, hle⟩) (not_le_of_gt ht.2)
  have hs_cont : Continuous s_b := (continuous_preact 0 0).comp hθbc
  have hS_closed : IsClosed S_hit := isClosed_Ici.inter (isClosed_Iic.preimage hs_cont)
  have hTb_mem : T_b ∈ S_hit := hS_closed.csInf_mem hS_ne hS_bdd
  have hTb_pos : 0 < T_b := lt_of_le_of_ne hTb_nonneg fun h ↦ by
    have := hTb_mem.2; rw [← h, hs0_pos] at this; linarith
  have hs_Tb : s_b T_b = 0 := by
    refine le_antisymm hTb_mem.2 ?_
    have hev : ∀ᶠ t in 𝓝[<] T_b, 0 ≤ s_b t :=
      Filter.Eventually.mono (Ico_mem_nhdsLT hTb_pos) fun t ht ↦ (hs_pos_lt t ht).le
    exact ge_of_tendsto (hs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  have hs_nn_Tb : ∀ t ∈ Icc 0 T_b, 0 ≤ s_b t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hs_Tb.ge
    · exact (hs_pos_lt t ⟨ht.1, hlt⟩).le
  obtain ⟨hg_ge_Tb, hsd_Tb, _⟩ := hcross_props hTb_pos.le hs_nn_Tb
  obtain ⟨hsym_Tb, _, hinv_Tb⟩ := symm_along_centralSmoothField hp2 hTb_pos.le hθb0
    (fun t ht ↦ hθbd t ht.1) hs_nn_Tb
  have hsb_d_Tb : HasDerivAt s_b (-((2 * ((p : ℝ) - 1) / (p : ℝ) ^ 3) * Real.sqrt Γ)) T_b := by
    have hi := hinv_Tb T_b ⟨hTb_pos.le, le_rfl⟩
    change (wPart p (θ_b T_b) 1 - wPart p (θ_b T_b) 0) ^ 2 -
        ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s_b T_b ^ 2 =
      (0 - -A₀) ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2 at hi
    rw [hs_Tb, zero_pow two_ne_zero, mul_zero, sub_zero] at hi
    have hgnn : 0 ≤ wPart p (θ_b T_b) 1 - wPart p (θ_b T_b) 0 :=
      (Real.sqrt_nonneg _).trans (hg_ge_Tb T_b ⟨hTb_pos.le, le_rfl⟩)
    have hg_eq : wPart p (θ_b T_b) 1 - wPart p (θ_b T_b) 0 = Real.sqrt Γ := by
      have : (wPart p (θ_b T_b) 1 - wPart p (θ_b T_b) 0) ^ 2 = Γ := by
        simpa [Γ] using hi
      rw [← Real.sqrt_sq hgnn, this]
    have hder := hsd_Tb T_b ⟨hTb_pos.le, le_rfl⟩
    rw [hs_Tb, zero_mul, Real.exp_zero, mul_one, hg_eq] at hder
    refine hder.congr_deriv ?_
    field_simp [hp_pos.ne']; ring
  have hs_ant_Tb : AntitoneOn s_b (Icc 0 T_b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T_b) hs_cont.continuousOn
      (fun t ht ↦ (hsd_Tb t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        have hgt := hg_ge_Tb t (interior_subset ht)
        have hden : 0 < 1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) := by positivity
        have hexp : 1 ≤ Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0)) :=
          Real.one_le_exp (mul_nonneg (hs_nn_Tb t (interior_subset ht))
            ((Real.sqrt_nonneg _).trans hgt))
        have h1 : 1 / (1 + ((p : ℝ) - 1) *
            Real.exp (s_b t * (wPart p (θ_b t) 1 - wPart p (θ_b t) 0))) ≤ 1 :=
          (div_le_one hden).mpr (by nlinarith)
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) ((Real.sqrt_nonneg _).trans hgt),
          show (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2 by positivity]
  have hoff_Tb : ∀ t ∈ Icc 0 T_b, ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
      preact p (θ_b t) a b ≤ s₀ / 2 - B := fun t ht a b hab ↦ by
    rw [hsym_Tb t ht]
    have hst_le : s_b t ≤ s₀ := by
      have := hs_ant_Tb ⟨le_rfl, hTb_pos.le⟩ ht ht.1; linarith [hs0_pos]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
      rw [ha, preact_symmParam_zero_ne _ _ _ _ hb]; linarith
    · by_cases hb : b = 0
      · rw [hb, preact_symmParam_ne_zero _ _ _ _ ha]; linarith
      · rw [preact_symmParam_ne_ne _ _ _ _ ha hb]; linarith
  have hspec_Tb : 0 < centeredNormSq p (θ_b T_b) ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
        fourierEnergyFrac p ζ (θ_b T_b) = 2 / ((p : ℝ) - 1) := by
    rw [hsym_Tb T_b ⟨hTb_pos.le, le_rfl⟩]
    refine fourierEnergyFrac_symmParam hp5 (Or.inl ?_); linarith [hs_Tb]
  have hkink_base : ((p : ℝ) - 1) / p * Real.sqrt Γ ≤ kinkSlope p 0 (wPart p (θ_b T_b)) := by
    rw [hsym_Tb T_b ⟨hTb_pos.le, le_rfl⟩, show wPart p (symmParam p (s_b T_b) B
        (wPart p (θ_b T_b) 0) (wPart p (θ_b T_b) 1)) =
      WithLp.toLp 2 (fun j : ZMod p ↦ if j = 0 then wPart p (θ_b T_b) 0 else wPart p (θ_b T_b) 1)
      from wPart_symmParam _ _ _ _, kinkSlope_twoLevel_zero]
    exact mul_le_mul_of_nonneg_left (hg_ge_Tb T_b ⟨hTb_pos.le, le_rfl⟩) (by positivity)
  have hpre_deriv_Tb : HasDerivAt s_b (preact p (centralSmoothField p (θ_b T_b)) 0 0) T_b := by
    have hcomp : (⇑(preactCLM p 0 0) ∘ θ_b) = s_b := funext fun r ↦ preactCLM_apply 0 0 (θ_b r)
    have hd := (preactCLM p 0 0).hasFDerivAt.comp_hasDerivAt T_b (hθbd T_b hTb_pos.le)
    rw [hcomp, preactCLM_apply] at hd
    exact hd
  have hfield_eq : preact p (centralSmoothField p (θ_b T_b)) 0 0 =
      -2 * (((p : ℝ) - 1) / (p : ℝ) ^ 3 * Real.sqrt Γ) := by
    rw [← hsb_d_Tb.unique hpre_deriv_Tb]; ring
  exact ⟨T_b, hTb_pos, hs_pos_lt, hs_Tb, hs_ant_Tb, hoff_Tb, hspec_Tb.1, hspec_Tb.2, hfield_eq,
    hkink_base⟩

private lemma dead_chamber_clarke_det {θ₀ : ParamSpace p} {θ_ode : ℝ → ParamSpace p} {T : ℝ}
    (hθ0 : θ_ode 0 = θ₀) (hθc : Continuous θ_ode)
    (hθd : ∀ t ≥ 0, HasDerivAt θ_ode (centralSmoothField p (θ_ode t)) t)
    (hT_pos : 0 < T) (h00_pos : ∀ t ∈ Ico 0 T, 0 < preact p (θ_ode t) 0 0)
    (h00_z : preact p (θ_ode T) 0 0 = 0)
    (hoff : ∀ t ∈ Icc 0 T, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_ode t) a b < 0)
    (hkink_T : 0 < kinkSlope p 0 (wPart p (θ_ode T))) :
    let φ_stop : TrajSpace p :=
      ⟨fun t : Ici (0 : ℝ) ↦ θ_ode (min t.1 T),
        hθc.comp (continuous_subtype_val.min continuous_const)⟩
    φ_stop ⟨0, mem_Ici.mpr le_rfl⟩ = θ₀ ∧
    IsClarkeTrajectory p (trajExtend φ_stop) ∧
    (∃ θ_det : ℝ → ParamSpace p, θ_det 0 = θ₀ ∧
      (∀ t ≥ 0, θ_det t = trajExtend φ_stop t) ∧
      (∀ t ∈ Ico 0 T, HasDerivAt θ_det (-reluZeroGrad p (θ_det t)) t)) ∧
    (∀ t ∈ Ico 0 T, 0 < preact p (trajExtend φ_stop t) 0 0) ∧
    preact p (trajExtend φ_stop T) 0 0 = 0 ∧
    (∀ t ∈ Icc 0 T, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (trajExtend φ_stop t) a b < 0) ∧
    (∀ t ∈ Icc 0 T, ∀ a b : ZMod p, preact p (trajExtend φ_stop t) a b = 0 →
      0 < kinkSlope p (a + b) (wPart p (trajExtend φ_stop t))) ∧
    (∀ t ≥ T, trajExtend φ_stop t = trajExtend φ_stop T) := by
  intro φ_stop
  let θ_det : ℝ → ParamSpace p := fun t ↦ if t ≤ T then θ_ode t else θ_ode T
  have hext : ∀ t ≥ 0, θ_det t = trajExtend φ_stop t := fun t ht ↦ by
    rw [trajExtend_of_nonneg _ ht]; dsimp only [φ_stop, ContinuousMap.coe_mk, θ_det]
    by_cases h : t ≤ T
    · rw [ite_eq_left h, min_eq_left h]
    · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
  have hsol_fin : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T θ_ode := by
    let v : ℝ → ParamSpace p := fun t ↦ centralSmoothField p (θ_ode t)
    have hv_cont : Continuous v := contDiff_centralSmoothField.continuous.comp hθc
    have hfd : ∀ t ∈ uIcc 0 T, HasDerivAt θ_ode (v t) t := fun t ht ↦
      hθd t (uIcc_of_le hT_pos.le ▸ ht).1
    refine ⟨v, hv_cont.continuousOn.intervalIntegrable, fun t ht ↦ ?_, ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hfd s ((uIcc_of_le ht.1 ▸ uIcc_of_le hT_pos.le ▸
          Icc_subset_Icc_right ht.2) hs)) hv_cont.continuousOn.intervalIntegrable]; abel
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t htne htm
      have hpos : 0 < preact p (θ_ode t) 0 0 := h00_pos t ⟨htm.1, htm.2.lt_of_ne htne⟩
      rw [clarkeGradSubdiff_eq_singleton_centralSmoothField hpos (hoff t htm), mem_singleton_iff]
  have hdead : ∀ a b : ZMod p, preact p (θ_ode T) a b ≤ 0 := fun a b ↦ by
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact h00_z.le
    · exact (hoff T ⟨hT_pos.le, le_rfl⟩ a b hab).le
  have hclarke_raw := isClarkeTrajectory_stop_at hT_pos.le hsol_fin hdead
  have hclarke : IsClarkeTrajectory p (trajExtend φ_stop) := by
    rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff] at hclarke_raw ⊢
    refine ⟨(continuous_trajExtend _).continuousOn, fun M hM ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := hclarke_raw.2 M hM
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [← hext t ht.1, ← hext 0 le_rfl]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htm
      rwa [← hext t htm.1]
  refine ⟨by simpa [φ_stop, min_eq_left hT_pos.le] using hθ0, hclarke,
    ⟨θ_det, by simp [θ_det, hT_pos.le, hθ0], hext, fun t ht ↦ ?_⟩,
    fun t ht ↦ by rw [← hext t ht.1]; simp [θ_det, ht.2.le, h00_pos t ht],
    by rw [← hext T hT_pos.le]; simp [θ_det, h00_z],
    fun t ht a b hab ↦ by
      rw [← hext t ht.1]; simp only [θ_det, ite_eq_left ht.2]; exact hoff t ht a b hab,
    fun t ht a b hz ↦ ?_,
    fun t ht ↦ by
      rw [← hext t (hT_pos.le.trans ht), ← hext T hT_pos.le]
      simp only [θ_det, ite_eq_left le_rfl]; by_cases h : t ≤ T
      · rw [le_antisymm h ht, ite_eq_left le_rfl]
      · exact ite_eq_right h⟩
  · have hev : θ_det =ᶠ[𝓝 t] θ_ode := by
      filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
      exact ite_eq_left (le_of_lt hs)
    have hpos : 0 < preact p (θ_det t) 0 0 := by simp [θ_det, ht.2.le, h00_pos t ht]
    have hoff_t : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_det t) a b < 0 := fun a b hab ↦ by
      simp only [θ_det, ite_eq_left ht.2.le]; exact hoff t ⟨ht.1, ht.2.le⟩ a b hab
    rw [reluZeroGrad_eq_centralSmoothField hpos hoff_t, neg_neg]
    exact (hθd t ht.1).congr_of_eventuallyEq hev |>.congr_deriv (by simp [θ_det, ht.2.le])
  · rw [← hext t ht.1] at hz ⊢; simp only [θ_det, ite_eq_left ht.2] at hz ⊢
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hab0 : (a, b) = (0, 0) := by
        by_contra hne
        exact (hoff t ⟨hT_pos.le, le_rfl⟩ a b hne).ne hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab0
      rw [add_zero]; exact hkink_T
    · have h0 := h00_pos t ⟨ht.1, hlt⟩
      by_cases hab : (a, b) = (0, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact absurd hz h0.ne'
      · exact absurd hz (hoff t ht a b hab).ne

/-- Symmetric central-chamber analysis (`centralSmoothField_dead_chamber`):
from `symmParam p s₀ B (-A₀) 0` with `0 < s₀ < 2 * B` and `Γ := A₀² - p/(2(p-1)) * s₀² > 0`,
the `centralSmoothField` solution crosses `preact 0 0 = 0` transversely at finite `T_b > 0`,
and every `θ₀` in an open neighborhood `U` hits `preact 0 0 = 0` at continuous time `T_hit θ₀`,
yielding both a smooth stopped deterministic trajectory `θ_det` and a continuous `TrajSpace` map.
-/
theorem centralSmoothField_dead_chamber (hp5 : 5 ≤ p) {s₀ B A₀ ρ : ℝ} (hs₀ : 0 < s₀)
    (hB : s₀ / 2 < B) (hA₀ : 0 < A₀) (hρ : 0 < ρ)
    (hΓ : ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2 < A₀ ^ 2) :
    let θ_init := symmParam p s₀ B (-A₀) 0
    ∃ θ_b : ℝ → ParamSpace p, ∃ T_b : ℝ, 0 < T_b ∧
      θ_b 0 = θ_init ∧ (∀ t ≥ 0, HasDerivAt θ_b (centralSmoothField p (θ_b t)) t) ∧
      (∀ t ∈ Ico 0 T_b, 0 < preact p (θ_b t) 0 0) ∧ preact p (θ_b T_b) 0 0 = 0 ∧
      (∀ t ∈ Icc 0 T_b, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_b t) a b ≤ s₀ / 2 - B) ∧
      0 < centeredNormSq p (θ_b T_b) ∧
      (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
        fourierEnergyFrac p ζ (θ_b T_b) = 2 / ((p : ℝ) - 1)) ∧
      ∃ U : Set (ParamSpace p), ∃ t_max : ℝ, ∃ T_hit : ParamSpace p → ℝ,
        ∃ Φ_stop : ParamSpace p → TrajSpace p,
        T_b < t_max ∧ IsOpen U ∧ θ_init ∈ U ∧ U ⊆ initActiveSet p ∧
        ContinuousOn T_hit U ∧ ContinuousOn Φ_stop U ∧
        ∀ θ₀ ∈ U,
          0 < T_hit θ₀ ∧ T_hit θ₀ < t_max ∧
          Φ_stop θ₀ ⟨0, mem_Ici.mpr le_rfl⟩ = θ₀ ∧
          IsClarkeTrajectory p (trajExtend (Φ_stop θ₀)) ∧
          (∃ θ_det : ℝ → ParamSpace p, θ_det 0 = θ₀ ∧
            (∀ t ≥ 0, θ_det t = trajExtend (Φ_stop θ₀) t) ∧
            (∀ t ∈ Ico 0 (T_hit θ₀), HasDerivAt θ_det (-reluZeroGrad p (θ_det t)) t)) ∧
          (∀ t ∈ Ico 0 (T_hit θ₀), 0 < preact p (trajExtend (Φ_stop θ₀) t) 0 0) ∧
          preact p (trajExtend (Φ_stop θ₀) (T_hit θ₀)) 0 0 = 0 ∧
          (∀ t ∈ Icc 0 (T_hit θ₀), ∀ a b : ZMod p,
            (a, b) ≠ (0, 0) → preact p (trajExtend (Φ_stop θ₀) t) a b < 0) ∧
          (∀ t ∈ Icc 0 (T_hit θ₀), ∀ a b : ZMod p,
            preact p (trajExtend (Φ_stop θ₀) t) a b = 0 →
              0 < kinkSlope p (a + b) (wPart p (trajExtend (Φ_stop θ₀) t))) ∧
          (∀ t ≥ T_hit θ₀, trajExtend (Φ_stop θ₀) t = trajExtend (Φ_stop θ₀) (T_hit θ₀)) ∧
          trajExtend (Φ_stop θ₀) (T_hit θ₀) ∈ ball (θ_b T_b) ρ := by
  intro θ_init
  let Γ : ℝ := A₀ ^ 2 - ((p : ℝ) / (2 * ((p : ℝ) - 1))) * s₀ ^ 2
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hΓ_pos : 0 < Γ := sub_pos.mpr hΓ
  have hLip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K (centralSmoothField p) (closedBall 0 R) :=
    fun R _ ↦ lipschitzOnWith_closedBall_of_contDiff contDiff_centralSmoothField R
  have hGrow : ∀ θ : ParamSpace p, ‖centralSmoothField p θ‖ ≤ (4 + 2 * Real.sqrt p) * ‖θ‖ + 0 :=
    linearGrowth_centralSmoothField
  have hex_glob : ∀ θ₀ : ParamSpace p, ∃ γ : ℝ → ParamSpace p,
      γ 0 = θ₀ ∧ Continuous γ ∧ (∀ t ≥ 0, HasDerivAt γ (centralSmoothField p (γ t)) t) ∧
      (∀ η : ℝ → ParamSpace p, η 0 = θ₀ →
        (∀ t ≥ 0, HasDerivAt η (centralSmoothField p (η t)) t) → ∀ t ≥ 0, η t = γ t) :=
    fun θ₀ ↦ existsUnique_global_odeSol hLip (by positivity) le_rfl hGrow θ₀
  choose θ_ode hθ_ode0 hθ_odec hθ_oded _ using hex_glob
  let θ_b := θ_ode θ_init
  let s_b : ℝ → ℝ := fun t ↦ preact p (θ_b t) 0 0
  obtain ⟨T_b, hTb_pos, hs_pos_lt, hs_Tb, hs_ant_Tb, hoff_Tb, hcn_Tb, hfrac_Tb, hs_field_Tb,
    hkink_base⟩ :=
    dead_chamber_base hp5 hs₀ hB hA₀ hΓ (hθ_ode0 θ_init) (hθ_odec θ_init) (hθ_oded θ_init)
  have hs0_pos : s_b 0 = s₀ := by
    dsimp only [s_b, θ_b]; rw [hθ_ode0 θ_init, preact_symmParam_zero_zero]
  let c_slope : ℝ := ((p : ℝ) - 1) / (p : ℝ) ^ 3 * Real.sqrt Γ
  have hc_slope : 0 < c_slope := by positivity
  have hpre_deriv : ∀ {η : ℝ → ParamSpace p} {η' : ParamSpace p} {t : ℝ},
      HasDerivAt η η' t →
      HasDerivAt (fun r ↦ preact p (η r) 0 0) (preact p η' 0 0) t := fun {η η' t} hη ↦ by
    have hcomp : (⇑(preactCLM p 0 0) ∘ η) = fun r ↦ preact p (η r) 0 0 :=
      funext fun r ↦ preactCLM_apply 0 0 (η r)
    have hd := (preactCLM p 0 0).hasFDerivAt.comp_hasDerivAt t hη
    rw [hcomp, preactCLM_apply] at hd
    exact hd
  have hs_field_cont : Continuous (fun θ : ParamSpace p ↦ preact p (centralSmoothField p θ) 0 0) :=
    (continuous_preact 0 0).comp contDiff_centralSmoothField.continuous
  let δ_off : ℝ := B - s₀ / 2
  have hδ_off : 0 < δ_off := sub_pos.mpr hB
  let γ_min : ℝ := ((p : ℝ) - 1) / p * Real.sqrt Γ
  have hγ_min : 0 < γ_min := by positivity
  have hρ_open : ∃ ρ₁ > 0, ρ₁ ≤ ρ ∧
      ∀ θ ∈ ball (θ_b T_b) ρ₁,
        preact p (centralSmoothField p θ) 0 0 ≤ -c_slope ∧
        (∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < -δ_off / 2) ∧
        γ_min / 2 < kinkSlope p 0 (wPart p θ) := by
    have h1 : ∀ᶠ θ in 𝓝 (θ_b T_b), preact p (centralSmoothField p θ) 0 0 < -c_slope :=
      hs_field_cont.continuousAt.tendsto.eventually
        (Iio_mem_nhds (by
          rw [hs_field_Tb]; change -2 * c_slope < -c_slope; linarith only [hc_slope]))
    have h2 : ∀ᶠ θ in 𝓝 (θ_b T_b),
        ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p θ a b < -δ_off / 2 := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b
      by_cases hab : (a, b) = (0, 0)
      · exact Eventually.of_forall fun _ h ↦ absurd hab h
      · exact ((continuous_preact a b).continuousAt.tendsto).eventually
          (Iio_mem_nhds ((hoff_Tb T_b ⟨hTb_pos.le, le_rfl⟩ a b hab).trans_lt
            (by dsimp only [δ_off]; linarith only [hB]))) |>.mono fun _ h _ ↦ h
    have hkcont : Continuous fun θ : ParamSpace p ↦ kinkSlope p 0 (wPart p θ) := by
      have : (fun θ : ParamSpace p ↦ kinkSlope p 0 (wPart p θ)) =
          fun θ ↦ meanWeight p (wPart p θ) - wPart p θ 0 := by ext θ; simp [kinkSlope_def]
      rw [this]
      exact (continuous_meanWeight.comp (wPart p).continuous).sub
        ((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous)
    have h3 : ∀ᶠ θ in 𝓝 (θ_b T_b), γ_min / 2 < kinkSlope p 0 (wPart p θ) :=
      hkcont.continuousAt.tendsto.eventually
        (Ioi_mem_nhds (by linarith only [hkink_base, hγ_min]))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (h1.and (h2.and h3))
    refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun θ hθ ↦ ?_⟩
    have hsub := hball (ball_subset_ball (min_le_left _ _) hθ)
    exact ⟨hsub.1.le, hsub.2.1, hsub.2.2⟩
  obtain ⟨ρ₁, hρ₁, hρ₁_le, hρ₁_prop⟩ := hρ_open
  have hθb_near : ∃ δt > 0, δt < T_b ∧
      ∀ t ∈ Icc (T_b - δt) (T_b + δt), θ_b t ∈ ball (θ_b T_b) (ρ₁ / 2) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hθ_odec θ_init).continuousAt.tendsto.eventually (ball_mem_nhds _ (half_pos hρ₁)))
    let δt : ℝ := min (δ / 2) (T_b / 2)
    refine ⟨δt, lt_min (half_pos hδ) (half_pos hTb_pos),
      (min_le_right _ _).trans_lt (half_lt_self hTb_pos), fun t ht ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : δt ≤ δ / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨δt, hδt, hδt_lt, hθb_ball⟩ := hθb_near
  let t_low : ℝ := T_b - δt
  let t_max : ℝ := T_b + δt
  have ht_low_pos : 0 < t_low := sub_pos.mpr hδt_lt
  have ht_max_gt : T_b < t_max := lt_add_of_pos_right T_b hδt
  have hs_low_pos : 0 < s_b t_low :=
    hs_pos_lt t_low ⟨ht_low_pos.le, by dsimp only [t_low]; linarith only [hδt]⟩
  have hs_max_neg : s_b t_max < 0 := by
    have hd_win : ∀ t ∈ Icc T_b t_max,
        HasDerivAt s_b (preact p (centralSmoothField p (θ_b t)) 0 0) t := fun t ht ↦
      hpre_deriv (hθ_oded θ_init t (hTb_pos.le.trans ht.1))
    have hle_c : ∀ t ∈ Icc T_b t_max, preact p (centralSmoothField p (θ_b t)) 0 0 ≤ -c_slope :=
      fun t ht ↦ (hρ₁_prop (θ_b t) (ball_subset_ball (half_lt_self hρ₁).le
        (hθb_ball t ⟨by linarith only [ht.1, hδt], ht.2⟩))).1
    let φ : ℝ → ℝ := fun t ↦ s_b t + c_slope * t
    have hφc : ContinuousOn φ (Icc T_b t_max) :=
      (((continuous_preact 0 0).comp (hθ_odec θ_init)).add
        (continuous_const.mul continuous_id)).continuousOn
    have hφd : ∀ t ∈ interior (Icc T_b t_max), HasDerivWithinAt φ
        (preact p (centralSmoothField p (θ_b t)) 0 0 + c_slope) (interior (Icc T_b t_max)) t :=
      fun t ht ↦ ((hd_win t (interior_subset ht)).add
        (((hasDerivAt_id t).const_mul c_slope).congr_deriv (mul_one c_slope))).hasDerivWithinAt
    have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc T_b t_max) hφc hφd
      (fun t ht ↦ by linarith only [hle_c t (interior_subset ht)])
    have h1 := hant ⟨le_rfl, ht_max_gt.le⟩ ⟨ht_max_gt.le, le_rfl⟩ ht_max_gt.le
    dsimp only [φ] at h1
    have hcs : c_slope * T_b < c_slope * t_max := mul_lt_mul_of_pos_left ht_max_gt hc_slope
    linarith only [hs_Tb, h1, hcs]
  have hs_min_0_low : ∀ t ∈ Icc 0 t_low, s_b t_low ≤ s_b t := fun t ht ↦
    hs_ant_Tb ⟨ht.1, ht.2.trans (by dsimp only [t_low]; linarith only [hδt])⟩
      ⟨ht_low_pos.le, by dsimp only [t_low]; linarith only [hδt]⟩ ht.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hθ_odec θ_init).continuousOn
  let M_b : ℝ := max M 0
  have hMb : ∀ t ∈ Icc 0 t_max, ‖θ_b t‖ ≤ M_b := fun t ht ↦ (hM t ht).trans (le_max_left _ _)
  let R : ℝ := (‖θ_init‖ + 1) * Real.exp ((4 + 2 * Real.sqrt p) * t_max) + M_b + 1
  have hR0 : 0 ≤ R := by
    have h0 : 0 ≤ M_b := le_max_right M 0
    positivity
  obtain ⟨K, hK⟩ := hLip R hR0
  have hstay_R : ∀ θ₀ ∈ ball θ_init 1, ∀ t ∈ Icc 0 t_max, ‖θ_ode θ₀ t‖ ≤ R := by
    intro θ₀ hθ₀ t ht
    have hnorm0 : ‖θ₀‖ ≤ ‖θ_init‖ + 1 := by
      have hd := Metric.mem_ball.mp hθ₀; rw [dist_eq_norm] at hd
      linarith [norm_sub_norm_le θ₀ θ_init]
    have hC : 0 ≤ (4 + 2 * Real.sqrt p : ℝ) := by positivity
    have hle : ∀ r ∈ Icc 0 t_max, ‖θ_ode θ₀ r‖ ≤ ‖θ₀‖ + ∫ s in (0 : ℝ)..r,
        (4 + 2 * Real.sqrt p) * ‖θ_ode θ₀ s‖ := fun r hr ↦ by
      have hfd : ∀ s ∈ uIcc 0 r, HasDerivAt (θ_ode θ₀) (centralSmoothField p (θ_ode θ₀ s)) s :=
        fun s hs ↦ hθ_oded θ₀ s (uIcc_of_le hr.1 ▸ hs).1
      have hfc : ContinuousOn (fun s ↦ centralSmoothField p (θ_ode θ₀ s)) (uIcc 0 r) :=
        contDiff_centralSmoothField.continuous.continuousOn.comp
          (hθ_odec θ₀).continuousOn (mapsTo_univ _ _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd hfc.intervalIntegrable
      have hdiff : θ_ode θ₀ r = θ₀ + ∫ s in (0 : ℝ)..r, centralSmoothField p (θ_ode θ₀ s) := by
        rw [hftc, hθ_ode0 θ₀]; abel
      have hint_norm : ‖∫ s in (0 : ℝ)..r, centralSmoothField p (θ_ode θ₀ s)‖ ≤
          ∫ s in (0 : ℝ)..r, (4 + 2 * Real.sqrt p) * ‖θ_ode θ₀ s‖ :=
        (intervalIntegral.norm_integral_le_integral_norm hr.1).trans
          (intervalIntegral.integral_mono_on hr.1 hfc.intervalIntegrable.norm
            ((continuous_const.mul (hθ_odec θ₀).norm).continuousOn.intervalIntegrable)
            fun s _ ↦ by simpa only [add_zero] using hGrow (θ_ode θ₀ s))
      calc ‖θ_ode θ₀ r‖ ≤ ‖θ₀‖ + ‖∫ s in (0 : ℝ)..r, centralSmoothField p (θ_ode θ₀ s)‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ ≤ ‖θ₀‖ + ∫ s in (0 : ℝ)..r, (4 + 2 * Real.sqrt p) * ‖θ_ode θ₀ s‖ := by linarith
    have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1
      (hθ_odec θ₀).continuousOn.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hC) hle t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t _] at hgr
    have hexp : Real.exp ((4 + 2 * Real.sqrt p) * t) ≤
        Real.exp ((4 + 2 * Real.sqrt p) * t_max) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)
    dsimp only [R]
    exact hgr.trans (by nlinarith [Real.exp_pos ((4 + 2 * Real.sqrt p) * t_max),
      hnorm0, hexp, norm_nonneg θ₀, show (0 : ℝ) ≤ M_b from le_max_right M 0])
  let ε : ℝ := min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) /
    (‖preactCLM p 0 0‖ + 1)
  have hε : 0 < ε := div_pos (lt_min (lt_min (half_pos hρ₁) (half_pos hs_low_pos))
    (lt_min (by linarith only [hs_max_neg]) (half_pos hδ_off))) (by positivity)
  let r₀ : ℝ := min 1 (ε / Real.exp ((K : ℝ) * t_max))
  have hr₀ : 0 < r₀ := lt_min zero_lt_one (div_pos hε (Real.exp_pos _))
  let U : Set (ParamSpace p) := ball θ_init r₀
  have hgron_U : ∀ θ₀ ∈ U, ∀ t ∈ Icc 0 t_max, dist (θ_ode θ₀ t) (θ_b t) < ε := fun θ₀ hθ₀ t ht ↦ by
    have hMb_R : M_b ≤ R := by
      dsimp only [R]
      linarith [show 0 ≤ (‖θ_init‖ + 1) * Real.exp ((4 + 2 * Real.sqrt p) * t_max) by positivity]
    have hd := dist_le_of_ode_closedBall hK (fun s hs ↦ hθ_oded θ₀ s hs.1)
      (hstay_R θ₀ (ball_subset_ball (min_le_left _ _) hθ₀))
      (fun s hs ↦ hθ_oded θ_init s hs.1)
      (fun s hs ↦ (hMb s hs).trans hMb_R) t ht
    rw [hθ_ode0 θ₀, hθ_ode0 θ_init] at hd
    have hdist0 : dist θ₀ θ_init < ε / Real.exp ((K : ℝ) * t_max) :=
      (mem_ball.mp hθ₀).trans_le (min_le_right _ _)
    have hexp : Real.exp ((K : ℝ) * (t - 0)) ≤ Real.exp ((K : ℝ) * t_max) := by
      rw [sub_zero]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    have hlt := mul_lt_mul hdist0 hexp (Real.exp_pos _) (le_of_lt (div_pos hε (Real.exp_pos _)))
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hlt
    exact hd.trans_lt hlt
  have hU_pre : ∀ θ₀ ∈ U, ∀ t ∈ Icc 0 t_max,
      |preact p (θ_ode θ₀ t) 0 0 - s_b t| <
        min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) :=
    fun θ₀ hθ₀ t ht ↦ by
      have hclm : |preact p (θ_ode θ₀ t) 0 0 - s_b t| =
          ‖preactCLM p 0 0 (θ_ode θ₀ t - θ_b t)‖ := by
        simp [preactCLM_apply, map_sub, s_b, Real.norm_eq_abs]
      rw [hclm]
      have hle1 : ‖preactCLM p 0 0 (θ_ode θ₀ t - θ_b t)‖ ≤
          (‖preactCLM p 0 0‖ + 1) * dist (θ_ode θ₀ t) (θ_b t) := by
        calc ‖preactCLM p 0 0 (θ_ode θ₀ t - θ_b t)‖
            ≤ ‖preactCLM p 0 0‖ * ‖θ_ode θ₀ t - θ_b t‖ := (preactCLM p 0 0).le_opNorm _
          _ ≤ (‖preactCLM p 0 0‖ + 1) * dist (θ_ode θ₀ t) (θ_b t) := by
              rw [dist_eq_norm]; nlinarith [norm_nonneg (θ_ode θ₀ t - θ_b t)]
      refine hle1.trans_lt ?_
      have := mul_lt_mul_of_pos_left (hgron_U θ₀ hθ₀ t ht)
        (by positivity : 0 < ‖preactCLM p 0 0‖ + 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hU_off : ∀ θ₀ ∈ U, ∀ t ∈ Icc 0 t_max, ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
      preact p (θ_ode θ₀ t) a b < 0 := fun θ₀ hθ₀ t ht a b hab ↦ by
    have hd_off : |preact p (θ_ode θ₀ t) a b - preact p (θ_b t) a b| < δ_off / 2 := by
      have hu : |uPart p (θ_ode θ₀ t - θ_b t) a| ≤ dist (θ_ode θ₀ t) (θ_b t) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ a).trans ((norm_uPart_le _).trans_eq (dist_eq_norm _ _).symm)
      have hv : |vPart p (θ_ode θ₀ t - θ_b t) b| ≤ dist (θ_ode θ₀ t) (θ_b t) := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ b).trans ((norm_vPart_le _).trans_eq (dist_eq_norm _ _).symm)
      have hsub : preact p (θ_ode θ₀ t) a b - preact p (θ_b t) a b =
          uPart p (θ_ode θ₀ t - θ_b t) a + vPart p (θ_ode θ₀ t - θ_b t) b := by
        simp [preact_def]; ring
      have hpc : (1 : ℝ) ≤ ‖preactCLM p 0 0‖ := by
        have h1 : ‖preactCLM p 0 0 (mkParam p (eVec p 0) 0 0)‖ = 1 := by
          simp [preactCLM_apply, preact_def]
        have hn : ‖mkParam p (eVec p 0) 0 0‖ = 1 := by
          have hsq : ‖mkParam p (eVec p 0) 0 0‖ ^ 2 = 1 := by
            rw [norm_sq_mkParam, norm_eVec, norm_zero]; norm_num
          exact (sq_eq_one_iff.mp hsq).resolve_right
            (by linarith [norm_nonneg (mkParam p (eVec p 0) 0 0)])
        calc (1 : ℝ) = ‖preactCLM p 0 0 (mkParam p (eVec p 0) 0 0)‖ := h1.symm
          _ ≤ ‖preactCLM p 0 0‖ * ‖mkParam p (eVec p 0) 0 0‖ := (preactCLM p 0 0).le_opNorm _
          _ = ‖preactCLM p 0 0‖ := by rw [hn, mul_one]
      have h2ε : 2 * dist (θ_ode θ₀ t) (θ_b t) < δ_off / 2 := by
        have hlt := hgron_U θ₀ hθ₀ t ht
        have hpre_e : ε ≤ δ_off / 2 / (‖preactCLM p 0 0‖ + 1) := by
          dsimp only [ε]
          exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
            (by positivity)
        have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < ‖preactCLM p 0 0‖ + 1)
        have hmul_div : ε * (‖preactCLM p 0 0‖ + 1) ≤ δ_off / 2 := by
          calc ε * (‖preactCLM p 0 0‖ + 1)
              ≤ (δ_off / 2 / (‖preactCLM p 0 0‖ + 1)) * (‖preactCLM p 0 0‖ + 1) :=
                mul_le_mul_of_nonneg_right hpre_e (by positivity)
            _ = δ_off / 2 := div_mul_cancel₀ _ (by positivity)
        nlinarith [dist_nonneg (x := θ_ode θ₀ t) (y := θ_b t)]
      rw [hsub]; exact (abs_add_le _ _).trans_lt (by linarith)
    rcases le_or_gt t T_b with htT | htT
    · have hb := hoff_Tb t ⟨ht.1, htT⟩ a b hab
      have hd1 := (abs_lt.mp hd_off).2
      dsimp only [θ_b, δ_off] at hd1; linarith only [hb, hd1, hB]
    · have hb := (hρ₁_prop (θ_b t) (ball_subset_ball (half_lt_self hρ₁).le
        (hθb_ball t ⟨by linarith only [htT, hδt], ht.2⟩))).2.1 a b hab
      have hd1 := (abs_lt.mp hd_off).2; linarith only [hb, hd1]
  have hε_le_half : ε ≤ ρ₁ / 2 := by
    have hnum_nn : 0 ≤ min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) :=
      le_min (le_min (by positivity) (by positivity))
        (le_min (by linarith only [hs_max_neg]) (by positivity))
    dsimp only [ε]
    exact (div_le_self hnum_nn (by linarith [norm_nonneg (preactCLM p 0 0)])).trans
      ((min_le_left _ _).trans (min_le_left _ _))
  have hU_sub_init : U ⊆ initActiveSet p := fun θ₀ hθ₀ ↦ by
    have h0_mem : (0 : ℝ) ∈ Icc 0 t_max := ⟨le_rfl, hTb_pos.le.trans ht_max_gt.le⟩
    have hd := (abs_lt.mp (hU_pre θ₀ hθ₀ 0 h0_mem)).1
    have hmin : min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) ≤
        s_b t_low / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hpos : s_b t_low ≤ s₀ :=
      (hs_min_0_low 0 ⟨le_rfl, ht_low_pos.le⟩).trans_eq hs0_pos
    rw [hθ_ode0 θ₀, hs0_pos] at hd
    exact mem_initActiveSet_iff.mpr (isInitiallyActive_iff.mpr ⟨0, 0,
      by linarith only [hd, hmin, hpos, hs_low_pos]⟩)
  let T_hit : ParamSpace p → ℝ := fun θ₀ ↦
    sInf {t : ℝ | t ∈ Icc 0 t_max ∧ preact p (θ_ode θ₀ t) 0 0 ≤ 0}
  have hThit_props : ∀ θ₀ ∈ U,
      t_low < T_hit θ₀ ∧ T_hit θ₀ < t_max ∧
      (∀ t ∈ Ico 0 (T_hit θ₀), 0 < preact p (θ_ode θ₀ t) 0 0) ∧
      preact p (θ_ode θ₀ (T_hit θ₀)) 0 0 = 0 ∧
      (∀ t ∈ Icc t_low t_max,
        HasDerivAt (fun r ↦ preact p (θ_ode θ₀ r) 0 0)
          (preact p (centralSmoothField p (θ_ode θ₀ t)) 0 0) t ∧
        preact p (centralSmoothField p (θ_ode θ₀ t)) 0 0 ≤ -c_slope) ∧
      (∀ t ∈ Icc t_low (T_hit θ₀), 0 < kinkSlope p 0 (wPart p (θ_ode θ₀ t))) ∧
      θ_ode θ₀ (T_hit θ₀) ∈ ball (θ_b T_b) ρ := by
    intro θ₀ hθ₀
    let Sθ : Set ℝ := {t : ℝ | t ∈ Icc 0 t_max ∧ preact p (θ_ode θ₀ t) 0 0 ≤ 0}
    have hSθ_bdd : BddBelow Sθ := ⟨0, fun _ h ↦ h.1.1⟩
    have h0_tmax : (0 : ℝ) ≤ t_max := hTb_pos.le.trans ht_max_gt.le
    have hSθ_ne : Sθ.Nonempty := ⟨t_max, ⟨h0_tmax, le_rfl⟩, by
      have hd := (abs_lt.mp (hU_pre θ₀ hθ₀ t_max ⟨h0_tmax, le_rfl⟩)).2
      have hmin : min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) ≤
          -s_b t_max / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hd, hmin, hs_max_neg]⟩
    have hSθ_closed : IsClosed Sθ := isClosed_Icc.inter
      (isClosed_Iic.preimage ((continuous_preact 0 0).comp (hθ_odec θ₀)))
    have hThit_mem : T_hit θ₀ ∈ Sθ := hSθ_closed.csInf_mem hSθ_ne hSθ_bdd
    have hpos_0_low : ∀ t ∈ Icc 0 t_low, 0 < preact p (θ_ode θ₀ t) 0 0 := fun t ht ↦ by
      have hlt_low_max : t_low ≤ t_max := by dsimp only [t_low, t_max]; linarith only [hδt]
      have hd := (abs_lt.mp (hU_pre θ₀ hθ₀ t ⟨ht.1, ht.2.trans hlt_low_max⟩)).1
      have hmin : min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) ≤
          s_b t_low / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith only [hd, hmin, hs_min_0_low t ht, hs_low_pos]
    have ht_low_lt : t_low < T_hit θ₀ := by
      by_contra! hle
      exact absurd (hpos_0_low (T_hit θ₀) ⟨hThit_mem.1.1, hle⟩) (not_lt.mpr hThit_mem.2)
    have ht_max_lt : T_hit θ₀ < t_max := by
      refine lt_of_le_of_ne hThit_mem.1.2 fun hEq ↦ ?_
      have hd := (abs_lt.mp (hU_pre θ₀ hθ₀ t_max ⟨h0_tmax, le_rfl⟩)).2
      have hmin : min (min (ρ₁ / 2) (s_b t_low / 2)) (min (-s_b t_max / 2) (δ_off / 2)) ≤
          -s_b t_max / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hpre_tmax : preact p (θ_ode θ₀ t_max) 0 0 < 0 := by linarith only [hd, hmin, hs_max_neg]
      have hev : ∀ᶠ t in 𝓝[<] t_max, preact p (θ_ode θ₀ t) 0 0 < 0 :=
        (((continuous_preact 0 0).comp (hθ_odec θ₀)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually (Iio_mem_nhds hpre_tmax)
      obtain ⟨r, hr, hlt⟩ := (hev.and (Ico_mem_nhdsLT (ht_low_lt.trans_eq hEq))).exists
      have hlt' : r < T_hit θ₀ := by rw [hEq]; exact hlt.2
      exact absurd (csInf_le hSθ_bdd ⟨⟨ht_low_pos.le.trans hlt.1, hlt.2.le⟩, hr.le⟩)
        (not_le_of_gt hlt')
    have hpos_ico : ∀ t ∈ Ico 0 (T_hit θ₀), 0 < preact p (θ_ode θ₀ t) 0 0 := fun t ht ↦ by
      by_contra! hle
      exact absurd (csInf_le hSθ_bdd ⟨⟨ht.1, ht.2.le.trans hThit_mem.1.2⟩, hle⟩)
        (not_le_of_gt ht.2)
    have hz_hit : preact p (θ_ode θ₀ (T_hit θ₀)) 0 0 = 0 := by
      refine le_antisymm hThit_mem.2 ?_
      have hev : ∀ᶠ t in 𝓝[<] (T_hit θ₀), 0 ≤ preact p (θ_ode θ₀ t) 0 0 :=
        Filter.Eventually.mono (Ico_mem_nhdsLT (ht_low_pos.trans ht_low_lt))
          fun t ht ↦ (hpos_ico t ht).le
      exact ge_of_tendsto (((continuous_preact 0 0).comp
        (hθ_odec θ₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
    have hball_win : ∀ t ∈ Icc t_low t_max, θ_ode θ₀ t ∈ ball (θ_b T_b) ρ₁ := fun t ht ↦ by
      have d1 := (hgron_U θ₀ hθ₀ t ⟨ht_low_pos.le.trans ht.1, ht.2⟩).trans_le hε_le_half
      exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (add_lt_add d1 (hθb_ball t ht) |>.trans_eq
        (add_halves ρ₁)))
    have hd_win : ∀ t ∈ Icc t_low t_max,
        HasDerivAt (fun r ↦ preact p (θ_ode θ₀ r) 0 0)
          (preact p (centralSmoothField p (θ_ode θ₀ t)) 0 0) t ∧
        preact p (centralSmoothField p (θ_ode θ₀ t)) 0 0 ≤ -c_slope := fun t ht ↦
      ⟨hpre_deriv (hθ_oded θ₀ t (ht_low_pos.le.trans ht.1)), (hρ₁_prop _ (hball_win t ht)).1⟩
    have hk_win : ∀ t ∈ Icc t_low (T_hit θ₀), 0 < kinkSlope p 0 (wPart p (θ_ode θ₀ t)) :=
      fun t ht ↦ by
        linarith only [(hρ₁_prop _ (hball_win t ⟨ht.1, ht.2.trans hThit_mem.1.2⟩)).2.2, hγ_min]
    exact ⟨ht_low_lt, ht_max_lt, hpos_ico, hz_hit, hd_win, hk_win,
      ball_subset_ball hρ₁_le (hball_win (T_hit θ₀) ⟨ht_low_lt.le, ht_max_lt.le⟩)⟩
  have hThit_cont : ContinuousOn T_hit U := by
    rw [Metric.continuousOn_iff]; intro θ₁ hθ₁ δ hδ
    let L : ℝ := ‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) / c_slope
    have hL : 0 ≤ L := by positivity
    refine ⟨δ / (L + 1), by positivity, fun θ₂ hθ₂ hd12 ↦ ?_⟩
    have hdiff_le : ∀ {x y : ParamSpace p}, x ∈ U → y ∈ U → T_hit x ≤ T_hit y →
        c_slope * (T_hit y - T_hit x) ≤
          ‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) * dist x y := by
      intro x y hx hy hxy
      have hpx := hThit_props x hx; have hpy := hThit_props y hy
      let φ : ℝ → ℝ := fun t ↦ preact p (θ_ode x t) 0 0 + c_slope * t
      have hφc : ContinuousOn φ (Icc t_low t_max) :=
        (((continuous_preact 0 0).comp (hθ_odec x)).add
          (continuous_const.mul continuous_id)).continuousOn
      have hφd : ∀ t ∈ interior (Icc t_low t_max), HasDerivWithinAt φ
          (preact p (centralSmoothField p (θ_ode x t)) 0 0 + c_slope)
          (interior (Icc t_low t_max)) t := by
        intro t ht
        rw [interior_Icc] at ht
        have hd1 := hpre_deriv (hθ_oded x t (ht_low_pos.le.trans ht.1.le))
        have hd2 : HasDerivAt (fun r : ℝ ↦ c_slope * r) c_slope t :=
          ((hasDerivAt_id t).const_mul c_slope).congr_deriv (mul_one c_slope)
        exact (hd1.add hd2).hasDerivWithinAt
      have hnonpos_φ : ∀ t ∈ interior (Icc t_low t_max),
          preact p (centralSmoothField p (θ_ode x t)) 0 0 + c_slope ≤ 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have hball_t : θ_ode x t ∈ ball (θ_b T_b) ρ₁ := by
          have d1 := (hgron_U x hx t ⟨ht_low_pos.le.trans ht.1.le, ht.2.le⟩).trans_le hε_le_half
          exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (add_lt_add d1
            (hθb_ball t (Ioo_subset_Icc_self ht)) |>.trans_eq (add_halves ρ₁)))
        linarith only [(hρ₁_prop _ hball_t).1]
      have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t_low t_max) hφc hφd
        hnonpos_φ
      have h1 := hant ⟨hpx.1.le, hpx.2.1.le⟩ ⟨hpy.1.le, hpy.2.1.le⟩ hxy
      dsimp only [φ] at h1
      have hgr := dist_le_of_ode_closedBall hK
        (fun s hs ↦ hθ_oded x s hs.1) (hstay_R x (ball_subset_ball (min_le_left _ _) hx))
        (fun s hs ↦ hθ_oded y s hs.1) (hstay_R y (ball_subset_ball (min_le_left _ _) hy))
        (T_hit y) ⟨ht_low_pos.le.trans hpy.1.le, hpy.2.1.le⟩
      rw [hθ_ode0 x, hθ_ode0 y, sub_zero] at hgr
      have hbd1 : c_slope * (T_hit y - T_hit x) ≤ |preact p (θ_ode x (T_hit y)) 0 0| := by
        have hle0 : preact p (θ_ode x (T_hit y)) 0 0 ≤ -c_slope * (T_hit y - T_hit x) := by
          linarith only [h1, hpx.2.2.2.1]
        exact le_trans (by linarith only [hle0]) (neg_le_abs _)
      have hclm : |preact p (θ_ode x (T_hit y)) 0 0| =
          ‖preactCLM p 0 0 (θ_ode x (T_hit y) - θ_ode y (T_hit y))‖ := by
        have : preact p (θ_ode x (T_hit y)) 0 0 =
            preactCLM p 0 0 (θ_ode x (T_hit y) - θ_ode y (T_hit y)) := by
          simp [preactCLM_apply, map_sub, hpy.2.2.2.1]
        rw [this, Real.norm_eq_abs]
      have hbd2 : |preact p (θ_ode x (T_hit y)) 0 0| ≤
          ‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) * dist x y := by
        rw [hclm]
        have hexp : Real.exp ((K : ℝ) * T_hit y) ≤ Real.exp ((K : ℝ) * t_max) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpy.2.1.le K.coe_nonneg)
        have hmul_exp : dist x y * Real.exp ((K : ℝ) * T_hit y) ≤
            dist x y * Real.exp ((K : ℝ) * t_max) :=
          mul_le_mul_of_nonneg_left hexp dist_nonneg
        calc ‖preactCLM p 0 0 (θ_ode x (T_hit y) - θ_ode y (T_hit y))‖
            ≤ ‖preactCLM p 0 0‖ * dist (θ_ode x (T_hit y)) (θ_ode y (T_hit y)) := by
              rw [dist_eq_norm]; exact (preactCLM p 0 0).le_opNorm _
          _ ≤ ‖preactCLM p 0 0‖ * (dist x y * Real.exp ((K : ℝ) * T_hit y)) :=
              mul_le_mul_of_nonneg_left hgr (norm_nonneg _)
          _ ≤ ‖preactCLM p 0 0‖ * (dist x y * Real.exp ((K : ℝ) * t_max)) :=
              mul_le_mul_of_nonneg_left hmul_exp (norm_nonneg _)
          _ = ‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) * dist x y := by ring
      exact hbd1.trans hbd2
    have hdist_T : dist (T_hit θ₂) (T_hit θ₁) ≤ L * dist θ₂ θ₁ := by
      rw [Real.dist_eq]
      rcases le_total (T_hit θ₁) (T_hit θ₂) with h12 | h21
      · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
        have := hdiff_le hθ₁ hθ₂ h12; rw [dist_comm θ₁ θ₂] at this
        calc T_hit θ₂ - T_hit θ₁
            = (c_slope * (T_hit θ₂ - T_hit θ₁)) / c_slope := by field_simp [hc_slope.ne']
          _ ≤ (‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) * dist θ₂ θ₁) / c_slope :=
              div_le_div_of_nonneg_right this hc_slope.le
          _ = L * dist θ₂ θ₁ := by dsimp only [L]; ring
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)]
        have := hdiff_le hθ₂ hθ₁ h21
        calc T_hit θ₁ - T_hit θ₂
            = (c_slope * (T_hit θ₁ - T_hit θ₂)) / c_slope := by field_simp [hc_slope.ne']
          _ ≤ (‖preactCLM p 0 0‖ * Real.exp ((K : ℝ) * t_max) * dist θ₂ θ₁) / c_slope :=
              div_le_div_of_nonneg_right this hc_slope.le
          _ = L * dist θ₂ θ₁ := by dsimp only [L]; ring
    exact hdist_T.trans_lt ((mul_le_mul_of_nonneg_left hd12.le hL).trans_lt (by
      have hpos : 0 < L + 1 := by positivity
      calc L * (δ / (L + 1)) = (L / (L + 1)) * δ := by ring
        _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith)) hδ
        _ = δ := one_mul δ))
  let Φ_stop : ParamSpace p → TrajSpace p := fun θ₀ ↦
    ⟨fun t : Ici (0 : ℝ) ↦ θ_ode θ₀ (min t.1 (T_hit θ₀)),
      (hθ_odec θ₀).comp (continuous_subtype_val.min continuous_const)⟩
  have hΦ_cont : ContinuousOn Φ_stop U := by
    rw [ContinuousOn]; intro θ₁ hθ₁
    rw [ContinuousWithinAt, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro C_comp hC_comp; rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    let M_f : ℝ := (4 + 2 * Real.sqrt p) * R + 1
    have hMf_pos : 0 < M_f := by positivity
    have hfield_bd : ∀ θ ∈ closedBall (0 : ParamSpace p) R, ‖centralSmoothField p θ‖ ≤ M_f :=
      fun θ hθ ↦ by
        rw [mem_closedBall_zero_iff] at hθ
        calc ‖centralSmoothField p θ‖
            ≤ (4 + 2 * Real.sqrt p) * ‖θ‖ + 0 := hGrow θ
          _ = (4 + 2 * Real.sqrt p) * ‖θ‖ := add_zero _
          _ ≤ (4 + 2 * Real.sqrt p) * R := mul_le_mul_of_nonneg_left hθ (by positivity)
          _ ≤ M_f := by dsimp only [M_f]; linarith
    have hev_T : ∀ᶠ θ₂ in 𝓝[U] θ₁, |T_hit θ₂ - T_hit θ₁| < η / (2 * M_f) := by
      have := (hThit_cont θ₁ hθ₁).eventually
        (Metric.ball_mem_nhds (T_hit θ₁) (div_pos hη (mul_pos two_pos hMf_pos)))
      filter_upwards [this] with θ₂ h2; rwa [Real.dist_eq] at h2
    have hev_x : ∀ᶠ θ₂ in 𝓝[U] θ₁,
        dist θ₂ θ₁ < η / (2 * Real.exp ((K : ℝ) * t_max)) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds θ₁ (by positivity))
    filter_upwards [self_mem_nhdsWithin, hev_T, hev_x] with θ₂ hθ₂ hT12 hx12 t _
    have h2b := hstay_R θ₂ (ball_subset_ball (min_le_left _ _) hθ₂)
    have h1b := hstay_R θ₁ (ball_subset_ball (min_le_left _ _) hθ₁)
    have hp1 := hThit_props θ₁ hθ₁; have hp2 := hThit_props θ₂ hθ₂
    let s₂ := min t.1 (T_hit θ₂); let s₁ := min t.1 (T_hit θ₁)
    have hs₂_mem : s₂ ∈ Icc 0 t_max := ⟨le_min t.2 (ht_low_pos.le.trans hp2.1.le),
      (min_le_right _ _).trans hp2.2.1.le⟩
    have hs₁_mem : s₁ ∈ Icc 0 t_max := ⟨le_min t.2 (ht_low_pos.le.trans hp1.1.le),
      (min_le_right _ _).trans hp1.2.1.le⟩
    have hgr : dist (θ_ode θ₁ s₂) (θ_ode θ₂ s₂) ≤ dist θ₁ θ₂ * Real.exp ((K : ℝ) * t_max) := by
      have h1 := dist_le_of_ode_closedBall hK (fun s hs ↦ hθ_oded θ₁ s hs.1) h1b
        (fun s hs ↦ hθ_oded θ₂ s hs.1) h2b s₂ hs₂_mem
      rw [hθ_ode0 θ₁, hθ_ode0 θ₂, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs₂_mem.2 K.coe_nonneg)) dist_nonneg)
    have hlip_s : dist (θ_ode θ₁ s₁) (θ_ode θ₁ s₂) ≤ M_f * |s₁ - s₂| := by
      have hmvt : ‖θ_ode θ₁ s₁ - θ_ode θ₁ s₂‖ ≤ M_f * ‖s₁ - s₂‖ := by
        have hs_le : min s₁ s₂ ∈ Icc 0 t_max ∧ max s₁ s₂ ∈ Icc 0 t_max := by
          rcases le_total s₁ s₂ with h | h <;> simp [h, hs₁_mem, hs₂_mem]
        have hsub : Icc (min s₁ s₂) (max s₁ s₂) ⊆ Icc 0 t_max :=
          Icc_subset_Icc hs_le.1.1 hs_le.2.2
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hθ_oded θ₁ s (hsub hs).1).hasDerivWithinAt)
          (fun s hs ↦ hfield_bd (θ_ode θ₁ s) (mem_closedBall_zero_iff.mpr (h1b s (hsub hs))))
          (convex_Icc (min s₁ s₂) (max s₁ s₂))
          ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hmvt
    have hs12 : |s₁ - s₂| ≤ |T_hit θ₂ - T_hit θ₁| := by
      rw [abs_sub_comm (T_hit θ₂) (T_hit θ₁)]
      dsimp only [s₁, s₂]
      exact (abs_min_sub_min_le_max _ _ _ _).trans_eq (by simp)
    have hterm1 : dist (θ_ode θ₁ s₁) (θ_ode θ₁ s₂) < η / 2 := by
      calc dist (θ_ode θ₁ s₁) (θ_ode θ₁ s₂) ≤ M_f * |s₁ - s₂| := hlip_s
        _ ≤ M_f * |T_hit θ₂ - T_hit θ₁| := mul_le_mul_of_nonneg_left hs12 hMf_pos.le
        _ < M_f * (η / (2 * M_f)) := mul_lt_mul_of_pos_left hT12 hMf_pos
        _ = η / 2 := by field_simp [hMf_pos.ne']
    have hterm2 : dist (θ_ode θ₁ s₂) (θ_ode θ₂ s₂) < η / 2 := by
      rw [dist_comm θ₁ θ₂] at hgr
      calc dist (θ_ode θ₁ s₂) (θ_ode θ₂ s₂)
          ≤ dist θ₂ θ₁ * Real.exp ((K : ℝ) * t_max) := hgr
        _ < (η / (2 * Real.exp ((K : ℝ) * t_max))) * Real.exp ((K : ℝ) * t_max) :=
            mul_lt_mul_of_pos_right hx12 (Real.exp_pos _)
        _ = η / 2 := by field_simp [(Real.exp_pos _).ne']
    change dist (θ_ode θ₁ (min t.1 (T_hit θ₁))) (θ_ode θ₂ (min t.1 (T_hit θ₂))) < η
    exact (dist_triangle _ (θ_ode θ₁ s₂) _).trans_lt (by linarith)
  refine ⟨θ_b, T_b, hTb_pos, hθ_ode0 θ_init, hθ_oded θ_init, hs_pos_lt, hs_Tb, hoff_Tb,
    hcn_Tb, hfrac_Tb, U, t_max, T_hit, Φ_stop, ht_max_gt, isOpen_ball, mem_ball_self hr₀,
    hU_sub_init, hThit_cont, hΦ_cont, fun θ₀ hθ₀ ↦ ?_⟩
  have hp := hThit_props θ₀ hθ₀
  have hT_pos : 0 < T_hit θ₀ := ht_low_pos.trans hp.1
  have hcd := dead_chamber_clarke_det (hθ_ode0 θ₀) (hθ_odec θ₀) (hθ_oded θ₀) hT_pos
    hp.2.2.1 hp.2.2.2.1
    (fun t ht a b hab ↦ hU_off θ₀ hθ₀ t ⟨ht.1, ht.2.trans hp.2.1.le⟩ a b hab)
    (hp.2.2.2.2.2.1 (T_hit θ₀) ⟨hp.1.le, le_rfl⟩)
  exact ⟨hT_pos, hp.2.1, hcd.1, hcd.2.1, hcd.2.2.1, hcd.2.2.2.1, hcd.2.2.2.2.1,
    hcd.2.2.2.2.2.1, hcd.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2,
    by rw [trajExtend_of_nonneg _ hT_pos.le]; simp only [Φ_stop, ContinuousMap.coe_mk, min_self]
       exact hp.2.2.2.2.2.2⟩

end DeadNeuronTheorem

/-- **Dead-Neuron Theorem (`thm:app-dead`)**: for prime `p ≥ 5`, there exist a nonempty open
subset `U ⊆ initActiveSet p` with positive conditional Gaussian probability containing
`deadBasePoint p` and a margin `δ₀ > 0` such that from every `θ₀ ∈ U`:
1. The deterministic `reluZeroGrad` trajectory stops at finite `T > 0` on the dead face (`θ T ≠ 0`)
   with `centeredNormSq > 0` and `fourierEnergyFrac p ζ (θ T) ≤ 1 - δ₀` for all `1 ≤ ζ ≤ (p-1)/2`,
   and agrees with every Clarke trajectory from `θ₀` for all `t ≥ 0`.
2. Every Clarke trajectory starting at `θ₀` freezes at finite `T > 0` on a nonzero dead state, and
   its normalized direction converges to a non-pure limit.
3. At `deadBasePoint p`, `fourierEnergyFrac p ζ (θ T) = 2 / (p - 1)` for all `1 ≤ ζ ≤ (p - 1) / 2`.
-/
theorem thm_app_dead (p : ℕ) [NeZero p] (_hp_prime : p.Prime) (hp5 : 5 ≤ p) :
    ∃ U : Set (ParamSpace p), ∃ δ₀ : ℝ,
      0 < δ₀ ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ initActiveSet p ∧
      0 < (stdGaussianParam p)[U | initActiveSet p] ∧ deadBasePoint p ∈ U ∧
      ∀ θ₀ ∈ U,
        (∃ θ_det : ℝ → ParamSpace p, θ_det 0 = θ₀ ∧ IsClarkeTrajectory p θ_det ∧
          ∃ T : ℝ, 0 < T ∧
            (∀ t ∈ Ico 0 T, HasDerivAt θ_det (-reluZeroGrad p (θ_det t)) t) ∧
            (∀ t ≥ T, θ_det t = θ_det T) ∧
            (∀ a b : ZMod p, preact p (θ_det T) a b ≤ 0) ∧
            θ_det T ≠ 0 ∧ 0 < centeredNormSq p (θ_det T) ∧
            (∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
              fourierEnergyFrac p ζ (θ_det T) ≤ 1 - δ₀) ∧
            (∀ θ : ℝ → ParamSpace p, IsClarkeTrajectory p θ → θ 0 = θ₀ →
              ∀ t ≥ 0, θ t = θ_det t)) ∧
        (∀ θ : ℝ → ParamSpace p, IsClarkeTrajectory p θ → θ 0 = θ₀ →
          ∃ T : ℝ, 0 < T ∧
            (∀ a b : ZMod p, preact p (θ T) a b ≤ 0) ∧
            (∀ t ≥ T, θ t = θ T) ∧
            θ T ≠ 0 ∧ 0 < centeredNormSq p (θ T) ∧
            (∃ θhat : ParamSpace p,
              Tendsto (fun t : ℝ ↦ ‖θ t‖⁻¹ • θ t) atTop (𝓝 θhat) ∧
              ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat)) ∧
        (θ₀ = deadBasePoint p → ∀ θ : ℝ → ParamSpace p, IsClarkeTrajectory p θ → θ 0 = θ₀ →
          ∃ T : ℝ, 0 < T ∧ (∀ t ≥ T, θ t = θ T) ∧ 0 < centeredNormSq p (θ T) ∧
            ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
              fourierEnergyFrac p ζ (θ T) = 2 / ((p : ℝ) - 1)) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hp_pos : (0 : ℝ) < p := by positivity
  let δ₀ : ℝ := (1 - 2 / ((p : ℝ) - 1)) / 2
  have h2div : 2 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hp1_pos]
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr h2div)
  have hΓ_dead : ((p : ℝ) / (2 * ((p : ℝ) - 1))) * (1 : ℝ) ^ 2 < (p : ℝ) ^ 2 := by
    have h1 : (p : ℝ) / (2 * ((p : ℝ) - 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    have h2 : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      nlinarith
    linarith [mul_one ((p : ℝ) / (2 * ((p : ℝ) - 1)))]
  have hB : (1 : ℝ) / 2 < (p : ℝ) := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  obtain ⟨θ_b0, T_b0, hTb0_pos, hθb0_init, hθb0_ode, hθb0_pos, hθb0_z, hθb0_off, hcn0, hfrac0,
    U0, _, T0, Φ0, _, hU0_open, _, hU0_sub, _, _, hU0_prop⟩ :=
    centralSmoothField_dead_chamber hp5 zero_lt_one hB hp_pos zero_lt_one hΓ_dead
  let θ_end : ParamSpace p := θ_b0 T_b0
  have hfrac_ev : ∀ᶠ θ in 𝓝 θ_end,
      0 < centeredNormSq p θ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1 - δ₀ := by
    have h1 : ∀ᶠ θ in 𝓝 θ_end, 0 < centeredNormSq p θ :=
      continuous_centeredNormSq.continuousAt.tendsto.eventually (Ioi_mem_nhds hcn0)
    have h2 : ∀ᶠ θ in 𝓝 θ_end, ∀ ζ ∈ Finset.Icc 1 ((p - 1) / 2),
        fourierEnergyFrac p ζ θ < 1 - δ₀ := by
      rw [eventually_all_finset]
      intro ζ hζ
      rw [Finset.mem_Icc] at hζ
      have heq := hfrac0 ζ hζ.1 hζ.2
      have hlt : 2 / ((p : ℝ) - 1) < 1 - δ₀ := by dsimp only [δ₀]; linarith
      exact (continuousAt_fourierEnergyFrac ζ hcn0).tendsto.eventually (Iio_mem_nhds (heq ▸ hlt))
    exact h1.and (h2.mono fun _ h ζ h1' h2' ↦ h ζ (Finset.mem_Icc.mpr ⟨h1', h2'⟩))
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.mem_nhds_iff.mp hfrac_ev
  obtain ⟨θ_b, T_b, hTb_pos, hθb_init, hθb_ode, hθb_pos, hθb_z, hθb_off, hcn_b, hfrac_b,
    U, t_max, T_hit, Φ_stop, _, hU_open, hbase_in_U, hU_sub, _, _, hU_prop⟩ :=
    centralSmoothField_dead_chamber hp5 zero_lt_one hB hp_pos hρ hΓ_dead
  have hθb_eqOn : ∀ t ≥ 0, θ_b t = θ_b0 t := fun t ht ↦
    eqOn_of_ode_closedBall (fun R _ ↦ lipschitzOnWith_closedBall_of_contDiff
      contDiff_centralSmoothField R) ht (fun s hs ↦ hθb_ode s hs.1)
      (fun s hs ↦ hθb0_ode s hs.1) (hθb_init.trans hθb0_init.symm) t ⟨ht, le_rfl⟩
  have hTb_eq : T_b = T_b0 := le_antisymm
    (by
      by_contra! hlt
      have hpos := hθb_pos T_b0 ⟨hTb0_pos.le, hlt⟩
      rw [hθb_eqOn T_b0 hTb0_pos.le, hθb0_z] at hpos
      exact lt_irrefl 0 hpos)
    (by
      by_contra! hlt
      have hpos := hθb0_pos T_b ⟨hTb_pos.le, hlt⟩
      rw [← hθb_eqOn T_b hTb_pos.le, hθb_z] at hpos
      exact lt_irrefl 0 hpos)
  have hθb_end_eq : θ_b T_b = θ_end := by rw [hTb_eq, hθb_eqOn T_b0 hTb0_pos.le]
  have hbase_in_U' : deadBasePoint p ∈ U := by rwa [deadBasePoint_def]
  refine ⟨U, δ₀, hδ₀, hU_open, ⟨deadBasePoint p, hbase_in_U'⟩, hU_sub,
    cond_stdGaussianParam_pos_of_open_subset hU_open ⟨deadBasePoint p, hbase_in_U'⟩ hU_sub,
    hbase_in_U', fun θ₀ hθ₀ ↦ ?_⟩
  obtain ⟨hT_pos, _, hΦ0, hΦ_clarke, ⟨θ_det, hdet0, hdet_ext, hdet_d⟩, h00_pos, h00_z, hoff,
    hkink, hstop, hball⟩ := hU_prop θ₀ hθ₀
  let T : ℝ := T_hit θ₀
  have hdet_T : θ_det T = trajExtend (Φ_stop θ₀) T := hdet_ext T hT_pos.le
  have hball_end : θ_det T ∈ ball θ_end ρ := by rw [hdet_T, ← hθb_end_eq]; exact hball
  obtain ⟨hcn_det, hfrac_det⟩ := hρ_ball hball_end
  have hne0_det : θ_det T ≠ 0 := ne_zero_of_centeredNormSq_pos hcn_det
  have hdet_dead : ∀ a b : ZMod p, preact p (θ_det T) a b ≤ 0 := fun a b ↦ by
    rw [hdet_T]
    by_cases hab : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact h00_z.le
    · exact (hoff T ⟨hT_pos.le, le_rfl⟩ a b hab).le
  have hdet_stop : ∀ t ≥ T, θ_det t = θ_det T := fun t ht ↦ by
    rw [hdet_ext t (hT_pos.le.trans ht), hdet_T, hstop t ht]
  have hdet_clarke : IsClarkeTrajectory p θ_det := by
    rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff] at hΦ_clarke ⊢
    refine ⟨hΦ_clarke.1.congr fun t ht ↦ hdet_ext t ht, fun M hM ↦ ?_⟩
    obtain ⟨v, hv, hrep, hae⟩ := hΦ_clarke.2 M hM
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hdet_ext t ht.1, hdet_ext 0 le_rfl]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htm
      rwa [hdet_ext t htm.1]
  have huniq : ∀ θ : ℝ → ParamSpace p, IsClarkeTrajectory p θ → θ 0 = θ₀ →
      ∀ t ≥ 0, θ t = θ_det t := fun θ hθ h0 t ht0 ↦ by
    have hstart : trajExtend (Φ_stop θ₀) 0 = θ 0 := by
      rw [trajExtend_of_nonneg _ le_rfl, hΦ0, h0]
    rcases le_or_gt t T with htT | htT
    · rw [hdet_ext t ht0]
      exact (eqOn_of_kinkPos_isClarkeTrajectory hT_pos.le hΦ_clarke hθ hstart hkink t
        ⟨ht0, htT⟩).symm
    · have hθT : θ T = trajExtend (Φ_stop θ₀) T :=
        (eqOn_of_kinkPos_isClarkeTrajectory hT_pos.le hΦ_clarke hθ hstart hkink T
          ⟨hT_pos.le, le_rfl⟩).symm
      have hnc := lem_app_no_continuation hθ hT_pos.le (by rw [hθT, h00_z])
        (fun a b hab ↦ by rw [hθT]; exact hoff T ⟨hT_pos.le, le_rfl⟩ a b hab)
        (by rw [hθT]; simpa using hkink T ⟨hT_pos.le, le_rfl⟩ 0 0 h00_z) t htT.le
      rw [hnc, hdet_stop t htT.le, hdet_T, hθT]
  refine ⟨⟨θ_det, hdet0, hdet_clarke, T, hT_pos, hdet_d, hdet_stop, hdet_dead, hne0_det,
      hcn_det, fun ζ h1 h2 ↦ (hfrac_det ζ h1 h2).le, huniq⟩, ?_, ?_⟩
  · intro θ hθ h0
    have hu := huniq θ hθ h0
    have hθT_eq : θ T = θ_det T := hu T hT_pos.le
    have hθ_stop : ∀ t ≥ T, θ t = θ T := fun t ht ↦ by
      rw [hu t (hT_pos.le.trans ht), hdet_stop t ht, ← hθT_eq]
    have hne0_θ : θ T ≠ 0 := hθT_eq ▸ hne0_det
    refine ⟨T, hT_pos, fun a b ↦ hθT_eq ▸ hdet_dead a b, hθ_stop, hne0_θ,
      hθT_eq ▸ hcn_det, ‖θ T‖⁻¹ • θ T, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      rw [hθ_stop t ht]
    · refine not_exists_isFreqPure_of_fourierEnergyFrac_lt_sub hδ₀ fun ζ h1 h2 ↦ ?_
      rw [fourierEnergyFrac_smul (inv_ne_zero (norm_ne_zero_iff.mpr hne0_θ)), hθT_eq]
      exact hfrac_det ζ h1 h2
  · intro hbase θ hθ h0
    have hu := huniq θ hθ h0
    have hθT_eq : θ T = θ_det T := hu T hT_pos.le
    have hθ_stop : ∀ t ≥ T, θ t = θ T := fun t ht ↦ by
      rw [hu t (hT_pos.le.trans ht), hdet_stop t ht, ← hθT_eq]
    let Tm : ℝ := min T_b T
    have hTm_pos : 0 < Tm := lt_min hTb_pos hT_pos
    have hagree_ico : ∀ r ∈ Ico 0 Tm, θ_det r = θ_b r := fun r hr ↦ by
      have hdet_ode : ∀ s ∈ Icc 0 r, HasDerivAt θ_det (centralSmoothField p (θ_det s)) s := by
        intro s hs
        have hsT : s < T := hs.2.trans_lt (hr.2.trans_le (min_le_right _ _))
        have hpos : 0 < preact p (θ_det s) 0 0 := by
          rw [hdet_ext s hs.1]; exact h00_pos s ⟨hs.1, hsT⟩
        have hoff_s : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ_det s) a b < 0 := by
          intro a b hab; rw [hdet_ext s hs.1]
          exact hoff s ⟨hs.1, hsT.le⟩ a b hab
        have hd := hdet_d s ⟨hs.1, hsT⟩
        rwa [reluZeroGrad_eq_centralSmoothField hpos hoff_s, neg_neg] at hd
      exact eqOn_of_ode_closedBall (fun R _ ↦ lipschitzOnWith_closedBall_of_contDiff
        contDiff_centralSmoothField R) hr.1 hdet_ode (fun s hs ↦ hθb_ode s hs.1)
        (by rw [hdet0, hbase, deadBasePoint_def, hθb_init]) r ⟨hr.1, le_rfl⟩
    have hdet_cont : ContinuousWithinAt θ_det (Ico 0 Tm) Tm := by
      have hc : ContinuousOn θ_det (Ici 0) :=
        (continuous_trajExtend (Φ_stop θ₀)).continuousOn.congr fun t ht ↦ hdet_ext t ht
      exact (hc Tm hTm_pos.le).mono fun _ h ↦ h.1
    have hθb_cont : ContinuousAt θ_b Tm := (hθb_ode Tm hTm_pos.le).continuousAt
    have hTm_eq : θ_det Tm = θ_b Tm := by
      have hle_filt : 𝓝[<] Tm ≤ 𝓝[Ico 0 Tm] Tm :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ico_mem_nhdsLT hTm_pos))
      have htend1 : Tendsto θ_b (𝓝[<] Tm) (𝓝 (θ_det Tm)) :=
        (hdet_cont.tendsto.mono_left hle_filt).congr'
          (Filter.Eventually.mono (Ico_mem_nhdsLT hTm_pos) fun r hr ↦ hagree_ico r hr)
      have htend2 : Tendsto θ_b (𝓝[<] Tm) (𝓝 (θ_b Tm)) :=
        hθb_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique htend1 htend2
    have hT_eq : T = T_b := by
      rcases lt_trichotomy T T_b with hlt | heq | hgt
      · have hmin : Tm = T := min_eq_right hlt.le
        rw [hmin, hdet_T] at hTm_eq
        have hpos := hθb_pos T ⟨hT_pos.le, hlt⟩
        rw [← hTm_eq, h00_z] at hpos
        exact absurd hpos (lt_irrefl 0)
      · exact heq
      · have hmin : Tm = T_b := min_eq_left hgt.le
        rw [hmin, hdet_ext T_b hTb_pos.le] at hTm_eq
        have hpos := h00_pos T_b ⟨hTb_pos.le, hgt⟩
        rw [hTm_eq, hθb_z] at hpos
        exact absurd hpos (lt_irrefl 0)
    have hθT_base : θ T = θ_b T_b := by
      rw [hθT_eq]; conv_lhs => rw [hT_eq]
      simpa [Tm, hT_eq] using hTm_eq
    refine ⟨T, hT_pos, hθ_stop, hθT_eq ▸ hcn_det, fun ζ h1 h2 ↦ ?_⟩
    rw [hθT_base]; exact hfrac_b ζ h1 h2

end

end Papers.arxiv_2608_04451
