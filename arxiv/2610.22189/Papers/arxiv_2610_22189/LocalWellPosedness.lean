module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2610_22189.Rescaling

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Piecewise

/-!
# Local Well-Posedness and Blow-Up Alternative for Generalised Solutions

This module formalizes Banach fixed-point local existence with step size depending only on the
initial `C^0([0, 1]; ℓ^1)` norm, uniqueness on arbitrary compact horizons, cocycle gluing of
generalised solutions, the maximal existence horizon, and the `C^0` blow-up alternative of Section
3.2.1 and Appendix A.1 of
`arXiv:2610.22189v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_22189.isGeneralisedSolutionOn_unique`: pointwise uniqueness of generalised
  solutions on any compact horizon `[0, T]`.
* `Papers.arxiv_2610_22189.IsGeneralisedSolutionOn.glue`: cocycle concatenation of generalised
  solutions on `[0, T₁]` and `[0, η]` into `[0, T₁ + η]`.
* `Papers.arxiv_2610_22189.maximalExistenceTime`: maximal existence horizon `t_{max} ∈ ℝ≥0∞`.
* `Papers.arxiv_2610_22189.thm_local_wellPosedness`: local existence, uniqueness, maximality,
  and `C^0([0, 1]; ℓ^1)` blow-up alternative.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.1
  (, lines 570–601) and Appendix A.1 (, lines 1285–1482).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-! ### 1. Local analytical helpers and Banach fibre space -/

private lemma wPos_eq (w : Fin 8 → ℝ) (i : Fin 4) : wPos w i = w ⟨i.1, by omega⟩ := rfl
private lemma wNeg_eq (w : Fin 8 → ℝ) (i : Fin 4) : wNeg w i = w ⟨i.1 + 4, by omega⟩ := rfl

private lemma abs_add_sub_add_le (a b c d : ℝ) : |(a + b) - (c + d)| ≤ |a - c| + |b - d| := by
  rw [show a + b - (c + d) = (a - c) + (b - d) by ring]; exact abs_add_le _ _

private lemma int_congr_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, f s = g s) : (∫ s in a..b, f s) = ∫ s in a..b, g s :=
  intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact h)

private lemma int_sub_eq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s) - (∫ s in a..b, g s) = ∫ s in a..b, (f s - g s) :=
  (intervalIntegral.integral_sub (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable
    (hg.mono (by rw [uIcc_of_le hab])).intervalIntegrable).symm

private lemma int_split_adj {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a c)) :
    (∫ s in a..b, f s) + (∫ s in b..c, f s) = ∫ s in a..c, f s :=
  intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc_right hbc)).intervalIntegrable
    (hf.mono (by rw [uIcc_of_le hbc]; exact Icc_subset_Icc_left hab)).intervalIntegrable

private lemma int_abs_le_const {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, |f s| ≤ C) : |∫ s in a..b, f s| ≤ C * (b - a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    fun s hs ↦ by rw [uIoc_of_le hab] at hs; rw [Real.norm_eq_abs]; exact hf s ⟨hs.1.le, hs.2⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

private lemma contOn_slice_t {ι : Type*} {f : ℝ → ℝ → ι → ℝ} {T t : ℝ}
    (hf : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (ht : t ∈ Icc (0 : ℝ) T) : ContinuousOn (fun z ↦ f z t) (Icc 0 1) :=
  (continuousOn_pi.mpr hf).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hz ↦ ⟨hz, ht⟩

private lemma contOn_slice_z {ι : Type*} {f : ℝ → ℝ → ι → ℝ} {T z : ℝ}
    (hf : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (hz : z ∈ Icc (0 : ℝ) 1) : ContinuousOn (fun s ↦ f z s) (Icc 0 T) :=
  (continuousOn_pi.mpr hf).comp (Continuous.prodMk_right z).continuousOn fun _ hs ↦ ⟨hz, hs⟩

private def clampIcc (a b r : ℝ) : ℝ := max a (min b r)
private lemma cont_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampIcc a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
private lemma clampIcc_eq {a b r : ℝ} (hr : r ∈ Icc a b) : clampIcc a b r = r := by
  simp only [clampIcc, min_eq_right hr.2, max_eq_right hr.1]
private lemma int_clamp_eq {a b c d : ℝ} {g : ℝ → ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ r in a..b, g (clampIcc c d r)) = ∫ r in a..b, g r :=
  int_congr_Icc hab fun _ hr ↦ congrArg g (clampIcc_eq ⟨hca.trans hr.1, hr.2.trans hbd⟩)

private lemma contOn_ite_le {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {r : α → ℝ} {c : ℝ} {f g : α → β} (hr : Continuous r)
    (hf : ContinuousOn f (s ∩ {a | r a ≤ c})) (hg : ContinuousOn g (s ∩ {a | c ≤ r a}))
    (heq : ∀ a ∈ s, r a = c → f a = g a) :
    ContinuousOn (fun a ↦ if r a ≤ c then f a else g a) s := by
  have hcl₁ : IsClosed {a | r a ≤ c} := isClosed_le hr continuous_const
  have hsub : closure {a | r a ≤ c}ᶜ ⊆ {a | c ≤ r a} :=
    closure_minimal (fun x (hx : ¬r x ≤ c) ↦ le_of_not_ge hx) (isClosed_le continuous_const hr)
  refine ContinuousOn.if ?_ (hf.mono (by rw [hcl₁.closure_eq]))
    (hg.mono (inter_subset_inter_right s hsub))
  rintro a ⟨ha, hfr⟩
  exact heq a ha (le_antisymm (by simpa [hcl₁.closure_eq] using hfr.1)
    (hsub (by simpa [closure_compl] using hfr.2)))

private lemma contOn_param_int {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → ℝ} {f : X → ℝ → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hf : ContinuousOn (fun p : X × ℝ ↦ f p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Icc (a p.1) (b p.1)})
    (hab : ∀ x ∈ s, a x ≤ b x) :
    ContinuousOn (fun x ↦ ∫ r in a x..b x, f x r) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let g : s → ℝ → ℝ := fun x r ↦ f x.1 (clampIcc (a x.1) (b x.1) r)
  have ha' := continuousOn_iff_continuous_domRestrict.mp ha
  have hb' := continuousOn_iff_continuous_domRestrict.mp hb
  have hg : Continuous g.uncurry :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_fst |>.prodMk
      ((ha'.comp continuous_fst).max ((hb'.comp continuous_fst).min continuous_snd)))
      fun ⟨⟨x, hx⟩, r⟩ ↦ ⟨hx, clampIcc_mem (hab x hx) r⟩
  refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 0) hg hb').sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 0) hg ha')).congr fun x ↦ ?_
  change (∫ r in (0 : ℝ)..b x.1, g x r) - (∫ r in (0 : ℝ)..a x.1, g x r) =
    ∫ r in a x.1..b x.1, f x.1 r
  have hgc : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  rw [show (∫ r in (0 : ℝ)..b x.1, g x r) - (∫ r in (0 : ℝ)..a x.1, g x r) =
      ∫ r in a x.1..b x.1, g x r by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]]
  exact int_clamp_eq le_rfl (hab x.1 x.2) le_rfl

private abbrev FibreLp (n₁ n₂ : ℕ) : Type := PiLp 1 (fun _ : FrBDIdx n₁ n₂ ⊕ Fin 8 ↦ ℝ)
private def packFibre {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) : FibreLp n₁ n₂ :=
  WithLp.toLp 1 (Sum.elim X w)
private def unpackX {n₁ n₂ : ℕ} (y : FibreLp n₁ n₂) : FrBDIdx n₁ n₂ → ℝ :=
  fun k ↦ (WithLp.ofLp y) (.inl k)
private def unpackW {n₁ n₂ : ℕ} (y : FibreLp n₁ n₂) : Fin 8 → ℝ :=
  fun m ↦ (WithLp.ofLp y) (.inr m)

private lemma norm_fibreLp_eq {n₁ n₂ : ℕ} (y : FibreLp n₁ n₂) :
    ‖y‖ = l1NormState (unpackX y) (unpackW y) := by
  simp [PiLp.norm_eq_of_L1, l1NormState_def, l1NormX_eq_sum, l1NormW_eq_sum, unpackX, unpackW]

/-! ### 2. Banach contraction, uniqueness, cocycle gluing, and local well-posedness -/

private lemma local_existence_uniform_step {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hF_lip : ∀ R ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormX (F X₁ w₁ z - F X₂ w₂ z) ≤ L_F * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_lip : ∀ R ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    {L_H M_H : ℝ} (hLH : 0 ≤ L_H) (hMH : 0 ≤ M_H)
    (hHL : ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (R₀ : ℝ) (hR₀ : 0 ≤ R₀) :
    ∃ δ > 0, ∀ {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ},
      ContinuousOn U (Ici 0) → (∀ t ≥ 0, l1NormW (H 0 0 (U t)) ≤ M_H) →
      ContinuousOn X₀ (Icc 0 1) → ContinuousOn w₀ (Icc 0 1) →
      ZerothOrderCompatible H w₀ (U 0) → c0NormState X₀ w₀ ≤ R₀ →
      ∃ X w, IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w δ := by
  obtain ⟨γ, hγ_pos, hLγ, _⟩ := exists_rescaledH_contraction hLH hHL
  let R0t := Real.exp γ * R₀
  have hR0t_nn : 0 ≤ R0t := by positivity
  let L_γ := L_H * Real.exp (-γ)
  have hLγ_nn : 0 ≤ L_γ := by positivity
  let ρ := 2 * (9 * R0t + 8 * M_H + 1)
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨L_ρ, hLρ_nn, hFG_lip⟩ := rescaled_lip_bounds hlam hγ_pos.le hF_lip hG_lip ρ hρ_pos.le
  have hFt_c := contOn_rescaledF γ hF_cont
  have hGt_c := contOn_rescaledG lam γ hG_cont
  have hHt_c := cont_rescaledH γ hH_cont
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn <| cont_l1X.comp_continuousOn <|
    hFt_c.comp ((continuous_const (y := (0 : FrBDIdx n₁ n₂ → ℝ))).prodMk
      ((continuous_const (y := (0 : Fin 8 → ℝ))).prodMk continuous_id)).continuousOn
      fun _ hz ↦ ⟨trivial, trivial, hz⟩
  obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn <| cont_l1W.comp_continuousOn <|
    hGt_c.comp ((continuous_const (y := (0 : FrBDIdx n₁ n₂ → ℝ))).prodMk
      ((continuous_const (y := (0 : Fin 8 → ℝ))).prodMk continuous_id)).continuousOn
      fun _ hz ↦ ⟨trivial, trivial, hz⟩
  let MFG := max 0 (max MF MG)
  have hMFG_nn : 0 ≤ MFG := le_max_left _ _
  have hF0_bd : ∀ z ∈ Icc (0 : ℝ) 1, l1NormX (rescaledF γ F 0 0 z) ≤ MFG := fun z hz ↦
    (le_abs_self _).trans ((hMF z hz).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hG0_bd : ∀ z ∈ Icc (0 : ℝ) 1, l1NormW (rescaledG lam γ Gsrc 0 0 z) ≤ MFG := fun z hz ↦
    (le_abs_self _).trans ((hMG z hz).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let δ := min (1 / (36 * (L_ρ + 1))) (1 / (9 * (MFG + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_contr : 9 * L_ρ * δ ≤ 1 / 4 := by
    have : 9 * L_ρ * (1 / (36 * (L_ρ + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    nlinarith [min_le_left (1 / (36 * (L_ρ + 1))) (1 / (9 * (MFG + 1)))]
  have hδ_ball : 9 * MFG * δ ≤ 1 := by
    have : 9 * MFG * (1 / (9 * (MFG + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    nlinarith [min_le_right (1 / (36 * (L_ρ + 1))) (1 / (9 * (MFG + 1)))]
  refine ⟨δ, hδ_pos, fun {U X₀ w₀} hU_c hU_bd hX₀_c hw₀_c hcompat hnorm₀ ↦ ?_⟩
  let w0t : ℝ → Fin 8 → ℝ := fun z ↦ expRescale γ z (w₀ z)
  have hw0t_c := contOn_expRescale γ hw₀_c
  have hR0t_bd : c0NormState X₀ w0t ≤ R0t :=
    (expRescale_c0Norm_bounds hγ_pos.le hX₀_c hw₀_c).2.trans
      (mul_le_mul_of_nonneg_left hnorm₀ (Real.exp_pos γ).le)
  have hcompat_t := (zerothOrderCompatible_rescaled_iff γ).mpr hcompat
  let Dom := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) δ
  have : CompactSpace Dom := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have : Nonempty Dom := ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, hδ_pos.le⟩⟩
  let B : Set C(Dom, FibreLp n₁ n₂) :=
    {Y | (∀ z (hz : z ∈ Icc (0 : ℝ) 1),
      Y ⟨(z, 0), hz, le_rfl, hδ_pos.le⟩ = packFibre (X₀ z) (w0t z)) ∧ ‖Y‖ ≤ ρ}
  have hB1 : IsClosed {Y : C(Dom, FibreLp n₁ n₂) | ∀ z (hz : z ∈ Icc (0 : ℝ) 1),
      Y ⟨(z, 0), hz, le_rfl, hδ_pos.le⟩ = packFibre (X₀ z) (w0t z)} := by
    rw [show {Y : C(Dom, FibreLp n₁ n₂) | ∀ z (hz : z ∈ Icc (0 : ℝ) 1),
          Y ⟨(z, 0), hz, le_rfl, hδ_pos.le⟩ = packFibre (X₀ z) (w0t z)} = ⋂ z : Icc (0 : ℝ) 1,
        {Y | Y ⟨(z.1, 0), z.2, le_rfl, hδ_pos.le⟩ = packFibre (X₀ z.1) (w0t z.1)} by ext Y; simp]
    exact isClosed_iInter fun z ↦ isClosed_eq
      (ContinuousMap.evalCLM ℝ (⟨(z.1, 0), z.2, le_rfl, hδ_pos.le⟩ : Dom)).continuous
      continuous_const
  have hB_cl : IsClosed B := hB1.inter (isClosed_le continuous_norm continuous_const)
  have : CompleteSpace C(Dom, FibreLp n₁ n₂) :=
    (ContinuousMap.isometryEquivBoundedOfCompact Dom (FibreLp n₁ n₂)).completeSpace
  have : CompleteSpace B := completeSpace_coe_iff_isComplete.mpr hB_cl.isComplete
  have hYinit_c : Continuous (fun p : Dom ↦ packFibre (X₀ p.1.1) (w0t p.1.1)) := by
    refine (PiLp.continuous_toLp 1 _).comp <| continuous_pi fun idx ↦ ?_
    cases idx with
    | inl k =>
      exact ((continuous_apply k).comp_continuousOn hX₀_c).comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2.1
    | inr m =>
      exact ((continuous_apply m).comp_continuousOn hw0t_c).comp_continuous
        (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2.1
  let Yinit : C(Dom, FibreLp n₁ n₂) := ⟨_, hYinit_c⟩
  have : Nonempty B := ⟨⟨Yinit, fun _ _ ↦ rfl, (ContinuousMap.norm_le _ hρ_pos.le).mpr fun p ↦ by
    rw [norm_fibreLp_eq]; exact (l1State_le_c0 hX₀_c hw0t_c p.2.1).trans (by linarith)⟩⟩
  let clampDom : ℝ × ℝ → Dom := fun p ↦
    ⟨(clampIcc 0 1 p.1, clampIcc 0 δ p.2), clampIcc_mem zero_le_one p.1,
      clampIcc_mem hδ_pos.le p.2⟩
  have hclamp_c : Continuous clampDom :=
    Continuous.subtype_mk (((cont_clampIcc 0 1).comp continuous_fst).prodMk
      ((cont_clampIcc 0 δ).comp continuous_snd)) _
  let extX : C(Dom, FibreLp n₁ n₂) → ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ := fun Y z t ↦
    unpackX (Y (clampDom (z, t)))
  let extW : C(Dom, FibreLp n₁ n₂) → ℝ → ℝ → Fin 8 → ℝ := fun Y z t ↦
    unpackW (Y (clampDom (z, t)))
  have hext_eq : ∀ (Y : C(Dom, FibreLp n₁ n₂)) (p : Dom),
      extX Y p.1.1 p.1.2 = unpackX (Y p) ∧ extW Y p.1.1 p.1.2 = unpackW (Y p) := fun Y p ↦ by
    have hcl : clampDom p.1 = p := by
      ext <;> simp [clampDom, clampIcc_eq p.2.1, clampIcc_eq p.2.2]
    exact ⟨by simp only [extX, hcl], by simp only [extW, hcl]⟩
  have hext_c : ∀ Y : C(Dom, FibreLp n₁ n₂),
      Continuous (fun p : ℝ × ℝ ↦ extX Y p.1 p.2) ∧
        Continuous (fun p : ℝ × ℝ ↦ extW Y p.1 p.2) := fun Y ↦ by
    have hcomp : Continuous (fun p : ℝ × ℝ ↦ WithLp.ofLp (Y (clampDom p))) :=
      (PiLp.continuous_ofLp 1 _).comp (Y.continuous.comp hclamp_c)
    exact ⟨continuous_pi fun k ↦ (continuous_apply (.inl k : FrBDIdx n₁ n₂ ⊕ Fin 8)).comp hcomp,
      continuous_pi fun m ↦ (continuous_apply (.inr m : FrBDIdx n₁ n₂ ⊕ Fin 8)).comp hcomp⟩
  let phiX : C(Dom, FibreLp n₁ n₂) → ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ := fun Y z t k ↦
    X₀ z k + ∫ s in (0 : ℝ)..t, rescaledF γ F (extX Y z s) (extW Y z s) z k
  let phiW : C(Dom, FibreLp n₁ n₂) → ℝ → ℝ → Fin 8 → ℝ := fun Y z t m ↦
    if hitM lam m z t ≤ 0 then
      w0t (charM lam m z t 0) m +
        ∫ s in (0 : ℝ)..t, rescaledG lam γ Gsrc (extX Y (charM lam m z t s) s)
          (extW Y (charM lam m z t s) s) (charM lam m z t s) m
    else
      rescaledH γ H (wPos (extW Y 1 (hitM lam m z t))) (wNeg (extW Y 0 (hitM lam m z t)))
        (U (hitM lam m z t)) m +
        ∫ s in hitM lam m z t..t, rescaledG lam γ Gsrc (extX Y (charM lam m z t s) s)
          (extW Y (charM lam m z t s) s) (charM lam m z t s) m
  have hphi_cont : ∀ Y ∈ B, ContinuousOn (fun p : ℝ × ℝ ↦
      packFibre (phiX Y p.1 p.2) (phiW Y p.1 p.2)) Dom := fun Y hYB ↦ by
    refine (PiLp.continuous_toLp 1 _).comp_continuousOn <| continuousOn_pi.mpr fun idx ↦ ?_
    cases idx with
    | inl k =>
      let fMap : (ℝ × ℝ) × ℝ → (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ := fun q ↦
        (extX Y q.1.1 q.2, extW Y q.1.1 q.2, q.1.1)
      have hfMap : Continuous fMap :=
        ((hext_c Y).1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (((hext_c Y).2.comp
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_fst.comp continuous_fst))
      exact (((continuous_apply k).comp_continuousOn hX₀_c).comp continuousOn_fst
          fun (p : ℝ × ℝ) (hp : p ∈ Dom) ↦ hp.1).add <|
        contOn_param_int continuousOn_const continuousOn_snd
          (((continuous_apply k).comp_continuousOn hFt_c).comp hfMap.continuousOn
            fun (q : (ℝ × ℝ) × ℝ) (hq : q.1 ∈ Dom ∧ q.2 ∈ Icc 0 q.1.2) ↦
              ⟨trivial, trivial, hq.1.1⟩)
          fun (p : ℝ × ℝ) (hp : p ∈ Dom) ↦ hp.2.1
    | inr m =>
      have hcm := cont_charM lam m
      have hhm := cont_hitM lam m
      have hG_map : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          (extX Y (charM lam m q.1.1 q.1.2 q.2) q.2, extW Y (charM lam m q.1.1 q.1.2 q.2) q.2,
            charM lam m q.1.1 q.1.2 q.2)) :=
        ((hext_c Y).1.comp (hcm.prodMk continuous_snd)).prodMk
          (((hext_c Y).2.comp (hcm.prodMk continuous_snd)).prodMk hcm)
      refine contOn_ite_le hhm ?_ ?_ ?_
      · exact (((continuous_apply m).comp_continuousOn hw0t_c).comp
            (hcm.comp (continuous_id.prodMk continuous_const)).continuousOn
            fun (p : ℝ × ℝ) (hp : p ∈ Dom ∩ {p | hitM lam m p.1 p.2 ≤ 0}) ↦
              charM_mem_le hlam m hp.1.1 ⟨le_rfl, hp.1.2.1⟩ hp.2).add <|
          contOn_param_int continuousOn_const continuousOn_snd
            (((continuous_apply m).comp_continuousOn hGt_c).comp hG_map.continuousOn
              fun (q : (ℝ × ℝ) × ℝ) (hq : q.1 ∈ Dom ∩ {p | hitM lam m p.1 p.2 ≤ 0} ∧
                q.2 ∈ Icc 0 q.1.2) ↦ ⟨trivial, trivial, charM_mem_le hlam m hq.1.1.1 hq.2 hq.1.2⟩)
            fun (p : ℝ × ℝ) (hp : p ∈ Dom ∩ {p | hitM lam m p.1 p.2 ≤ 0}) ↦ hp.1.2.1
      · have hw1 : Continuous (fun p : ℝ × ℝ ↦ wPos (extW Y 1 (hitM lam m p.1 p.2))) :=
          continuous_pi fun j ↦
            ((continuous_apply (⟨j.1, by omega⟩ : Fin 8)).comp
              ((hext_c Y).2.comp ((continuous_const (y := (1 : ℝ))).prodMk hhm)))
        have hw0 : Continuous (fun p : ℝ × ℝ ↦ wNeg (extW Y 0 (hitM lam m p.1 p.2))) :=
          continuous_pi fun j ↦
            ((continuous_apply (⟨j.1 + 4, by omega⟩ : Fin 8)).comp
              ((hext_c Y).2.comp ((continuous_const (y := (0 : ℝ))).prodMk hhm)))
        exact (((continuous_apply m).comp hHt_c).comp_continuousOn
          (hw1.continuousOn.prodMk (hw0.continuousOn.prodMk
            (hU_c.comp hhm.continuousOn
              fun (p : ℝ × ℝ) (hp : p ∈ Dom ∩ {p | 0 ≤ hitM lam m p.1 p.2}) ↦ hp.2)))).add <|
          contOn_param_int hhm.continuousOn continuousOn_snd
            (((continuous_apply m).comp_continuousOn hGt_c).comp hG_map.continuousOn
              fun (q : (ℝ × ℝ) × ℝ) (hq : q.1 ∈ Dom ∩ {p | 0 ≤ hitM lam m p.1 p.2} ∧
                q.2 ∈ Icc (hitM lam m q.1.1 q.1.2) q.1.2) ↦
                ⟨trivial, trivial, charM_mem_ge hlam m hq.1.1.1 hq.2⟩)
            fun (p : ℝ × ℝ) (hp : p ∈ Dom ∩ {p | 0 ≤ hitM lam m p.1 p.2}) ↦
              hitM_le hlam m hp.1.1 _
      · intro p _ hzero
        have h10 : extW Y 1 0 = w0t 1 := by
          rw [(hext_eq Y ⟨(1, 0), ⟨zero_le_one, le_rfl⟩, le_rfl, hδ_pos.le⟩).2,
            hYB.1 1 ⟨zero_le_one, le_rfl⟩]; rfl
        have h00 : extW Y 0 0 = w0t 0 := by
          rw [(hext_eq Y ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, hδ_pos.le⟩).2,
            hYB.1 0 ⟨le_rfl, zero_le_one⟩]; rfl
        rw [hzero, h10, h00]; congr 1
        rw [charM_of_hitM_eq_zero hlam m hzero]; split_ifs with hm
        · simpa only [wPos_eq] using hcompat_t.1 ⟨m.1, hm⟩
        · have heq : (⟨m.1 - 4 + 4, by omega⟩ : Fin 8) = m := by ext; simp; omega
          simpa only [wNeg_eq, heq] using hcompat_t.2 ⟨m.1 - 4, by omega⟩
  have hY_pt : ∀ (Y : C(Dom, FibreLp n₁ n₂)), ‖Y‖ ≤ ρ →
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) δ, l1NormState (extX Y z t) (extW Y z t) ≤ ρ :=
    fun Y hY z hz t ht ↦ by
      obtain ⟨hx, hw⟩ := hext_eq Y ⟨(z, t), hz, ht⟩
      rw [hx, hw, ← norm_fibreLp_eq]; exact (Y.norm_coe_le_norm _).trans hY
  have hY_diff : ∀ (Y₁ Y₂ : C(Dom, FibreLp n₁ n₂)) z, z ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) δ,
      l1NormState (extX Y₁ z t - extX Y₂ z t) (extW Y₁ z t - extW Y₂ z t) ≤ dist Y₁ Y₂ :=
    fun Y₁ Y₂ z hz t ht ↦ by
      obtain ⟨hx₁, hw₁⟩ := hext_eq Y₁ ⟨(z, t), hz, ht⟩
      obtain ⟨hx₂, hw₂⟩ := hext_eq Y₂ ⟨(z, t), hz, ht⟩
      rw [hx₁, hx₂, hw₁, hw₂, show l1NormState (unpackX (Y₁ ⟨(z, t), hz, ht⟩) -
          unpackX (Y₂ ⟨(z, t), hz, ht⟩)) (unpackW (Y₁ ⟨(z, t), hz, ht⟩) -
          unpackW (Y₂ ⟨(z, t), hz, ht⟩)) = ‖Y₁ ⟨(z, t), hz, ht⟩ - Y₂ ⟨(z, t), hz, ht⟩‖ by
        rw [norm_fibreLp_eq]; rfl, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
  have hphi_lip : ∀ (Y₁ Y₂ : C(Dom, FibreLp n₁ n₂)), ‖Y₁‖ ≤ ρ → ‖Y₂‖ ≤ ρ → ∀ p : Dom,
      ‖packFibre (phiX Y₁ p.1.1 p.1.2) (phiW Y₁ p.1.1 p.1.2) -
        packFibre (phiX Y₂ p.1.1 p.1.2) (phiW Y₂ p.1.1 p.1.2)‖ ≤ (1 / 2 : ℝ) * dist Y₁ Y₂ := by
    intro Y₁ Y₂ h1ρ h2ρ p; have hz := p.2.1; have ht := p.2.2; rw [norm_fibreLp_eq]
    change l1NormX (phiX Y₁ p.1.1 p.1.2 - phiX Y₂ p.1.1 p.1.2) +
      l1NormW (phiW Y₁ p.1.1 p.1.2 - phiW Y₂ p.1.1 p.1.2) ≤ _
    have hF_ic : ∀ (Y : C(Dom, FibreLp n₁ n₂)) (k : FrBDIdx n₁ n₂), ContinuousOn (fun s ↦
        rescaledF γ F (extX Y p.1.1 s) (extW Y p.1.1 s) p.1.1 k) (Icc 0 p.1.2) := fun Y k ↦
      ((continuous_apply k).comp_continuousOn hFt_c).comp
        ((((hext_c Y).1.comp (continuous_const.prodMk continuous_id)).prodMk
          (((hext_c Y).2.comp (continuous_const.prodMk continuous_id)).prodMk
            continuous_const)).continuousOn) fun _ _ ↦ ⟨trivial, trivial, hz⟩
    have hX_diff :
        l1NormX (phiX Y₁ p.1.1 p.1.2 - phiX Y₂ p.1.1 p.1.2) ≤ L_ρ * δ * dist Y₁ Y₂ := by
      have heq : phiX Y₁ p.1.1 p.1.2 - phiX Y₂ p.1.1 p.1.2 = fun k ↦ ∫ s in (0 : ℝ)..p.1.2,
          (rescaledF γ F (extX Y₁ p.1.1 s) (extW Y₁ p.1.1 s) p.1.1 -
            rescaledF γ F (extX Y₂ p.1.1 s) (extW Y₂ p.1.1 s) p.1.1) k := funext fun k ↦ by
        simp only [Pi.sub_apply, phiX, add_sub_add_left_eq_sub]
        exact int_sub_eq ht.1 (hF_ic Y₁ k) (hF_ic Y₂ k)
      rw [heq]
      have h1 := l1X_int_le ht.1 fun k ↦ (hF_ic Y₁ k).sub (hF_ic Y₂ k)
      have h2 := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((cont_l1X.comp_continuousOn ((continuousOn_pi.mpr (hF_ic Y₁)).sub
          (continuousOn_pi.mpr (hF_ic Y₂)))).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
        (intervalIntegrable_const (c := L_ρ * dist Y₁ Y₂)) fun s hs ↦ ((hFG_lip p.1.1 hz _ _ _ _
          (hY_pt Y₁ h1ρ p.1.1 hz s ⟨hs.1, hs.2.trans ht.2⟩)
          (hY_pt Y₂ h2ρ p.1.1 hz s ⟨hs.1, hs.2.trans ht.2⟩)).1).trans
          (mul_le_mul_of_nonneg_left (hY_diff Y₁ Y₂ p.1.1 hz s ⟨hs.1, hs.2.trans ht.2⟩) hLρ_nn)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
      exact h1.trans (h2.trans
        ((mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hLρ_nn dist_nonneg)).trans_eq (by ring)))
    have hG_diff : ∀ (m : Fin 8) (a : ℝ), 0 ≤ a → a ≤ p.1.2 →
        (∀ s ∈ Icc a p.1.2, charM lam m p.1.1 p.1.2 s ∈ Icc (0 : ℝ) 1) →
        |(∫ s in a..p.1.2, rescaledG lam γ Gsrc (extX Y₁ (charM lam m p.1.1 p.1.2 s) s)
            (extW Y₁ (charM lam m p.1.1 p.1.2 s) s) (charM lam m p.1.1 p.1.2 s) m) -
          (∫ s in a..p.1.2, rescaledG lam γ Gsrc (extX Y₂ (charM lam m p.1.1 p.1.2 s) s)
            (extW Y₂ (charM lam m p.1.1 p.1.2 s) s) (charM lam m p.1.1 p.1.2 s) m)| ≤
          L_ρ * δ * dist Y₁ Y₂ := fun m a ha hap hchm ↦ by
      have hc : ∀ Y : C(Dom, FibreLp n₁ n₂), ContinuousOn (fun s ↦ rescaledG lam γ Gsrc
          (extX Y (charM lam m p.1.1 p.1.2 s) s) (extW Y (charM lam m p.1.1 p.1.2 s) s)
          (charM lam m p.1.1 p.1.2 s) m) (Icc a p.1.2) := fun Y ↦
        cont_along hGt_c (fun k ↦ ((continuous_apply k).comp (hext_c Y).1).continuousOn)
          (fun j ↦ ((continuous_apply j).comp (hext_c Y).2).continuousOn)
          ((cont_charM lam m).comp ((continuous_const (y := p.1)).prodMk continuous_id))
          (fun s hs ↦ ⟨hchm s hs, ha.trans hs.1, hs.2.trans ht.2⟩) m
      rw [int_sub_eq hap (hc Y₁) (hc Y₂)]
      exact (int_abs_le_const hap fun s hs ↦
        (abs_le_l1W _ m).trans (((hFG_lip _ (hchm s hs) _ _ _ _
          (hY_pt Y₁ h1ρ _ (hchm s hs) s ⟨ha.trans hs.1, hs.2.trans ht.2⟩)
          (hY_pt Y₂ h2ρ _ (hchm s hs) s ⟨ha.trans hs.1, hs.2.trans ht.2⟩)).2).trans
          (mul_le_mul_of_nonneg_left
            (hY_diff Y₁ Y₂ _ (hchm s hs) s ⟨ha.trans hs.1, hs.2.trans ht.2⟩) hLρ_nn))).trans
        (by nlinarith [ha, ht.2, mul_nonneg hLρ_nn (dist_nonneg (x := Y₁) (y := Y₂))])
    have hW_sum : l1NormW (phiW Y₁ p.1.1 p.1.2 - phiW Y₂ p.1.1 p.1.2) ≤
        8 * ((2 * L_γ + L_ρ * δ) * dist Y₁ Y₂) := l1NormW_le_eight_mul fun m ↦ by
      simp only [Pi.sub_apply, phiW]; split_ifs with hτ
      · rw [add_sub_add_left_eq_sub]
        have hi := hG_diff m 0 le_rfl ht.1 fun s hs ↦ charM_mem_le hlam m hz hs hτ
        nlinarith [hLγ_nn, dist_nonneg (x := Y₁) (y := Y₂)]
      · push Not at hτ; have ht₀ := hitM_le hlam m hz p.1.2
        have hwd : ∀ x ∈ Icc (0 : ℝ) 1,
            l1NormW (extW Y₁ x (hitM lam m p.1.1 p.1.2) - extW Y₂ x (hitM lam m p.1.1 p.1.2)) ≤
              dist Y₁ Y₂ := fun x hx ↦
          (l1W_le_S _ _).trans (hY_diff Y₁ Y₂ x hx _ ⟨hτ.le, ht₀.trans ht.2⟩)
        have hb := (abs_le_l1W _ m).trans (rescaledH_diff_le γ hLH hHL
          (hwd 1 ⟨zero_le_one, le_rfl⟩) (hwd 0 ⟨le_rfl, zero_le_one⟩)
          (U (hitM lam m p.1.1 p.1.2)))
        have hi := hG_diff m _ hτ.le ht₀ fun s hs ↦ charM_mem_ge hlam m hz hs
        simp only [Pi.sub_apply] at hb; change _ ≤ 2 * L_γ * dist Y₁ Y₂ at hb
        exact (abs_add_sub_add_le _ _ _ _).trans (by linarith)
    have : L_γ ≤ 1 / 64 := hLγ; nlinarith [hδ_contr, dist_nonneg (x := Y₁) (y := Y₂)]
  have hphi_zero : ∀ p : Dom,
      ‖packFibre (phiX 0 p.1.1 p.1.2) (phiW 0 p.1.1 p.1.2)‖ ≤ 9 * R0t + 8 * M_H + 1 := by
    intro p; have hz := p.2.1; have ht := p.2.2; rw [norm_fibreLp_eq]
    change l1NormX (phiX 0 p.1.1 p.1.2) + l1NormW (phiW 0 p.1.1 p.1.2) ≤ _
    have he0 : ∀ z s, extX 0 z s = 0 ∧ extW 0 z s = 0 := fun _ _ ↦ ⟨rfl, rfl⟩
    have hX0 : l1NormX (phiX 0 p.1.1 p.1.2) ≤ R0t + MFG * δ := by
      have htri := l1X_add_le (X₀ p.1.1) (fun k ↦ p.1.2 * rescaledF γ F 0 0 p.1.1 k)
      rw [show phiX 0 p.1.1 p.1.2 = X₀ p.1.1 + fun k ↦ p.1.2 * rescaledF γ F 0 0 p.1.1 k by
        ext k; simp [phiX, he0, smul_eq_mul]]
      have h1 : l1NormX (X₀ p.1.1) ≤ R0t := (l1X_le_S _ _).trans
        ((l1State_le_c0 hX₀_c hw0t_c hz).trans hR0t_bd)
      have h2 : l1NormX (fun k ↦ p.1.2 * rescaledF γ F 0 0 p.1.1 k) =
          p.1.2 * l1NormX (rescaledF γ F 0 0 p.1.1) := by
        rw [l1NormX_eq_sum, l1NormX_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [hF0_bd p.1.1 hz, ht.2, l1X_nn (rescaledF γ F 0 0 p.1.1)]
    have hWs : l1NormW (phiW 0 p.1.1 p.1.2) ≤ 8 * (R0t + M_H + MFG * δ) :=
      l1NormW_le_eight_mul fun m ↦ by
        simp only [phiW, he0]; split_ifs with hτ
        · have h0 : |w0t (charM lam m p.1.1 p.1.2 0) m| ≤ R0t := (abs_le_l1W _ m).trans <|
            (l1W_le_S (X₀ _) _).trans ((l1State_le_c0 hX₀_c hw0t_c
              (charM_mem_le hlam m hz ⟨le_rfl, ht.1⟩ hτ)).trans hR0t_bd)
          have hi := int_abs_le_const (C := MFG) ht.1 fun s hs ↦
            (abs_le_l1W _ m).trans (hG0_bd _ (charM_mem_le hlam m hz hs hτ))
          exact (abs_add_le _ _).trans (by nlinarith [ht.2])
        · push Not at hτ; have ht₀ := hitM_le hlam m hz p.1.2
          have h0 : |rescaledH γ H (wPos 0) (wNeg 0) (U (hitM lam m p.1.1 p.1.2)) m| ≤ M_H :=
            (abs_le_l1W _ m).trans (by simpa only [rescaledH_zero] using hU_bd _ hτ.le)
          have hi := int_abs_le_const (C := MFG) ht₀ fun s hs ↦
            (abs_le_l1W _ m).trans (hG0_bd _ (charM_mem_ge hlam m hz hs))
          exact (abs_add_le _ _).trans (by nlinarith [ht.2])
    linarith [hδ_ball]
  let Φ : B → B := fun Y ↦
    ⟨⟨fun p ↦ packFibre (phiX Y.1 p.1.1 p.1.2) (phiW Y.1 p.1.1 p.1.2),
      continuousOn_iff_continuous_domRestrict.mp (hphi_cont Y.1 Y.2)⟩,
      fun z hz ↦ by
        apply WithLp.ofLp_injective; ext idx; cases idx with
        | inl k => simp [packFibre, phiX]
        | inr m => simp [packFibre, phiW, hitM_le hlam m hz 0, charM_self],
      (ContinuousMap.norm_le _ hρ_pos.le).mpr fun p ↦ by
        have h1 := hphi_lip Y.1 0 Y.2.2 (by simp [hρ_pos.le]) p; rw [dist_zero_right] at h1
        have htri := norm_add_le (packFibre (phiX Y.1 p.1.1 p.1.2) (phiW Y.1 p.1.1 p.1.2) -
            packFibre (phiX 0 p.1.1 p.1.2) (phiW 0 p.1.1 p.1.2))
          (packFibre (phiX 0 p.1.1 p.1.2) (phiW 0 p.1.1 p.1.2))
        rw [sub_add_cancel] at htri
        change ‖packFibre (phiX Y.1 p.1.1 p.1.2) (phiW Y.1 p.1.1 p.1.2)‖ ≤ ρ
        linarith [hphi_zero p, Y.2.2]⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) Φ :=
    ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ by
        change dist (Φ Y₁).1 (Φ Y₂).1 ≤ (1 / 2 : ℝ) * dist Y₁.1 Y₂.1
        rw [ContinuousMap.dist_le (by positivity)]; intro p; rw [dist_eq_norm]
        exact hphi_lip Y₁.1 Y₂.1 Y₁.2.2 Y₂.2.2 p⟩
  let Ystar := hcontr.fixedPoint Φ
  have hfix : Φ Ystar = Ystar := hcontr.fixedPoint_isFixedPt
  refine ⟨extX Ystar.1, fun z t ↦ expUnscale γ z (extW Ystar.1 z t),
    isGeneralisedSolutionOn_of_rescaled hlam γ hG_cont <| isGeneralisedSolutionOn_of_coord
      (fun k ↦ ((continuous_apply k).comp (hext_c Ystar.1).1).continuousOn)
      (fun m ↦ ((continuous_apply m).comp (hext_c Ystar.1).2).continuousOn)
      (fun z hz t ht k ↦ by
        have h1 := congrArg (fun Y : B ↦ unpackX (Y.1 ⟨(z, t), hz, ht⟩) k) hfix.symm
        rwa [← (hext_eq Ystar.1 ⟨(z, t), hz, ht⟩).1] at h1)
      (fun z hz t ht m ↦ by
        have h1 := congrArg (fun Y : B ↦ unpackW (Y.1 ⟨(z, t), hz, ht⟩) m) hfix.symm
        rwa [← (hext_eq Ystar.1 ⟨(z, t), hz, ht⟩).2] at h1)⟩

/-- Pointwise uniqueness of generalised solutions on any compact horizon `[0, T]` (`T ≥ 0`). -/
theorem isGeneralisedSolutionOn_unique {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hF_lip : ∀ R ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormX (F X₁ w₁ z - F X₂ w₂ z) ≤ L_F * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_lip : ∀ R ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X₁ X₂ : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w₁ w₂ : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsol₁ : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X₁ w₁ T)
    (hsol₂ : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X₂ w₂ T) :
    ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X₁ z t = X₂ z t ∧ w₁ z t = w₂ z t := by
  obtain ⟨L_H, hLH, hHL⟩ := hH_lip
  obtain ⟨γ, hγ_pos, hLγ, _⟩ := exists_rescaledH_contraction hLH hHL
  let w1t := fun z t ↦ expRescale γ z (w₁ z t)
  let w2t := fun z t ↦ expRescale γ z (w₂ z t)
  have hs₁ := isGeneralisedSolutionOn_rescaled hlam γ hG_cont hsol₁
  have hs₂ := isGeneralisedSolutionOn_rescaled hlam γ hG_cont hsol₂
  let rect := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T
  have hrc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hrc.exists_bound_of_continuousOn <|
    (cont_l1X.comp_continuousOn (continuousOn_pi.mpr hs₁.cont_X)).add
      (cont_l1W.comp_continuousOn (continuousOn_pi.mpr hs₁.cont_w))
  obtain ⟨B₂, hB₂⟩ := hrc.exists_bound_of_continuousOn <|
    (cont_l1X.comp_continuousOn (continuousOn_pi.mpr hs₂.cont_X)).add
      (cont_l1W.comp_continuousOn (continuousOn_pi.mpr hs₂.cont_w))
  let ρ := max 0 (max B₁ B₂)
  have hb₁ : ∀ p ∈ rect, l1NormState (X₁ p.1 p.2) (w1t p.1 p.2) ≤ ρ := fun p hp ↦
    (le_abs_self _).trans ((hB₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hb₂ : ∀ p ∈ rect, l1NormState (X₂ p.1 p.2) (w2t p.1 p.2) ≤ ρ := fun p hp ↦
    (le_abs_self _).trans ((hB₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨L_ρ, hLρ_nn, hFG⟩ :=
    rescaled_lip_bounds hlam hγ_pos.le hF_lip hG_lip ρ (le_max_left _ _)
  let η : ℝ := 1 / (36 * (L_ρ + 1))
  have hη_pos : 0 < η := by positivity
  have hLρη : 9 * L_ρ * η ≤ 1 / 4 := by
    rw [show η = 1 / (36 * (L_ρ + 1)) from rfl, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hFt_c := contOn_rescaledF γ hF_cont
  have hGt_c := contOn_rescaledG lam γ hG_cont
  have hstep : ∀ k : ℕ, ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (min T (k * η)),
      X₁ z t = X₂ z t ∧ w1t z t = w2t z t := by
    intro k; induction k with
    | zero =>
      intro z hz t ht; have ht0 : t = 0 := le_antisymm (ht.2.trans (by simp [hT])) ht.1; subst ht0
      dsimp only [w1t, w2t]
      rw [(hs₁.init_eq hlam hT hz).1, (hs₂.init_eq hlam hT hz).1,
        (hs₁.init_eq hlam hT hz).2, (hs₂.init_eq hlam hT hz).2]; exact ⟨rfl, rfl⟩
    | succ k ih =>
      let Tk := min T (k * η)
      let Tk1 := min T ((k + 1 : ℕ) * η)
      have hTk_nn : 0 ≤ Tk := le_min hT (by positivity)
      have hTk1_nn : 0 ≤ Tk1 := le_min hT (by positivity)
      have hTk1_T : Tk1 ≤ T := min_le_left _ _
      let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Tk1
      let df : ℝ × ℝ → ℝ := fun p ↦
        l1NormState (X₁ p.1 p.2 - X₂ p.1 p.2) (w1t p.1 p.2 - w2t p.1 p.2)
      have hsub : S ⊆ rect := prod_mono Subset.rfl (Icc_subset_Icc_right hTk1_T)
      have hdf_c : ContinuousOn df S :=
        (cont_l1X.comp_continuousOn
          (((continuousOn_pi.mpr hs₁.cont_X).sub (continuousOn_pi.mpr hs₂.cont_X)).mono hsub)).add
        (cont_l1W.comp_continuousOn
          (((continuousOn_pi.mpr hs₁.cont_w).sub (continuousOn_pi.mpr hs₂.cont_w)).mono hsub))
      have hbdd : BddAbove (df '' S) :=
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hdf_c).bddAbove
      let M := sSup (df '' S)
      have hM_le : ∀ p ∈ S, df p ≤ M := fun p hp ↦ le_csSup hbdd (mem_image_of_mem _ hp)
      have hM_nn : 0 ≤ M :=
        (l1S_nn _ _).trans (hM_le (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, hTk1_nn⟩)
      have hM_contr : M ≤ (3 / 4) * M := by
        refine csSup_le (Nonempty.image _ ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, hTk1_nn⟩) ?_
        rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
        by_cases htle : t ≤ Tk
        · obtain ⟨hx, hw⟩ := ih z hz t ⟨ht.1, htle⟩
          simp only [df, hx, hw, sub_self, l1NormState_def, l1NormX_eq_sum, l1NormW_eq_sum,
            Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero]; positivity
        · push Not at htle; have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans hTk1_T⟩
          have hTk_e : Tk = k * η := by
            rcases min_cases T ((k : ℝ) * η) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd (lt_of_lt_of_le (show T < t by rwa [← h]) htT.2) (lt_irrefl T)
            · exact h
          have htsub : t - Tk ≤ η := by
            have : t ≤ (k + 1 : ℕ) * η := ht.2.trans (min_le_right _ _)
            push_cast at this; linarith
          have hX_c : ∀ j, ContinuousOn (fun s ↦ rescaledF γ F (X₁ z s) (w1t z s) z j) (Icc 0 t) ∧
              ContinuousOn (fun s ↦ rescaledF γ F (X₂ z s) (w2t z s) z j) (Icc 0 t) := fun j ↦
            ⟨((continuous_apply j).comp_continuousOn hFt_c).comp
                (((contOn_slice_z hs₁.cont_X hz).prodMk
                  ((contOn_slice_z (f := w1t) hs₁.cont_w hz).prodMk continuousOn_const)).mono
                (Icc_subset_Icc_right htT.2)) fun _ _ ↦ ⟨trivial, trivial, hz⟩,
              ((continuous_apply j).comp_continuousOn hFt_c).comp
                (((contOn_slice_z hs₂.cont_X hz).prodMk
                  ((contOn_slice_z (f := w2t) hs₂.cont_w hz).prodMk continuousOn_const)).mono
                (Icc_subset_Icc_right htT.2)) fun _ _ ↦ ⟨trivial, trivial, hz⟩⟩
          have hX_bd : l1NormX (X₁ z t - X₂ z t) ≤ L_ρ * η * M := by
            have hstepX : X₁ z t - X₂ z t = fun j ↦ ∫ s in Tk..t,
                (rescaledF γ F (X₁ z s) (w1t z s) z - rescaledF γ F (X₂ z s) (w2t z s) z) j := by
              ext j
              rw [Pi.sub_apply, hs₁.ode_eq z hz t htT j, hs₂.ode_eq z hz t htT j,
                add_sub_add_left_eq_sub, int_sub_eq ht.1 (hX_c j).1 (hX_c j).2]
              have hφc : ContinuousOn (fun s ↦ rescaledF γ F (X₁ z s) (w1t z s) z j -
                  rescaledF γ F (X₂ z s) (w2t z s) z j) (Icc 0 t) := (hX_c j).1.sub (hX_c j).2
              rw [← int_split_adj hTk_nn htle.le hφc,
                int_congr_Icc hTk_nn (g := fun _ ↦ 0) fun s hs ↦ by
                  obtain ⟨hx, hw⟩ := ih z hz s hs; rw [hx, hw, sub_self]]
              simp
            rw [hstepX]
            have h1 := l1X_int_le htle.le
              (f := fun s ↦
                rescaledF γ F (X₁ z s) (w1t z s) z - rescaledF γ F (X₂ z s) (w2t z s) z)
              fun j ↦ ((hX_c j).1.sub (hX_c j).2).mono (Icc_subset_Icc_left hTk_nn)
            have h2 := intervalIntegral.integral_mono_on (μ := volume) htle.le
              ((cont_l1X.comp_continuousOn ((continuousOn_pi.mpr fun j ↦ (hX_c j).1).sub
                (continuousOn_pi.mpr fun j ↦ (hX_c j).2))).mono
                (by rw [uIcc_of_le htle.le]; exact Icc_subset_Icc_left hTk_nn)).intervalIntegrable
              (intervalIntegrable_const (c := L_ρ * M)) fun s hs ↦
                ((hFG z hz _ _ _ _ (hb₁ (z, s) ⟨hz, hTk_nn.trans hs.1, hs.2.trans htT.2⟩)
                  (hb₂ (z, s) ⟨hz, hTk_nn.trans hs.1, hs.2.trans htT.2⟩)).1).trans
                  (mul_le_mul_of_nonneg_left
                    (hM_le (z, s) ⟨hz, hTk_nn.trans hs.1, hs.2.trans ht.2⟩) hLρ_nn)
            simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
            exact h1.trans (h2.trans (by nlinarith [mul_nonneg hLρ_nn hM_nn]))
          have hw_comp : ∀ (m : Fin 8) (a : ℝ), 0 ≤ a → a ≤ t →
              (∀ s ∈ Icc a t, charM lam m z t s ∈ Icc (0 : ℝ) 1) →
              |(∫ s in a..t, rescaledG lam γ Gsrc (X₁ (charM lam m z t s) s)
                  (w1t (charM lam m z t s) s) (charM lam m z t s) m) -
                (∫ s in a..t, rescaledG lam γ Gsrc (X₂ (charM lam m z t s) s)
                  (w2t (charM lam m z t s) s) (charM lam m z t s) m)| ≤ L_ρ * η * M :=
            fun m a ha hat hchm ↦ by
              have hch : Continuous (fun s ↦ charM lam m z t s) :=
                (cont_charM lam m).comp ((continuous_const (y := (z, t))).prodMk continuous_id)
              have hmem : ∀ s ∈ Icc a t, (charM lam m z t s, s) ∈ S := fun s hs ↦
                ⟨hchm s hs, ha.trans hs.1, hs.2.trans ht.2⟩
              have hc1 := cont_along hGt_c hs₁.cont_X (w := w1t) hs₁.cont_w hch
                (fun s hs ↦ hsub (hmem s hs)) m
              have hc2 := cont_along hGt_c hs₂.cont_X (w := w2t) hs₂.cont_w hch
                (fun s hs ↦ hsub (hmem s hs)) m
              have hφc : ContinuousOn (fun s ↦
                  rescaledG lam γ Gsrc (X₁ (charM lam m z t s) s)
                    (w1t (charM lam m z t s) s) (charM lam m z t s) m -
                  rescaledG lam γ Gsrc (X₂ (charM lam m z t s) s)
                    (w2t (charM lam m z t s) s) (charM lam m z t s) m) (Icc a t) := hc1.sub hc2
              rw [int_sub_eq hat hc1 hc2]
              let b := max a Tk
              have hab : a ≤ b := le_max_left _ _
              have hbt : b ≤ t := max_le hat htle.le
              rw [← int_split_adj hab hbt hφc]
              have hz0 : ∫ s in a..b, (rescaledG lam γ Gsrc (X₁ (charM lam m z t s) s)
                  (w1t (charM lam m z t s) s) (charM lam m z t s) m -
                  rescaledG lam γ Gsrc (X₂ (charM lam m z t s) s)
                  (w2t (charM lam m z t s) s) (charM lam m z t s) m) = 0 := by
                by_cases haTk : a ≤ Tk
                · rw [int_congr_Icc hab (g := fun _ ↦ 0) fun s hs ↦ by
                    obtain ⟨hx, hw⟩ := ih _ (hchm s ⟨hs.1, hs.2.trans hbt⟩) s
                      ⟨ha.trans hs.1, hs.2.trans (max_le haTk le_rfl)⟩
                    rw [hx, hw, sub_self]]; simp
                · rw [show b = a from max_eq_left (le_of_not_ge haTk),
                    intervalIntegral.integral_same]
              rw [hz0, zero_add]
              exact (int_abs_le_const (C := L_ρ * M) hbt fun s hs ↦ by
                have hsm : s ∈ Icc a t := ⟨hab.trans hs.1, hs.2⟩
                exact (abs_le_l1W _ m).trans (((hFG _ (hchm s hsm) _ _ _ _
                  (hb₁ _ (hsub (hmem s hsm))) (hb₂ _ (hsub (hmem s hsm)))).2).trans
                  (mul_le_mul_of_nonneg_left (hM_le _ (hmem s hsm)) hLρ_nn))).trans
                (by nlinarith [le_max_right a Tk, mul_nonneg hLρ_nn hM_nn])
          have hw_bd : l1NormW (w1t z t - w2t z t) ≤
              8 * ((2 * (L_H * Real.exp (-γ)) + L_ρ * η) * M) := l1NormW_le_eight_mul fun m ↦ by
            have hp1 : w1t z t m = _ := hs₁.pde_coord_eq hz htT m
            have hp2 : w2t z t m = _ := hs₂.pde_coord_eq hz htT m
            rw [Pi.sub_apply, hp1, hp2]; split_ifs with hτ
            · rw [add_sub_add_left_eq_sub]
              have hi := hw_comp m 0 le_rfl ht.1 fun s hs ↦ charM_mem_le hlam m hz hs hτ
              exact hi.trans (by nlinarith [mul_nonneg hLH (Real.exp_pos (-γ)).le, hM_nn])
            · push Not at hτ; have ht₀ := hitM_le hlam m hz t
              have hwd : ∀ x ∈ Icc (0 : ℝ) 1,
                  l1NormW (w1t x (hitM lam m z t) - w2t x (hitM lam m z t)) ≤ M := fun x hx ↦
                (l1W_le_S _ _).trans (hM_le (x, hitM lam m z t) ⟨hx, hτ.le, ht₀.trans ht.2⟩)
              have hb := (abs_le_l1W _ m).trans (rescaledH_diff_le γ hLH hHL
                (hwd 1 ⟨zero_le_one, le_rfl⟩) (hwd 0 ⟨le_rfl, zero_le_one⟩)
                (U (hitM lam m z t)))
              have hi := hw_comp m _ hτ.le ht₀ fun s hs ↦ charM_mem_ge hlam m hz hs
              simp only [Pi.sub_apply] at hb
              exact (abs_add_sub_add_le _ _ _ _).trans (by linarith)
          change l1NormX (X₁ z t - X₂ z t) + l1NormW (w1t z t - w2t z t) ≤ _
          nlinarith [hLγ, hLρη, hM_nn]
      have hM0 : M = 0 := by linarith
      intro z hz t ht
      have hX0 : l1NormX (X₁ z t - X₂ z t) ≤ 0 :=
        (l1X_le_S _ _).trans ((hM_le (z, t) ⟨hz, ht⟩).trans hM0.le)
      have hW0 : l1NormW (w1t z t - w2t z t) ≤ 0 :=
        (l1W_le_S _ _).trans ((hM_le (z, t) ⟨hz, ht⟩).trans hM0.le)
      refine ⟨funext fun j ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((abs_le_l1X _ j).trans hX0) (abs_nonneg _))),
        funext fun m ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((abs_le_l1W _ m).trans hW0) (abs_nonneg _)))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T / η)
  have hTN : min T (N * η) = T := min_eq_left (le_of_lt ((div_lt_iff₀ hη_pos).mp hN))
  intro z hz t ht
  obtain ⟨hx, hw⟩ := hstep N z hz t (by rwa [hTN])
  exact ⟨hx, by simpa only [w1t, w2t, expUnscale_expRescale] using congrArg (expUnscale γ z) hw⟩

/-- Cocycle gluing of generalised solutions: concatenating a solution on `[0, T₁]` with a shifted
solution on `[0, η]` (`η ≥ 0`) starting from `(X₁(·, T₁), w₁(·, T₁))` yields a generalised
solution on `[0, T₁ + η]`. -/
theorem IsGeneralisedSolutionOn.glue {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X₁ X₂ : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w₁ w₂ : ℝ → ℝ → Fin 8 → ℝ} {T₁ η : ℝ}
    (hT₁ : 0 ≤ T₁) (hη : 0 ≤ η)
    (hsol₁ : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X₁ w₁ T₁)
    (hsol₂ : IsGeneralisedSolutionOn lam F Gsrc H (fun t ↦ U (T₁ + t))
      (fun z ↦ X₁ z T₁) (fun z ↦ w₁ z T₁) X₂ w₂ η) :
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀
      (fun z t ↦ if t ≤ T₁ then X₁ z t else X₂ z (t - T₁))
      (fun z t ↦ if t ≤ T₁ then w₁ z t else w₂ z (t - T₁)) (T₁ + η) := by
  let Xg := fun z t ↦ if t ≤ T₁ then X₁ z t else X₂ z (t - T₁)
  let wg := fun z t ↦ if t ≤ T₁ then w₁ z t else w₂ z (t - T₁)
  let shMap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - T₁)
  have hshMap : Continuous shMap := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hX_cont : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ Xg p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 (T₁ + η)) :=
    fun k ↦ by
      rw [show (fun p : ℝ × ℝ ↦ Xg p.1 p.2 k) = fun p ↦ if p.2 ≤ T₁ then X₁ p.1 p.2 k else
          X₂ p.1 (p.2 - T₁) k from funext fun p ↦ by simp only [Xg]; split_ifs <;> rfl]
      exact contOn_ite_le continuous_snd
        ((hsol₁.cont_X k).mono fun p hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2⟩)
        ((hsol₂.cont_X k).comp hshMap.continuousOn
          fun p hp ↦ ⟨hp.1.1, sub_nonneg.mpr hp.2, sub_le_iff_le_add'.mpr hp.1.2.2⟩)
        fun p hp heq ↦ by rw [heq, sub_self, (hsol₂.init_eq hlam hη hp.1).1]
  have hw_cont : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ wg p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 (T₁ + η)) :=
    fun m ↦ by
      rw [show (fun p : ℝ × ℝ ↦ wg p.1 p.2 m) = fun p ↦ if p.2 ≤ T₁ then w₁ p.1 p.2 m else
          w₂ p.1 (p.2 - T₁) m from funext fun p ↦ by simp only [wg]; split_ifs <;> rfl]
      exact contOn_ite_le continuous_snd
        ((hsol₁.cont_w m).mono fun p hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2⟩)
        ((hsol₂.cont_w m).comp hshMap.continuousOn
          fun p hp ↦ ⟨hp.1.1, sub_nonneg.mpr hp.2, sub_le_iff_le_add'.mpr hp.1.2.2⟩)
        fun p hp heq ↦ by rw [heq, sub_self, (hsol₂.init_eq hlam hη hp.1).2]
  have hXg_le : ∀ z t, t ≤ T₁ → Xg z t = X₁ z t := fun z t h ↦ by simp [Xg, h]
  have hwg_le : ∀ z t, t ≤ T₁ → wg z t = w₁ z t := fun z t h ↦ by simp [wg, h]
  have hXg_ge : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ≥ T₁, Xg z t = X₂ z (t - T₁) := fun z hz t h ↦ by
    by_cases he : t = T₁
    · subst he; simp [Xg, (hsol₂.init_eq hlam hη hz).1]
    · simp [Xg, not_le.mpr (lt_of_le_of_ne h (Ne.symm he))]
  have hwg_ge : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ≥ T₁, wg z t = w₂ z (t - T₁) := fun z hz t h ↦ by
    by_cases he : t = T₁
    · subst he; simp [wg, (hsol₂.init_eq hlam hη hz).2]
    · simp [wg, not_le.mpr (lt_of_le_of_ne h (Ne.symm he))]
  refine isGeneralisedSolutionOn_of_coord (X := Xg) (w := wg) hX_cont hw_cont
    (fun z hz t ht k ↦ ?_) (fun z hz t ht m ↦ ?_)
  · by_cases htle : t ≤ T₁
    · rw [hXg_le z t htle, hsol₁.ode_eq z hz t ⟨ht.1, htle⟩ k]
      exact congrArg (X₀ z k + ·) (int_congr_Icc ht.1 fun s hs ↦ by
        rw [hXg_le z s (hs.2.trans htle), hwg_le z s (hs.2.trans htle)])
    · push Not at htle
      rw [hXg_ge z hz t htle.le, hsol₂.ode_eq z hz (t - T₁)
          ⟨sub_nonneg.mpr htle.le, by linarith [ht.2]⟩ k,
        hsol₁.ode_eq z hz T₁ ⟨hT₁, le_rfl⟩ k, add_assoc]; congr 1
      have hFc : ContinuousOn (fun s ↦ F (Xg z s) (wg z s) z k) (Icc 0 t) :=
        ((continuous_apply k).comp_continuousOn hF_cont).comp
          (((contOn_slice_z hX_cont hz).prodMk
            ((contOn_slice_z hw_cont hz).prodMk continuousOn_const)).mono
            (Icc_subset_Icc_right ht.2)) fun _ _ ↦ ⟨trivial, trivial, hz⟩
      rw [← int_split_adj hT₁ htle.le hFc]
      congr 1
      · exact int_congr_Icc hT₁ fun s hs ↦ by rw [hXg_le z s hs.2, hwg_le z s hs.2]
      · have hsh := intervalIntegral.integral_comp_add_right
          (f := fun s ↦ F (Xg z s) (wg z s) z k) (a := 0) (b := t - T₁) T₁
        simp only [zero_add, sub_add_cancel] at hsh
        rw [← hsh]
        exact int_congr_Icc (sub_nonneg.mpr htle.le) fun s hs ↦ by
          rw [hXg_ge z hz (s + T₁) (by linarith [hs.1]),
            hwg_ge z hz (s + T₁) (by linarith [hs.1]), add_sub_cancel_right]
  · by_cases htle : t ≤ T₁
    · rw [hwg_le z t htle, hsol₁.pde_coord_eq hz ⟨ht.1, htle⟩ m]; split_ifs with hτ
      · exact congrArg (_ + ·) (int_congr_Icc ht.1 fun s hs ↦ by
          rw [hXg_le _ s (hs.2.trans htle), hwg_le _ s (hs.2.trans htle)])
      · push Not at hτ; have ht₀ := hitM_le hlam m hz t
        rw [hwg_le 1 _ (ht₀.trans htle), hwg_le 0 _ (ht₀.trans htle)]
        exact congrArg (_ + ·) (int_congr_Icc ht₀ fun s hs ↦ by
          rw [hXg_le _ s (hs.2.trans htle), hwg_le _ s (hs.2.trans htle)])
    · push Not at htle
      have hch_sh := charM_shift lam m z t T₁
      have hhit_sh := hitM_shift lam m z t T₁
      rw [hwg_ge z hz t htle.le,
        hsol₂.pde_coord_eq hz ⟨sub_nonneg.mpr htle.le, by linarith [ht.2]⟩ m]
      have hch_c : Continuous (fun s ↦ charM lam m z t s) :=
        (cont_charM lam m).comp ((continuous_const (y := (z, t))).prodMk continuous_id)
      have hsh_int : ∀ a, T₁ ≤ a → a ≤ t → (∀ s ∈ Icc a t, charM lam m z t s ∈ Icc (0 : ℝ) 1) →
          (∫ s in (a - T₁)..(t - T₁), Gsrc (X₂ (charM lam m z (t - T₁) s) s)
            (w₂ (charM lam m z (t - T₁) s) s) (charM lam m z (t - T₁) s) m) =
          ∫ s in a..t, Gsrc (Xg (charM lam m z t s) s) (wg (charM lam m z t s) s)
            (charM lam m z t s) m := fun a ha hat hm ↦ by
        have h1 := intervalIntegral.integral_comp_add_right
          (f := fun s ↦ Gsrc (Xg (charM lam m z t s) s) (wg (charM lam m z t s) s)
            (charM lam m z t s) m) (a := a - T₁) (b := t - T₁) T₁
        simp only [sub_add_cancel] at h1
        rw [← h1]
        exact int_congr_Icc (by linarith) fun s hs ↦ by
          have hmem := hm (s + T₁) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [hch_sh s, hXg_ge _ hmem (s + T₁) (by linarith [hs.1]),
            hwg_ge _ hmem (s + T₁) (by linarith [hs.1]), add_sub_cancel_right]
      by_cases hτ₂ : hitM lam m z (t - T₁) ≤ 0
      · have hz₁ : charM lam m z t T₁ ∈ Icc (0 : ℝ) 1 := by
          rw [← zero_add T₁, ← hch_sh]
          exact charM_mem_le hlam m hz ⟨le_rfl, sub_nonneg.mpr htle.le⟩ hτ₂
        have hp₁ := hsol₁.pde_coord_eq hz₁ ⟨hT₁, le_rfl⟩ m
        have hi₂ := hsh_int T₁ le_rfl htle.le fun s hs ↦ by
          have heq : charM lam m z t s = charM lam m z (t - T₁) (s - T₁) := by
            rw [hch_sh, sub_add_cancel]
          rw [heq]
          exact charM_mem_le hlam m hz ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩ hτ₂
        simp only [hτ₂, ↓reduceIte, sub_self] at hi₂ ⊢
        rw [show charM lam m z (t - T₁) 0 = charM lam m z t T₁ by rw [hch_sh, zero_add],
          hp₁, hitM_comp hlam m z t T₁, hi₂]
        split_ifs with hτ
        · have hGc := cont_along hG_cont hX_cont hw_cont hch_c
            (fun s hs ↦ ⟨charM_mem_le hlam m hz hs hτ, hs.1, hs.2.trans ht.2⟩) m
          rw [add_assoc, charM_comp lam m z t T₁ 0,
            int_congr_Icc hT₁ (g := fun s ↦ Gsrc (Xg (charM lam m z t s) s)
              (wg (charM lam m z t s) s) (charM lam m z t s) m) fun s hs ↦ by
                rw [charM_comp lam m z t T₁ s, hXg_le _ s hs.2, hwg_le _ s hs.2],
            int_split_adj hT₁ htle.le hGc]
        · push Not at hτ; have hτT₁ : hitM lam m z t ≤ T₁ := by linarith [hhit_sh]
          have hGc := cont_along hG_cont hX_cont hw_cont hch_c
            (fun s hs ↦ ⟨charM_mem_ge hlam m hz hs, hτ.le.trans hs.1, hs.2.trans ht.2⟩) m
          rw [add_assoc, hwg_le 1 _ hτT₁, hwg_le 0 _ hτT₁,
            int_congr_Icc hτT₁ (g := fun s ↦ Gsrc (Xg (charM lam m z t s) s)
              (wg (charM lam m z t s) s) (charM lam m z t s) m) fun s hs ↦ by
                rw [charM_comp lam m z t T₁ s, hXg_le _ s hs.2, hwg_le _ s hs.2],
            int_split_adj hτT₁ htle.le hGc]
      · push Not at hτ₂; have hτT₁ : T₁ < hitM lam m z t := by linarith [hhit_sh]
        have hτpos : ¬(hitM lam m z t ≤ 0) := not_le.mpr (lt_of_le_of_lt hT₁ hτT₁)
        simp only [not_le.mpr hτ₂, hτpos, ↓reduceIte]
        rw [hhit_sh, add_sub_cancel, hwg_ge 1 ⟨zero_le_one, le_rfl⟩ _ hτT₁.le,
          hwg_ge 0 ⟨le_rfl, zero_le_one⟩ _ hτT₁.le,
          hsh_int _ hτT₁.le (hitM_le hlam m hz t) fun s hs ↦ charM_mem_ge hlam m hz hs]

/-- Maximal existence horizon `t_{max} ∈ ℝ≥0∞` of generalised solutions. -/
@[expose] def maximalExistenceTime {n₁ n₂ nU : ℕ}
    (lam : Fin 4 → ℝ)
    (F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ))
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (U : ℝ → Fin nU → ℝ) (X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ) (w₀ : ℝ → Fin 8 → ℝ) : ℝ≥0∞ :=
  sSup {τ : ℝ≥0∞ | ∃ T ≥ 0, τ = ENNReal.ofReal T ∧
    ∃ X w, IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T}

/-- Local existence, uniqueness, maximality, and `C^0([0, 1]; ℓ^1)` blow-up alternative for
generalised solutions of the hyperbolic ODE-PDE system. -/
theorem thm_local_wellPosedness {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hF_lip : ∀ R ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormX (F X₁ w₁ z - F X₂ w₂ z) ≤ L_F * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_lip : ∀ R ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    {U : ℝ → Fin nU → ℝ} (hU_cont : ContinuousOn U (Ici 0))
    (hH_bd : ∃ M_H ≥ 0, ∀ t ≥ 0, l1NormW (H 0 0 (U t)) ≤ M_H)
    {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1)) (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0)) :
    let tMax := maximalExistenceTime lam F Gsrc H U X₀ w₀
    ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      0 < tMax ∧
      IsGeneralisedSolutionBefore lam F Gsrc H U X₀ w₀ X w tMax ∧
      (∀ T ≥ 0, tMax ≤ ENNReal.ofReal T →
        ¬∃ X' w', IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X' w' T) ∧
      (∀ T ≥ 0, ENNReal.ofReal T < tMax → ∀ X' w',
        IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (tMax ≠ ⊤ →
        Tendsto (fun t ↦ c0NormState (fun z ↦ X z t) (fun z ↦ w z t))
          (𝓝[<] tMax.toReal) atTop) := by
  classical
  obtain ⟨L_H, hLH, hHL⟩ := hH_lip
  obtain ⟨M_H, hMH, hU_bd⟩ := hH_bd
  let tMax := maximalExistenceTime lam F Gsrc H U X₀ w₀
  have hS_pos : 0 < tMax := by
    obtain ⟨δ, hδ_pos, hloc⟩ := local_existence_uniform_step hlam hF_cont hG_cont hF_lip hG_lip
      hH_cont hLH hMH hHL (c0NormState X₀ w₀) (c0_nonneg hX₀_cont hw₀_cont)
    obtain ⟨X, w, hsol⟩ := hloc hU_cont hU_bd hX₀_cont hw₀_cont hcompat le_rfl
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ_pos) (le_sSup ⟨δ, hδ_pos.le, rfl, X, w, hsol⟩)
  have hex_lt : ∀ T ≥ 0, ENNReal.ofReal T < tMax →
      ∃ X w, IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T := by
    intro T _ hTlt; obtain ⟨_, ⟨T', _, rfl, X', w', hsol'⟩, hlt⟩ := lt_sSup_iff.mp hTlt
    have hle : T ≤ T' := by
      by_contra h; push Not at h; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal h.le) hlt
    exact ⟨X', w', hsol'.mono hle⟩
  let Xmax : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ := fun z t ↦
    if h : 0 ≤ t ∧ ENNReal.ofReal t < tMax then (hex_lt t h.1 h.2).choose z t else 0
  let wmax : ℝ → ℝ → Fin 8 → ℝ := fun z t ↦
    if h : 0 ≤ t ∧ ENNReal.ofReal t < tMax then (hex_lt t h.1 h.2).choose_spec.choose z t else 0
  have hagree : ∀ {T : ℝ} (hT : 0 ≤ T) (hTlt : ENNReal.ofReal T < tMax) {X' w'},
      IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X' w' T →
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, Xmax z t = X' z t ∧ wmax z t = w' z t := by
    intro T _ hTlt X' w' hsol' z hz t ht
    have htlt : ENNReal.ofReal t < tMax := (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTlt
    simpa only [Xmax, wmax, ht.1, htlt, and_self, ↓reduceDIte] using
      isGeneralisedSolutionOn_unique hlam hF_cont hG_cont hF_lip hG_lip ⟨L_H, hLH, hHL⟩ ht.1
        (hex_lt t ht.1 htlt).choose_spec.choose_spec (hsol'.mono ht.2) z hz t ⟨ht.1, le_rfl⟩
  have hbefore : IsGeneralisedSolutionBefore lam F Gsrc H U X₀ w₀ Xmax wmax tMax := by
    intro T hT hTlt; obtain ⟨X', w', hsol'⟩ := hex_lt T hT hTlt
    have heq := hagree hT hTlt hsol'
    refine isGeneralisedSolutionOn_of_coord
      (fun k ↦ (hsol'.cont_X k).congr fun p hp ↦ by rw [(heq p.1 hp.1 p.2 hp.2).1])
      (fun m ↦ (hsol'.cont_w m).congr fun p hp ↦ by rw [(heq p.1 hp.1 p.2 hp.2).2])
      (fun z hz t ht k ↦ by
        rw [(heq z hz t ht).1, hsol'.ode_eq z hz t ht k]
        exact congrArg (X₀ z k + ·) (int_congr_Icc ht.1 fun s hs ↦ by
          rw [(heq z hz s ⟨hs.1, hs.2.trans ht.2⟩).1, (heq z hz s ⟨hs.1, hs.2.trans ht.2⟩).2]))
      (fun z hz t ht m ↦ by
        rw [(heq z hz t ht).2, hsol'.pde_coord_eq hz ht m]; split_ifs with hτ
        · exact congrArg (_ + ·) (int_congr_Icc ht.1 fun s hs ↦ by
            have hcs := charM_mem_le hlam m hz hs hτ
            rw [(heq _ hcs s ⟨hs.1, hs.2.trans ht.2⟩).1, (heq _ hcs s ⟨hs.1, hs.2.trans ht.2⟩).2])
        · push Not at hτ; have ht₀ := hitM_le hlam m hz t
          rw [(heq 1 ⟨zero_le_one, le_rfl⟩ _ ⟨hτ.le, ht₀.trans ht.2⟩).2,
            (heq 0 ⟨le_rfl, zero_le_one⟩ _ ⟨hτ.le, ht₀.trans ht.2⟩).2]
          exact congrArg (_ + ·) (int_congr_Icc ht₀ fun s hs ↦ by
            have hcs := charM_mem_ge hlam m hz hs
            rw [(heq _ hcs s ⟨hτ.le.trans hs.1, hs.2.trans ht.2⟩).1,
              (heq _ hcs s ⟨hτ.le.trans hs.1, hs.2.trans ht.2⟩).2]))
  have hextend_step : ∀ {T R₀ : ℝ} (hT : 0 ≤ T) {X' w'},
      IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X' w' T →
      c0NormState (fun z ↦ X' z T) (fun z ↦ w' z T) ≤ R₀ →
      ∀ {η : ℝ}, 0 < η → (∀ {U' X₀' w₀'}, ContinuousOn U' (Ici 0) →
        (∀ s ≥ 0, l1NormW (H 0 0 (U' s)) ≤ M_H) → ContinuousOn X₀' (Icc 0 1) →
        ContinuousOn w₀' (Icc 0 1) → ZerothOrderCompatible H w₀' (U' 0) →
        c0NormState X₀' w₀' ≤ R₀ →
          ∃ X₂ w₂, IsGeneralisedSolutionOn lam F Gsrc H U' X₀' w₀' X₂ w₂ η) →
      ENNReal.ofReal (T + η) ≤ tMax := by
    intro T R₀ hT X' w' hsol' hbd η hη hloc
    have hUsh : ContinuousOn (fun t ↦ U (T + t)) (Ici 0) :=
      hU_cont.comp (continuous_const.add continuous_id).continuousOn
        fun (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) ↦ show 0 ≤ T + s by linarith [mem_Ici.mp hs]
    have hbcT : ZerothOrderCompatible H (fun z ↦ w' z T) (U (T + 0)) := by
      rw [add_zero]; exact hsol'.boundary_eq hlam hcompat ⟨hT, le_rfl⟩
    obtain ⟨X₂, w₂, hsol₂⟩ := hloc hUsh (fun s hs ↦ hU_bd (T + s) (by linarith))
      (contOn_slice_t hsol'.cont_X ⟨hT, le_rfl⟩)
      (contOn_slice_t hsol'.cont_w ⟨hT, le_rfl⟩) hbcT hbd
    exact le_sSup ⟨T + η, by linarith, rfl, _, _, hsol'.glue hlam hF_cont hG_cont hT hη.le hsol₂⟩
  refine ⟨Xmax, wmax, hS_pos, hbefore, ?_, fun T hT hTlt X' w' hsol' z hz t ht ↦
      ⟨(hagree hT hTlt hsol' z hz t ht).1.symm, (hagree hT hTlt hsol' z hz t ht).2.symm⟩, ?_⟩
  · rintro T hT hle ⟨X', w', hsol'⟩
    obtain ⟨η, hη_pos, hloc⟩ := local_existence_uniform_step hlam hF_cont hG_cont hF_lip hG_lip
      hH_cont hLH hMH hHL (c0NormState (fun z ↦ X' z T) (fun z ↦ w' z T))
      (c0_nonneg (contOn_slice_t hsol'.cont_X ⟨hT, le_rfl⟩)
        (contOn_slice_t hsol'.cont_w ⟨hT, le_rfl⟩))
    exact not_lt_of_ge ((hextend_step hT hsol' le_rfl hη_pos hloc).trans hle)
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  · intro hfin; rw [Filter.tendsto_atTop]; intro R
    obtain ⟨η, hη_pos, hloc⟩ := local_existence_uniform_step hlam hF_cont hG_cont hF_lip hG_lip
      hH_cont hLH hMH hHL (max 0 R) (le_max_left _ _)
    have htMax_pos : 0 < tMax.toReal := ENNReal.toReal_pos hS_pos.ne' hfin
    have hofR : ENNReal.ofReal tMax.toReal = tMax := ENNReal.ofReal_toReal hfin
    filter_upwards [Ioo_mem_nhdsLT (max_lt htMax_pos (show tMax.toReal - η / 2 < tMax.toReal by
      linarith))] with t ht
    have ht_nn : 0 ≤ t := (le_max_left _ _).trans ht.1.le
    have ht_lt_tMax : ENNReal.ofReal t < tMax :=
      hofR ▸ (ENNReal.ofReal_lt_ofReal_iff htMax_pos).mpr ht.2
    by_contra hltR; push Not at hltR
    have hsup := hextend_step ht_nn (hbefore t ht_nn ht_lt_tMax)
      (hltR.le.trans (le_max_right 0 R)) hη_pos hloc
    have hgt : tMax.toReal < t + η := by linarith [le_max_right 0 (tMax.toReal - η / 2), ht.1]
    exact not_lt_of_ge hsup (hofR ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt)

end Papers.arxiv_2610_22189
