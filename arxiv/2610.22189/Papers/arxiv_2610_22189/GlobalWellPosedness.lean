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

public import Papers.arxiv_2610_22189.LocalWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dissipative FrBD Integrating-Factor Estimate and Global Well-Posedness

This module formalizes the dissipative decay rate of the distributed Kelvin-Voigt friction ODEs,
local Lipschitz regularity of `frbdRiemannSource`, the exact integrating-factor representation of
the contact friction force, the unconditional linear-growth bound on the FrBD subsystem without
growth hypotheses on `μ(v, z)` or `g(v, z)`, and global well-posedness via Grönwall-Bellman a
priori estimates of Section 3.2.1 and Appendix A.2 of `arXiv:2610.22189v3` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_22189.KelvinVoigtRheology.alphaRate`,
  `KelvinVoigtRheology.alphaRate_nonneg`, `KelvinVoigtRheology.alphaRate_pos`: dissipative decay
  rate `α(v, z)` of the contact-force ODE.
* `Papers.arxiv_2610_22189.frbdRiemannSource_inl_eq`, `frbdRiemannSource_locallyLipschitz`:
  dissipative isolation identity and local `ℓ^1`-Lipschitzness.
* `Papers.arxiv_2610_22189.frbd_integrating_factor_eq`, `frbd_dissipative_c0_estimate`: exact
  integrating-factor representation and unconditional dissipative growth bound.
* `Papers.arxiv_2610_22189.thm_global_wellPosedness`: global existence and uniqueness of
  generalised solutions.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.1
  (, lines 600–616) and Appendix A.2 (, lines 1485–1607).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real MeasureTheory Filter
open scoped ENNReal Topology

/-! ### 1. Local integral and running-supremum helpers -/

private lemma int_congr_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, f s = g s) : (∫ s in a..b, f s) = ∫ s in a..b, g s :=
  intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact h)

private lemma int_split_adj {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a c)) :
    (∫ s in a..b, f s) + (∫ s in b..c, f s) = ∫ s in a..c, f s :=
  intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc_right hbc)).intervalIntegrable
    (hf.mono (by rw [uIcc_of_le hbc]; exact Icc_subset_Icc_left hab)).intervalIntegrable

private lemma int_mono_sub {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) {f : ℝ → ℝ}
    (hf_nn : ∀ s ∈ Icc c d, 0 ≤ f s) (hfi : IntervalIntegrable f volume c d) :
    (∫ s in a..b, f s) ≤ ∫ s in c..d, f s :=
  intervalIntegral.integral_mono_interval hca hab hbd
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun s hs ↦ hf_nn s ⟨hs.1.le, hs.2⟩)) hfi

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
private lemma cont_comp_clamp {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : Continuous (fun r ↦ g (clampIcc a b r)) :=
  hg.comp_continuous (cont_clampIcc a b) (clampIcc_mem hab)
private lemma int_clamp_eq {a b c d : ℝ} {g : ℝ → ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ r in a..b, g (clampIcc c d r)) = ∫ r in a..b, g r :=
  int_congr_Icc hab fun _ hr ↦ congrArg g (clampIcc_eq ⟨hca.trans hr.1, hr.2.trans hbd⟩)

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

/-! ### 2. FrBD dissipative integrating-factor bound and global well-posedness -/

namespace KelvinVoigtRheology

/-- Dissipative decay rate
`α(v, z) = k̄_0(z) (g(v, z) + ∑_i 1 / c̄_{1,i}(z) + ∑_j 1 / c̄_{2,j}(z))`. -/
@[expose] def alphaRate {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) (v z : ℝ) : ℝ :=
  R.k₀ z * (R.gRate v z + (∑ i : Fin n₁, 1 / R.c₁ i z) + ∑ j : Fin n₂, 1 / R.c₂ j z)

/-- Nonnegativity of `α(v, z)` on `[0, 1]` for all `n₁, n₂ : ℕ`. -/
theorem alphaRate_nonneg {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) (v : ℝ)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ R.alphaRate v z := by
  unfold alphaRate
  refine mul_nonneg (R.hk₀_pos z hz).le (add_nonneg (add_nonneg (R.gRate_nonneg v hz) ?_) ?_)
  · exact Finset.sum_nonneg fun i _ ↦ div_nonneg zero_le_one (R.hc₁_pos i z hz).le
  · exact Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one (R.hc₂_pos j z hz).le

/-- Strict positivity of `α(v, z)` when `0 < ε` (so `g(v, z) > 0`) or `0 < n₁ + n₂`. -/
theorem alphaRate_pos {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) (v : ℝ)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (h : 0 < R.ε ∨ 0 < n₁ + n₂) : 0 < R.alphaRate v z := by
  unfold alphaRate; refine mul_pos (R.hk₀_pos z hz) ?_
  have h1 : 0 ≤ ∑ i : Fin n₁, 1 / R.c₁ i z :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg zero_le_one (R.hc₁_pos i z hz).le
  have h2 : 0 ≤ ∑ j : Fin n₂, 1 / R.c₂ j z :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg zero_le_one (R.hc₂_pos j z hz).le
  rcases h with hε | hn
  · have hg : 0 < R.gRate v z :=
      div_pos (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg v])) (R.hμ_pos v hz)
    linarith
  · have hg := R.gRate_nonneg v hz
    by_cases h1p : 0 < n₁
    · linarith [lt_of_lt_of_le (div_pos zero_lt_one (R.hc₁_pos ⟨0, h1p⟩ z hz))
        (Finset.single_le_sum (fun i _ ↦ div_nonneg zero_le_one (R.hc₁_pos i z hz).le)
          (Finset.mem_univ (⟨0, h1p⟩ : Fin n₁)))]
    · have h2p : 0 < n₂ := by omega
      linarith [lt_of_lt_of_le (div_pos zero_lt_one (R.hc₂_pos ⟨0, h2p⟩ z hz))
        (Finset.single_le_sum (fun j _ ↦ div_nonneg zero_le_one (R.hc₂_pos j z hz).le)
          (Finset.mem_univ (⟨0, h2p⟩ : Fin n₂)))]

end KelvinVoigtRheology

/-- Rewritten `f`-component of `frbdRiemannSource R` isolating the dissipative term `-α(v, z) f`. -/
theorem frbdRiemannSource_inl_eq {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) (z : ℝ) :
    frbdRiemannSource R X w z (.inl ()) =
      -R.alphaRate ((w 3 + w 7) / 2) z * X (.inl ()) - R.k₀ z * ((w 3 + w 7) / 2) +
        R.k₀ z * (∑ i : Fin n₁, X (.inr (.inl i)) / R.τ₁ i z) -
        R.k₀ z * (∑ j : Fin n₂, X (.inr (.inr j)) / R.τ₂ j z) := by
  change -R.k₀ z * R.gRate ((w 3 + w 7) / 2) z * X (.inl ()) - R.k₀ z * ((w 3 + w 7) / 2) -
      R.k₀ z * ∑ i : Fin n₁, (-X (.inr (.inl i)) / R.τ₁ i z + X (.inl ()) / R.c₁ i z) +
      R.k₀ z * ∑ j : Fin n₂, (-X (.inr (.inr j)) / R.τ₂ j z - X (.inl ()) / R.c₂ j z) = _
  simp only [KelvinVoigtRheology.alphaRate, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    div_eq_mul_inv, ← Finset.mul_sum, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma rheology_coeff_bounds {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) :
    ∃ K₀ > 0, ∃ B > 0,
      (∀ z ∈ Icc (0 : ℝ) 1, R.k₀ z ≤ K₀) ∧
      (∀ i z, z ∈ Icc (0 : ℝ) 1 → 1 / R.τ₁ i z ≤ B ∧ 1 / R.c₁ i z ≤ B) ∧
      (∀ j z, z ∈ Icc (0 : ℝ) 1 → 1 / R.τ₂ j z ≤ B ∧ 1 / R.c₂ j z ≤ B) := by
  obtain ⟨Bk, hBk⟩ := isCompact_Icc.exists_bound_of_continuousOn R.hk₀_cont
  have hfam : ∀ {n : ℕ} (φ : Fin n → ℝ → ℝ),
      (∀ i, ContinuousOn (φ i) (Icc 0 1)) → (∀ i z, z ∈ Icc (0 : ℝ) 1 → 0 < φ i z) →
      ∃ C > 0, ∀ i z, z ∈ Icc (0 : ℝ) 1 → 1 / φ i z ≤ C := fun φ hφc hφp ↦ by
    choose C hC using fun i ↦ isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.div (hφc i) fun z hz ↦ (hφp i z hz).ne')
    refine ⟨1 + ∑ i, max 0 (C i), by
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ le_max_left 0 (C i)],
      fun i z hz ↦ ?_⟩
    have hsi : max 0 (C i) ≤ ∑ j, max 0 (C j) :=
      Finset.single_le_sum (fun j _ ↦ le_max_left 0 (C j)) (Finset.mem_univ i)
    have hci : 1 / φ i z ≤ C i := (le_abs_self _).trans (hC i z hz)
    linarith [le_max_right 0 (C i)]
  obtain ⟨B1, hB1, hb1⟩ := hfam R.τ₁ R.hτ₁_cont R.hτ₁_pos
  obtain ⟨B2, _, hb2⟩ := hfam R.c₁ R.hc₁_cont R.hc₁_pos
  obtain ⟨B3, _, hb3⟩ := hfam R.τ₂ R.hτ₂_cont R.hτ₂_pos
  obtain ⟨B4, _, hb4⟩ := hfam R.c₂ R.hc₂_cont R.hc₂_pos
  refine ⟨max 1 Bk, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max (max B1 B2) (max B3 B4),
    lt_of_lt_of_le hB1 ((le_max_left _ _).trans (le_max_left _ _)),
    fun z hz ↦ (le_abs_self _).trans ((hBk z hz).trans (le_max_right _ _)),
    fun i z hz ↦ ⟨(hb1 i z hz).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hb2 i z hz).trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
    fun j z hz ↦ ⟨(hb3 j z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hb4 j z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- Local `ℓ^1`-Lipschitz continuity (uniform in `z ∈ [0, 1]`) and joint continuity of
`frbdRiemannSource R` whenever `μ(v, z)` is locally Lipschitz in `v` uniformly in `z ∈ [0, 1]`. -/
theorem frbdRiemannSource_locallyLipschitz {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|) :
    ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      frbdRiemannSource R q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ M ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormX (frbdRiemannSource R X₁ w₁ z - frbdRiemannSource R X₂ w₂ z) ≤
          L_F * l1NormState (X₁ - X₂) (w₁ - w₂) := by
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R.gRate p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add continuous_const)).continuousOn.div
      R.hμ_cont fun p hp ↦ (R.hμ_pos p.1 hp.2).ne'
  have hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      frbdRiemannSource R q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]; intro k
    let DomQ : Set ((FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ) := univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1
    have hcompZ : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc 0 1) →
        ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦ φ q.2.2) DomQ := fun hφ ↦
      hφ.comp (continuous_snd.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.2
    have hX0 :
        ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦ q.1 (.inl ())) DomQ :=
      ((continuous_apply (.inl () : FrBDIdx n₁ n₂)).comp continuous_fst).continuousOn
    have hb1 : ∀ i, ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
        -q.1 (.inr (.inl i)) / R.τ₁ i q.2.2 + q.1 (.inl ()) / R.c₁ i q.2.2) DomQ := fun i ↦
      (((continuous_apply (.inr (.inl i) : FrBDIdx n₁ n₂)).comp
          continuous_fst).neg.continuousOn.div
        (hcompZ (R.hτ₁_cont i)) fun _ hq ↦ (R.hτ₁_pos i _ hq.2.2).ne').add
        (hX0.div (hcompZ (R.hc₁_cont i)) fun _ hq ↦ (R.hc₁_pos i _ hq.2.2).ne')
    have hb2 : ∀ j, ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
        -q.1 (.inr (.inr j)) / R.τ₂ j q.2.2 - q.1 (.inl ()) / R.c₂ j q.2.2) DomQ := fun j ↦
      (((continuous_apply (.inr (.inr j) : FrBDIdx n₁ n₂)).comp
          continuous_fst).neg.continuousOn.div
        (hcompZ (R.hτ₂_cont j)) fun _ hq ↦ (R.hτ₂_pos j _ hq.2.2).ne').sub
        (hX0.div (hcompZ (R.hc₂_cont j)) fun _ hq ↦ (R.hc₂_pos j _ hq.2.2).ne')
    cases k with
    | inl u =>
      cases u
      have hv : Continuous (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
          (q.2.1 3 + q.2.1 7) / 2) :=
        (((continuous_apply 3).comp (continuous_fst.comp continuous_snd)).add
          ((continuous_apply 7).comp (continuous_fst.comp continuous_snd))).div_const 2
      have hgv := hg_cont.comp (hv.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun (q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ) (hq : q ∈ DomQ) ↦ ⟨trivial, hq.2.2⟩
      exact (((((hcompZ R.hk₀_cont).neg.mul hgv).mul hX0).sub
        ((hcompZ R.hk₀_cont).mul hv.continuousOn)).sub
        ((hcompZ R.hk₀_cont).mul (continuousOn_finsetSum _ fun i _ ↦ hb1 i))).add
        ((hcompZ R.hk₀_cont).mul (continuousOn_finsetSum _ fun j _ ↦ hb2 j))
    | inr k' => cases k' with | inl i => exact hb1 i | inr j => exact hb2 j
  refine ⟨hF_cont, fun M hM ↦ ?_⟩
  obtain ⟨L_μ, hLμ, hμL⟩ := hμ_lip M hM
  obtain ⟨K₀, hK₀_pos, B, hB_pos, hBk_bd, hB1, hB2⟩ := rheology_coeff_bounds R
  let gMax := (M + Real.sqrt R.ε) / R.μMin
  let Lg := 1 / R.μMin + (M + Real.sqrt R.ε) * L_μ / R.μMin ^ 2
  have hgMax_nn : 0 ≤ gMax := div_nonneg (by positivity) R.hμMin_pos.le
  have hLg_nn : 0 ≤ Lg := by positivity [R.hμMin_pos]
  let L_F := K₀ * (gMax + M * Lg + 1 + (n₁ + n₂ + 1 : ℝ) * B) + (n₁ + n₂ + 1 : ℝ) * B
  refine ⟨L_F, by positivity, fun z hz X₁ w₁ X₂ w₂ h1 h2 ↦ ?_⟩
  let v₁ := (w₁ 3 + w₁ 7) / 2; let v₂ := (w₂ 3 + w₂ 7) / 2
  have hv_le : ∀ w, |(w 3 + w 7) / 2| ≤ l1NormW w := fun w ↦ by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_add_le (w 3) (w 7), abs_le_l1W w 3, abs_le_l1W w 7]
  have hv₁ : |v₁| ≤ M := (hv_le w₁).trans (by rw [l1NormState_def] at h1; linarith [l1X_nn X₁])
  have hv₂ : |v₂| ≤ M := (hv_le w₂).trans (by rw [l1NormState_def] at h2; linarith [l1X_nn X₂])
  have hv_diff : |v₁ - v₂| ≤ l1NormW (w₁ - w₂) := by
    have heq : v₁ - v₂ = ((w₁ - w₂) 3 + (w₁ - w₂) 7) / 2 := by simp [v₁, v₂]; ring
    rw [heq]; exact hv_le (w₁ - w₂)
  have hg_bd : R.gRate v₁ z ≤ gMax :=
    div_le_div₀ (by positivity) ((regAbs_le_abs_add_sqrt R.hε_nonneg v₁).trans (by linarith))
      R.hμMin_pos (R.hμ_ge v₁ z hz)
  have hg_lip : |R.gRate v₁ z - R.gRate v₂ z| ≤ Lg * |v₁ - v₂| := by
    have hμ₁ := R.hμ_pos v₁ hz; have hμ₂ := R.hμ_pos v₂ hz
    rw [show R.gRate v₁ z - R.gRate v₂ z = (regAbs R.ε v₁ - regAbs R.ε v₂) / R.μ v₁ z +
        regAbs R.ε v₂ * (R.μ v₂ z - R.μ v₁ z) / (R.μ v₁ z * R.μ v₂ z) by
      change regAbs R.ε v₁ / R.μ v₁ z - regAbs R.ε v₂ / R.μ v₂ z = _
      field_simp [hμ₁.ne', hμ₂.ne']; ring]
    have ht1 : |(regAbs R.ε v₁ - regAbs R.ε v₂) / R.μ v₁ z| ≤ (1 / R.μMin) * |v₁ - v₂| := by
      have h1 := (lipschitzWith_one_regAbs R.hε_nonneg).dist_le_mul v₁ v₂
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      rw [abs_div, abs_of_pos hμ₁, one_div_mul_eq_div]
      exact div_le_div₀ (abs_nonneg _) h1 R.hμMin_pos (R.hμ_ge v₁ z hz)
    have ht2 : |regAbs R.ε v₂ * (R.μ v₂ z - R.μ v₁ z) / (R.μ v₁ z * R.μ v₂ z)| ≤
        ((M + Real.sqrt R.ε) * L_μ / R.μMin ^ 2) * |v₁ - v₂| := by
      rw [abs_div, abs_mul, abs_of_nonneg (regAbs_nonneg _ _), abs_of_pos (mul_pos hμ₁ hμ₂),
        abs_sub_comm]
      have hnum : regAbs R.ε v₂ * |R.μ v₁ z - R.μ v₂ z| ≤
          (M + Real.sqrt R.ε) * (L_μ * |v₁ - v₂|) :=
        mul_le_mul ((regAbs_le_abs_add_sqrt R.hε_nonneg v₂).trans (by linarith))
          (hμL z hz v₁ v₂ hv₁ hv₂) (abs_nonneg _) (by positivity)
      have hden : R.μMin ^ 2 ≤ R.μ v₁ z * R.μ v₂ z := by
        rw [sq]; exact mul_le_mul (R.hμ_ge v₁ z hz) (R.hμ_ge v₂ z hz) R.hμMin_pos.le hμ₁.le
      exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos R.hμMin_pos) hden).trans_eq (by ring)
    linarith [abs_add_le ((regAbs R.ε v₁ - regAbs R.ε v₂) / R.μ v₁ z)
      (regAbs R.ε v₂ * (R.μ v₂ z - R.μ v₁ z) / (R.μ v₁ z * R.μ v₂ z))]
  have hX_le_S : l1NormX (X₁ - X₂) ≤ l1NormState (X₁ - X₂) (w₁ - w₂) := l1X_le_S _ _
  have hW_le_S : l1NormW (w₁ - w₂) ≤ l1NormState (X₁ - X₂) (w₁ - w₂) := l1W_le_S _ _
  have hbr : ∀ (a b τ c : ℝ), 0 < τ → 0 < c → 1 / τ ≤ B → 1 / c ≤ B →
      |-a / τ + b / c| ≤ B * (|a| + |b|) ∧ |-a / τ - b / c| ≤ B * (|a| + |b|) := by
    intro a b τ c hτ hc h1 h2
    have hm1 : |-a / τ| ≤ B * |a| := by
      rw [abs_div, abs_neg, abs_of_pos hτ, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
    have hm2 : |b / c| ≤ B * |b| := by
      rw [abs_div, abs_of_pos hc, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg b)
    exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
  have h1i : ∀ i : Fin n₁,
      |frbdRiemannSource R X₁ w₁ z (.inr (.inl i)) -
          frbdRiemannSource R X₂ w₂ z (.inr (.inl i))| ≤
        B * (|(X₁ - X₂) (.inr (.inl i))| + |(X₁ - X₂) (.inl ())|) := fun i ↦ by
    rw [show frbdRiemannSource R X₁ w₁ z (.inr (.inl i)) -
        frbdRiemannSource R X₂ w₂ z (.inr (.inl i)) =
        -(X₁ - X₂) (.inr (.inl i)) / R.τ₁ i z + (X₁ - X₂) (.inl ()) / R.c₁ i z by
      change (-X₁ (.inr (.inl i)) / R.τ₁ i z + X₁ (.inl ()) / R.c₁ i z) -
        (-X₂ (.inr (.inl i)) / R.τ₁ i z + X₂ (.inl ()) / R.c₁ i z) = _; simp; ring]
    exact (hbr _ _ _ _ (R.hτ₁_pos i z hz) (R.hc₁_pos i z hz) (hB1 i z hz).1 (hB1 i z hz).2).1
  have h2j : ∀ j : Fin n₂,
      |frbdRiemannSource R X₁ w₁ z (.inr (.inr j)) -
          frbdRiemannSource R X₂ w₂ z (.inr (.inr j))| ≤
        B * (|(X₁ - X₂) (.inr (.inr j))| + |(X₁ - X₂) (.inl ())|) := fun j ↦ by
    rw [show frbdRiemannSource R X₁ w₁ z (.inr (.inr j)) -
        frbdRiemannSource R X₂ w₂ z (.inr (.inr j)) =
        -(X₁ - X₂) (.inr (.inr j)) / R.τ₂ j z - (X₁ - X₂) (.inl ()) / R.c₂ j z by
      change (-X₁ (.inr (.inr j)) / R.τ₂ j z - X₁ (.inl ()) / R.c₂ j z) -
        (-X₂ (.inr (.inr j)) / R.τ₂ j z - X₂ (.inl ()) / R.c₂ j z) = _; simp; ring]
    exact (hbr _ _ _ _ (R.hτ₂_pos j z hz) (R.hc₂_pos j z hz) (hB2 j z hz).1 (hB2 j z hz).2).2
  have hsum_br :
      (∑ i : Fin n₁, |frbdRiemannSource R X₁ w₁ z (.inr (.inl i)) -
        frbdRiemannSource R X₂ w₂ z (.inr (.inl i))|) +
      (∑ j : Fin n₂, |frbdRiemannSource R X₁ w₁ z (.inr (.inr j)) -
        frbdRiemannSource R X₂ w₂ z (.inr (.inr j))|) ≤
      ((n₁ + n₂ + 1 : ℝ) * B) * l1NormState (X₁ - X₂) (w₁ - w₂) := by
    have h0 := abs_le_l1X (X₁ - X₂) (.inl ())
    have hsp := l1NormX_sum_split (X₁ - X₂)
    have h1 := (Finset.sum_le_sum fun i _ ↦ h1i i).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])
    have h2 := (Finset.sum_le_sum fun j _ ↦ h2j j).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])
    have hn1 : 0 ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁; have hn2 : 0 ≤ (n₂ : ℝ) := Nat.cast_nonneg n₂
    have hsum_le : (∑ i : Fin n₁, |(X₁ - X₂) (.inr (.inl i))|) +
        (∑ j : Fin n₂, |(X₁ - X₂) (.inr (.inr j))|) +
        ((n₁ : ℝ) + (n₂ : ℝ)) * |(X₁ - X₂) (.inl ())| ≤
        (n₁ + n₂ + 1 : ℝ) * l1NormState (X₁ - X₂) (w₁ - w₂) := by
      nlinarith [abs_nonneg ((X₁ - X₂) (.inl ()))]
    linarith [mul_le_mul_of_nonneg_left hsum_le hB_pos.le]
  let dF := fun k ↦ frbdRiemannSource R X₁ w₁ z k - frbdRiemannSource R X₂ w₂ z k
  have h0_bd : |dF (.inl ())| ≤
      K₀ * (gMax + M * Lg + 1 + (n₁ + n₂ + 1 : ℝ) * B) * l1NormState (X₁ - X₂) (w₁ - w₂) := by
    have hrew : dF (.inl ()) =
        R.k₀ z * (-(R.gRate v₁ z * (X₁ - X₂) (.inl ()) +
            (R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())) -
          (v₁ - v₂) - ∑ i : Fin n₁, dF (.inr (.inl i)) +
          ∑ j : Fin n₂, dF (.inr (.inr j))) := by
      change (-R.k₀ z * R.gRate v₁ z * X₁ (.inl ()) - R.k₀ z * v₁ -
          R.k₀ z * ∑ i, frbdRiemannSource R X₁ w₁ z (.inr (.inl i)) +
          R.k₀ z * ∑ j, frbdRiemannSource R X₁ w₁ z (.inr (.inr j))) -
        (-R.k₀ z * R.gRate v₂ z * X₂ (.inl ()) - R.k₀ z * v₂ -
          R.k₀ z * ∑ i, frbdRiemannSource R X₂ w₂ z (.inr (.inl i)) +
          R.k₀ z * ∑ j, frbdRiemannSource R X₂ w₂ z (.inr (.inr j))) = _
      simp only [dF, Finset.sum_sub_distrib, Pi.sub_apply]; ring
    rw [hrew, abs_mul, abs_of_pos (R.hk₀_pos z hz)]
    have hX2_0 : |X₂ (.inl ())| ≤ M := (abs_le_l1X X₂ (.inl ())).trans
      (by rw [l1NormState_def] at h2; linarith [l1W_nn w₂])
    have ha1 : |R.gRate v₁ z * (X₁ - X₂) (.inl ())| ≤ gMax * l1NormState (X₁ - X₂) (w₁ - w₂) := by
      rw [abs_mul, abs_of_nonneg (R.gRate_nonneg v₁ hz)]
      exact mul_le_mul hg_bd ((abs_le_l1X _ _).trans hX_le_S) (abs_nonneg _) hgMax_nn
    have ha2 : |(R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())| ≤
        M * Lg * l1NormState (X₁ - X₂) (w₁ - w₂) := by
      rw [abs_mul]
      linarith [mul_le_mul (hg_lip.trans (mul_le_mul_of_nonneg_left
        (hv_diff.trans hW_le_S) hLg_nn)) hX2_0 (abs_nonneg _) (mul_nonneg hLg_nn (l1S_nn _ _))]
    have hb1 := Finset.abs_sum_le_sum_abs (fun i : Fin n₁ ↦ dF (.inr (.inl i))) Finset.univ
    have hb2 := Finset.abs_sum_le_sum_abs (fun j : Fin n₂ ↦ dF (.inr (.inr j))) Finset.univ
    have hinner : |-(R.gRate v₁ z * (X₁ - X₂) (.inl ()) +
            (R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())) -
          (v₁ - v₂) - ∑ i : Fin n₁, dF (.inr (.inl i)) +
          ∑ j : Fin n₂, dF (.inr (.inr j))| ≤
        (gMax + M * Lg + 1 + (n₁ + n₂ + 1 : ℝ) * B) * l1NormState (X₁ - X₂) (w₁ - w₂) := by
      have t1 := abs_add_le (-(R.gRate v₁ z * (X₁ - X₂) (.inl ()) +
        (R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())) - (v₁ - v₂) -
        ∑ i : Fin n₁, dF (.inr (.inl i))) (∑ j : Fin n₂, dF (.inr (.inr j)))
      have t2 := abs_sub (-(R.gRate v₁ z * (X₁ - X₂) (.inl ()) +
        (R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())) - (v₁ - v₂))
        (∑ i : Fin n₁, dF (.inr (.inl i)))
      have t3 := abs_sub (-(R.gRate v₁ z * (X₁ - X₂) (.inl ()) +
        (R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ()))) (v₁ - v₂)
      rw [abs_neg] at t3
      dsimp only [dF] at t1 t2 hb1 hb2
      linarith [abs_add_le (R.gRate v₁ z * (X₁ - X₂) (.inl ()))
        ((R.gRate v₁ z - R.gRate v₂ z) * X₂ (.inl ())), hv_diff.trans hW_le_S]
    exact (mul_le_mul (hBk_bd z hz) hinner (abs_nonneg _) hK₀_pos.le).trans_eq (by ring)
  rw [l1NormX_sum_split]; simp only [Pi.sub_apply]; dsimp only [dF] at h0_bd
  linarith [h0_bd, hsum_br]

private lemma linear_ode_integrating_factor {T : ℝ} (hT : 0 ≤ T) {y α b : ℝ → ℝ}
    (hy_c : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T))
    (hy : ∀ t ∈ Icc (0 : ℝ) T, y t = y 0 + ∫ s in (0 : ℝ)..t, (-α s * y s + b s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      y t = Real.exp (-(∫ τ in (0 : ℝ)..t, α τ)) * y 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-(∫ τ in s..t, α τ)) * b s := by
  let α₁ := fun r ↦ α (clampIcc 0 T r)
  let b₁ := fun r ↦ b (clampIcc 0 T r)
  let y₁ := fun r ↦ y (clampIcc 0 T r)
  have hα₁ := cont_comp_clamp hT hα
  have hb₁ := cont_comp_clamp hT hb
  have hy₁ := cont_comp_clamp hT hy_c
  let Y₁ : ℝ → ℝ := fun s ↦ y 0 + ∫ r in (0 : ℝ)..s, (-α₁ r * y₁ r + b₁ r)
  have hY₁ : ∀ s ∈ Icc (0 : ℝ) T, Y₁ s = y s := fun s hs ↦ by
    rw [hy s hs]; exact congrArg (y 0 + ·) (int_congr_Icc hs.1 fun r hr ↦ by
      simp only [α₁, b₁, y₁, clampIcc_eq ⟨hr.1, hr.2.trans hs.2⟩])
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, α₁ τ
  have hA_c : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) τ ↦ α₁ τ) (hα₁.comp continuous_snd) continuous_id
  have hEY_d : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ Real.exp (A τ) * Y₁ τ) (Real.exp (A s) * b₁ s) s := fun s hs ↦ by
    have hE := ((hα₁.integral_hasStrictDerivAt 0 s).hasDerivAt).exp
    have hY :=
      (((hα₁.neg.mul hy₁).add hb₁).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add (y 0)
    refine (hE.mul hY).congr_deriv ?_
    have hys : y 0 + ∫ x in (0 : ℝ)..s, (-α₁ * y₁ + b₁) x = y₁ s := by
      change Y₁ s = y₁ s; rw [hY₁ s hs]; simp [y₁, clampIcc_eq hs]
    rw [hys]; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hEY_d s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))
    ((Real.continuous_exp.comp hA_c |>.mul hb₁).intervalIntegrable 0 t)
  rw [show A 0 = 0 by simp [A], Real.exp_zero, one_mul, show Y₁ 0 = y 0 by simp [Y₁],
    hY₁ t ht] at hftc
  have hA_eq : ∀ s ∈ Icc (0 : ℝ) t, A s = ∫ τ in (0 : ℝ)..s, α τ := fun s hs ↦
    int_clamp_eq le_rfl hs.1 (hs.2.trans ht.2)
  have hsolve : y t = Real.exp (-A t) * (y 0 + ∫ s in (0 : ℝ)..t, Real.exp (A s) * b₁ s) := by
    have he : Real.exp (-A t) * Real.exp (A t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : Real.exp (A t) * y t = y 0 + ∫ s in (0 : ℝ)..t, Real.exp (A s) * b₁ s := by
      linarith
    calc y t = (Real.exp (-A t) * Real.exp (A t)) * y t := by rw [he, one_mul]
      _ = Real.exp (-A t) * (Real.exp (A t) * y t) := by ring
      _ = _ := by rw [hmul]
  rw [hsolve, mul_add, hA_eq t ⟨ht.1, le_rfl⟩, ← intervalIntegral.integral_const_mul]
  congr 1; refine int_congr_Icc ht.1 fun s hs ↦ ?_
  have hsplit := (int_split_adj hs.1 hs.2 (hα.mono (Icc_subset_Icc_right ht.2))).symm
  dsimp only [b₁]
  rw [clampIcc_eq ⟨hs.1, hs.2.trans ht.2⟩, hA_eq s hs, ← mul_assoc, ← Real.exp_add, hsplit]
  congr 2; ring

private lemma gronwall_linear_continuous {T C₀ C₁ : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    {u : ℝ → ℝ} (hu_c : ContinuousOn u (Icc 0 T))
    (hineq : ∀ t ∈ Icc (0 : ℝ) T, u t ≤ C₀ + C₁ * t + C₁ * ∫ s in (0 : ℝ)..t, u s) :
    ∀ t ∈ Icc (0 : ℝ) T, u t ≤ (C₀ + C₁ * T) * Real.exp (C₁ * T) := by
  let u₁ := fun r ↦ u (clampIcc 0 T r)
  have hu₁ := cont_comp_clamp hT hu_c
  let intU : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u₁ s
  have hI_eq : ∀ t ∈ Icc (0 : ℝ) T, intU t = ∫ s in (0 : ℝ)..t, u s := fun t ht ↦
    int_clamp_eq le_rfl ht.1 ht.2
  let K := C₀ + C₁ * T
  have hK : 0 ≤ K := by positivity
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-C₁ * t) * (K + C₁ * intU t)
  have hΦ_d : ∀ t,
      HasDerivAt Φ (C₁ * Real.exp (-C₁ * t) * (u₁ t - (K + C₁ * intU t))) t := fun t ↦ by
    have hE : HasDerivAt (fun r ↦ Real.exp (-C₁ * r)) (Real.exp (-C₁ * t) * (-C₁)) t := by
      have harg : HasDerivAt (fun r ↦ -C₁ * r) (-C₁) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul (-C₁)
      exact harg.exp
    have hI : HasDerivAt (fun r ↦ K + C₁ * intU r) (C₁ * u₁ t) t :=
      (((hu₁.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul C₁).const_add K
    exact (hE.mul hI).congr_deriv (by ring)
  have hΦ_anti : AntitoneOn Φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hΦ_d t).continuousAt.continuousWithinAt) (fun t _ ↦ (hΦ_d t).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; have htm := Ioo_subset_Icc_self ht
    have hle : u t ≤ K + C₁ * intU t := by
      have h1 := hineq t htm; rw [← hI_eq t htm] at h1
      linarith [mul_le_mul_of_nonneg_left htm.2 hC₁]
    rw [show u₁ t = u t from congrArg u (clampIcc_eq htm)]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₁ (Real.exp_pos _).le) (sub_nonpos.mpr hle)
  intro t ht
  have hanti : Φ t ≤ K := by simpa [Φ, intU] using hΦ_anti ⟨le_rfl, hT⟩ ht ht.1
  have hbound : K + C₁ * intU t ≤ K * Real.exp (C₁ * t) := by
    have he : Real.exp (C₁ * t) * Real.exp (-C₁ * t) = 1 := by
      rw [← Real.exp_add, show C₁ * t + -C₁ * t = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (C₁ * t)).le
    have hlhs : Real.exp (C₁ * t) * Φ t = K + C₁ * intU t := by
      dsimp only [Φ]; linear_combination (K + C₁ * intU t) * he
    linarith
  have h1 := hineq t ht; rw [← hI_eq t ht] at h1
  have h3 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC₁)
  nlinarith [mul_le_mul_of_nonneg_left ht.2 hC₁]

private def runningSup (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((Function.uncurry φ) '' (Icc 0 1 ×ˢ Icc 0 t))

private lemma le_runningSup {T : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 1 ×ˢ Icc 0 T))
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t) :
    φ z s ≤ runningSup φ t :=
  le_csSup ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hφ.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2)))).bddAbove
    ⟨(z, s), ⟨hz, hs⟩, rfl⟩

private lemma runningSup_le {φ : ℝ → ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) t, φ z s ≤ C) : runningSup φ t ≤ C := by
  refine csSup_le (Nonempty.image _ ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, ht⟩) ?_
  rintro _ ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩; exact h z hz s hs

private lemma contOn_runningSup {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Icc 0 1 ×ˢ Icc 0 T)) :
    ContinuousOn (runningSup φ) (Icc 0 T) := by
  let cl : ℝ × ℝ → ℝ × ℝ := fun p ↦ (clampIcc 0 1 p.1, clampIcc 0 T p.2)
  have hcl_e : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T, cl p = p := fun p hp ↦
    Prod.ext (clampIcc_eq hp.1) (clampIcc_eq hp.2)
  let g : ℝ → (ℝ × ℝ) → ℝ := fun t q ↦ Function.uncurry φ (cl (q.1, t * q.2))
  have hg_c : Continuous (Function.uncurry g) :=
    hφ.comp_continuous ((((cont_clampIcc 0 1).comp continuous_fst).prodMk
      ((cont_clampIcc 0 T).comp continuous_snd)).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.mul (continuous_snd.comp continuous_snd))))
      fun _ ↦ ⟨clampIcc_mem zero_le_one _, clampIcc_mem hT _⟩
  have hsup_c : Continuous (fun t : ℝ ↦ sSup (g t '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    IsCompact.continuous_sSup (K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (f := g)
      (isCompact_Icc.prod isCompact_Icc) hg_c
  refine hsup_c.continuousOn.congr fun t ht ↦ ?_
  unfold runningSup; congr 1; ext y; constructor
  · rintro ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; have hs0 : s = 0 := le_antisymm hs.2 hs.1; subst hs0
      exact ⟨(z, 0), ⟨hz, le_rfl, zero_le_one⟩, by simp [g, hcl_e (z, 0) ⟨hz, le_rfl, hT⟩]⟩
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      refine ⟨(z, s / t), ⟨hz, div_nonneg hs.1 htp.le, (div_le_one htp).mpr hs.2⟩, ?_⟩
      simp only [g, mul_div_cancel₀ _ htp.ne']
      exact congrArg (Function.uncurry φ) (hcl_e (z, s) ⟨hz, hs.1, hs.2.trans ht.2⟩)
  · rintro ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩
    have htm : t * θ ∈ Icc (0 : ℝ) t := ⟨mul_nonneg ht.1 hθ.1, by nlinarith [ht.1, hθ.2]⟩
    exact ⟨(z, t * θ), ⟨hz, htm⟩,
      (congrArg (Function.uncurry φ) (hcl_e (z, t * θ) ⟨hz, htm.1, htm.2.trans ht.2⟩)).symm⟩

private lemma contOn_frbd_alpha_b {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T z : ℝ}
    (hX : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (hw : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T))
    (hz : z ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun s ↦ R.alphaRate ((w z s 3 + w z s 7) / 2) z) (Icc 0 T) ∧
    ContinuousOn (fun s ↦ -R.k₀ z * ((w z s 3 + w z s 7) / 2) +
      R.k₀ z * (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z) -
      R.k₀ z * (∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z)) (Icc 0 T) := by
  have hXc : ∀ k, ContinuousOn (fun s ↦ X z s k) (Icc 0 T) := fun k ↦
    (continuous_apply k).comp_continuousOn (contOn_slice_z hX hz)
  have hwc : ∀ m, ContinuousOn (fun s ↦ w z s m) (Icc 0 T) := fun m ↦
    (continuous_apply m).comp_continuousOn (contOn_slice_z hw hz)
  have hvc : ContinuousOn (fun s ↦ (w z s 3 + w z s 7) / 2) (Icc 0 T) :=
    ((hwc 3).add (hwc 7)).div_const 2
  exact ⟨continuousOn_const.mul
    ((((Real.continuous_sqrt.comp_continuousOn ((hvc.pow 2).add continuousOn_const)).div
      (R.hμ_cont.comp (hvc.prodMk continuousOn_const) fun _ _ ↦ ⟨trivial, hz⟩)
      fun s _ ↦ (R.hμ_pos _ hz).ne').add continuousOn_const).add continuousOn_const),
    ((continuousOn_const.mul hvc).add (continuousOn_const.mul
      (continuousOn_finsetSum _ fun i _ ↦ (hXc (.inr (.inl i))).div_const _))).sub
      (continuousOn_const.mul
        (continuousOn_finsetSum _ fun j _ ↦ (hXc (.inr (.inr j))).div_const _))⟩

/-- Exact integrating-factor representation of the FrBD internal force
`f(z, t) = X(z, t, .inl ())` along any generalised solution with `F = frbdRiemannSource R`. -/
theorem frbd_integrating_factor_eq {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let v : ℝ → ℝ := fun s ↦ (w z s 3 + w z s 7) / 2
    let α : ℝ → ℝ := fun s ↦ R.alphaRate (v s) z
    let b : ℝ → ℝ := fun s ↦
      -R.k₀ z * v s + R.k₀ z * (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z) -
        R.k₀ z * (∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z)
    X z t (.inl ()) =
      Real.exp (-(∫ τ in (0 : ℝ)..t, α τ)) * X₀ z (.inl ()) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(∫ τ in s..t, α τ)) * b s := by
  intro v α b
  obtain ⟨hα_c, hb_c⟩ := contOn_frbd_alpha_b R hsol.cont_X hsol.cont_w hz
  have hX0 : X z 0 (.inl ()) = X₀ z (.inl ()) := by
    simpa using hsol.ode_eq z hz 0 ⟨le_rfl, hT⟩ (.inl ())
  have hode : ∀ s ∈ Icc (0 : ℝ) T, X z s (.inl ()) = X z 0 (.inl ()) +
      ∫ r in (0 : ℝ)..s, (-α r * X z r (.inl ()) + b r) := fun s hs ↦ by
    rw [hX0, hsol.ode_eq z hz s hs (.inl ())]; congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [frbdRiemannSource_inl_eq]; dsimp only [v, α, b]; ring
  have hXf : ContinuousOn (fun s ↦ X z s (.inl ())) (Icc 0 T) :=
    (continuous_apply (.inl () : FrBDIdx n₁ n₂)).comp_continuousOn (contOn_slice_z hsol.cont_X hz)
  have hres := linear_ode_integrating_factor hT hXf hα_c hb_c hode t ht
  rwa [hX0] at hres

private lemma dissipative_ode_abs_bound {T : ℝ} (hT : 0 ≤ T) {y α b g : ℝ → ℝ}
    (hy_c : ContinuousOn y (Icc 0 T)) (hα_c : ContinuousOn α (Icc 0 T))
    (hb_c : ContinuousOn b (Icc 0 T)) (hg_c : ContinuousOn g (Icc 0 T))
    (hα_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ α s) {C : ℝ}
    (hb_bd : ∀ s ∈ Icc (0 : ℝ) T, |b s| ≤ C * g s)
    (hy : ∀ t ∈ Icc (0 : ℝ) T, y t = y 0 + ∫ s in (0 : ℝ)..t, (-α s * y s + b s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : |y t| ≤ |y 0| + C * ∫ s in (0 : ℝ)..t, g s := by
  have hif := linear_ode_integrating_factor hT hy_c hα_c hb_c hy t ht
  have hexp_le : ∀ s ∈ Icc (0 : ℝ) t, Real.exp (-(∫ τ in s..t, α τ)) ≤ 1 := fun s hs ↦ by
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)
    exact intervalIntegral.integral_nonneg hs.2
      fun r hr ↦ hα_nn r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have h0_le : |Real.exp (-(∫ τ in (0 : ℝ)..t, α τ)) * y 0| ≤ |y 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hexp_le 0 ⟨le_rfl, ht.1⟩)
  have hI : ContinuousOn (fun s ↦ ∫ τ in s..t, α τ) (Icc 0 t) :=
    contOn_param_int continuousOn_id continuousOn_const
      (hα_c.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p.1 ∈ Icc (0 : ℝ) t ∧ p.2 ∈ Icc p.1 t) ↦
        ⟨hp.1.1.trans hp.2.1, hp.2.2.trans ht.2⟩) fun _ hs ↦ hs.2
  have hint_c : ContinuousOn (fun s ↦ |Real.exp (-(∫ τ in s..t, α τ)) * b s|) (Icc 0 t) :=
    continuous_abs.comp_continuousOn
      ((Real.continuous_exp.comp_continuousOn hI.neg).mul (hb_c.mono (Icc_subset_Icc_right ht.2)))
  have hg_int : IntervalIntegrable g volume 0 t :=
    (hg_c.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hint_le : |∫ s in (0 : ℝ)..t, Real.exp (-(∫ τ in s..t, α τ)) * b s| ≤
      C * ∫ s in (0 : ℝ)..t, g s := calc
    _ ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(∫ τ in s..t, α τ)) * b s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, C * g s :=
      intervalIntegral.integral_mono_on ht.1
        (hint_c.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable (hg_int.const_mul C)
        fun s hs ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hexp_le s hs)).trans
            (hb_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hif]; exact (abs_add_le _ _).trans (add_le_add h0_le hint_le)

/-- Unconditional dissipative linear growth bound on the FrBD ODE subsystem along any generalised
solution: `C_X` depends only on `R` and requires no
growth assumption on `μ(v, z)` or `g(v, z)`. -/
theorem frbd_dissipative_c0_estimate {n₁ n₂ : ℕ} (R : KelvinVoigtRheology n₁ n₂) :
    ∃ C_X > 0, ∀ {nU : ℕ} {lam : Fin 4 → ℝ}
      {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
      {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
      {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
      {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}, 0 ≤ T →
      IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w T →
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
        l1NormX (X z t) ≤ l1NormX (X₀ z) +
          C_X * ∫ s in (0 : ℝ)..t, l1NormState (X z s) (w z s) := by
  obtain ⟨K₀, hK₀_pos, B, hB_pos, hBk_bd, hB1, hB2⟩ := rheology_coeff_bounds R
  refine ⟨K₀ * (1 + B) + (n₁ + n₂ : ℝ) * B, by positivity, ?_⟩
  intro nU lam Gsrc H U X₀ w₀ X w T hT hsol z hz t ht
  have hX_c : ∀ k, ContinuousOn (fun s ↦ X z s k) (Icc 0 T) := fun k ↦
    (continuous_apply k).comp_continuousOn (contOn_slice_z hsol.cont_X hz)
  have hS_c : ContinuousOn (fun s ↦ l1NormState (X z s) (w z s)) (Icc 0 T) :=
    (cont_l1X.comp_continuousOn (contOn_slice_z hsol.cont_X hz)).add
      (cont_l1W.comp_continuousOn (contOn_slice_z hsol.cont_w hz))
  have hX0_eq : ∀ k, X z 0 k = X₀ z k := fun k ↦ by
    simpa using hsol.ode_eq z hz 0 ⟨le_rfl, hT⟩ k
  obtain ⟨hα_c, hb_c⟩ := contOn_frbd_alpha_b R hsol.cont_X hsol.cont_w hz
  let b : ℝ → ℝ := fun s ↦ -R.k₀ z * ((w z s 3 + w z s 7) / 2) +
    R.k₀ z * (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z) -
    R.k₀ z * (∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z)
  have hf_bd : |X z t (.inl ())| ≤ |X₀ z (.inl ())| +
      K₀ * (1 + B) * ∫ s in (0 : ℝ)..t, l1NormState (X z s) (w z s) := by
    have h := dissipative_ode_abs_bound (b := b) (C := K₀ * (1 + B)) hT (hX_c (.inl ())) hα_c hb_c
      hS_c (fun s _ ↦ R.alphaRate_nonneg _ hz) (fun s _ ↦ by
        have hv_le : |(w z s 3 + w z s 7) / 2| ≤ l1NormW (w z s) := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith [abs_add_le (w z s 3) (w z s 7), abs_le_l1W (w z s) 3, abs_le_l1W (w z s) 7]
        have hs1 : |∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z| ≤
            B * ∑ i : Fin n₁, |X z s (.inr (.inl i))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_div, abs_of_pos (R.hτ₁_pos i z hz), div_eq_mul_inv, mul_comm, ← one_div]
            exact mul_le_mul_of_nonneg_right (hB1 i z hz).1 (abs_nonneg _)
        have hs2 : |∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z| ≤
            B * ∑ j : Fin n₂, |X z s (.inr (.inr j))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_div, abs_of_pos (R.hτ₂_pos j z hz), div_eq_mul_inv, mul_comm, ← one_div]
            exact mul_le_mul_of_nonneg_right (hB2 j z hz).1 (abs_nonneg _)
        have hsum12 := l1NormX_sum_split (X z s)
        have hbfac : b s = R.k₀ z * (-((w z s 3 + w z s 7) / 2) +
            (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z) -
            ∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z) := by dsimp only [b]; ring
        rw [hbfac, abs_mul, abs_of_pos (R.hk₀_pos z hz)]
        have htri : |-((w z s 3 + w z s 7) / 2) +
            (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z) -
            ∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z| ≤
            (1 + B) * l1NormState (X z s) (w z s) := by
          have t1 := abs_sub (-((w z s 3 + w z s 7) / 2) +
            ∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z)
            (∑ j : Fin n₂, X z s (.inr (.inr j)) / R.τ₂ j z)
          have t2 := abs_add_le (-((w z s 3 + w z s 7) / 2))
            (∑ i : Fin n₁, X z s (.inr (.inl i)) / R.τ₁ i z)
          rw [abs_neg] at t2; rw [l1NormState_def]
          nlinarith [abs_nonneg (X z s (.inl ())), l1X_nn (X z s), l1W_nn (w z s)]
        exact (mul_le_mul (hBk_bd z hz) htri (abs_nonneg _) hK₀_pos.le).trans_eq (by ring))
      (fun s hs ↦ by
        rw [hX0_eq, hsol.ode_eq z hz s hs (.inl ())]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [frbdRiemannSource_inl_eq]; dsimp only [b]; ring) ht
    rwa [hX0_eq] at h
  have h1i : ∀ i : Fin n₁, |X z t (.inr (.inl i))| ≤ |X₀ z (.inr (.inl i))| +
      B * ∫ s in (0 : ℝ)..t, l1NormState (X z s) (w z s) := fun i ↦ by
    have h := dissipative_ode_abs_bound (C := B) hT (hX_c (.inr (.inl i))) continuousOn_const
      ((hX_c (.inl ())).div_const (R.c₁ i z)) hS_c
      (fun _ _ ↦ div_nonneg zero_le_one (R.hτ₁_pos i z hz).le)
      (fun s _ ↦ by
        rw [abs_div, abs_of_pos (R.hc₁_pos i z hz), div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul (hB1 i z hz).2 ((abs_le_l1X (X z s) (.inl ())).trans (l1X_le_S _ _))
          (abs_nonneg _) hB_pos.le)
      (fun s hs ↦ by
        rw [hX0_eq, hsol.ode_eq z hz s hs (.inr (.inl i))]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        change -X z r (.inr (.inl i)) / R.τ₁ i z + X z r (.inl ()) / R.c₁ i z = _; ring) ht
    rwa [hX0_eq] at h
  have h2j : ∀ j : Fin n₂, |X z t (.inr (.inr j))| ≤ |X₀ z (.inr (.inr j))| +
      B * ∫ s in (0 : ℝ)..t, l1NormState (X z s) (w z s) := fun j ↦ by
    have h := dissipative_ode_abs_bound (C := B) hT (hX_c (.inr (.inr j))) continuousOn_const
      (b := fun s ↦ -X z s (.inl ()) / R.c₂ j z) ((hX_c (.inl ())).neg.div_const (R.c₂ j z)) hS_c
      (fun _ _ ↦ div_nonneg zero_le_one (R.hτ₂_pos j z hz).le)
      (fun s _ ↦ by
        rw [abs_div, abs_neg, abs_of_pos (R.hc₂_pos j z hz), div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul (hB2 j z hz).2 ((abs_le_l1X (X z s) (.inl ())).trans (l1X_le_S _ _))
          (abs_nonneg _) hB_pos.le)
      (fun s hs ↦ by
        rw [hX0_eq, hsol.ode_eq z hz s hs (.inr (.inr j))]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        change -X z r (.inr (.inr j)) / R.τ₂ j z - X z r (.inl ()) / R.c₂ j z = _; ring) ht
    rwa [hX0_eq] at h
  rw [l1NormX_sum_split (X z t), l1NormX_sum_split (X₀ z)]
  have hs1 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1i i).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul])
  have hs2 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h2j j).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul])
  linarith

/-- Global existence and uniqueness of generalised solutions for the hyperbolic ODE-PDE system
with distributed FrBD friction under global linear growth of `G`. -/
theorem thm_global_wellPosedness {n₁ n₂ nU : ℕ} (R : KelvinVoigtRheology n₁ n₂)
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    (hF_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      frbdRiemannSource R q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hF_lip : ∀ M ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormX (frbdRiemannSource R X₁ w₁ z - frbdRiemannSource R X₂ w₂ z) ≤
          L_F * l1NormState (X₁ - X₂) (w₁ - w₂))
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_lin : ∃ M_G ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X w,
      l1NormW (Gsrc X w z) ≤ M_G + L_G * l1NormState X w)
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    {U : ℝ → Fin nU → ℝ} (hU_cont : ContinuousOn U (Ici 0))
    (hH_bd : ∃ M_H ≥ 0, ∀ t ≥ 0, l1NormW (H 0 0 (U t)) ≤ M_H)
    {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1)) (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0)) :
    ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) := by
  obtain ⟨M_G, hMG_nn, L_G, hLG_nn, hG_grow⟩ := hG_lin
  obtain ⟨L_H, hLH_nn, hHL⟩ := hH_lip
  obtain ⟨M_H, hMH_nn, hU_bd⟩ := hH_bd
  obtain ⟨C_X, hCX_pos, hX_est⟩ := frbd_dissipative_c0_estimate R
  obtain ⟨X, w, htMax_pos, hbefore, _, huniq, hblow⟩ :=
    thm_local_wellPosedness hlam hF_cont hG_cont hF_lip hG_lip hH_cont ⟨L_H, hLH_nn, hHL⟩
      hU_cont ⟨M_H, hMH_nn, hU_bd⟩ hX₀_cont hw₀_cont hcompat
  let tMax := maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀
  have htMax_top : tMax = ⊤ := by
    by_contra hfin
    have htMax_p : 0 < tMax.toReal := ENNReal.toReal_pos htMax_pos.ne' hfin
    have hofR : ENNReal.ofReal tMax.toReal = tMax := ENNReal.ofReal_toReal hfin
    obtain ⟨γ, hγ_pos, hLγ, _⟩ := exists_rescaledH_contraction hLH_nn hHL
    let L_γ := L_H * Real.exp (-γ)
    have hLγ_nn : 0 ≤ L_γ := by positivity
    let lamMax := ∑ i : Fin 4, lam i
    have hlamMax_nn : 0 ≤ lamMax := Finset.sum_nonneg fun i _ ↦ (hlam i).le
    let w0t : ℝ → Fin 8 → ℝ := fun z ↦ expRescale γ z (w₀ z)
    have hw0t_c := contOn_expRescale γ hw₀_cont
    let C₀_init := c0NormState X₀ w0t
    have hC0i_nn : 0 ≤ C₀_init := c0_nonneg hX₀_cont hw0t_c
    let Gt_M := Real.exp γ * M_G
    let Gt_L := Real.exp γ * L_G + γ * lamMax
    have hGtM_nn : 0 ≤ Gt_M := by positivity
    have hGtL_nn : 0 ≤ Gt_L := by positivity
    have hGt_grow : ∀ z ∈ Icc (0 : ℝ) 1, ∀ Xv wv,
        l1NormW (rescaledG lam γ Gsrc Xv wv z) ≤ Gt_M + Gt_L * l1NormState Xv wv :=
      fun z hz Xv wv ↦ l1NormW_rescaledG_le_of_linearGrowth hlam hγ_pos.le hLG_nn hG_grow hz Xv wv
    let C₀_ap : ℝ := 17 * C₀_init + 16 * M_H
    let C₁_ap : ℝ := C_X + 16 * Gt_M + 16 * Gt_L
    have hC0ap_nn : 0 ≤ C₀_ap := by positivity
    have hC1ap_nn : 0 ≤ C₁_ap := by positivity
    let B_ap : ℝ := (C₀_ap + C₁_ap * tMax.toReal) * Real.exp (C₁_ap * tMax.toReal)
    have hbound : ∀ T, 0 ≤ T → T < tMax.toReal →
        c0NormState (fun z ↦ X z T) (fun z ↦ w z T) ≤ B_ap := by
      intro T hT hTlt
      have hT_lt : ENNReal.ofReal T < tMax :=
        hofR ▸ (ENNReal.ofReal_lt_ofReal_iff htMax_p).mpr hTlt
      have hsol := hbefore T hT hT_lt
      have hsol_t := isGeneralisedSolutionOn_rescaled hlam γ hG_cont hsol
      let wt : ℝ → ℝ → Fin 8 → ℝ := fun z t ↦ expRescale γ z (w z t)
      let φX : ℝ → ℝ → ℝ := fun z s ↦ l1NormX (X z s)
      let φW : ℝ → ℝ → ℝ := fun z s ↦ l1NormW (wt z s)
      have hX_j : ContinuousOn (Function.uncurry φX) (Icc 0 1 ×ˢ Icc 0 T) :=
        cont_l1X.comp_continuousOn (continuousOn_pi.mpr hsol_t.cont_X)
      have hW_j : ContinuousOn (Function.uncurry φW) (Icc 0 1 ×ˢ Icc 0 T) :=
        cont_l1W.comp_continuousOn (continuousOn_pi.mpr hsol_t.cont_w)
      let Xstar : ℝ → ℝ := runningSup φX
      let Wstar : ℝ → ℝ := runningSup φW
      let Ystar : ℝ → ℝ := fun t ↦ Xstar t + Wstar t
      have hYs_c : ContinuousOn Ystar (Icc 0 T) :=
        (contOn_runningSup hT hX_j).add (contOn_runningSup hT hW_j)
      have hWs_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Wstar t := fun t ht ↦
        (l1W_nn _).trans (le_runningSup hW_j ⟨le_rfl, zero_le_one⟩ ht ⟨le_rfl, ht.1⟩)
      have hYs_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Ystar t := fun t ht ↦
        add_nonneg ((l1X_nn _).trans
          (le_runningSup hX_j ⟨le_rfl, zero_le_one⟩ ht ⟨le_rfl, ht.1⟩)) (hWs_nn t ht)
      have hS_le_Ys : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T,
          l1NormState (X z s) (wt z s) ≤ Ystar s := fun z hz s hs ↦
        add_le_add (le_runningSup hX_j hz hs ⟨hs.1, le_rfl⟩)
          (le_runningSup hW_j hz hs ⟨hs.1, le_rfl⟩)
      have hYs_int : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
          IntervalIntegrable Ystar volume a b := fun a b ha hb ↦
        (hYs_c.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hXstar_ineq : ∀ t ∈ Icc (0 : ℝ) T,
           Xstar t ≤ C₀_init + C_X * ∫ s in (0 : ℝ)..t, Ystar s := by
        intro t ht; refine runningSup_le ht.1 fun z hz r hr ↦ ?_
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
        have h1 := hX_est hT hsol z hz r hrT
        have hX0_bd : l1NormX (X₀ z) ≤ C₀_init :=
          (l1X_le_S _ _).trans (l1State_le_c0 hX₀_cont hw0t_c hz)
        have hS_c : ContinuousOn (fun s ↦ l1NormState (X z s) (w z s)) (Icc 0 r) :=
          ((cont_l1X.comp_continuousOn (contOn_slice_z hsol.cont_X hz)).add
            (cont_l1W.comp_continuousOn (contOn_slice_z hsol.cont_w hz))).mono
            (Icc_subset_Icc_right hrT.2)
        have h2 : (∫ s in (0 : ℝ)..r, l1NormState (X z s) (w z s)) ≤ ∫ s in (0 : ℝ)..t, Ystar s :=
          (intervalIntegral.integral_mono_on hr.1
            (hS_c.mono (by rw [uIcc_of_le hr.1])).intervalIntegrable
            (hYs_int 0 r ⟨le_rfl, hT⟩ hrT) fun s hs ↦ by
              have hsw := (l1W_expRescale hγ_pos.le hz (w z s)).1
              have hst := hS_le_Ys z hz s ⟨hs.1, hs.2.trans hrT.2⟩
              rw [l1NormState_def] at hst ⊢; linarith).trans
          (int_mono_sub le_rfl hr.1 hr.2 (fun s hs ↦ hYs_nn s ⟨hs.1, hs.2.trans ht.2⟩)
            (hYs_int 0 t ⟨le_rfl, hT⟩ ht))
        change l1NormX (X z r) ≤ _; nlinarith [hCX_pos]
      have hWstar_ineq : ∀ t ∈ Icc (0 : ℝ) T,
          Wstar t ≤ 16 * (C₀_init + M_H) + 16 * Gt_M * t +
            16 * Gt_L * ∫ s in (0 : ℝ)..t, Ystar s := by
        intro t ht
        have hW_half : Wstar t ≤ 8 * (C₀_init + M_H + 2 * L_γ * Wstar t +
            Gt_M * t + Gt_L * ∫ s in (0 : ℝ)..t, Ystar s) := by
          refine runningSup_le ht.1 fun z hz r hr ↦ ?_
          have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
          have hcomp : ∀ (m : Fin 8) (a : ℝ), 0 ≤ a → a ≤ r →
              (∀ s ∈ Icc a r, charM lam m z r s ∈ Icc (0 : ℝ) 1) →
              |∫ s in a..r, rescaledG lam γ Gsrc (X (charM lam m z r s) s)
                (wt (charM lam m z r s) s) (charM lam m z r s) m| ≤
                Gt_M * t + Gt_L * ∫ s in (0 : ℝ)..t, Ystar s := fun m a ha har hchm ↦ by
            have hGc := cont_along (contOn_rescaledG lam γ hG_cont) hsol_t.cont_X (w := wt)
              hsol_t.cont_w ((cont_charM lam m).comp ((continuous_const (y := (z, r))).prodMk
                continuous_id)) (fun s hs ↦ ⟨hchm s hs, ha.trans hs.1, hs.2.trans hrT.2⟩) m
            have h1 : |∫ s in a..r, rescaledG lam γ Gsrc (X (charM lam m z r s) s)
                (wt (charM lam m z r s) s) (charM lam m z r s) m| ≤
                ∫ s in a..r, (Gt_M + Gt_L * Ystar s) :=
              (intervalIntegral.abs_integral_le_integral_abs har).trans <|
                intervalIntegral.integral_mono_on har
                  ((continuous_abs.comp_continuousOn hGc).mono
                    (by rw [uIcc_of_le har])).intervalIntegrable
                  (intervalIntegrable_const.add
                    ((hYs_int a r ⟨ha, har.trans hrT.2⟩ hrT).const_mul Gt_L))
                  fun s hs ↦ (abs_le_l1W _ m).trans <| (hGt_grow _ (hchm s hs) _ _).trans <| by
                    nlinarith [hS_le_Ys _ (hchm s hs) s ⟨ha.trans hs.1, hs.2.trans hrT.2⟩]
            have h2 := int_mono_sub (f := fun s ↦ Gt_M + Gt_L * Ystar s) ha har hr.2
              (fun s hs ↦ add_nonneg hGtM_nn (mul_nonneg hGtL_nn
                (hYs_nn s ⟨hs.1, hs.2.trans ht.2⟩)))
              (intervalIntegrable_const.add ((hYs_int 0 t ⟨le_rfl, hT⟩ ht).const_mul Gt_L))
            have h3 : (∫ s in (0 : ℝ)..t, (Gt_M + Gt_L * Ystar s)) =
                Gt_M * t + Gt_L * ∫ s in (0 : ℝ)..t, Ystar s := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                ((hYs_int 0 t ⟨le_rfl, hT⟩ ht).const_mul Gt_L),
                intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
              simp [smul_eq_mul]; ring
            linarith
          have hbc : ∀ τ ∈ Icc (0 : ℝ) r,
              l1NormW (rescaledH γ H (wPos (wt 1 τ)) (wNeg (wt 0 τ)) (U τ)) ≤
                M_H + 2 * L_γ * Wstar t := fun τ hτ ↦ by
            have htri := l1W_add_le
              (rescaledH γ H (wPos (wt 1 τ)) (wNeg (wt 0 τ)) (U τ) -
                rescaledH γ H (wPos 0) (wNeg 0) (U τ)) (rescaledH γ H (wPos 0) (wNeg 0) (U τ))
            rw [sub_add_cancel] at htri
            have h0 : l1NormW (rescaledH γ H (wPos 0) (wNeg 0) (U τ)) ≤ M_H := by
              simpa only [rescaledH_zero] using hU_bd τ hτ.1
            have hlip := rescaledH_diff_le γ hLH_nn hHL (w₁1 := wt 1 τ) (w₂1 := 0)
              (w₁0 := wt 0 τ) (w₂0 := 0) (C := Wstar t)
              (by simpa using le_runningSup hW_j ⟨zero_le_one, le_rfl⟩ ht ⟨hτ.1, hτ.2.trans hr.2⟩)
              (by simpa using le_runningSup hW_j ⟨le_rfl, zero_le_one⟩ ht ⟨hτ.1, hτ.2.trans hr.2⟩)
              (U τ)
            change _ ≤ 2 * L_γ * Wstar t at hlip; linarith
          change l1NormW (wt z r) ≤ _
          refine l1NormW_le_eight_mul fun m ↦ ?_
          have hp : wt z r m = _ := hsol_t.pde_coord_eq hz hrT m
          rw [hp]; split_ifs with hτ
          · have h0 : |w0t (charM lam m z r 0) m| ≤ C₀_init := (abs_le_l1W _ m).trans <|
              (l1W_le_S (X₀ _) _).trans (l1State_le_c0 hX₀_cont hw0t_c
                (charM_mem_le hlam m hz ⟨le_rfl, hr.1⟩ hτ))
            have hi := hcomp m 0 le_rfl hr.1 fun s hs ↦ charM_mem_le hlam m hz hs hτ
            change |w0t (charM lam m z r 0) m + _| ≤ _
            exact (abs_add_le _ _).trans (by nlinarith [hMH_nn, hLγ_nn, hWs_nn t ht])
          · push Not at hτ; have ht₀ := hitM_le hlam m hz r
            have hb := (abs_le_l1W _ m).trans (hbc _ ⟨hτ.le, ht₀⟩)
            have hi := hcomp m _ hτ.le ht₀ fun s hs ↦ charM_mem_ge hlam m hz hs
            exact (abs_add_le _ _).trans (by linarith [hC0i_nn])
        have : L_γ ≤ 1 / 64 := hLγ; nlinarith [hWs_nn t ht]
      have hY_gron := gronwall_linear_continuous hT hC0ap_nn hC1ap_nn hYs_c fun t ht ↦ by
        have h1 := hXstar_ineq t ht; have h2 := hWstar_ineq t ht
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Ystar s :=
          intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hYs_nn s ⟨hs.1, hs.2.trans ht.2⟩
        dsimp only [Ystar, C₀_ap, C₁_ap]; nlinarith [ht.1]
      have hYT : Ystar T ≤ B_ap := (hY_gron T ⟨hT, le_rfl⟩).trans <|
        mul_le_mul (by nlinarith [hTlt]) (Real.exp_le_exp.mpr (by nlinarith [hTlt]))
          (Real.exp_pos _).le (by positivity)
      refine (c0_le_iff (contOn_slice_t hsol.cont_X ⟨hT, le_rfl⟩)
        (contOn_slice_t hsol.cont_w ⟨hT, le_rfl⟩)).mpr fun z hz ↦ ?_
      have h1 := hS_le_Ys z hz T ⟨hT, le_rfl⟩
      have h2 := (l1W_expRescale hγ_pos.le hz (w z T)).1
      rw [l1NormState_def] at h1 ⊢; linarith
    obtain ⟨t, ht_ge, ht_ioo⟩ := ((Filter.tendsto_atTop.mp (hblow hfin)) (B_ap + 1)).and
      (Ioo_mem_nhdsLT htMax_p) |>.exists
    linarith [hbound t ht_ioo.1.le ht_ioo.2]
  have hall : ∀ T : ℝ,
      ENNReal.ofReal T < maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀ :=
    fun T ↦ by change ENNReal.ofReal T < tMax; rw [htMax_top]; exact ENNReal.ofReal_lt_top
  exact ⟨X, w, fun T hT _ ↦ hbefore T hT (hall T),
    fun T hT X' w' hsol' z hz t ht ↦ huniq T hT (hall T) X' w' hsol' z hz t ht⟩

end Papers.arxiv_2610_22189
