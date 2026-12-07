module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2606_02635.Defs

/-!
# Hilger Nabla Integral and Variation of Parameters on `ℙ_{α, β}`

This module defines the Hilger nabla integral `∫_0^t g(s) ∇s` on the periodic dash-gap time scale
`ℙ_{α, β}` (`arXiv:2606.02635`, Section 4), proves the fundamental theorem of nabla calculus
(`nablaIntegral_nablaDeriv_eq_sub` and `hasNablaDerivAt_nablaIntegral`), and derives the
variation-of-parameters representation (`variation_of_parameters_nabla`) for
solutions of `x^∇(t) - λ x(t) = q(t)`.

## Main declarations

- `Papers.arxiv_2606_02635.nablaIntegral`: Hilger nabla integral `∫_0^t g(s) ∇s` on `ℙ_{α, β}`.
- `Papers.arxiv_2606_02635.nablaIntegral_nablaDeriv_eq_sub`: fundamental theorem recovering
  `F(t) - F(0)` from `∫_0^t F^∇(s) ∇s`.
- `Papers.arxiv_2606_02635.variation_of_parameters_nabla`: variation-of-parameters formula
  `φ(t) = φ(0) ê_λ(t, 0) + ê_λ(t, 0) ∫_0^t q(s) / ê_λ(ρ(s), 0) ∇s`.
- `Papers.arxiv_2606_02635.hasNablaDerivAt_nablaIntegral`: nabla differentiation of the
  indefinite nabla integral `t ↦ ∫_0^t h(s) ∇s`.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 4.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Hilger Nabla Integral and Variation of Parameters -/

/-- Hilger nabla integral `∫_0^t g(s) ∇s` on `timeScale α β` for `t ≥ 0`. -/
noncomputable def nablaIntegral (α β : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (stepIndex α β t),
      (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), g s) +
    ∑ m ∈ Finset.range (stepIndex α β t),
      (β : ℂ) * g (((m + 1 : ℕ) : ℝ) * (α + β)) +
    ∫ s in ((stepIndex α β t : ℝ) * (α + β))..t, g s

theorem nablaIntegral_def (α β : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    nablaIntegral α β g t =
      ∑ m ∈ Finset.range (stepIndex α β t),
          (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), g s) +
        ∑ m ∈ Finset.range (stepIndex α β t),
          (β : ℂ) * g (((m + 1 : ℕ) : ℝ) * (α + β)) +
        ∫ s in ((stepIndex α β t : ℝ) * (α + β))..t, g s := by rfl

/-- The nabla integral from `0` to `0` vanishes. -/
@[simp, grind =]
theorem nablaIntegral_zero (α β : ℝ) (g : ℝ → ℂ) : nablaIntegral α β g 0 = 0 := by
  simp [nablaIntegral]

/-- Expansion of `nablaIntegral` at `t = k (α + β) + j` for `j ∈ [0, α]`. -/
theorem nablaIntegral_add_offset {α β j : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℂ) (k : ℕ)
    (hj : j ∈ Set.Icc 0 α) :
    nablaIntegral α β g ((k : ℝ) * (α + β) + j) =
      ∑ m ∈ Finset.range k, (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), g s) +
        ∑ m ∈ Finset.range k, (β : ℂ) * g (((m + 1 : ℕ) : ℝ) * (α + β)) +
        ∫ s in ((k : ℝ) * (α + β))..((k : ℝ) * (α + β) + j), g s := by
  simp [nablaIntegral, stepIndex_add_offset hα hβ k hj]

/-- Evaluation of `nablaIntegral` on real-valued integrands coerced to `ℂ`. -/
theorem nablaIntegral_ofReal (α β : ℝ) (M : ℝ → ℝ) (t : ℝ) :
    nablaIntegral α β (fun s ↦ (M s : ℂ)) t =
      ((∑ m ∈ Finset.range (stepIndex α β t),
          (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), M s) +
        ∑ m ∈ Finset.range (stepIndex α β t),
          β * M (((m + 1 : ℕ) : ℝ) * (α + β)) +
        ∫ s in ((stepIndex α β t : ℝ) * (α + β))..t, M s : ℝ) : ℂ) := by
  simp [nablaIntegral, intervalIntegral.integral_ofReal]

/-- Closed `m`-th continuous dash interval `[m (α + β), m (α + β) + α]`. -/
abbrev dashIcc (α β : ℝ) (m : ℕ) : Set ℝ :=
  Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)

/-- Half-open `m`-th continuous dash interval `(m (α + β), m (α + β) + α]`. -/
abbrev dashIoc (α β : ℝ) (m : ℕ) : Set ℝ :=
  Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)

lemma dashIcc_subset_timeScale {α β : ℝ} (m : ℕ) : dashIcc α β m ⊆ timeScale α β :=
  fun _ hs ↦ by rw [timeScale_def]; exact Set.mem_iUnion.mpr ⟨m, hs⟩

lemma mem_dashIcc_stepIndex {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ∈ timeScale α β) : t ∈ dashIcc α β (stepIndex α β t) := by
  have hj := stepOffset_mem_Icc hα hβ ht; have ht_eq := stepIndex_mul_add_stepOffset α β t
  exact ⟨by linarith [hj.1, ht_eq], by linarith [hj.2, ht_eq]⟩

lemma stepIndex_of_mem_dashIcc {α β s : ℝ} {m : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s ∈ dashIcc α β m) : stepIndex α β s = m := by
  have hs_eq : s = (m : ℝ) * (α + β) + (s - (m : ℝ) * (α + β)) := by ring
  conv_lhs => rw [hs_eq]
  exact stepIndex_add_offset hα hβ m ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma stepOffset_of_mem_dashIcc {α β s : ℝ} {m : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s ∈ dashIcc α β m) : stepOffset α β s = s - (m : ℝ) * (α + β) := by
  have hs_eq : s = (m : ℝ) * (α + β) + (s - (m : ℝ) * (α + β)) := by ring
  conv_lhs => rw [hs_eq]
  exact stepOffset_add_offset hα hβ m ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma nablaExp_backwardJump_of_mem_dashIoc {α β s : ℝ} {lam : ℂ} {m : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hs : s ∈ dashIoc α β m) :
    nablaExp α β lam (backwardJump α β s) =
      nablaBase α β lam ^ m * Complex.exp (lam * ((s - (m : ℝ) * (α + β) : ℝ) : ℂ)) := by
  have hsj : s - (m : ℝ) * (α + β) ∈ Set.Ioc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs_eq : s = (m : ℝ) * (α + β) + (s - (m : ℝ) * (α + β)) := by ring
  conv_lhs => rw [hs_eq]
  rw [backwardJump_of_pos_offset hα hβ m hsj,
    nablaExp_add_offset hα hβ lam m (Set.Ioc_subset_Icc_self hsj)]

lemma isNablaDifferentiableOn_of_hasNablaDerivAt {α β : ℝ} {f df : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hf : ∀ t ∈ timeScale α β, HasNablaDerivAt α β f (df t) t) :
    IsNablaDifferentiableOn α β f ∧ ∀ t ∈ timeScale α β, nablaDeriv α β f t = df t := by
  have hnd : ∀ t ∈ timeScale α β, nablaDeriv α β f t = df t :=
    fun t ht ↦ (hf t ht).nablaDeriv_eq hα hβ ht
  exact ⟨(isNablaDifferentiableOn_iff α β f).mpr fun t ht ↦ hnd t ht ▸ hf t ht, hnd⟩

lemma continuousOn_timeScale_of_piecewise {α β : ℝ} {E : Type*} [TopologicalSpace E]
    (hα : 0 < α) (hβ : 0 < β) {f : ℝ → E}
    (hf : ∀ k : ℕ, ∃ G : ℝ → E, ContinuousOn G (dashIcc α β k) ∧ Set.EqOn f G (dashIcc α β k)) :
    ContinuousOn f (timeScale α β) := by
  intro t ht; have ht_Ik := mem_dashIcc_stepIndex hα hβ ht
  obtain ⟨G, hG_cont, hG_eq⟩ := hf (stepIndex α β t)
  rw [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ ht_Ik]
  exact (hG_cont t ht_Ik).congr hG_eq (hG_eq ht_Ik)

lemma hasNablaDerivAt_of_piecewise {α β : ℝ} {f df : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β)
    (hF : ∀ k : ℕ, ∃ F : ℝ → ℂ,
      Set.EqOn f F (dashIcc α β k) ∧ ∀ s ∈ dashIcc α β k, HasDerivAt F (df s) s)
    (hjump : ∀ k : ℕ, 1 ≤ k → df ((k : ℝ) * (α + β)) =
      (f ((k : ℝ) * (α + β)) - f (((k - 1 : ℕ) : ℝ) * (α + β) + α)) / (β : ℂ)) :
    ∀ t ∈ timeScale α β, HasNablaDerivAt α β f (df t) t := by
  intro t ht; have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t; set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  obtain ⟨Fk, hEqOn, hFk⟩ := hF k; have ht_Ik := mem_dashIcc_stepIndex hα hβ ht
  rcases eq_or_lt_of_le hj.1 with heq | hlt
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have ht0 : t = 0 := by rw [ht_eq, hk0, ← heq]; simp
      have hs_Ik : ∀ s ∈ Set.Icc 0 α, s ∈ dashIcc α β k := fun s hs ↦ by simpa [hk0] using hs
      rw [ht0, hasNablaDerivAt_zero_iff_Icc hα hβ]
      exact (hFk 0 (hs_Ik 0 (Set.left_mem_Icc.mpr hα.le))).hasDerivWithinAt.congr
        (fun s hs ↦ hEqOn (hs_Ik s hs)) (hEqOn (hs_Ik 0 (Set.left_mem_Icc.mpr hα.le)))
    · have ht_k : t = (k : ℝ) * (α + β) := by linarith
      rw [ht_k, hasNablaDerivAt_iff_of_left_endpoint hα hβ hkpos]
      have hleft : (k : ℝ) * (α + β) ∈ dashIcc α β k := ⟨le_rfl, by linarith⟩
      refine ⟨?_, ?_⟩
      · simpa only [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hleft] using
          (hFk _ hleft).continuousAt.continuousWithinAt.congr hEqOn (hEqOn hleft)
      · have hprev : (k : ℝ) * (α + β) - β = ((k - 1 : ℕ) : ℝ) * (α + β) + α := by
          rw [Nat.cast_sub hkpos]; push_cast; ring
        rw [hprev]; exact hjump k hkpos
  · exact ht_eq ▸ (hasNablaDerivAt_iff_hasDerivWithinAt_Icc_of_pos_offset hα hβ k ⟨hlt, hj.2⟩).mpr
      (ht_eq ▸ (hFk t ht_Ik).hasDerivWithinAt.congr hEqOn (hEqOn ht_Ik))

lemma integral_add_adjacent_of_eqOn_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (f f₀ : ℝ → E) (hf₀_cont : ContinuousOn f₀ (Set.Icc a b))
    (hf_eq : Set.EqOn f f₀ (Set.Ioc a b)) :
    (∫ s in a..t, f s) + (∫ s in t..b, f s) = ∫ s in a..b, f s := by
  have hc {u v : ℝ} (huv : u ≤ v) (hsub : Set.Ioc u v ⊆ Set.Ioc a b) :
      (∫ s in u..v, f s) = ∫ s in u..v, f₀ s :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ hs ↦
      hf_eq (hsub (Set.uIoc_of_le huv ▸ hs)))
  rw [hc hat fun _ hs ↦ ⟨hs.1, hs.2.trans htb⟩, hc htb fun _ hs ↦ ⟨hat.trans_lt hs.1, hs.2⟩,
    hc (hat.trans htb) fun _ hs ↦ hs]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hf₀_cont.mono (Set.Icc_subset_Icc_right htb)).intervalIntegrable_of_Icc hat)
    ((hf₀_cont.mono (Set.Icc_subset_Icc_left hat)).intervalIntegrable_of_Icc htb)

lemma norm_integral_le_of_eqOn_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {g : ℝ → E} {M M₀ : ℝ → ℝ}
    (hM₀_cont : ContinuousOn M₀ (Set.Icc a b)) (hM₀_eq : Set.EqOn M M₀ (Set.Ioc a b))
    (hbound : ∀ s ∈ Set.Ioc a b, ‖g s‖ ≤ M s) :
    ‖∫ s in c..d, g s‖ ≤ ∫ s in c..d, M s := by
  have hsub : Set.Ioc c d ⊆ Set.Ioc a b := fun _ hs ↦ ⟨hac.trans_lt hs.1, hs.2.trans hdb⟩
  have hcongr : Set.EqOn M M₀ (Set.uIoc c d) := by
    rw [Set.uIoc_of_le hcd]; exact fun _ hs ↦ hM₀_eq (hsub hs)
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ hs ↦ hcongr hs)]
  refine intervalIntegral.norm_integral_le_of_norm_le hcd
    (Filter.Eventually.of_forall fun s hs ↦ ?_)
    ((hM₀_cont.mono (Set.Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd)
  rw [← hM₀_eq (hsub hs)]; exact hbound s (hsub hs)

/-- Majorant bound for `‖nablaIntegral α β g t‖` on `timeScale α β` for piecewise-continuous
majorants `M`. -/
theorem norm_nablaIntegral_le {α β t : ℝ} {g : ℝ → ℂ} {M : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β)
    (hM_piecewise : ∀ m : ℕ, ∃ M₀ : ℝ → ℝ,
      ContinuousOn M₀ (Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
        Set.EqOn M M₀ (Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)))
    (hbound : ∀ s ∈ timeScale α β, ‖g s‖ ≤ M s) :
    ‖nablaIntegral α β g t‖ ≤
      ∑ m ∈ Finset.range (stepIndex α β t),
          (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), M s) +
        ∑ m ∈ Finset.range (stepIndex α β t), β * M (((m + 1 : ℕ) : ℝ) * (α + β)) +
        ∫ s in ((stepIndex α β t : ℝ) * (α + β))..t, M s := by
  rw [nablaIntegral]
  have hdash : ∀ (m : ℕ) {b : ℝ}, b ∈ dashIcc α β m →
      ‖∫ s in ((m : ℝ) * (α + β))..b, g s‖ ≤ ∫ s in ((m : ℝ) * (α + β))..b, M s := by
    intro m b hb; obtain ⟨M₀, hM₀_cont, hM₀_eq⟩ := hM_piecewise m
    exact norm_integral_le_of_eqOn_Ioc le_rfl hb.1 hb.2 hM₀_cont hM₀_eq fun s hs ↦
      hbound s (dashIcc_subset_timeScale m (Set.Ioc_subset_Icc_self hs))
  have hsum1 := (norm_sum_le (Finset.range (stepIndex α β t))
    fun m ↦ ∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), g s).trans
    (Finset.sum_le_sum fun m _ ↦ hdash m ⟨by linarith, le_rfl⟩)
  have hsum2 : ‖∑ m ∈ Finset.range (stepIndex α β t),
      (β : ℂ) * g (((m + 1 : ℕ) : ℝ) * (α + β))‖ ≤
      ∑ m ∈ Finset.range (stepIndex α β t), β * M (((m + 1 : ℕ) : ℝ) * (α + β)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left
        (hbound _ (mul_period_mem_timeScale (β := β) hα.le (m + 1))) hβ.le)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hsum1 hsum2))
    (hdash (stepIndex α β t) (mem_dashIcc_stepIndex hα hβ ht)))

private lemma intervalIntegral_eq_sub_of_isNablaDifferentiableOn {α β : ℝ} {F : ℝ → ℂ} {m : ℕ}
    (b : ℝ) (hα : 0 < α) (hβ : 0 < β) (hF_diff : IsNablaDifferentiableOn α β F)
    (hb : b ∈ dashIcc α β m) {G : ℝ → ℂ} (hG_cont : ContinuousOn G (dashIcc α β m))
    (hG_eq : Set.EqOn (nablaDeriv α β F) G (dashIoc α β m)) :
    ∫ s in ((m : ℝ) * (α + β))..b, nablaDeriv α β F s = F b - F ((m : ℝ) * (α + β)) := by
  set a := (m : ℝ) * (α + β)
  rcases eq_or_lt_of_le hb.1 with hab | hab
  · rw [← hab, intervalIntegral.integral_same, sub_self]
  · have hsub_Icc : Set.Icc a b ⊆ dashIcc α β m := Set.Icc_subset_Icc_right hb.2
    have hF_cont_Icc : ContinuousOn F (dashIcc α β m) := fun s hs ↦ by
      have hcontT := HasNablaDerivAt.continuousWithinAt (dashIcc_subset_timeScale m hs)
        ((isNablaDifferentiableOn_iff α β F).mp hF_diff s (dashIcc_subset_timeScale m hs))
      simpa only [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hs] using hcontT
    have hG_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt F (G s) s := by
      intro s hs; have hs_Ioo : s ∈ Set.Ioo a (a + α) := ⟨hs.1, hs.2.trans_le hb.2⟩
      have hsj : s - a ∈ Set.Ioc 0 α := ⟨by linarith [hs.1], by linarith [hs.2, hb.2]⟩
      have hs_eq : s = a + (s - a) := by ring
      have hnd : HasNablaDerivAt α β F (G s) (a + (s - a)) := by
        rw [← hs_eq, ← hG_eq ⟨hs.1, hs.2.le.trans hb.2⟩]
        exact (isNablaDifferentiableOn_iff α β F).mp hF_diff s
          (dashIcc_subset_timeScale m (Set.Ioo_subset_Icc_self hs_Ioo))
      have hd_within : HasDerivWithinAt F (G s) (timeScale α β) s := by
        have hd' := (hasNablaDerivAt_iff_hasDerivWithinAt_of_pos_offset hα hβ m hsj).mp hnd
        rwa [← hs_eq] at hd'
      rw [hasDerivWithinAt_iff_tendsto, nhdsWithin_timeScale_eq_nhds hα hβ hs_Ioo] at hd_within
      rwa [hasDerivAt_iff_tendsto]
    have hcongr : Set.EqOn (nablaDeriv α β F) G (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab.le]; exact fun _ hs ↦ hG_eq ⟨hs.1, hs.2.trans hb.2⟩
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun _ hs ↦ hcongr hs)]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [Set.uIcc_of_le hab.le]; exact hF_cont_Icc.mono hsub_Icc)
      (fun s hs ↦
        (hG_deriv s (by rwa [min_eq_left hab.le, max_eq_right hab.le] at hs)).hasDerivWithinAt)
      ((hG_cont.mono hsub_Icc).intervalIntegrable_of_Icc hab.le)

/-- Fundamental theorem of calculus for the Hilger nabla integral on `timeScale α β`:
`∫_0^t F^∇(s) ∇s = F(t) - F(0)`. -/
theorem nablaIntegral_nablaDeriv_eq_sub {α β t : ℝ} {F : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β)
    (hF_diff : IsNablaDifferentiableOn α β F)
    (hG : IsLdContinuous α β (nablaDeriv α β F)) :
    nablaIntegral α β (nablaDeriv α β F) t = F t - F 0 := by
  rw [nablaIntegral]; set k := stepIndex α β t
  have hstep : ∀ m : ℕ,
      (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), nablaDeriv α β F s) +
        (β : ℂ) * nablaDeriv α β F (((m + 1 : ℕ) : ℝ) * (α + β)) =
        F (((m + 1 : ℕ) : ℝ) * (α + β)) - F ((m : ℝ) * (α + β)) := by
    intro m; obtain ⟨G, hG_cont, hG_eq⟩ := (isLdContinuous_iff _ _ _).mp hG m
    have hint := intervalIntegral_eq_sub_of_isNablaDifferentiableOn
      ((m : ℝ) * (α + β) + α) hα hβ hF_diff ⟨by linarith, le_rfl⟩ hG_cont hG_eq
    have hd := ((hasNablaDerivAt_iff_of_left_endpoint hα hβ (Nat.succ_pos m)).mp
      ((isNablaDifferentiableOn_iff α β F).mp hF_diff _
        (mul_period_mem_timeScale (β := β) hα.le (m + 1)))).2
    have hprev : ((m + 1 : ℕ) : ℝ) * (α + β) - β = (m : ℝ) * (α + β) + α := by push_cast; ring
    rw [hint, hd, hprev, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]; ring
  have hsum : (∑ m ∈ Finset.range k,
      ∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), nablaDeriv α β F s) +
      (∑ m ∈ Finset.range k, (β : ℂ) * nablaDeriv α β F (((m + 1 : ℕ) : ℝ) * (α + β))) =
      F ((k : ℝ) * (α + β)) - F 0 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ hstep m,
      Finset.sum_range_sub (fun m : ℕ ↦ F ((m : ℝ) * (α + β)))]; simp
  obtain ⟨Gk, hGk_cont, hGk_eq⟩ := (isLdContinuous_iff _ _ _).mp hG k
  rw [hsum, intervalIntegral_eq_sub_of_isNablaDifferentiableOn
    t hα hβ hF_diff (mem_dashIcc_stepIndex hα hβ ht) hGk_cont hGk_eq]; ring

private lemma nablaIntegral_congr_on_timeScale {α β t : ℝ} {g₁ g₂ : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β) (hg : Set.EqOn g₁ g₂ (timeScale α β)) :
    nablaIntegral α β g₁ t = nablaIntegral α β g₂ t := by
  have ht_Ik := mem_dashIcc_stepIndex hα hβ ht; rw [nablaIntegral, nablaIntegral]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hs; exact hg (dashIcc_subset_timeScale m hs)
  · exact Finset.sum_congr rfl fun m _ ↦ by
      rw [hg (mul_period_mem_timeScale (β := β) hα.le (m + 1))]
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht_Ik.1] at hs
    exact hg (dashIcc_subset_timeScale (stepIndex α β t) ⟨hs.1, hs.2.trans ht_Ik.2⟩)

/-- Variation-of-parameters representation for a `C^1_ld` function `φ` on
`timeScale α β` when `lam ≠ 1 / β`. -/
theorem variation_of_parameters_nabla {α β t : ℝ} {lam : ℂ} {φ : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ))
    (hφ_diff : IsNablaDifferentiableOn α β φ)
    (hφ_ld : IsLdContinuous α β (nablaDeriv α β φ))
    (ht : t ∈ timeScale α β) :
    φ t = φ 0 * nablaExp α β lam t +
      nablaExp α β lam t *
        nablaIntegral α β
          (fun s ↦ (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)) t := by
  let F : ℝ → ℂ := fun s ↦ φ s / nablaExp α β lam s
  obtain ⟨hF_diff, hF_nd⟩ := isNablaDifferentiableOn_of_hasNablaDerivAt hα hβ fun s hs ↦
    ((isNablaDifferentiableOn_iff α β φ).mp hφ_diff s hs).div_nablaExp hα hβ hlam hs
  have hφ_cont_T : ContinuousOn φ (timeScale α β) := fun s hs ↦
    HasNablaDerivAt.continuousWithinAt (ht := hs)
      ((isNablaDifferentiableOn_iff α β φ).mp hφ_diff s hs)
  have hG : IsLdContinuous α β (nablaDeriv α β F) := by
    rw [isLdContinuous_iff]
    intro m
    obtain ⟨Gm, hGm_cont, hGm_eq⟩ := (isLdContinuous_iff _ _ _).mp hφ_ld m
    refine ⟨fun s ↦ (Gm s - lam * φ s) /
        (nablaBase α β lam ^ m * Complex.exp (lam * ((s - (m : ℝ) * (α + β) : ℝ) : ℂ))),
      ((hGm_cont.sub
          (continuousOn_const.mul (hφ_cont_T.mono (dashIcc_subset_timeScale m)))).div
        (continuousOn_const.mul (by fun_prop))
        (fun _ _ ↦ mul_ne_zero (pow_ne_zero _ (nablaBase_ne_zero hβ hlam))
          (Complex.exp_ne_zero _))),
      fun s hs ↦ by
        rw [hF_nd s (dashIcc_subset_timeScale m (Set.Ioc_subset_Icc_self hs)),
          nablaExp_backwardJump_of_mem_dashIoc hα hβ hs, hGm_eq hs]⟩
  have hftc := nablaIntegral_nablaDeriv_eq_sub hα hβ ht hF_diff hG
  rw [nablaIntegral_congr_on_timeScale hα hβ ht (fun s hs ↦ hF_nd s hs)] at hftc
  have hftc' : nablaIntegral α β
      (fun s ↦ (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)) t =
      φ t / nablaExp α β lam t - φ 0 := by simpa [F] using hftc
  calc
    φ t = (φ t / nablaExp α β lam t) * nablaExp α β lam t :=
          (div_mul_cancel₀ _ (nablaExp_ne_zero hα hβ hlam ht)).symm
    _ = (φ 0 + nablaIntegral α β
          (fun s ↦ (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)) t) *
          nablaExp α β lam t := by congr 1; linear_combination -hftc'
    _ = φ 0 * nablaExp α β lam t + nablaExp α β lam t * nablaIntegral α β
          (fun s ↦ (nablaDeriv α β φ s - lam * φ s) / nablaExp α β lam (backwardJump α β s)) t := by
          ring

/-- Fundamental theorem of calculus (differentiation of the indefinite nabla integral) for
integrands `h` that are continuous on every half-open dash `(m (α + β), m (α + β) + α]` and
right-continuous at `0`. -/
theorem hasNablaDerivAt_nablaIntegral {α β t : ℝ} {h : ℝ → ℂ}
    (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ timeScale α β)
    (hH : ∀ m : ℕ, ∃ H : ℝ → ℂ,
      ContinuousOn H (Set.Icc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
        Set.EqOn h H (Set.Ioc ((m : ℝ) * (α + β)) ((m : ℝ) * (α + β) + α)) ∧
        (m = 0 → h 0 = H 0)) :
    HasNablaDerivAt α β (nablaIntegral α β h) (h t) t := by
  have hj := stepOffset_mem_Icc hα hβ ht
  set k := stepIndex α β t; set j := stepOffset α β t
  have ht_eq : t = (k : ℝ) * (α + β) + j := (stepIndex_mul_add_stepOffset α β t).symm
  let Ck : ℂ := ∑ m ∈ Finset.range k,
      (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), h s) +
    ∑ m ∈ Finset.range k, (β : ℂ) * h (((m + 1 : ℕ) : ℝ) * (α + β))
  obtain ⟨Hk, hHk_cont, hHk_eq, hHk0⟩ := hH k
  let Hk' : ℝ → ℂ := fun s ↦ Hk (max ((k : ℝ) * (α + β)) (min ((k : ℝ) * (α + β) + α) s))
  have hHk'_cont : Continuous Hk' :=
    hHk_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hHk'_eq : ∀ s ∈ dashIcc α β k, Hk' s = Hk s := fun s hs ↦ by
    dsimp [Hk']; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hprimitive : ∀ s ∈ dashIcc α β k,
      nablaIntegral α β h s = Ck + ∫ u in ((k : ℝ) * (α + β))..s, Hk' u := by
    intro s hs; rw [nablaIntegral, stepIndex_of_mem_dashIcc hα hβ hs]
    change Ck + ∫ u in ((k : ℝ) * (α + β))..s, h u = Ck + ∫ u in ((k : ℝ) * (α + β))..s, Hk' u
    congr 1; refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le hs.1] at hu
    have hu_Ioc : u ∈ dashIoc α β k := ⟨hu.1, hu.2.trans hs.2⟩
    rw [hHk_eq hu_Ioc, hHk'_eq u (Set.Ioc_subset_Icc_self hu_Ioc)]
  have hcont_Ik : ContinuousOn (nablaIntegral α β h) (dashIcc α β k) :=
    (continuousOn_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hHk'_cont.intervalIntegrable a b) ((k : ℝ) * (α + β))).continuousOn).congr
      hprimitive
  rcases eq_or_lt_of_le hj.1 with heq | hlt
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have ht0 : t = 0 := by rw [ht_eq, hk0, ← heq]; simp
      have hs_Ik : ∀ s ∈ Set.Icc 0 α, s ∈ dashIcc α β k := fun s hs ↦ by simpa [hk0] using hs
      rw [ht0, hasNablaDerivAt_zero_iff_Icc hα hβ]
      have hd_prim : HasDerivAt (fun s ↦ Ck + ∫ u in ((k : ℝ) * (α + β))..s, Hk' u) (Hk' 0) 0 := by
        simpa using (intervalIntegral.integral_hasDerivAt_right (hHk'_cont.intervalIntegrable _ 0)
          (hHk'_cont.stronglyMeasurableAtFilter _ _) hHk'_cont.continuousAt).const_add Ck
      have hd_within : HasDerivWithinAt (fun s ↦ Ck + ∫ u in ((k : ℝ) * (α + β))..s, Hk' u)
          (h 0) (Set.Icc 0 α) 0 := by
        rw [hHk0 hk0, ← hHk'_eq 0 (hs_Ik 0 (Set.left_mem_Icc.mpr hα.le))]
        exact hd_prim.hasDerivWithinAt
      exact hd_within.congr (fun s hs ↦ hprimitive s (hs_Ik s hs))
        (hprimitive 0 (hs_Ik 0 (Set.left_mem_Icc.mpr hα.le)))
    · have ht_k : t = (k : ℝ) * (α + β) := by linarith
      rw [ht_k, hasNablaDerivAt_iff_of_left_endpoint hα hβ hkpos]
      refine ⟨?_, ?_⟩
      · have hleft : (k : ℝ) * (α + β) ∈ dashIcc α β k := ⟨le_rfl, by linarith⟩
        simpa only [ContinuousWithinAt, nhdsWithin_timeScale_eq_nhdsWithin_Icc hα hβ hleft] using
          hcont_Ik _ hleft
      · have hprev : (k : ℝ) * (α + β) - β = ((k - 1 : ℕ) : ℝ) * (α + β) + α := by
          rw [Nat.cast_sub hkpos]; push_cast; ring
        have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
        have hsum_k : ∀ (f : ℕ → ℂ),
            ∑ m ∈ Finset.range k, f m = (∑ m ∈ Finset.range (k - 1), f m) + f (k - 1) :=
          fun f ↦ by rw [← Finset.sum_range_succ, ← hk_succ]
        rw [hprev, ← add_zero ((k : ℝ) * (α + β)),
          nablaIntegral_add_offset hα hβ h k (Set.left_mem_Icc.mpr hα.le),
          nablaIntegral_add_offset hα hβ h (k - 1) ⟨hα.le, le_rfl⟩,
          add_zero, intervalIntegral.integral_same, add_zero, hsum_k, hsum_k,
          show ((k - 1 + 1 : ℕ) : ℝ) * (α + β) = (k : ℝ) * (α + β) by rw [← hk_succ]]
        exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hβ.ne')).mpr (by ring)
  · have ht_Ik := mem_dashIcc_stepIndex hα hβ ht
    have hd_prim : HasDerivAt (fun s ↦ Ck + ∫ u in ((k : ℝ) * (α + β))..s, Hk' u) (Hk' t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right (hHk'_cont.intervalIntegrable _ t)
        (hHk'_cont.stronglyMeasurableAtFilter _ _) hHk'_cont.continuousAt).const_add Ck
    have hd_within : HasDerivWithinAt (nablaIntegral α β h) (h t) (dashIcc α β k) t := by
      rw [hHk_eq ⟨by linarith [ht_eq], ht_Ik.2⟩, ← hHk'_eq t ht_Ik]
      exact hd_prim.hasDerivWithinAt.congr hprimitive (hprimitive t ht_Ik)
    exact ht_eq ▸ (hasNablaDerivAt_iff_hasDerivWithinAt_Icc_of_pos_offset hα hβ k ⟨hlt, hj.2⟩).mpr
      (ht_eq ▸ hd_within)


end Papers.arxiv_2606_02635
