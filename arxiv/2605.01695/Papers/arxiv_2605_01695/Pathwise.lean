/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To
  Title: Relaxation dynamics of the Inertial Winfree model
  Source: arXiv:2605.01695 (v1), https://arxiv.org/abs/2605.01695
  Copyright: Copyright © 2026 Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace To (CC BY 4.0)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
  Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
  Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
  Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2605_01695.Defs
public import Papers.arxiv_2605_01695.Duhamel
public import Papers.arxiv_2605_01695.Lojasiewicz

/-!
# Partial Oscillator Death and Pathwise Synchronization

This file formalizes Section 4 and Theorem 1.1 of Moreno-Earle, Ryoo, and To,
*Relaxation dynamics of the Inertial Winfree model* (`arXiv:2605.01695v1`):

- `partial_trapping` (Lemma 4.1): a priori trapping of a cluster $\mathcal{B} \subseteq [N]$
  under a lower bound $R_{\mathcal{B}}(t) \ge \rho$ on $[\eta m, T)$, yielding
  $\cos \theta_i(t) \ge y$ and $\mathrm{osc}_{[\eta m, T)} \theta_i < 2\pi$ (or $< 4\pi$ without
  initial alignment).
- `partial_oscillator_death` (Proposition 4.3): order-parameter bootstrapping criterion for
  $\mathcal{A} \subseteq \mathcal{B} \subseteq [N]$.
- `pathwise_synchronization` (Theorem 1.1): pathwise oscillator death and uniform lower bound
  $\inf_{t \ge 0} R(t) \ge R_0 / 4$ under the explicit smallness thresholds $a = 1/50$,
  $b = 1/80$, $c = 1/20$ scaling as $R_0^{3/2}$.
-/

open Filter Topology

namespace Papers.arxiv_2605_01695

public section

/-! ### Elementary Trigonometric Oscillation and Unimodality Helpers -/

/-- Unimodality of $s \mapsto s e^{-s}$ on $(0, \infty)$: if $0 < \eta \le s$, then
$s e^{-s} \le (\eta \vee 1) e^{-(\eta \vee 1)}$. -/
private theorem mul_exp_neg_le_max_one {η s : ℝ} (_hη : 0 < η) (hηs : η ≤ s) :
    s * Real.exp (-s) ≤ max η 1 * Real.exp (-max η 1) := by
  by_cases h1 : 1 ≤ η
  · rw [max_eq_left h1]
    have hdiff : Differentiable ℝ (fun u : ℝ ↦ u * Real.exp (-u)) := by fun_prop
    have hanti : AntitoneOn (fun u : ℝ ↦ u * Real.exp (-u)) (Set.Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hdiff.continuous.continuousOn
        (fun u _ ↦ (hdiff.differentiableAt (x := u)).differentiableWithinAt) fun u hu ↦ ?_
      have hu_gt : 1 < u := by simpa using hu
      have hd : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x)) ((1 - u) * Real.exp (-u)) u := by
        have h1d : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
        have h2d : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
          (hasDerivAt_neg u).exp
        convert h1d.mul h2d using 1; ring
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    exact hanti h1 (h1.trans hηs) hηs
  · push Not at h1
    rw [max_eq_right h1.le, one_mul]
    have hexp : s ≤ Real.exp (s - 1) := by
      linarith [Real.add_one_le_exp (s - 1)]
    calc s * Real.exp (-s) ≤ Real.exp (s - 1) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by
          rw [← Real.exp_add]; congr 1; ring

/-- Helper: if $f : \mathbb{R} \to \mathbb{R}$ is continuous on an interval $I$, $t_0 \in I$, and
$\cos(f(t)) \ge y$ on $I$ ($y > -1$), then $f(I) \subseteq [c_0 - \arccos y, c_0 + \arccos y]$
around the nearest even multiple $c_0 = 2 k_0 \pi$ of $\pi$ to $f(t_0)$. -/
private theorem mem_Icc_of_cos_ge {f : ℝ → ℝ} {I : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hI_ord : Set.OrdConnected I) (hf : ContinuousOn f I) {y : ℝ} (hy : -1 < y)
    (hcos : ∀ t ∈ I, y ≤ Real.cos (f t)) :
    let k₀ : ℤ := ⌊(f t₀ + Real.pi) / (2 * Real.pi)⌋
    let c₀ : ℝ := 2 * (k₀ : ℝ) * Real.pi
    ∀ t ∈ I, f t ∈ Set.Icc (c₀ - Real.arccos y) (c₀ + Real.arccos y) := by
  intro k₀ c₀ t ht
  have h2pi_ne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hc₀_lo : f t₀ - Real.pi < c₀ := by
    have hlt : (f t₀ + Real.pi) / (2 * Real.pi) - 1 < (k₀ : ℝ) := by
      dsimp [k₀]; exact Int.sub_one_lt_floor _
    have hmul : ((f t₀ + Real.pi) / (2 * Real.pi) - 1) * (2 * Real.pi) <
        (k₀ : ℝ) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hlt Real.two_pi_pos
    have hsimp : ((f t₀ + Real.pi) / (2 * Real.pi) - 1) * (2 * Real.pi) = f t₀ - Real.pi := by
      field_simp [h2pi_ne]; ring
    dsimp [c₀]; linarith
  have hc₀_hi : c₀ ≤ f t₀ + Real.pi := by
    have hle : (k₀ : ℝ) ≤ (f t₀ + Real.pi) / (2 * Real.pi) := by
      dsimp [k₀]; exact Int.floor_le _
    have hmul : (k₀ : ℝ) * (2 * Real.pi) ≤ ((f t₀ + Real.pi) / (2 * Real.pi)) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle Real.two_pi_pos.le
    have hsimp : ((f t₀ + Real.pi) / (2 * Real.pi)) * (2 * Real.pi) = f t₀ + Real.pi := by
      field_simp [h2pi_ne]
    dsimp [c₀]; linarith
  have hodd_ne : ∀ m : ℤ, ∀ s ∈ I, f s ≠ c₀ + (2 * (m : ℝ) + 1) * Real.pi := by
    intro m s hs heq
    have hcos_eq : Real.cos (f s) = -1 := by
      have heq' : f s = Real.pi + ((k₀ + m : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [heq]; dsimp [c₀]; push_cast; ring
      rw [heq', Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith [hcos s hs]
  have ht0_gt_lo : c₀ - Real.pi < f t₀ := by
    refine lt_of_le_of_ne (by linarith) (Ne.symm fun heq ↦ ?_)
    have h1 := hodd_ne (-1) t₀ ht₀
    have heq' : c₀ + (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi = c₀ - Real.pi := by push_cast; ring
    exact h1 (heq.trans heq'.symm)
  have hsub : Set.uIcc t₀ t ⊆ I := hI_ord.uIcc_subset ht₀ ht
  have hlo_t : c₀ - Real.pi < f t := by
    by_contra hle
    push Not at hle
    have hmem : c₀ - Real.pi ∈ Set.Icc (f t) (f t₀) := ⟨hle, by linarith⟩
    obtain ⟨s, hs_u, hs_eq⟩ :=
      intermediate_value_uIcc (hf.mono hsub)
        (Set.uIcc_comm (f t) (f t₀) ▸ Set.Icc_subset_uIcc hmem)
    have h1 := hodd_ne (-1) s (hsub hs_u)
    have heq' : c₀ + (2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi = c₀ - Real.pi := by push_cast; ring
    exact h1 (hs_eq.trans heq'.symm)
  have hhi_t : f t < c₀ + Real.pi := by
    by_contra hge
    push Not at hge
    have hmem : c₀ + Real.pi ∈ Set.Icc (f t₀) (f t) := ⟨by linarith, hge⟩
    obtain ⟨s, hs_u, hs_eq⟩ :=
      intermediate_value_uIcc (hf.mono hsub) (Set.Icc_subset_uIcc hmem)
    have h1 := hodd_ne 0 s (hsub hs_u)
    have heq' : c₀ + (2 * ((0 : ℤ) : ℝ) + 1) * Real.pi = c₀ + Real.pi := by push_cast; ring
    exact h1 (hs_eq.trans heq'.symm)
  have hcos_shift : Real.cos |f t - c₀| ≥ y := by
    rw [Real.cos_abs]
    have heq' : f t = (f t - c₀) + (k₀ : ℝ) * (2 * Real.pi) := by dsimp [c₀]; ring
    have hper : Real.cos (f t) = Real.cos (f t - c₀) := by
      conv_lhs => rw [heq']
      exact Real.cos_add_int_mul_two_pi (f t - c₀) k₀
    rw [← hper]
    exact hcos t ht
  have habs_le_pi : |f t - c₀| ≤ Real.pi := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_le_arc : |f t - c₀| ≤ Real.arccos y := by
    have harc_eq : Real.arccos (Real.cos |f t - c₀|) = |f t - c₀| :=
      Real.arccos_cos (abs_nonneg _) habs_le_pi
    rw [← harc_eq]
    exact Real.arccos_le_arccos hcos_shift
  have habs_b := abs_le.mp habs_le_arc
  exact ⟨by linarith, by linarith⟩

/-- Helper: if $f : \mathbb{R} \to \mathbb{R}$ is continuous on an interval $I$ and satisfies
$\cos(f(t)) \ge y$ on $I$ for some $y > -1$, then $f(I)$ is contained in a closed interval of
length $2 \arccos y < 2\pi$. -/
private theorem exists_Icc_of_cos_ge {f : ℝ → ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (hI_ord : Set.OrdConnected I) (hf : ContinuousOn f I) {y : ℝ} (hy : -1 < y)
    (hcos : ∀ t ∈ I, y ≤ Real.cos (f t)) :
    ∃ a b : ℝ, b - a < 2 * Real.pi ∧ ∀ t ∈ I, f t ∈ Set.Icc a b := by
  obtain ⟨t₀, ht₀⟩ := hI
  let k₀ : ℤ := ⌊(f t₀ + Real.pi) / (2 * Real.pi)⌋
  let c₀ : ℝ := 2 * (k₀ : ℝ) * Real.pi
  refine ⟨c₀ - Real.arccos y, c₀ + Real.arccos y, ?_, mem_Icc_of_cos_ge ht₀ hI_ord hf hy hcos⟩
  linarith [Real.arccos_lt_pi.mpr hy]

/-- Helper: if $f : \mathbb{R} \to \mathbb{R}$ is continuous on an interval $I$ and satisfies
$\cos(f(t)) \le z$ on $I$ for some $z < 1$, then $f(I)$ is contained in a closed interval of
length $< 2\pi$. -/
private theorem exists_Icc_of_cos_le {f : ℝ → ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (hI_ord : Set.OrdConnected I) (hf : ContinuousOn f I) {z : ℝ} (hz : z < 1)
    (hcos : ∀ t ∈ I, Real.cos (f t) ≤ z) :
    ∃ a b : ℝ, b - a < 2 * Real.pi ∧ ∀ t ∈ I, f t ∈ Set.Icc a b := by
  have hcos_shift : ∀ t ∈ I, -z ≤ Real.cos (f t + Real.pi) := fun t ht ↦ by
    rw [Real.cos_add_pi]; linarith [hcos t ht]
  obtain ⟨a, b, hba, hbox⟩ :=
    exists_Icc_of_cos_ge hI hI_ord (hf.add continuousOn_const) (by linarith) hcos_shift
  refine ⟨a - Real.pi, b - Real.pi, by linarith, fun t ht ↦ ?_⟩
  have h : f t + Real.pi ∈ Set.Icc a b := hbox t ht
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- If $f : \mathbb{R} \to \mathbb{R}$ is continuous and $\{\cos f \ge z\}$ ($z \in (-1, 1)$) is
forward-invariant on an interval $I$ with minimum $a_0 \in I$, then $f(I)$ lies in a closed
interval of length $< 2\pi$ (combining the pre-entry $\{\cos < z\}$ component of length
$< 2(\pi - \arccos z)$ with the post-entry $\{\cos \ge z\}$ component of length $2 \arccos z$). -/
private theorem exists_Icc_of_forward_cos_trap {f : ℝ → ℝ} {I : Set ℝ} {a₀ : ℝ}
    (ha₀_mem : a₀ ∈ I) (ha₀_le : ∀ t ∈ I, a₀ ≤ t) (hI_ord : Set.OrdConnected I)
    (hf : Continuous f) {z : ℝ} (hz_lo : -1 < z) (hz_hi : z < 1)
    (htrap : ∀ t₁ ∈ I, z ≤ Real.cos (f t₁) → ∀ t ∈ I, t₁ ≤ t → z ≤ Real.cos (f t)) :
    ∃ a b : ℝ, b - a < 2 * Real.pi ∧ ∀ t ∈ I, f t ∈ Set.Icc a b := by
  let S : Set ℝ := {t ∈ I | z ≤ Real.cos (f t)}
  by_cases hS_empty : S = ∅
  · refine exists_Icc_of_cos_le ⟨a₀, ha₀_mem⟩ hI_ord hf.continuousOn hz_hi fun t ht ↦ ?_
    by_contra hgt
    push Not at hgt
    have hmem : t ∈ S := ⟨ht, hgt.le⟩
    rw [hS_empty] at hmem
    exact hmem
  · obtain ⟨t_w, ht_w⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
    have hbdd_S : BddBelow S := ⟨a₀, fun t ht ↦ ha₀_le t ht.1⟩
    let t_star : ℝ := sInf S
    have ht_star_ge : a₀ ≤ t_star := le_csInf ⟨t_w, ht_w⟩ fun t ht ↦ ha₀_le t ht.1
    have ht_star_le_w : t_star ≤ t_w := csInf_le hbdd_S ht_w
    have ht_star_mem : t_star ∈ I := hI_ord.out ha₀_mem ht_w.1 ⟨ht_star_ge, ht_star_le_w⟩
    have ht_star_cos_ge : z ≤ Real.cos (f t_star) := by
      have hcl : t_star ∈ closure S := csInf_mem_closure ⟨t_w, ht_w⟩ hbdd_S
      have hclosed : IsClosed {t : ℝ | z ≤ Real.cos (f t)} :=
        isClosed_le continuous_const (Real.continuous_cos.comp hf)
      exact closure_minimal (s := S) (fun _ ht ↦ ht.2) hclosed hcl
    have hcos_right : ∀ t ∈ I ∩ Set.Ici t_star, z ≤ Real.cos (f t) :=
      fun t ht ↦ htrap t_star ht_star_mem ht_star_cos_ge t ht.1 ht.2
    rcases eq_or_lt_of_le ht_star_ge with h_eq | h_lt
    · refine exists_Icc_of_cos_ge ⟨a₀, ha₀_mem⟩ hI_ord hf.continuousOn hz_lo fun t ht ↦ ?_
      exact hcos_right t ⟨ht, h_eq ▸ ha₀_le t ht⟩
    · have hcos_lt_Ico : ∀ t ∈ Set.Ico a₀ t_star, Real.cos (f t) < z := by
        intro t ht
        by_contra hge
        push Not at hge
        have ht_I : t ∈ I := hI_ord.out ha₀_mem ht_star_mem ⟨ht.1, ht.2.le⟩
        linarith [csInf_le hbdd_S ⟨ht_I, hge⟩, ht.2]
      have hcos_le_Icc : ∀ t ∈ Set.Icc a₀ t_star, Real.cos (f t) ≤ z := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with h_eq' | ht_lt
        · have hcl : t_star ∈ closure (Set.Ico a₀ t_star) := by
            rw [closure_Ico h_lt.ne]; exact Set.right_mem_Icc.mpr h_lt.le
          have hclosed : IsClosed {s : ℝ | Real.cos (f s) ≤ z} :=
            isClosed_le (Real.continuous_cos.comp hf) continuous_const
          rw [h_eq']
          exact closure_minimal (s := Set.Ico a₀ t_star)
            (fun s hs ↦ (hcos_lt_Ico s hs).le) hclosed hcl
        · exact (hcos_lt_Ico t ⟨ht.1, ht_lt⟩).le
      have ht_star_cos_eq : Real.cos (f t_star) = z :=
        le_antisymm (hcos_le_Icc t_star (Set.right_mem_Icc.mpr h_lt.le)) ht_star_cos_ge
      let β : ℝ := Real.arccos z
      have hβ_pos : 0 < β := Real.arccos_pos.mpr hz_hi
      have hβ_lt_pi : β < Real.pi := Real.arccos_lt_pi.mpr hz_lo
      have hcos_β : Real.cos β = z := Real.cos_arccos hz_lo.le hz_hi.le
      let k₀ : ℤ := ⌊(f t_star + Real.pi) / (2 * Real.pi)⌋
      let c₀ : ℝ := 2 * (k₀ : ℝ) * Real.pi
      have hbox_right : ∀ t ∈ I ∩ Set.Ici t_star, f t ∈ Set.Icc (c₀ - β) (c₀ + β) :=
        mem_Icc_of_cos_ge (I := I ∩ Set.Ici t_star) (t₀ := t_star) ⟨ht_star_mem, le_rfl⟩
          (hI_ord.inter Set.ordConnected_Ici) hf.continuousOn hz_lo hcos_right
      have habs_star_le : |f t_star - c₀| ≤ β := by
        have h := hbox_right t_star ⟨ht_star_mem, le_rfl⟩
        exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      have habs_star_eq : |f t_star - c₀| = β := by
        have hper : Real.cos |f t_star - c₀| = z := by
          rw [Real.cos_abs]
          have heq' : f t_star = (f t_star - c₀) + (k₀ : ℝ) * (2 * Real.pi) := by dsimp [c₀]; ring
          have hp : Real.cos (f t_star) = Real.cos (f t_star - c₀) := by
            conv_lhs => rw [heq']
            exact Real.cos_add_int_mul_two_pi (f t_star - c₀) k₀
          rw [← hp, ht_star_cos_eq]
        calc |f t_star - c₀|
            = Real.arccos (Real.cos |f t_star - c₀|) :=
                (Real.arccos_cos (abs_nonneg _) (habs_star_le.trans hβ_lt_pi.le)).symm
          _ = β := by rw [hper]
      have hcos_g : ∀ t ∈ Set.Icc a₀ t_star, -z ≤ Real.cos (f t + Real.pi) := fun t ht ↦ by
        rw [Real.cos_add_pi]; linarith [hcos_le_Icc t ht]
      have hbox_g := mem_Icc_of_cos_ge (f := fun t ↦ f t + Real.pi) (I := Set.Icc a₀ t_star)
        (Set.right_mem_Icc.mpr h_lt.le) Set.ordConnected_Icc
        (hf.add continuous_const).continuousOn (by linarith : -1 < -z) hcos_g
      have harc_neg : Real.arccos (-z) = Real.pi - β := Real.arccos_neg z
      rcases eq_or_eq_neg_of_abs_eq habs_star_eq with hplus | hminus
      · have hf_star : f t_star = c₀ + β := by linarith
        have hk1 : ⌊(f t_star + Real.pi + Real.pi) / (2 * Real.pi)⌋ = k₀ + 1 := by
          rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
          push_cast
          exact ⟨by dsimp [c₀] at hf_star; linarith, by dsimp [c₀] at hf_star; linarith⟩
        have hleft : ∀ t ∈ Set.Icc a₀ t_star,
            c₀ + β ≤ f t ∧ f t < c₀ + 2 * Real.pi - β := by
          intro t ht
          have hg := hbox_g t ht
          simp only [hk1, harc_neg] at hg
          have hlo : c₀ + β ≤ f t := by
            have h1 := hg.1; push_cast at h1; dsimp [c₀]; linarith
          have hhi_le : f t ≤ c₀ + 2 * Real.pi - β := by
            have h2 := hg.2; push_cast at h2; dsimp [c₀]; linarith
          refine ⟨hlo, lt_of_le_of_ne hhi_le fun heq ↦ ?_⟩
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · linarith
          · have hcos_eq : Real.cos (f t) = z := by
              have heq' : f t = -β + ((k₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
                rw [heq]; dsimp [c₀]; push_cast; ring
              rw [heq', Real.cos_add_int_mul_two_pi, Real.cos_neg, hcos_β]
            linarith [hcos_lt_Ico t ⟨ht.1, ht_lt⟩]
        obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨a₀, Set.left_mem_Icc.mpr h_lt.le⟩ hf.continuousOn
        have hstar_le_max : c₀ + β ≤ f t_max :=
          hf_star ▸ (isMaxOn_iff.mp ht_max t_star (Set.right_mem_Icc.mpr h_lt.le))
        refine ⟨c₀ - β, f t_max, by linarith [(hleft t_max ht_max_mem).2], fun t ht ↦ ?_⟩
        rcases le_total t t_star with hle | hge
        · exact ⟨by linarith [(hleft t ⟨ha₀_le t ht, hle⟩).1],
            isMaxOn_iff.mp ht_max t ⟨ha₀_le t ht, hle⟩⟩
        · exact ⟨(hbox_right t ⟨ht, hge⟩).1, (hbox_right t ⟨ht, hge⟩).2.trans hstar_le_max⟩
      · have hf_star : f t_star = c₀ - β := by linarith
        have hk1 : ⌊(f t_star + Real.pi + Real.pi) / (2 * Real.pi)⌋ = k₀ := by
          rw [Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
          exact ⟨by dsimp [c₀] at hf_star; linarith, by dsimp [c₀] at hf_star; linarith⟩
        have hleft : ∀ t ∈ Set.Icc a₀ t_star,
            c₀ - 2 * Real.pi + β < f t ∧ f t ≤ c₀ - β := by
          intro t ht
          have hg := hbox_g t ht
          simp only [hk1, harc_neg] at hg
          have hlo_le : c₀ - 2 * Real.pi + β ≤ f t := by
            have h1 := hg.1; dsimp [c₀]; linarith
          have hhi : f t ≤ c₀ - β := by
            have h2 := hg.2; dsimp [c₀]; linarith
          refine ⟨lt_of_le_of_ne hlo_le (Ne.symm fun heq ↦ ?_), hhi⟩
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · linarith
          · have hcos_eq : Real.cos (f t) = z := by
              have heq' : f t = β + ((k₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
                rw [heq]; dsimp [c₀]; push_cast; ring
              rw [heq', Real.cos_add_int_mul_two_pi, hcos_β]
            linarith [hcos_lt_Ico t ⟨ht.1, ht_lt⟩]
        obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
          isCompact_Icc.exists_isMinOn ⟨a₀, Set.left_mem_Icc.mpr h_lt.le⟩ hf.continuousOn
        have hmin_le_star : f t_min ≤ c₀ - β :=
          (isMinOn_iff.mp ht_min t_star (Set.right_mem_Icc.mpr h_lt.le)).trans hf_star.le
        refine ⟨f t_min, c₀ + β, by linarith [(hleft t_min ht_min_mem).1], fun t ht ↦ ?_⟩
        rcases le_total t t_star with hle | hge
        · exact ⟨isMinOn_iff.mp ht_min t ⟨ha₀_le t ht, hle⟩,
            by linarith [(hleft t ⟨ha₀_le t ht, hle⟩).2]⟩
        · exact ⟨hmin_le_star.trans (hbox_right t ⟨ht, hge⟩).1, (hbox_right t ⟨ht, hge⟩).2⟩

/-! ### Lemma 4.1: A Priori Partial Trapping -/

/-- A priori partial trapping threshold bound for a cluster $\mathcal{B} \subseteq [N]$ with
parameters $\eta > 0$, $\rho > 0$, and $x \in (-1, 1)$. -/
@[expose] def PartialTrappingBound {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ) (ω₀ : Fin N → ℝ)
    (B : Finset (Fin N)) (η ρ x : ℝ) : Prop :=
  1 - x ^ 2 ≥
    ((subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν +
      2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
        (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
        ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) /
      (κ * ρ * (1 - Real.exp (-η)))) ^ 2

theorem PartialTrappingBound_def {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ) (ω₀ : Fin N → ℝ)
    (B : Finset (Fin N)) (η ρ x : ℝ) :
    PartialTrappingBound ν κ m ω₀ B η ρ x ↔
      1 - x ^ 2 ≥
        ((subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν +
          2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
            (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
            ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) /
          (κ * ρ * (1 - Real.exp (-η)))) ^ 2 := Iff.rfl

/-- Monotonicity of `PartialTrappingBound` in $\eta > 0$: increasing $\eta$ to $\eta' \ge \eta$
decreases the numerator and increases the positive denominator. -/
theorem PartialTrappingBound.mono_eta {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {ω₀ : Fin N → ℝ} {B : Finset (Fin N)}
    {η η' ρ x : ℝ} (hη : 0 < η) (hη' : η ≤ η') (hρ : 0 < ρ)
    (hx_bound : PartialTrappingBound ν κ m ω₀ B η ρ x) :
    PartialTrappingBound ν κ m ω₀ B η' ρ x := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη'_pos : 0 < η' := hη.trans_le hη'
  have h1η_pos : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1η'_pos : 0 < 1 - Real.exp (-η') :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden_le : κ * ρ * (1 - Real.exp (-η)) ≤ κ * ρ * (1 - Real.exp (-η')) := by
    have : Real.exp (-η') ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmax_le : max η' 1 * Real.exp (-max η' 1) ≤ max η 1 * Real.exp (-max η 1) :=
    mul_exp_neg_le_max_one hη (le_max_of_le_left hη')
  have hnum_le :
      subsetSupNorm B ω₀ * Real.exp (-η') + subsetSupNorm B ν +
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) ≤
      subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν +
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) := by
    have hω_nn := subsetSupNorm_nonneg B ω₀
    have hexp_le : Real.exp (-η') ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have hB_nn : 0 ≤ (B.card : ℝ) / (N : ℝ) := by positivity
    have h1 : subsetSupNorm B ω₀ * Real.exp (-η') ≤ subsetSupNorm B ω₀ * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left hexp_le hω_nn
    have h2 : subsetSupNorm B ω₀ * (max η' 1 * Real.exp (-max η' 1)) ≤
        subsetSupNorm B ω₀ * (max η 1 * Real.exp (-max η 1)) :=
      mul_le_mul_of_nonneg_left hmax_le hω_nn
    have h3 : (B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) ≤
        (B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) ≤
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hnum'_nn :
      0 ≤ subsetSupNorm B ω₀ * Real.exp (-η') + subsetSupNorm B ν +
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) := by
    have := subsetSupNorm_nonneg B ω₀
    have := subsetSupNorm_nonneg B ν
    have hB_le : (B.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin N)
    have hMF_nn : 0 ≤ partialFieldBound B ν κ := partialFieldBound_nonneg B ν hκ.le
    have hmax_nn : 0 ≤ max η' 1 * Real.exp (-max η' 1) :=
      mul_nonneg (le_max_of_le_right zero_le_one) (Real.exp_pos _).le
    have h1 : 0 ≤ (B.card : ℝ) / (N : ℝ) * m *
        (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) := by
      positivity
    have h2 : 0 ≤ ((N : ℝ) - (B.card : ℝ)) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
    positivity
  have hdiv_le :
      (subsetSupNorm B ω₀ * Real.exp (-η') + subsetSupNorm B ν +
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η' 1 * Real.exp (-max η' 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) /
        (κ * ρ * (1 - Real.exp (-η'))) ≤
      (subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν +
        2 * κ * ((B.card : ℝ) / (N : ℝ) * m *
          (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) /
        (κ * ρ * (1 - Real.exp (-η))) :=
    div_le_div₀ (hnum'_nn.trans hnum_le) hnum_le (by positivity) hden_le
  have hsq_le := pow_le_pow_left₀ (div_nonneg hnum'_nn (by positivity)) hdiv_le 2
  exact hsq_le.trans hx_bound

/-- Interval $[\eta m, T)$ for $T \in (\eta m, \infty]$, encoded via `T : WithTop ℝ`. -/
@[expose] def trappingInterval (η m : ℝ) (T : WithTop ℝ) : Set ℝ :=
  {t : ℝ | η * m ≤ t ∧ (t : WithTop ℝ) < T}

theorem trappingInterval_def (η m : ℝ) (T : WithTop ℝ) :
    trappingInterval η m T = {t : ℝ | η * m ≤ t ∧ (t : WithTop ℝ) < T} := rfl

private theorem ordConnected_trappingInterval (η m : ℝ) (T : WithTop ℝ) :
    Set.OrdConnected (trappingInterval η m T) := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ⟨ht₁.1.trans ht.1, ?_⟩⟩
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) ht₂.2

/-- **A priori partial trapping**:
Let $\mathcal{B} \subseteq [N]$, $\eta > 0$, $\rho > 0$, and $T \in (\eta m, \infty]$, and suppose
$R_{\mathcal{B}}(t) \ge \rho$ for all $t \in [\eta m, T)$. Let $x \in (-1, 1)$ satisfy
`PartialTrappingBound`, and let $y \in [-|x|, |x|]$.
1. If $i \in \mathcal{B}$ satisfies $\cos \theta_i(t_0) \ge y$ at some $t_0 \in [\eta m, T)$, then
   $\cos \theta_i(t) \ge y$ for all $t \in [t_0, T)$ and
   $\mathrm{osc}_{[\eta m, T)} \theta_i < 2\pi$.
2. For every $i \in \mathcal{B}$, $\mathrm{osc}_{[\eta m, T)} \theta_i < 4\pi$. -/
theorem partial_trapping {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    {B : Finset (Fin N)} {η ρ x : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {T : WithTop ℝ} (hT : ((η * m : ℝ) : WithTop ℝ) < T)
    (hRB : ∀ t ∈ trappingInterval η m T, ρ ≤ partialOrderParam B (θ t))
    (hx_lo : -1 < x) (hx_hi : x < 1)
    (hx_bound : PartialTrappingBound ν κ m ω₀ B η ρ x) :
    (∀ {y : ℝ}, -|x| ≤ y → y ≤ |x| → ∀ i ∈ B, ∀ t₀ ∈ trappingInterval η m T,
      y ≤ Real.cos (θ t₀ i) →
        (∀ t ∈ trappingInterval η m T, t₀ ≤ t → y ≤ Real.cos (θ t i)) ∧
          setOsc (trappingInterval η m T) (fun t ↦ θ t i) < 2 * Real.pi) ∧
    (∀ i ∈ B, setOsc (trappingInterval η m T) (fun t ↦ θ t i) < 4 * Real.pi) ∧
    (∀ i ∈ B, ∀ t₁ ∈ trappingInterval η m T, ∀ t₂ ∈ trappingInterval η m T,
      |θ t₂ i - θ t₁ i| ≤ 4 * Real.pi) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hcoord_cont : ∀ i : Fin N, Continuous (fun t ↦ θ t i) := fun i ↦
    (continuous_apply i).comp hθ_cont
  -- Core barrier derivative inequality at any boundary crossing `cos (θ t₁ i) = y`
  have hderiv_pos : ∀ {y : ℝ}, -|x| ≤ y → y ≤ |x| → ∀ i ∈ B,
      ∀ t₁ ∈ trappingInterval η m T, Real.cos (θ t₁ i) = y →
        0 < -Real.sin (θ t₁ i) * deriv θ t₁ i := by
    intro y hy_lo hy_hi i hiB t₁ ht₁ hcos_eq
    have hy2_le_x2 : y ^ 2 ≤ x ^ 2 := by
      have habs_y : |y| ≤ |x| := abs_le.mpr ⟨hy_lo, hy_hi⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) habs_y 2
    have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mpr ⟨hx_lo, hx_hi⟩]
    have h1y2_pos : 0 < 1 - y ^ 2 := by linarith
    have hsin_sq : (Real.sin (θ t₁ i)) ^ 2 = 1 - y ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (θ t₁ i)
      rw [hcos_eq] at hsc; linarith
    have habs_sin : |Real.sin (θ t₁ i)| = Real.sqrt (1 - y ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsin_sq]
    have habs_sin_pos : 0 < |Real.sin (θ t₁ i)| := by
      rw [habs_sin]; exact Real.sqrt_pos.mpr h1y2_pos
    have ht1_pos : 0 < t₁ := lt_of_lt_of_le (mul_pos hη hm) ht₁.1
    have h1m_pos : 0 < 1 - Real.exp (-t₁ / m) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hm))
    have h1m_lt1 : 1 - Real.exp (-t₁ / m) < 1 := by linarith [Real.exp_pos (-t₁ / m)]
    have h1η_pos : 0 < 1 - Real.exp (-η) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hexp_le : Real.exp (-t₁ / m) ≤ Real.exp (-η) := by
      have hdiv : η ≤ t₁ / m := (le_div_iff₀ hm).mpr ht₁.1
      have hneg_le : -t₁ / m ≤ -η := by
        have : -(t₁ / m) ≤ -η := by linarith
        linarith [show -t₁ / m = -(t₁ / m) by ring]
      exact Real.exp_le_exp.mpr hneg_le
    have h1η_le : 1 - Real.exp (-η) ≤ 1 - Real.exp (-t₁ / m) := by linarith
    have hlow := abs_le.mp (order_lowering_partial hκ.le hm hθ hiB ht1_pos.le)
    have hcard_le : B.card ≤ N := by simpa using Finset.card_le_univ B
    have hcast_sub : (((N - B.card : ℕ) : ℝ) / (N : ℝ)) = ((N : ℝ) - (B.card : ℝ)) / (N : ℝ) := by
      rw [Nat.cast_sub hcard_le]
    have hωi_le : |ω₀ i| ≤ subsetSupNorm B ω₀ := abs_le_subsetSupNorm hiB
    have hνi_le : |ν i| ≤ subsetSupNorm B ν := abs_le_subsetSupNorm hiB
    have htrig_lb :
        κ * partialOrderParam B (θ t₁) * (Real.sin (θ t₁ i)) ^ 2 * (1 - Real.exp (-t₁ / m)) -
          |Real.sin (θ t₁ i)| *
            (subsetSupNorm B ω₀ * Real.exp (-t₁ / m) +
              subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) +
              2 * κ * (1 - Real.exp (-t₁ / m)) *
                ((B.card : ℝ) / (N : ℝ) *
                    (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                      m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
                  ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) ≤
          -Real.sin (θ t₁ i) * deriv θ t₁ i := by
      rw [hcast_sub] at hlow
      have hω_term : |ω₀ i * Real.exp (-t₁ / m)| ≤ subsetSupNorm B ω₀ * Real.exp (-t₁ / m) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hωi_le (Real.exp_pos _).le
      have hν_term : |ν i * (1 - Real.exp (-t₁ / m))| ≤
          subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) := by
        rw [abs_mul, abs_of_pos h1m_pos]
        exact mul_le_mul_of_nonneg_right hνi_le h1m_pos.le
      have hω_b := abs_le.mp hω_term
      have hν_b := abs_le.mp hν_term
      have hlow1 := hlow.1
      have hlow2 := hlow.2
      have hlin_low :
          -(subsetSupNorm B ω₀ * Real.exp (-t₁ / m) + subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) +
            2 * κ * (1 - Real.exp (-t₁ / m)) *
              ((B.card : ℝ) / (N : ℝ) *
                  (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                    m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
                ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) ≤
          deriv θ t₁ i +
            κ * partialOrderParam B (θ t₁) * Real.sin (θ t₁ i) * (1 - Real.exp (-t₁ / m)) := by
        linarith only [hlow1, hω_b.1, hν_b.1]
      have hlin_high :
          deriv θ t₁ i +
            κ * partialOrderParam B (θ t₁) * Real.sin (θ t₁ i) * (1 - Real.exp (-t₁ / m)) ≤
          subsetSupNorm B ω₀ * Real.exp (-t₁ / m) + subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) +
            2 * κ * (1 - Real.exp (-t₁ / m)) *
              ((B.card : ℝ) / (N : ℝ) *
                  (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                    m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
                ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) := by
        linarith only [hlow2, hω_b.2, hν_b.2]
      rcases le_total 0 (Real.sin (θ t₁ i)) with hsin_nn | hsin_np
      · rw [abs_of_nonneg hsin_nn]
        have hmul := mul_le_mul_of_nonneg_left hlin_high hsin_nn
        have hsq : Real.sin (θ t₁ i) * (κ * partialOrderParam B (θ t₁) * Real.sin (θ t₁ i) *
            (1 - Real.exp (-t₁ / m))) =
            κ * partialOrderParam B (θ t₁) * (Real.sin (θ t₁ i)) ^ 2 *
              (1 - Real.exp (-t₁ / m)) := by
          ring
        linarith only [hmul, hsq]
      · rw [abs_of_nonpos hsin_np]
        have hmul := mul_le_mul_of_nonpos_right hlin_low hsin_np
        have hsq : (κ * partialOrderParam B (θ t₁) * Real.sin (θ t₁ i) *
            (1 - Real.exp (-t₁ / m))) * Real.sin (θ t₁ i) =
            κ * partialOrderParam B (θ t₁) * (Real.sin (θ t₁ i)) ^ 2 *
              (1 - Real.exp (-t₁ / m)) := by
          ring
        linarith only [hmul, hsq]
    let C_rem : ℝ := (B.card : ℝ) / (N : ℝ) * m *
        (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) +
      ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)
    have hC_rem_pos : 0 < C_rem := by
      dsimp [C_rem]
      by_cases hB0 : B = ∅
      · simp [hB0, hN_pos]
      · have hB_pos : (0 : ℝ) < B.card :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0))
        have hB_le : (B.card : ℝ) ≤ N := Nat.cast_le.mpr hcard_le
        have hMF_pos : 0 < partialFieldBound B ν κ := by
          rw [partialFieldBound_def]
          have := subsetSupNorm_nonneg B ν
          linarith
        have hω_nn : 0 ≤ subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) :=
          mul_nonneg (mul_nonneg (subsetSupNorm_nonneg B ω₀) (le_max_of_le_right zero_le_one))
            (Real.exp_pos _).le
        have h1 : 0 < (B.card : ℝ) / (N : ℝ) * m *
            (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) + partialFieldBound B ν κ) := by
          positivity
        have h2 : 0 ≤ ((N : ℝ) - (B.card : ℝ)) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
        linarith
    have hbr_le :
        (B.card : ℝ) / (N : ℝ) *
            (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
              m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
          ((N : ℝ) - (B.card : ℝ)) / (N : ℝ) ≤ C_rem := by
      have hdiv : η ≤ t₁ / m := (le_div_iff₀ hm).mpr ht₁.1
      have hunim : t₁ * Real.exp (-t₁ / m) ≤ m * (max η 1 * Real.exp (-max η 1)) := by
        have heq : t₁ * Real.exp (-t₁ / m) = m * ((t₁ / m) * Real.exp (-(t₁ / m))) := by
          have : -t₁ / m = -(t₁ / m) := by ring
          rw [this]; field_simp [hm.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left (mul_exp_neg_le_max_one hη hdiv) hm.le
      have h1m_sq : (1 - Real.exp (-t₁ / m)) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h1m_lt1.le
      have hω_nn := subsetSupNorm_nonneg B ω₀
      have hMF_nn : 0 ≤ partialFieldBound B ν κ := partialFieldBound_nonneg B ν hκ.le
      have hB_nn : 0 ≤ (B.card : ℝ) / (N : ℝ) := by positivity
      have h1 : subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) ≤
          subsetSupNorm B ω₀ * (m * (max η 1 * Real.exp (-max η 1))) := by
        calc subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m)
            = subsetSupNorm B ω₀ * (t₁ * Real.exp (-t₁ / m)) := by ring
          _ ≤ subsetSupNorm B ω₀ * (m * (max η 1 * Real.exp (-max η 1))) :=
              mul_le_mul_of_nonneg_left hunim hω_nn
      have h2 : m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2 ≤
          m * partialFieldBound B ν κ * 1 :=
        mul_le_mul_of_nonneg_left h1m_sq (by positivity)
      have h3 : (B.card : ℝ) / (N : ℝ) *
            (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
              m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) ≤
          (B.card : ℝ) / (N : ℝ) *
            (m * (subsetSupNorm B ω₀ * max η 1 * Real.exp (-max η 1) +
              partialFieldBound B ν κ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB_nn
      dsimp [C_rem]
      linarith
    have hrem_strict :
        subsetSupNorm B ω₀ * Real.exp (-t₁ / m) +
          subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) +
          2 * κ * (1 - Real.exp (-t₁ / m)) *
            ((B.card : ℝ) / (N : ℝ) *
                (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                  m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
              ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) <
        subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν + 2 * κ * C_rem := by
      have h1 : subsetSupNorm B ω₀ * Real.exp (-t₁ / m) ≤ subsetSupNorm B ω₀ * Real.exp (-η) :=
        mul_le_mul_of_nonneg_left hexp_le (subsetSupNorm_nonneg B ω₀)
      have h2 : subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) ≤ subsetSupNorm B ν * 1 :=
        mul_le_mul_of_nonneg_left h1m_lt1.le (subsetSupNorm_nonneg B ν)
      have h3 : 2 * κ * (1 - Real.exp (-t₁ / m)) *
            ((B.card : ℝ) / (N : ℝ) *
                (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                  m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
              ((N : ℝ) - (B.card : ℝ)) / (N : ℝ)) ≤
            2 * κ * (1 - Real.exp (-t₁ / m)) * C_rem :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)
      have h4 : 2 * κ * (1 - Real.exp (-t₁ / m)) * C_rem < 2 * κ * 1 * C_rem :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1m_lt1 (by positivity)) hC_rem_pos
      linarith
    let num : ℝ := subsetSupNorm B ω₀ * Real.exp (-η) + subsetSupNorm B ν + 2 * κ * C_rem
    let den : ℝ := κ * ρ * (1 - Real.exp (-η))
    have hden_pos : 0 < den := by positivity
    have hnum_nn : 0 ≤ num := by
      dsimp [num]
      have := subsetSupNorm_nonneg B ω₀
      have := subsetSupNorm_nonneg B ν
      positivity
    have hnum_le : num ≤ den * Real.sqrt (1 - y ^ 2) := by
      have hsq : (num / den) ^ 2 ≤ 1 - y ^ 2 := by
        calc (num / den) ^ 2 ≤ 1 - x ^ 2 := hx_bound
          _ ≤ 1 - y ^ 2 := by linarith
      have hdiv_le : num / den ≤ Real.sqrt (1 - y ^ 2) := by
        calc num / den = Real.sqrt ((num / den) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_le_sqrt hsq
      linarith [(div_le_iff₀ hden_pos).mp hdiv_le]
    have hlead_ge : |Real.sin (θ t₁ i)| * (den * Real.sqrt (1 - y ^ 2)) ≤
        κ * partialOrderParam B (θ t₁) * (Real.sin (θ t₁ i)) ^ 2 * (1 - Real.exp (-t₁ / m)) := by
      have hRB1 : ρ ≤ partialOrderParam B (θ t₁) := hRB t₁ ht₁
      have hRB1_nn : 0 ≤ partialOrderParam B (θ t₁) := partialOrderParam_nonneg B (θ t₁)
      have hsin_eq : |Real.sin (θ t₁ i)| * Real.sqrt (1 - y ^ 2) = (Real.sin (θ t₁ i)) ^ 2 := by
        rw [habs_sin, Real.mul_self_sqrt h1y2_pos.le, hsin_sq]
      calc |Real.sin (θ t₁ i)| * (den * Real.sqrt (1 - y ^ 2))
          = κ * ρ * (Real.sin (θ t₁ i)) ^ 2 * (1 - Real.exp (-η)) := by
              dsimp [den]; linear_combination (κ * ρ * (1 - Real.exp (-η))) * hsin_eq
        _ ≤ κ * partialOrderParam B (θ t₁) * (Real.sin (θ t₁ i)) ^ 2 *
              (1 - Real.exp (-t₁ / m)) := by
              have hsin2_nn : 0 ≤ (Real.sin (θ t₁ i)) ^ 2 := sq_nonneg _
              gcongr
    have hrem_prod :
        |Real.sin (θ t₁ i)| *
          (subsetSupNorm B ω₀ * Real.exp (-t₁ / m) +
            subsetSupNorm B ν * (1 - Real.exp (-t₁ / m)) +
            2 * κ * (1 - Real.exp (-t₁ / m)) *
              ((B.card : ℝ) / (N : ℝ) *
                  (subsetSupNorm B ω₀ * t₁ * Real.exp (-t₁ / m) +
                    m * partialFieldBound B ν κ * (1 - Real.exp (-t₁ / m)) ^ 2) +
                ((N : ℝ) - (B.card : ℝ)) / (N : ℝ))) <
        |Real.sin (θ t₁ i)| * num :=
      mul_lt_mul_of_pos_left hrem_strict habs_sin_pos
    have hnum_prod : |Real.sin (θ t₁ i)| * num ≤
        |Real.sin (θ t₁ i)| * (den * Real.sqrt (1 - y ^ 2)) :=
      mul_le_mul_of_nonneg_left hnum_le habs_sin_pos.le
    linarith
  -- Forward invariance of `cos (θ t i) ≥ y` from any `t₀ ∈ trappingInterval η m T`
  have hcos_ge : ∀ {y : ℝ}, -|x| ≤ y → y ≤ |x| → ∀ i ∈ B, ∀ t₀ ∈ trappingInterval η m T,
      y ≤ Real.cos (θ t₀ i) → ∀ t ∈ trappingInterval η m T, t₀ ≤ t → y ≤ Real.cos (θ t i) := by
    intro y hy_lo hy_hi i hiB t₀ ht₀ hcos_t0 t_star ht_star ht0_star
    by_contra hlt
    push Not at hlt
    have hlocal_cross : ∀ t₁ ∈ Set.Icc t₀ t_star, Real.cos (θ t₁ i) = y →
        (∃ δ₁ > 0, ∀ t ∈ Set.Ioo t₁ (t₁ + δ₁), y < Real.cos (θ t i)) ∧
        (∃ δ₂ > 0, ∀ t ∈ Set.Ioo (t₁ - δ₂) t₁, Real.cos (θ t i) < y) := by
      intro t₁ ht₁ hcos1
      have ht₁_mem : t₁ ∈ trappingInterval η m T :=
        (ordConnected_trappingInterval η m T).out ht₀ ht_star ht₁
      have hhd :
          HasDerivAt (fun t ↦ Real.cos (θ t i)) (-Real.sin (θ t₁ i) * deriv θ t₁ i) t₁ := by
        simpa [mul_comm] using (hθ.hasDerivAt_coord i t₁).1.cos
      have hpos := hderiv_pos hy_lo hy_hi i hiB t₁ ht₁_mem hcos1
      have hten := hhd.tendsto_slope_zero
      rw [tendsto_nhds] at hten
      have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          0 < t⁻¹ • (Real.cos (θ (t₁ + t) i) - Real.cos (θ t₁ i)) :=
        hten (Set.Ioi 0) isOpen_Ioi hpos
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hmem
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hmem
      refine ⟨⟨δ, hδ_pos, fun t ht ↦ ?_⟩, ⟨δ, hδ_pos, fun t ht ↦ ?_⟩⟩
      · have hne : t - t₁ ≠ 0 := by linarith [ht.1]
        have hdist : t - t₁ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
          linarith [ht.2]
        have hsl : 0 < (t - t₁)⁻¹ * (Real.cos (θ t i) - Real.cos (θ t₁ i)) := by
          have h0 := hδ_sub ⟨hdist, hne⟩
          rw [add_sub_cancel, smul_eq_mul] at h0
          exact h0
        have hdiff_pos := pos_of_mul_pos_right hsl (inv_pos.mpr (by linarith [ht.1])).le
        linarith
      · have hne : t - t₁ ≠ 0 := by linarith [ht.2]
        have hdist : t - t₁ ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith [ht.2])]
          linarith [ht.1]
        have hsl : 0 < (t - t₁)⁻¹ * (Real.cos (θ t i) - Real.cos (θ t₁ i)) := by
          have h0 := hδ_sub ⟨hdist, hne⟩
          rw [add_sub_cancel, smul_eq_mul] at h0
          exact h0
        have hdiff_neg := neg_of_mul_pos_right hsl (inv_lt_zero.mpr (by linarith [ht.2])).le
        linarith
    let S₁ : Set ℝ := {t ∈ Set.Icc t₀ t_star | Real.cos (θ t i) ≤ y}
    have hS₁_ne : S₁.Nonempty := ⟨t_star, ⟨ht0_star, le_rfl⟩, hlt.le⟩
    have hbdd_S₁ : BddBelow S₁ := ⟨t₀, fun t ht ↦ ht.1.1⟩
    have hS₁_closed : IsClosed S₁ :=
      isClosed_Icc.inter (isClosed_le (Real.continuous_cos.comp (hcoord_cont i)) continuous_const)
    let t₁ : ℝ := sInf S₁
    have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hbdd_S₁
    have ht₁_eq : Real.cos (θ t₁ i) = y := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with h_eq | ht0_lt1
      · have hcos_eq1 : Real.cos (θ t₁ i) = Real.cos (θ t₀ i) := by rw [← h_eq]
        exact le_antisymm ht₁_mem.2 (hcos_eq1 ▸ hcos_t0)
      · by_contra hne
        have hlt1 : Real.cos (θ t₁ i) < y := lt_of_le_of_ne ht₁_mem.2 hne
        have hcont1 : ContinuousAt (fun t ↦ Real.cos (θ t i)) t₁ :=
          (Real.continuous_cos.comp (hcoord_cont i)).continuousAt
        rw [ContinuousAt, tendsto_nhds] at hcont1
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
          (hcont1 (Set.Iio y) isOpen_Iio hlt1)
        let t_prev := max t₀ (t₁ - δ / 2)
        have hprev_lt : t_prev < t₁ := max_lt ht0_lt1 (by linarith)
        have hprev_mem : t_prev ∈ S₁ := by
          refine ⟨⟨le_max_left _ _, hprev_lt.le.trans ht₁_mem.1.2⟩, le_of_lt (hδ_ball ?_)⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith [le_max_right t₀ (t₁ - δ / 2)]
        linarith [csInf_le hbdd_S₁ hprev_mem]
    have ht₁_lt_star : t₁ < t_star :=
      lt_of_le_of_ne ht₁_mem.1.2 (fun h ↦ by
        have hcos_eq_s : Real.cos (θ t_star i) = y := by rw [← h, ht₁_eq]
        linarith)
    obtain ⟨⟨δ₁, hδ₁_pos, hδ₁_gt⟩, _⟩ := hlocal_cross t₁ ht₁_mem.1 ht₁_eq
    let t₂ : ℝ := min t_star (t₁ + δ₁ / 2)
    have ht₂_gt1 : t₁ < t₂ := lt_min ht₁_lt_star (by linarith)
    have ht₂_lt_add : t₂ < t₁ + δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hcos_t₂ : y < Real.cos (θ t₂ i) := hδ₁_gt t₂ ⟨ht₂_gt1, ht₂_lt_add⟩
    have ht₂_lt_star : t₂ < t_star :=
      lt_of_le_of_ne (min_le_left _ _) (fun h ↦ by
        have hcos_eq_s : Real.cos (θ t_star i) = Real.cos (θ t₂ i) := by rw [h]
        linarith)
    let S₂ : Set ℝ := {t ∈ Set.Icc t₂ t_star | Real.cos (θ t i) ≤ y}
    have hS₂_ne : S₂.Nonempty := ⟨t_star, ⟨ht₂_lt_star.le, le_rfl⟩, hlt.le⟩
    have hbdd_S₂ : BddBelow S₂ := ⟨t₂, fun t ht ↦ ht.1.1⟩
    have hS₂_closed : IsClosed S₂ :=
      isClosed_Icc.inter (isClosed_le (Real.continuous_cos.comp (hcoord_cont i)) continuous_const)
    let t₃ : ℝ := sInf S₂
    have ht₃_mem : t₃ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hbdd_S₂
    have ht₂_lt3 : t₂ < t₃ :=
      lt_of_le_of_ne ht₃_mem.1.1 (fun h ↦ by
        have hcos_eq2 : Real.cos (θ t₂ i) ≤ y := by rw [h]; exact ht₃_mem.2
        linarith)
    have ht₃_eq : Real.cos (θ t₃ i) = y := by
      by_contra hne
      have hlt3 : Real.cos (θ t₃ i) < y := lt_of_le_of_ne ht₃_mem.2 hne
      have hcont3 : ContinuousAt (fun t ↦ Real.cos (θ t i)) t₃ :=
        (Real.continuous_cos.comp (hcoord_cont i)).continuousAt
      rw [ContinuousAt, tendsto_nhds] at hcont3
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
        (hcont3 (Set.Iio y) isOpen_Iio hlt3)
      let t_prev := max t₂ (t₃ - δ / 2)
      have hprev_lt : t_prev < t₃ := max_lt ht₂_lt3 (by linarith)
      have hprev_mem : t_prev ∈ S₂ := by
        refine ⟨⟨le_max_left _ _, hprev_lt.le.trans ht₃_mem.1.2⟩, le_of_lt (hδ_ball ?_)⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [le_max_right t₂ (t₃ - δ / 2)]
      linarith [csInf_le hbdd_S₂ hprev_mem]
    obtain ⟨_, ⟨δ₂, hδ₂_pos, hδ₂_lt⟩⟩ :=
      hlocal_cross t₃ ⟨ht₁_mem.1.1.trans (ht₂_gt1.le.trans ht₃_mem.1.1), ht₃_mem.1.2⟩ ht₃_eq
    let t_bad := max t₂ (t₃ - δ₂ / 2)
    have hbad_lt3 : t_bad < t₃ := max_lt ht₂_lt3 (by linarith)
    have hbad_ge2 : t₂ ≤ t_bad := le_max_left _ _
    have hbad_cos : Real.cos (θ t_bad i) < y :=
      hδ₂_lt t_bad ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hbad_lt3⟩
    have hbad_mem : t_bad ∈ S₂ := ⟨⟨hbad_ge2, hbad_lt3.le.trans ht₃_mem.1.2⟩, hbad_cos.le⟩
    linarith [csInf_le hbdd_S₂ hbad_mem]
  -- Full-interval `< 2π` enclosure for every `i ∈ B` via `exists_Icc_of_forward_cos_trap`
  have hbox_2pi : ∀ i ∈ B, ∃ a b : ℝ,
      b - a < 2 * Real.pi ∧ ∀ t ∈ trappingInterval η m T, θ t i ∈ Set.Icc a b := by
    intro i hiB
    have hnegx_gt : -1 < -|x| := by linarith [abs_lt.mpr ⟨hx_lo, hx_hi⟩]
    have hnegx_lt1 : -|x| < 1 := by linarith [abs_nonneg x]
    exact exists_Icc_of_forward_cos_trap (I := trappingInterval η m T) (a₀ := η * m)
      ⟨le_rfl, hT⟩ (fun _ ht ↦ ht.1)
      (ordConnected_trappingInterval η m T) (hcoord_cont i) hnegx_gt hnegx_lt1
      fun t₁ ht₁ hcos₁ t ht ht₁_le ↦
        hcos_ge le_rfl ((neg_abs_le x).trans (le_abs_self x)) i hiB t₁ ht₁ hcos₁ t ht ht₁_le
  refine ⟨fun hy_lo hy_hi i hiB t₀ ht₀ hcos_t0 ↦ ⟨hcos_ge hy_lo hy_hi i hiB t₀ ht₀ hcos_t0, ?_⟩,
    fun i hiB ↦ ?_, fun i hiB t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · obtain ⟨a, b, hba, hbox⟩ := hbox_2pi i hiB
    exact (setOsc_le_of_mem_Icc ⟨t₀, ht₀⟩ hbox).trans_lt hba
  · obtain ⟨a, b, hba, hbox⟩ := hbox_2pi i hiB
    have hne_I : (trappingInterval η m T).Nonempty := ⟨η * m, le_rfl, hT⟩
    exact ((setOsc_le_of_mem_Icc hne_I hbox).trans_lt hba).trans (by linarith [Real.pi_pos])
  · obtain ⟨a, b, hba, hbox⟩ := hbox_2pi i hiB
    rcases hbox t₁ ht₁ with ⟨h1a, h1b⟩
    rcases hbox t₂ ht₂ with ⟨h2a, h2b⟩
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos]

/-! ### Proposition 4.3: Criterion for Partial Oscillator Death -/

/-- **Criterion for partial oscillator death**:
Let $\Theta(t)$ be the solution to the inertial Winfree system, and let $\eta > 0$,
$t_0 \ge \eta m$, $\rho \in (0, 2]$, $x \in (-1, 1)$, and
$\mathcal{A} \subseteq \mathcal{B} \subseteq [N]$. Assume `PartialTrappingBound` and assume
that at time $t_0$, $\cos \theta_i(t_0) \ge x$ for every $i \in \mathcal{A}$ and
$\frac{1}{N} \sum_{i \in \mathcal{A}} (1 + \cos \theta_i(t_0)) > \frac{2\rho}{1 + |x|}$.
Then:
1. $R_{\mathcal{A}}(t) \ge \rho$ for every $t \ge t_0$;
2. $\cos \theta_i(t) \ge x$ for every $i \in \mathcal{A}$ and $t \ge t_0$, and
   $\mathrm{osc}_{[t_0, \infty)} \theta_i < 2\pi$ for every $i \in \mathcal{A}$;
3. $\mathrm{osc}_{[t_0, \infty)} \theta_i < 4\pi$ for every $i \in \mathcal{B}$. -/
theorem partial_oscillator_death {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θ : ℝ → Fin N → ℝ}
    (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ)
    {η t₀ ρ x : ℝ} (hη : 0 < η) (ht₀ : η * m ≤ t₀) (hρ_pos : 0 < ρ)
    (hx_lo : -1 < x) (hx_hi : x < 1)
    {A B : Finset (Fin N)} (hAB : A ⊆ B)
    (hx_bound : PartialTrappingBound ν κ m ω₀ B η ρ x)
    (hinit_cos : ∀ i ∈ A, x ≤ Real.cos (θ t₀ i))
    (hinit_sum : 2 * ρ / (1 + |x|) < (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ t₀ i))) :
    (∀ t ≥ t₀, ρ ≤ partialOrderParam A (θ t)) ∧
    (∀ i ∈ A, ∀ t ≥ t₀, x ≤ Real.cos (θ t i)) ∧
    (∀ i ∈ A, setOsc (Set.Ici t₀) (fun t ↦ θ t i) < 2 * Real.pi) ∧
    (∀ i ∈ B, setOsc (Set.Ici t₀) (fun t ↦ θ t i) < 4 * Real.pi) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hRA_cont : Continuous (fun t ↦ partialOrderParam A (θ t)) := by
    simp only [partialOrderParam_def]
    fun_prop
  -- Shift `η` to `η₀ := t₀ / m ≥ η` so `trappingInterval η₀ m T = Set.Ico t₀ T`
  let η₀ : ℝ := t₀ / m
  have hη₀_ge : η ≤ η₀ := (le_div_iff₀ hm).mpr ht₀
  have hη₀_pos : 0 < η₀ := hη.trans_le hη₀_ge
  have hη₀_mul : η₀ * m = t₀ := div_mul_cancel₀ t₀ hm.ne'
  have hx_bound₀ : PartialTrappingBound ν κ m ω₀ B η₀ ρ x :=
    hx_bound.mono_eta hN hκ hm hη hη₀_ge hρ_pos
  have habs_x_lt1 : |x| < 1 := abs_lt.mpr ⟨hx_lo, hx_hi⟩
  have h1x_pos : 0 < 1 + |x| := by linarith [abs_nonneg x]
  have h1x_lt2 : 1 + |x| < 2 := by linarith
  -- Lower bound on `R_A(t)` from trapping at `t₀`
  have hbootstrap_step : ∀ {T : WithTop ℝ}, ((t₀ : ℝ) : WithTop ℝ) < T →
      (∀ t ∈ trappingInterval η₀ m T, ρ ≤ partialOrderParam A (θ t)) →
      ∀ t ∈ trappingInterval η₀ m T,
        ((1 + |x|) / 2) * ((1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ t₀ i))) ≤
          partialOrderParam A (θ t) := by
    intro T hT hRA_T
    have hT' : ((η₀ * m : ℝ) : WithTop ℝ) < T := by rwa [hη₀_mul]
    have hRB_T : ∀ t ∈ trappingInterval η₀ m T, ρ ≤ partialOrderParam B (θ t) := fun t ht ↦
      (hRA_T t ht).trans (partialOrderParam_mono hAB (θ t))
    obtain ⟨htrap, _, _⟩ :=
      partial_trapping hN hκ hm hθ hη₀_pos hρ_pos hT' hRB_T hx_lo hx_hi hx_bound₀
    have ht₀_mem : t₀ ∈ trappingInterval η₀ m T := ⟨hη₀_mul.le, hT⟩
    intro t ht
    have ht0_le : t₀ ≤ t := hη₀_mul ▸ ht.1
    have hcoord_lb : ∀ i ∈ A,
        ((1 + |x|) / 2) * (1 + Real.cos (θ t₀ i)) ≤ 1 + Real.cos (θ t i) := by
      intro i hiA
      rcases le_total (Real.cos (θ t₀ i)) |x| with hle_abs | hgt_abs
      · have hcos_ge :=
          (htrap (y := Real.cos (θ t₀ i)) ((neg_abs_le x).trans (hinit_cos i hiA)) hle_abs
            i (hAB hiA) t₀ ht₀_mem le_rfl).1 t ht ht0_le
        have h1cos_nn : 0 ≤ 1 + Real.cos (θ t₀ i) := by linarith [Real.neg_one_le_cos (θ t₀ i)]
        have hfac_le1 : (1 + |x|) / 2 ≤ 1 := by linarith
        have h1 : ((1 + |x|) / 2) * (1 + Real.cos (θ t₀ i)) ≤ 1 * (1 + Real.cos (θ t₀ i)) :=
          mul_le_mul_of_nonneg_right hfac_le1 h1cos_nn
        linarith
      · have hcos_ge :=
          (htrap (y := |x|) ((neg_abs_le x).trans (le_abs_self x)) le_rfl
            i (hAB hiA) t₀ ht₀_mem hgt_abs).1 t ht ht0_le
        have h1cos_le2 : 1 + Real.cos (θ t₀ i) ≤ 2 := by linarith [Real.cos_le_one (θ t₀ i)]
        have h1 : ((1 + |x|) / 2) * (1 + Real.cos (θ t₀ i)) ≤ ((1 + |x|) / 2) * 2 :=
          mul_le_mul_of_nonneg_left h1cos_le2 (by positivity)
        linarith
    rw [partialOrderParam_def]
    have hsum := Finset.sum_le_sum hcoord_lb
    rw [← Finset.mul_sum] at hsum
    have hN_inv_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    calc ((1 + |x|) / 2) * ((1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ t₀ i)))
        = (1 / (N : ℝ)) * (((1 + |x|) / 2) * ∑ i ∈ A, (1 + Real.cos (θ t₀ i))) := by ring
      _ ≤ (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ t i)) :=
          mul_le_mul_of_nonneg_left hsum hN_inv_nn
  -- Bootstrap set `𝒯 = {T > t₀ | ∀ t ∈ [t₀, T), R_A(t) ≥ ρ}`
  let T_set : Set ℝ := {T : ℝ | t₀ < T ∧ ∀ t ∈ Set.Ico t₀ T, ρ ≤ partialOrderParam A (θ t)}
  have hRA_t0_gt : ρ < partialOrderParam A (θ t₀) := by
    have h1 : ρ < 2 * ρ / (1 + |x|) := by
      rw [lt_div_iff₀ h1x_pos]; nlinarith
    exact h1.trans hinit_sum
  have hT_nonempty : T_set.Nonempty := by
    have hcont0 := hRA_cont.continuousAt (x := t₀)
    rw [ContinuousAt, tendsto_nhds] at hcont0
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (hcont0 (Set.Ioi ρ) isOpen_Ioi hRA_t0_gt)
    refine ⟨t₀ + δ, by linarith, fun t ht ↦ le_of_lt (hδ_ball ?_)⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have hT_unbdd : ¬ BddAbove T_set := by
    intro hbdd
    let T_star : ℝ := sSup T_set
    have ⟨T_wit, hT_wit⟩ := hT_nonempty
    have ht0_lt_star : t₀ < T_star := lt_of_lt_of_le hT_wit.1 (le_csSup hbdd hT_wit)
    have hIco_star : ∀ t ∈ trappingInterval η₀ m (T_star : WithTop ℝ),
        ρ ≤ partialOrderParam A (θ t) := by
      intro t ht
      have ht_ge : t₀ ≤ t := hη₀_mul ▸ ht.1
      have ht_lt : t < T_star := WithTop.coe_lt_coe.mp ht.2
      obtain ⟨T₁, hT₁_mem, ht_lt_T₁⟩ := exists_lt_of_lt_csSup hT_nonempty ht_lt
      exact hT₁_mem.2 t ⟨ht_ge, ht_lt_T₁⟩
    have hlow_star := hbootstrap_step (WithTop.coe_lt_coe.mpr ht0_lt_star) hIco_star
    let L_val : ℝ := ((1 + |x|) / 2) * ((1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ t₀ i)))
    have hL_gt_ρ : ρ < L_val := by
      dsimp [L_val]
      have hmul := mul_lt_mul_of_pos_left hinit_sum (by positivity : 0 < (1 + |x|) / 2)
      have hcancel : ((1 + |x|) / 2) * (2 * ρ / (1 + |x|)) = ρ := by
        field_simp [h1x_pos.ne']
      linarith
    have hRA_star_ge : L_val ≤ partialOrderParam A (θ T_star) := by
      have hcl : T_star ∈ closure (Set.Ico t₀ T_star) := by
        rw [closure_Ico ht0_lt_star.ne]; exact Set.right_mem_Icc.mpr ht0_lt_star.le
      have hclosed : IsClosed {t : ℝ | L_val ≤ partialOrderParam A (θ t)} :=
        isClosed_le continuous_const hRA_cont
      refine closure_minimal (s := Set.Ico t₀ T_star)
        (t := {t : ℝ | L_val ≤ partialOrderParam A (θ t)})
        (fun t ht ↦ hlow_star t ⟨hη₀_mul ▸ ht.1, WithTop.coe_lt_coe.mpr ht.2⟩) hclosed hcl
    have hRA_star_gt : ρ < partialOrderParam A (θ T_star) := hL_gt_ρ.trans_le hRA_star_ge
    have hcont_star := hRA_cont.continuousAt (x := T_star)
    rw [ContinuousAt, tendsto_nhds] at hcont_star
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_star (Set.Ioi ρ) isOpen_Ioi hRA_star_gt)
    have hT_ext : T_star + δ ∈ T_set := by
      refine ⟨by linarith, fun t ht ↦ ?_⟩
      rcases lt_or_ge t T_star with ht_lt | ht_ge
      · exact hIco_star t ⟨hη₀_mul ▸ ht.1, WithTop.coe_lt_coe.mpr ht_lt⟩
      · refine le_of_lt (hδ_ball ?_)
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2]
    linarith [le_csSup hbdd hT_ext]
  have hRA_all : ∀ t ≥ t₀, ρ ≤ partialOrderParam A (θ t) := by
    intro t ht
    rw [not_bddAbove_iff] at hT_unbdd
    obtain ⟨T₁, hT₁_mem, ht_lt_T₁⟩ := hT_unbdd t
    exact hT₁_mem.2 t ⟨ht, ht_lt_T₁⟩
  -- Apply Lemma 4.1 on `[t₀, ∞)` (`T = ⊤`)
  have hT_top : ((η₀ * m : ℝ) : WithTop ℝ) < ⊤ := WithTop.coe_lt_top _
  have htrap_Ici : trappingInterval η₀ m ⊤ = Set.Ici t₀ := by
    ext t; simp [trappingInterval, hη₀_mul]
  have hRB_all : ∀ t ∈ trappingInterval η₀ m ⊤, ρ ≤ partialOrderParam B (θ t) := by
    rw [htrap_Ici]
    intro t ht
    exact (hRA_all t ht).trans (partialOrderParam_mono hAB (θ t))
  obtain ⟨hfinal1, hfinal2, _⟩ :=
    partial_trapping hN hκ hm hθ hη₀_pos hρ_pos hT_top hRB_all hx_lo hx_hi hx_bound₀
  have ht₀_top : t₀ ∈ trappingInterval η₀ m ⊤ := by simp [trappingInterval, hη₀_mul]
  refine ⟨hRA_all, ?_, ?_, ?_⟩
  · intro i hiA t ht
    have ht_mem : t ∈ trappingInterval η₀ m ⊤ := by simp [trappingInterval, hη₀_mul, ht]
    exact (hfinal1 (neg_abs_le x) (le_abs_self x)
      i (hAB hiA) t₀ ht₀_top (hinit_cos i hiA)).1 t ht_mem ht
  · intro i hiA
    rw [← htrap_Ici]
    exact (hfinal1 (neg_abs_le x) (le_abs_self x)
      i (hAB hiA) t₀ ht₀_top (hinit_cos i hiA)).2
  · intro i hiB
    rw [← htrap_Ici]
    exact hfinal2 i hiB

/-! ### Theorem 1.1: Pathwise Synchronization -/

/-- Numerical margin check for $a = 1/50$, $b = 1/80$, $c = 1/20$:
$4bc + (2 + 2\sqrt{2}a) e^{-1} \sqrt{2} b < 1/2$. -/
private theorem pathwise_stageA_const_check :
    4 * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
      (2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.exp (-1) * Real.sqrt 2 * ((1 : ℝ) / 80) <
    (1 : ℝ) / 2 := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hprod1 : Real.exp (-1) * Real.sqrt 2 ≤ 1 * (3 / 2) :=
    mul_le_mul hexp_le1 hsqrt2_lt.le hsqrt2_pos.le zero_le_one
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hprod2 : Real.exp (-1) * (Real.sqrt 2 * Real.sqrt 2) ≤ 1 * 2 := by
    rw [hsq2]; linarith
  have hlin : (2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.exp (-1) * Real.sqrt 2 =
      2 * (Real.exp (-1) * Real.sqrt 2) +
        (2 / 50) * (Real.exp (-1) * (Real.sqrt 2 * Real.sqrt 2)) := by ring
  linarith

/-- Numerical bottleneck margin check for $a = 1/50$, $b = 1/80$, $c = 1/20$:
$e^{-1} c + a + 4\sqrt{2} e^{-1} b c + 4b(1 + a\sqrt{2})
\le \frac{\sqrt{3}}{8\sqrt{2}}(1 - e^{-1})$. -/
private theorem pathwise_stageB_const_check :
    Real.exp (-1) * ((1 : ℝ) / 20) + ((1 : ℝ) / 50) +
      4 * Real.sqrt 2 * Real.exp (-1) * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
      4 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2) ≤
    (Real.sqrt 3 / (8 * Real.sqrt 2)) * (1 - Real.exp (-1)) := by
  have hexp1_ge : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_neg1_le : Real.exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  have hexp_neg1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 10 / 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_gt : (17 : ℝ) / 10 < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdiv_ge : (17 : ℝ) / 10 / (8 * (10 / 7)) ≤ Real.sqrt 3 / (8 * Real.sqrt 2) :=
    div_le_div₀ (by positivity) hsqrt3_gt.le (by positivity) (by linarith)
  nlinarith

/-- **Pathwise synchronization**:
Fix the absolute constants $a = 1/50$, $b = 1/80$, and $c = 1/20$. For any initial data
$(\Theta^0, \Omega^0) \in \mathbb{R}^N \times \mathbb{R}^N$ and parameters
$(\mathcal{V}, \kappa, m)$ with $N > 0$, $\kappa > 0$, $m > 0$, $R_0 := R(\Theta^0) > 0$, and
$$
\frac{\|\mathcal{V}\|_\infty}{\kappa} < a R_0^{3/2},\qquad
m \kappa < b R_0^{3/2},\qquad
\frac{\|\Omega^0\|_\infty}{\kappa} < c R_0^{3/2},
$$
the solution $\Theta(t)$ to the inertial Winfree system satisfies:
1. (Oscillator death) For every $i \in [N]$, $\lim_{t \to \infty} \theta_i(t)$ and
   $\lim_{t \to \infty} \dot{\theta}_i(t) = 0$ exist (`HasOscillatorDeath θ`);
2. (Lower bound on the order parameter) $R(\Theta(t)) \ge R_0 / 4$ for all $t \ge 0$, and hence
   $\inf_{t \ge 0} R(\Theta(t)) \ge R_0 / 4$. -/
theorem pathwise_synchronization {N : ℕ} (hN : 0 < N) {ν θ₀ ω₀ : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m)
    (hR0_pos : 0 < orderParam θ₀)
    (hν : ‖ν‖ / κ < ((1 : ℝ) / 50) * orderParam θ₀ ^ ((3 : ℝ) / 2))
    (hmκ : m * κ < ((1 : ℝ) / 80) * orderParam θ₀ ^ ((3 : ℝ) / 2))
    (hω0 : ‖ω₀‖ / κ < ((1 : ℝ) / 20) * orderParam θ₀ ^ ((3 : ℝ) / 2))
    {θ : ℝ → Fin N → ℝ} (hθ : IsInertialWinfreeSol ν κ m θ₀ ω₀ θ) :
    HasOscillatorDeath θ ∧
      (∀ t ≥ 0, orderParam θ₀ / 4 ≤ orderParam (θ t)) ∧
      orderParam θ₀ / 4 ≤ sInf (Set.range fun t : {t : ℝ // 0 ≤ t} ↦ orderParam (θ t.1)) := by
  let R₀ : ℝ := orderParam θ₀
  have hR0_le2 : R₀ ≤ 2 := orderParam_le_two θ₀
  let s₀ : ℝ := Real.sqrt R₀
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hR0_pos
  have hs₀_sq : s₀ ^ 2 = R₀ := Real.sq_sqrt hR0_pos.le
  have hs₀_le_sqrt2 : s₀ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hR0_le2
  have hR0_rpow : R₀ ^ ((3 : ℝ) / 2) = s₀ ^ 3 := by
    have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add hR0_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    dsimp [s₀]
    nlinarith [hs₀_sq]
  have hν_lt : ‖ν‖ < ((1 : ℝ) / 50) * s₀ ^ 3 * κ := by
    have h1 := (div_lt_iff₀ hκ).mp (hR0_rpow ▸ hν)
    linarith
  have hmκ_lt : m * κ < ((1 : ℝ) / 80) * s₀ ^ 3 := hR0_rpow ▸ hmκ
  have hω0_lt : ‖ω₀‖ < ((1 : ℝ) / 20) * s₀ ^ 3 * κ := by
    have h1 := (div_lt_iff₀ hκ).mp (hR0_rpow ▸ hω0)
    linarith
  have hMF_lt : fieldBound ν κ < (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * κ := by
    rw [fieldBound_def]; linarith
  -- Stage A: Initial layer on `[0, m]`, establishing `R(t) > R₀ / 2` for `t ∈ [0, m]`
  have hstageA_cond :
      m * ‖ω₀‖ * (1 - Real.exp (-1)) + fieldBound ν κ * (m * Real.exp (-1)) <
        ((1 : ℝ) / 2) * R₀ := by
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have h1m_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hterm1 : m * ‖ω₀‖ * (1 - Real.exp (-1)) <
        ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (1 - Real.exp (-1)) * s₀ ^ 6 := by
      have hprod : m * ‖ω₀‖ < (((1 : ℝ) / 80) * s₀ ^ 3) * (((1 : ℝ) / 20) * s₀ ^ 3) := by
        have h1 : m * ‖ω₀‖ = (m * κ) * (‖ω₀‖ / κ) := by field_simp [hκ.ne']
        rw [h1]
        have hω_div : ‖ω₀‖ / κ < ((1 : ℝ) / 20) * s₀ ^ 3 := hR0_rpow ▸ hω0
        exact mul_lt_mul'' hmκ_lt hω_div (by positivity) (by positivity)
      calc m * ‖ω₀‖ * (1 - Real.exp (-1))
          < (((1 : ℝ) / 80) * s₀ ^ 3 * (((1 : ℝ) / 20) * s₀ ^ 3)) * (1 - Real.exp (-1)) :=
            mul_lt_mul_of_pos_right hprod h1m_pos
        _ = ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (1 - Real.exp (-1)) * s₀ ^ 6 := by ring
    have hterm2 : fieldBound ν κ * (m * Real.exp (-1)) <
        (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * ((1 : ℝ) / 80) * Real.exp (-1) * s₀ ^ 3 := by
      have hprod :
          fieldBound ν κ * m < (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * (((1 : ℝ) / 80) * s₀ ^ 3) := by
        have h1 : fieldBound ν κ * m = (fieldBound ν κ / κ) * (m * κ) := by field_simp [hκ.ne']
        rw [h1]
        have hMF_div : fieldBound ν κ / κ < 2 + ((1 : ℝ) / 50) * s₀ ^ 3 :=
          (div_lt_iff₀ hκ).mpr hMF_lt
        have hMF_div_nn : 0 ≤ fieldBound ν κ / κ :=
          div_nonneg (fieldBound_nonneg ν hκ.le) hκ.le
        exact mul_lt_mul'' hMF_div hmκ_lt hMF_div_nn (mul_pos hm hκ).le
      calc fieldBound ν κ * (m * Real.exp (-1))
          = (fieldBound ν κ * m) * Real.exp (-1) := by ring
        _ < (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * (((1 : ℝ) / 80) * s₀ ^ 3) * Real.exp (-1) :=
            mul_lt_mul_of_pos_right hprod hexp_pos
        _ = (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * ((1 : ℝ) / 80) * Real.exp (-1) * s₀ ^ 3 := by ring
    have hs4_le : s₀ ^ 4 ≤ 4 := by
      calc s₀ ^ 4 = (s₀ ^ 2) ^ 2 := by ring
        _ = R₀ ^ 2 := by rw [hs₀_sq]
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ hR0_pos.le hR0_le2 2
        _ = 4 := by norm_num
    have hs3_le : s₀ ^ 3 ≤ 2 * Real.sqrt 2 := by
      calc s₀ ^ 3 = s₀ ^ 2 * s₀ := by ring
        _ ≤ 2 * Real.sqrt 2 :=
            mul_le_mul (by linarith [hs₀_sq]) hs₀_le_sqrt2 hs₀_pos.le (by norm_num)
    have h1m_le1 : 1 - Real.exp (-1) ≤ 1 := by linarith
    have hs2_nn : 0 ≤ s₀ ^ 2 := sq_nonneg s₀
    have hpoly :
        ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (1 - Real.exp (-1)) * s₀ ^ 6 +
          (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * ((1 : ℝ) / 80) * Real.exp (-1) * s₀ ^ 3 ≤
        (4 * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
          (2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.exp (-1) * Real.sqrt 2 * ((1 : ℝ) / 80)) *
          s₀ ^ 2 := by
      have hA : ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (1 - Real.exp (-1)) * s₀ ^ 6 ≤
          4 * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 2 := by
        calc ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (1 - Real.exp (-1)) * s₀ ^ 6
            = (((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 2) * ((1 - Real.exp (-1)) * s₀ ^ 4) := by ring
          _ ≤ (((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 2) * (1 * 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul h1m_le1 hs4_le (by positivity) zero_le_one
          _ = 4 * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 2 := by ring
      have hB : (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * ((1 : ℝ) / 80) * Real.exp (-1) * s₀ ^ 3 ≤
          (2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.exp (-1) * Real.sqrt 2 * ((1 : ℝ) / 80) *
            s₀ ^ 2 := by
        calc (2 + ((1 : ℝ) / 50) * s₀ ^ 3) * ((1 : ℝ) / 80) * Real.exp (-1) * s₀ ^ 3
            = (Real.exp (-1) * ((1 : ℝ) / 80) * s₀ ^ 2) *
                ((2 + ((1 : ℝ) / 50) * s₀ ^ 3) * s₀) := by ring
          _ ≤ (Real.exp (-1) * ((1 : ℝ) / 80) * s₀ ^ 2) *
                ((2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.sqrt 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul (by linarith) hs₀_le_sqrt2 hs₀_pos.le (by positivity)
          _ = (2 + 2 * Real.sqrt 2 * ((1 : ℝ) / 50)) * Real.exp (-1) *
                Real.sqrt 2 * ((1 : ℝ) / 80) * s₀ ^ 2 := by ring
      linarith
    have hconst := mul_lt_mul_of_pos_right pathwise_stageA_const_check (sq_pos_of_pos hs₀_pos)
    linarith [hs₀_sq]
  have hinit_layer : ∀ t ∈ Set.Icc (0 : ℝ) m, ((1 : ℝ) / 2) * orderParam θ₀ < orderParam (θ t) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) (1 * m) := by simpa using ht
    have hsmall' : m * ‖ω₀‖ * (1 - Real.exp (-1)) + fieldBound ν κ * m * (1 - 1 + Real.exp (-1)) <
        (1 - (1 : ℝ) / 2) * orderParam θ₀ := by
      have h1 : (1 - (1 : ℝ) / 2) * orderParam θ₀ = ((1 : ℝ) / 2) * R₀ := by dsimp [R₀]; ring
      have h2 : m * ‖ω₀‖ * (1 - Real.exp (-1)) + fieldBound ν κ * m * (1 - 1 + Real.exp (-1)) =
          m * ‖ω₀‖ * (1 - Real.exp (-1)) + fieldBound ν κ * (m * Real.exp (-1)) := by ring
      linarith [hstageA_cond]
    have hres := initial_layer_orderParam_gt hN hκ.le hm hθ (δ := (1 : ℝ) / 2) (η := 1)
      zero_lt_one hsmall' ht'
    linarith
  have hRm_gt : R₀ / 2 < orderParam (θ m) := by
    have h1 := hinit_layer m ⟨hm.le, le_rfl⟩
    linarith
  -- Stage B: Condensation at `t₀ = m` with `μ = ρ = R₀ / 4`, `x = -1 + R₀ / 4`
  let μ : ℝ := R₀ / 4
  let x : ℝ := -1 + μ
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμ_le_half : μ ≤ 1 / 2 := by dsimp [μ]; linarith
  have hx_lo : -1 < x := by dsimp [x]; linarith
  have hx_hi : x < 1 := by dsimp [x]; linarith
  have habs_x : |x| = 1 - μ := by
    rw [abs_of_nonpos (by dsimp [x]; linarith)]; dsimp [x]; ring
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ x ≤ Real.cos (θ m i)
  have hinit_cos : ∀ i ∈ A, x ≤ Real.cos (θ m i) := fun i hiA ↦
    (Finset.mem_filter.mp hiA).2
  have hinit_sum : 2 * μ / (1 + |x|) < (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ m i)) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsplit : orderParam (θ m) =
        partialOrderParam A (θ m) + partialOrderParam (Finset.univ \ A) (θ m) := by
      rw [← Finset.compl_eq_univ_sdiff]
      exact orderParam_eq_add_compl A (θ m)
    simp only [partialOrderParam_def] at hsplit
    have hcompl_le :
        (1 / (N : ℝ)) * ∑ i ∈ Finset.univ \ A, (1 + Real.cos (θ m i)) ≤
          μ * (((Finset.univ \ A).card : ℝ) / (N : ℝ)) := by
      have hterm : ∀ i ∈ Finset.univ \ A, 1 + Real.cos (θ m i) ≤ μ := by
        intro i hi
        have hnotA : ¬ x ≤ Real.cos (θ m i) := by
          intro hcos
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcos⟩)
        push Not at hnotA
        dsimp [x] at hnotA
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      calc (1 / (N : ℝ)) * ∑ i ∈ Finset.univ \ A, (1 + Real.cos (θ m i))
          ≤ (1 / (N : ℝ)) * (((Finset.univ \ A).card : ℝ) * μ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = μ * (((Finset.univ \ A).card : ℝ) / (N : ℝ)) := by ring
    have hA_le :
        (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ m i)) ≤
          2 * ((A.card : ℝ) / (N : ℝ)) := by
      have hterm : ∀ i ∈ A, 1 + Real.cos (θ m i) ≤ 2 := fun i _ ↦ by
        linarith [Real.cos_le_one (θ m i)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      calc (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ m i))
          ≤ (1 / (N : ℝ)) * ((A.card : ℝ) * 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 2 * ((A.card : ℝ) / (N : ℝ)) := by ring
    have hcard_sum : ((A.card : ℝ) / (N : ℝ)) + (((Finset.univ \ A).card : ℝ) / (N : ℝ)) = 1 := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      have hcR : (((Finset.univ \ A).card : ℝ) + (A.card : ℝ)) = N := by exact_mod_cast hc
      field_simp [hN_pos.ne']
      linarith
    let SA : ℝ := (1 / (N : ℝ)) * ∑ i ∈ A, (1 + Real.cos (θ m i))
    have hlin : μ * SA ≤ 2 * μ - 2 * orderParam (θ m) + 2 * SA := by nlinarith
    have h2μ_pos : 0 < 2 - μ := by linarith
    have hSA_gt : 2 * μ / (2 - μ) < SA := by
      rw [div_lt_iff₀ h2μ_pos]
      have : R₀ = 4 * μ := by dsimp [μ]; ring
      nlinarith
    have h1x_eq : 1 + |x| = 2 - μ := by rw [habs_x]; ring
    rw [h1x_eq]
    exact hSA_gt
  -- Verify `PartialTrappingBound` at `B = univ`, `η = 1`, `ρ = μ = R₀ / 4`, `x = -1 + R₀ / 4`
  have htrap_bound : PartialTrappingBound ν κ m ω₀ Finset.univ 1 μ x := by
    unfold PartialTrappingBound
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have huniv_card : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
    have hsub_ω : subsetSupNorm Finset.univ ω₀ = ‖ω₀‖ := subsetSupNorm_univ ω₀
    have hsub_ν : subsetSupNorm Finset.univ ν = ‖ν‖ := subsetSupNorm_univ ν
    have hsub_MF : partialFieldBound Finset.univ ν κ = fieldBound ν κ := by
      rw [partialFieldBound_def, fieldBound_def, subsetSupNorm_univ]
    rw [huniv_card, hsub_ω, hsub_ν, hsub_MF, max_self]
    have hN_div1 : (N : ℝ) / (N : ℝ) = 1 := div_self hN_pos.ne'
    have hN_div0 : ((N : ℝ) - (N : ℝ)) / (N : ℝ) = 0 := by simp
    rw [hN_div1, hN_div0, add_zero, one_mul]
    have h1m1_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    let C_B : ℝ := Real.exp (-1) * ((1 : ℝ) / 20) + ((1 : ℝ) / 50) +
      4 * Real.sqrt 2 * Real.exp (-1) * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
      4 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2)
    have hCB_pos : 0 < C_B := by dsimp [C_B]; positivity
    have hnum_le :
        ‖ω₀‖ * Real.exp (-1) + ‖ν‖ +
          2 * κ * (m * (‖ω₀‖ * 1 * Real.exp (-1) + fieldBound ν κ)) ≤
        C_B * s₀ ^ 3 * κ := by
      have hs3_le : s₀ ^ 3 ≤ 2 * Real.sqrt 2 := by
        calc s₀ ^ 3 = s₀ ^ 2 * s₀ := by ring
          _ ≤ 2 * Real.sqrt 2 :=
              mul_le_mul (by linarith [hs₀_sq]) hs₀_le_sqrt2 hs₀_pos.le (by norm_num)
      have hmω : m * ‖ω₀‖ ≤ ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (2 * Real.sqrt 2) * s₀ ^ 3 := by
        have h1 : m * ‖ω₀‖ = (m * κ) * (‖ω₀‖ / κ) := by field_simp [hκ.ne']
        have hω_div : ‖ω₀‖ / κ < ((1 : ℝ) / 20) * s₀ ^ 3 := hR0_rpow ▸ hω0
        have h2 : m * ‖ω₀‖ ≤ (((1 : ℝ) / 80) * s₀ ^ 3) * (((1 : ℝ) / 20) * s₀ ^ 3) := by
          rw [h1]; exact mul_le_mul hmκ_lt.le hω_div.le (by positivity) (by positivity)
        have h3 : (((1 : ℝ) / 80) * s₀ ^ 3) * (((1 : ℝ) / 20) * s₀ ^ 3) ≤
            ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (2 * Real.sqrt 2) * s₀ ^ 3 := by
          calc (((1 : ℝ) / 80) * s₀ ^ 3) * (((1 : ℝ) / 20) * s₀ ^ 3)
              = (((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 3) * s₀ ^ 3 := by ring
            _ ≤ (((1 : ℝ) / 80) * ((1 : ℝ) / 20) * s₀ ^ 3) * (2 * Real.sqrt 2) :=
                mul_le_mul_of_nonneg_left hs3_le (by positivity)
            _ = ((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (2 * Real.sqrt 2) * s₀ ^ 3 := by ring
        exact h2.trans h3
      have hmMF : m * fieldBound ν κ ≤
          2 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2) * s₀ ^ 3 := by
        have h1 : m * fieldBound ν κ = (m * κ) * (fieldBound ν κ / κ) := by field_simp [hκ.ne']
        have hMF_div : fieldBound ν κ / κ < 2 + ((1 : ℝ) / 50) * s₀ ^ 3 :=
          (div_lt_iff₀ hκ).mpr hMF_lt
        have h2 : m * fieldBound ν κ ≤
            (((1 : ℝ) / 80) * s₀ ^ 3) * (2 + ((1 : ℝ) / 50) * s₀ ^ 3) := by
          have hMF_div_nn : 0 ≤ fieldBound ν κ / κ :=
            div_nonneg (fieldBound_nonneg ν hκ.le) hκ.le
          rw [h1]; exact mul_le_mul hmκ_lt.le hMF_div.le hMF_div_nn (by positivity)
        have h3 : (((1 : ℝ) / 80) * s₀ ^ 3) * (2 + ((1 : ℝ) / 50) * s₀ ^ 3) ≤
            2 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2) * s₀ ^ 3 := by
          calc (((1 : ℝ) / 80) * s₀ ^ 3) * (2 + ((1 : ℝ) / 50) * s₀ ^ 3)
              ≤ (((1 : ℝ) / 80) * s₀ ^ 3) * (2 + ((1 : ℝ) / 50) * (2 * Real.sqrt 2)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2) * s₀ ^ 3 := by ring
        exact h2.trans h3
      dsimp [C_B]
      have hterm_ω : ‖ω₀‖ * Real.exp (-1) ≤
          Real.exp (-1) * ((1 : ℝ) / 20) * s₀ ^ 3 * κ := by
        calc ‖ω₀‖ * Real.exp (-1) ≤ (((1 : ℝ) / 20) * s₀ ^ 3 * κ) * Real.exp (-1) :=
              mul_le_mul_of_nonneg_right hω0_lt.le hexp_pos.le
          _ = Real.exp (-1) * ((1 : ℝ) / 20) * s₀ ^ 3 * κ := by ring
      have hterm_ν : ‖ν‖ ≤ ((1 : ℝ) / 50) * s₀ ^ 3 * κ := hν_lt.le
      have hterm_prod : 2 * κ * (m * (‖ω₀‖ * 1 * Real.exp (-1) + fieldBound ν κ)) ≤
          (4 * Real.sqrt 2 * Real.exp (-1) * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
            4 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2)) * s₀ ^ 3 * κ := by
        calc 2 * κ * (m * (‖ω₀‖ * 1 * Real.exp (-1) + fieldBound ν κ))
            = 2 * κ * ((m * ‖ω₀‖) * Real.exp (-1) + m * fieldBound ν κ) := by ring
          _ ≤ 2 * κ * ((((1 : ℝ) / 80) * ((1 : ℝ) / 20) * (2 * Real.sqrt 2) * s₀ ^ 3) *
                Real.exp (-1) +
                2 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2) * s₀ ^ 3) :=
              mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right hmω hexp_pos.le) hmMF) (by positivity)
          _ = (4 * Real.sqrt 2 * Real.exp (-1) * ((1 : ℝ) / 80) * ((1 : ℝ) / 20) +
                4 * ((1 : ℝ) / 80) * (1 + ((1 : ℝ) / 50) * Real.sqrt 2)) * s₀ ^ 3 * κ := by ring
      linarith
    have hnum_nn : 0 ≤ ‖ω₀‖ * Real.exp (-1) + ‖ν‖ +
        2 * κ * (m * (‖ω₀‖ * 1 * Real.exp (-1) + fieldBound ν κ)) := by
      have := norm_nonneg ω₀; have := norm_nonneg ν
      have := fieldBound_nonneg ν hκ.le
      positivity
    have hden_pos : 0 < κ * μ * (1 - Real.exp (-1)) := by positivity
    have hquot_le :
        (‖ω₀‖ * Real.exp (-1) + ‖ν‖ +
          2 * κ * (m * (‖ω₀‖ * 1 * Real.exp (-1) + fieldBound ν κ))) /
          (κ * μ * (1 - Real.exp (-1))) ≤
        (4 * C_B / (1 - Real.exp (-1))) * s₀ := by
      have h1 := div_le_div_of_nonneg_right hnum_le hden_pos.le
      have hsimp : (C_B * s₀ ^ 3 * κ) / (κ * μ * (1 - Real.exp (-1))) =
          (4 * C_B / (1 - Real.exp (-1))) * s₀ := by
        have hμ_eq : μ = s₀ ^ 2 / 4 := by dsimp [μ]; rw [hs₀_sq]
        rw [hμ_eq]
        field_simp [hκ.ne', hs₀_pos.ne', h1m1_pos.ne']
      rwa [hsimp] at h1
    have hsq_rhs :
        ((4 * C_B / (1 - Real.exp (-1))) * s₀) ^ 2 ≤ (3 / 8) * s₀ ^ 2 := by
      have hCB_le : 4 * C_B / (1 - Real.exp (-1)) ≤ Real.sqrt 3 / (2 * Real.sqrt 2) := by
        rw [div_le_iff₀ h1m1_pos]
        have hchk := pathwise_stageB_const_check
        dsimp [C_B]
        have hmul : 4 * ((Real.sqrt 3 / (8 * Real.sqrt 2)) * (1 - Real.exp (-1))) =
            (Real.sqrt 3 / (2 * Real.sqrt 2)) * (1 - Real.exp (-1)) := by ring
        linarith
      have hsq_c : (4 * C_B / (1 - Real.exp (-1))) ^ 2 ≤ 3 / 8 := by
        have h1 := pow_le_pow_left₀ (by positivity) hCB_le 2
        have h2 : (Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = 3 / 8 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        linarith
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq_c (sq_nonneg s₀)
    have hsq_lhs : (3 / 8) * s₀ ^ 2 ≤ 1 - x ^ 2 := by
      have hx_id : 1 - x ^ 2 = μ * (2 - μ) := by dsimp [x]; ring
      have hμ_eq : μ = s₀ ^ 2 / 4 := by dsimp [μ]; rw [hs₀_sq]
      rw [hx_id, hμ_eq]
      have hs2_le2 : s₀ ^ 2 ≤ 2 := by linarith [hs₀_sq]
      calc (3 / 8) * s₀ ^ 2 = (s₀ ^ 2 / 4) * (3 / 2) := by ring
        _ ≤ (s₀ ^ 2 / 4) * (2 - s₀ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpow := pow_le_pow_left₀ (div_nonneg hnum_nn hden_pos.le) hquot_le 2
    linarith
  -- Stage C: Apply Proposition 4.3 at `η = 1`, `t₀ = m`, `ρ = μ = R₀ / 4`
  obtain ⟨hRA_ge, _, _, _⟩ :=
    partial_oscillator_death hN hκ hm hθ zero_lt_one (by rw [one_mul]) hμ_pos hx_lo hx_hi
      (Finset.subset_univ A) htrap_bound hinit_cos hinit_sum
  have hR_all_ge : ∀ t ≥ 0, R₀ / 4 ≤ orderParam (θ t) := by
    intro t ht
    rcases le_or_gt t m with hle_m | hgt_m
    · have h1 := hinit_layer t ⟨ht, hle_m⟩
      linarith
    · exact (hRA_ge t hgt_m.le).trans (partialOrderParam_mono (Finset.subset_univ A) (θ t))
  have hinf_ge : R₀ / 4 ≤ sInf (Set.range fun t : {t : ℝ // 0 ≤ t} ↦ orderParam (θ t.1)) := by
    refine le_csInf ⟨orderParam (θ 0), ⟨0, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact hR_all_ge t ht
  -- Uniform boundedness of `θ` on `[0, ∞)` from `partial_trapping` on `[m, ∞)` and compactness
  -- on `[0, m]`
  have hθ_cont : Continuous θ := Differentiable.continuous fun t ↦ (hθ.2.2 t).1.differentiableAt
  have hR_top : ∀ t ∈ trappingInterval 1 m ⊤, μ ≤ partialOrderParam Finset.univ (θ t) := by
    intro t ht
    have ht_ge : m ≤ t := by simpa [trappingInterval] using ht.1
    rw [partialOrderParam_univ]
    exact hR_all_ge t (hm.le.trans ht_ge)
  obtain ⟨_, _, hdisp_4pi⟩ :=
    partial_trapping hN hκ hm hθ zero_lt_one hμ_pos (WithTop.coe_lt_top _) hR_top hx_lo hx_hi
      htrap_bound
  have hcoord_bdd : ∀ i : Fin N, ∃ M_i : ℝ, ∀ t ≥ 0, |θ t i| ≤ M_i := by
    intro i
    have hcomp_Icc : IsCompact ((fun t ↦ |θ t i|) '' Set.Icc (0 : ℝ) m) :=
      (isCompact_Icc.image_of_continuousOn
        ((continuous_abs.comp ((continuous_apply i).comp hθ_cont)).continuousOn))
    obtain ⟨M₀, hM₀⟩ := hcomp_Icc.bddAbove
    refine ⟨max M₀ (|θ m i| + 4 * Real.pi), fun t ht ↦ ?_⟩
    rcases le_or_gt t m with hle_m | hgt_m
    · exact (hM₀ ⟨t, ⟨ht, hle_m⟩, rfl⟩).trans (le_max_left _ _)
    · have hm_mem : m ∈ trappingInterval 1 m ⊤ := by simp [trappingInterval]
      have ht_mem : t ∈ trappingInterval 1 m ⊤ := by simp [trappingInterval, hgt_m.le]
      have hd := hdisp_4pi i (Finset.mem_univ i) m hm_mem t ht_mem
      have habs_le : |θ t i| ≤ |θ m i| + 4 * Real.pi := by
        have htri : |θ t i| ≤ |θ m i| + |θ t i - θ m i| := by
          calc |θ t i| = |θ m i + (θ t i - θ m i)| := by ring_nf
            _ ≤ |θ m i| + |θ t i - θ m i| := abs_add_le _ _
        linarith
      exact habs_le.trans (le_max_right _ _)
  choose M_coord hM_coord using hcoord_bdd
  have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let M_tot : ℝ := (Finset.univ : Finset (Fin N)).sup' hfin_ne M_coord
  have hM_tot_nn : 0 ≤ M_tot := by
    obtain ⟨i₀, _⟩ := hfin_ne
    exact (abs_nonneg (θ 0 i₀)).trans
      ((hM_coord i₀ 0 le_rfl).trans (Finset.le_sup' M_coord (Finset.mem_univ i₀)))
  have hθ_bdd : ∃ B : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ B := by
    refine ⟨M_tot, fun t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg hM_tot_nn]
    intro i
    rw [Real.norm_eq_abs]
    exact (hM_coord i t ht).trans (Finset.le_sup' M_coord (Finset.mem_univ i))
  obtain ⟨θInf, _, hθ_to_θInf, hv_lim, _⟩ :=
    inertial_winfree_lojasiewicz_convergence hN hκ.le hm hθ hθ_bdd
  have hdeath : HasOscillatorDeath θ := by
    refine ⟨θInf, fun i ↦ ?_⟩
    refine ⟨((continuous_apply i).continuousAt.tendsto).comp hθ_to_θInf, ?_⟩
    simpa [Function.comp_def] using ((continuous_apply i).continuousAt.tendsto).comp hv_lim
  exact ⟨hdeath, hR_all_ge, hinf_ge⟩

end

end Papers.arxiv_2605_01695

