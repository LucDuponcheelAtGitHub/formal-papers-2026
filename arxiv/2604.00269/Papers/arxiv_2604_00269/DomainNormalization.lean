/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iason Efraimidis, Rodrigo Hernández,
   "Harmonic mappings, univalence criteria and a theorem of Lehtinen", arXiv:2604.00269,
   https://arxiv.org/abs/2604.00269, DOI: https://doi.org/10.1007/s41478-026-01157-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00269.Defs

import Papers.arxiv_2604_00269.SphericalInnerRadius
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Möbius Domain Normalization for Spherical and Hyperbolic Domains

This module extracts the shared Möbius domain normalization lemmas for spherical domains omitting
an open set and hyperbolic subdomains of the unit disc from I. Efraimidis and R. Hernández,
*"Harmonic mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_00269.exists_normalized_domain_of_omitsOpenSet`: Möbius normalization of a
  spherical domain omitting a nonempty open set to a hyperbolic subdomain `Ω₃ ⊆ Metric.ball 0 1`
  with `0 ∈ Ω₃` and `1 ∈ frontier Ω₃` preserving both spherical inner radii.
* `Papers.arxiv_2604_00269.exists_moebius_subset_ball_containing`: Möbius transport of a
  normalized subdomain `Ω₃ ⊆ Metric.ball 0 1` (`0 ∈ Ω₃`, `1 ∈ closure Ω₃`) to a subdomain
  `Ω_hat ⊆ Metric.ball 0 1` containing any two given points `z₁ ≠ z₂` of `Metric.ball 0 1`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

private lemma nonempty_planarPreimage_of_isOpen {U : Set (OnePoint ℂ)}
    (hUo : IsOpen U) (hUne : U.Nonempty) : (planarPreimage U).Nonempty := by
  by_contra hem
  rw [Set.not_nonempty_iff_eq_empty] at hem
  obtain ⟨p, hp⟩ := hUne
  have hU_sub : U ⊆ {OnePoint.infty} := fun q hq ↦ by
    by_contra hq_ne
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
    have hz_mem : z ∈ planarPreimage U := by
      rw [mem_planarPreimage_iff, hz]
      exact hq
    rw [hem] at hz_mem
    exact hz_mem
  have hU_eq : U = {OnePoint.infty} :=
    Set.Subset.antisymm hU_sub (Set.singleton_subset_iff.mpr (hU_sub hp ▸ hp))
  have hclosed_C : IsClosed (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
    rw [show Set.range ((↑) : ℂ → OnePoint ℂ) = ({OnePoint.infty} : Set (OnePoint ℂ))ᶜ by
      ext q
      constructor
      · rintro ⟨z, rfl⟩ hq
        simp at hq
      · intro hq
        obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hq
        exact ⟨z, hz⟩]
    exact (hU_eq ▸ hUo).isClosed_compl
  have hcomp_C : IsCompact (Set.univ : Set ℂ) := by
    have hcomp_range : IsCompact (Set.range ((↑) : ℂ → OnePoint ℂ)) := hclosed_C.isCompact
    rw [← Set.image_univ] at hcomp_range
    exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.mpr hcomp_range
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)
    (isCompact_univ_iff.mp hcomp_C)

private lemma planarPreimage_props_of_notMem_infty {S : Set (OnePoint ℂ)}
    (hSo : IsOpen S) (hSc : IsConnected S) (hinf : OnePoint.infty ∉ S) :
    IsOpen (planarPreimage S) ∧ IsConnected (planarPreimage S) ∧
      ((↑) : ℂ → OnePoint ℂ) '' planarPreimage S = S := by
  have hopen : IsOpen (planarPreimage S) := by
    rw [planarPreimage_def]
    exact OnePoint.continuous_coe.isOpen_preimage S hSo
  have him : ((↑) : ℂ → OnePoint ℂ) '' planarPreimage S = S := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_planarPreimage_iff).mp hz
    · intro hq
      have hq_ne : q ≠ OnePoint.infty := fun h ↦ hinf (h ▸ hq)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
      exact ⟨z, (mem_planarPreimage_iff).mpr hq, rfl⟩
  have hconn : IsConnected (planarPreimage S) := by
    have hpre := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp
      (him ▸ hSc.isPreconnected)
    refine ⟨?_, hpre⟩
    obtain ⟨q, hq⟩ := hSc.nonempty
    have hq_ne : q ≠ OnePoint.infty := fun h ↦ hinf (h ▸ hq)
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hq_ne
    exact ⟨z, (mem_planarPreimage_iff).mpr hq⟩
  exact ⟨hopen, hconn, him⟩

private lemma mem_closure_image_of_continuousAt {f : ℂ → ℂ} {s : Set ℂ} {b : ℂ}
    (hb : b ∈ closure s) (hf : ContinuousAt f b) : f b ∈ closure (f '' s) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  obtain ⟨z, hzs, hzb⟩ := Metric.mem_closure_iff.mp hb δ hδ
  exact ⟨f z, ⟨z, hzs, rfl⟩, by simpa [dist_comm] using hmap (by simpa [dist_comm] using hzb)⟩

/-- Möbius normalization of a spherical domain `Ω ⊆ OnePoint ℂ` omitting a nonempty open set to
a hyperbolic subdomain `Ω₃ ⊆ Metric.ball (0 : ℂ) 1` with `0 ∈ Ω₃` and `1 ∈ frontier Ω₃`,
preserving both spherical inner radii. -/
theorem exists_normalized_domain_of_omitsOpenSet {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    ∃ Ω₃ : Set ℂ,
      Complex.IsHyperbolicDomain Ω₃ ∧
      (0 : ℂ) ∈ Ω₃ ∧
      Ω₃ ⊆ Metric.ball (0 : ℂ) 1 ∧
      (1 : ℂ) ∈ frontier Ω₃ ∧
      sphericalHarmonicInnerRadius Ω = Complex.harmonicInnerRadius Ω₃ ∧
      sphericalInnerRadius Ω = Complex.innerRadius Ω₃ := by
  rw [omitsOpenSet_iff] at homits
  obtain ⟨U, hUo, hUne, hdisj⟩ := homits
  obtain ⟨z_u, hz_u⟩ := nonempty_planarPreimage_of_isOpen hUo hUne
  have hopen_pre : IsOpen (planarPreimage U) := by
    rw [planarPreimage_def]
    exact OnePoint.continuous_coe.isOpen_preimage U hUo
  obtain ⟨δ, hδ_pos, hball_u⟩ := Metric.isOpen_iff.mp hopen_pre z_u hz_u
  have hD₀ : (0 : ℂ) * (-z_u) - 1 * 1 ≠ 0 := by norm_num
  have hinf₀ : OnePoint.infty ∉ Complex.mobiusMap 0 1 1 (-z_u) '' Ω := by
    rintro ⟨p, hpΩ, hpinf⟩
    induction p using OnePoint.rec with
    | infty =>
      simp [Complex.mobiusMap_infty] at hpinf
    | coe z =>
      rw [Complex.mobiusMap_coe] at hpinf
      split_ifs at hpinf with hden
      · have hz_eq : z = z_u := by linear_combination hden
        have hz_in_U : (z : OnePoint ℂ) ∈ U :=
          (mem_planarPreimage_iff).mp (hball_u (by rw [hz_eq]; exact mem_ball_self hδ_pos))
        exact Set.disjoint_left.mp hdisj hpΩ hz_in_U
      · simp at hpinf
  let Ω₁ : Set ℂ := planarPreimage (Complex.mobiusMap 0 1 1 (-z_u) '' Ω)
  have hΩ₁_sph_open : IsOpen (Complex.mobiusMap 0 1 1 (-z_u) '' Ω) :=
    (Complex.mobiusHomeomorph hD₀).isOpen_image.mpr hΩ.isOpen
  have hΩ₁_sph_conn : IsConnected (Complex.mobiusMap 0 1 1 (-z_u) '' Ω) :=
    hΩ.isConnected.image _ (Complex.mobiusHomeomorph hD₀).continuous.continuousOn
  obtain ⟨hΩ₁_open, hΩ₁_conn, hΩ₁_im⟩ :=
    planarPreimage_props_of_notMem_infty hΩ₁_sph_open hΩ₁_sph_conn hinf₀
  have hΩ₁_bdd : Ω₁ ⊆ closedBall (0 : ℂ) δ⁻¹ := by
    intro w hw
    rw [mem_planarPreimage_iff] at hw
    obtain ⟨p, hpΩ, hpw⟩ := hw
    rw [mem_closedBall_zero_iff]
    induction p using OnePoint.rec with
    | infty =>
      simp only [Complex.mobiusMap_infty, one_ne_zero, ↓reduceIte, zero_div,
        OnePoint.coe_eq_coe] at hpw
      rw [← hpw, norm_zero]
      exact inv_nonneg.mpr hδ_pos.le
    | coe z =>
      rw [Complex.mobiusMap_coe] at hpw
      split_ifs at hpw with hden
      · simp at hpw
      · have hw_eq : w = 1 / (z - z_u) := by
          have := OnePoint.coe_eq_coe.mp hpw
          rw [← this]
          ring_nf
        have hz_nmem : z ∉ ball z_u δ := fun hz_mem ↦
          Set.disjoint_left.mp hdisj hpΩ ((mem_planarPreimage_iff).mp (hball_u hz_mem))
        have hδ_le : δ ≤ ‖z - z_u‖ := by
          rw [mem_ball, dist_eq_norm, not_lt] at hz_nmem
          exact hz_nmem
        rw [hw_eq, norm_div, norm_one, one_div]
        exact inv_anti₀ hδ_pos hδ_le
  let p₀ : ℂ := ((δ⁻¹ + 2 : ℝ) : ℂ)
  have hp₀_norm : ‖p₀‖ = δ⁻¹ + 2 := by
    have hpos : 0 < δ⁻¹ + 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hcl_bdd : closure Ω₁ ⊆ closedBall (0 : ℂ) δ⁻¹ :=
    closure_minimal hΩ₁_bdd isClosed_closedBall
  have hdist_ge_two : ∀ w ∈ closure Ω₁, 2 ≤ dist w p₀ := fun w hw ↦ by
    have hw_norm : ‖w‖ ≤ δ⁻¹ := mem_closedBall_zero_iff.mp (hcl_bdd hw)
    have htri : ‖p₀‖ - ‖w‖ ≤ ‖p₀ - w‖ := norm_sub_norm_le p₀ w
    rw [hp₀_norm, ← dist_eq_norm, dist_comm] at htri
    linarith
  have hcl_compact : IsCompact (closure Ω₁) :=
    (isCompact_closedBall (0 : ℂ) δ⁻¹).of_isClosed_subset isClosed_closure hcl_bdd
  have hcl_ne : (closure Ω₁).Nonempty := hΩ₁_conn.nonempty.closure
  obtain ⟨b, hb_cl, hb_min⟩ :=
    hcl_compact.exists_isMinOn hcl_ne (continuous_id.dist continuous_const).continuousOn
  have hb_dist_ge : 1 ≤ dist b p₀ := by linarith [hdist_ge_two b hb_cl]
  have hb_ne_p₀ : b ≠ p₀ := by
    intro h
    rw [h, dist_self] at hb_dist_ge
    linarith
  have hb_strict : ∀ w ∈ Ω₁, dist b p₀ < dist w p₀ := by
    intro w hw
    have hle : dist b p₀ ≤ dist w p₀ := hb_min (subset_closure hw)
    by_contra hlt
    have heq : dist w p₀ = dist b p₀ := le_antisymm (not_lt.mp hlt) hle
    obtain ⟨ε, hε_pos, hball_w⟩ := Metric.isOpen_iff.mp hΩ₁_open w hw
    let d : ℝ := dist w p₀
    have hd_pos : 0 < d := by linarith [hdist_ge_two w (subset_closure hw)]
    let t : ℝ := min (ε / 2) (d / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (half_pos hd_pos)
    have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have ht_lt_d : t < d := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd_pos)
    let w' : ℂ := w + ((t / d : ℝ) : ℂ) * (p₀ - w)
    have hw'_mem : w' ∈ Ω₁ := by
      apply hball_w
      rw [mem_ball, dist_eq_norm, show w' - w = ((t / d : ℝ) : ℂ) * (p₀ - w) by dsimp [w']; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht_pos.le hd_pos.le),
        ← dist_eq_norm, dist_comm p₀ w]
      change (t / d) * d < ε
      rwa [div_mul_cancel₀ _ hd_pos.ne']
    have hw'_dist : dist w' p₀ = d - t := by
      have hsub : w' - p₀ = ((1 - t / d : ℝ) : ℂ) * (w - p₀) := by
        dsimp [w']
        push_cast
        ring
      have hcoef_nonneg : 0 ≤ 1 - t / d := by
        rw [sub_nonneg, div_le_one hd_pos]
        exact ht_lt_d.le
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nonneg,
        ← dist_eq_norm]
      change (1 - t / d) * d = d - t
      field_simp [hd_pos.ne']
    have hmin' : dist b p₀ ≤ dist w' p₀ := hb_min (subset_closure hw'_mem)
    linarith
  have hb_nmem : b ∉ Ω₁ := fun hb ↦ lt_irrefl _ (hb_strict b hb)
  have hD₁ : (0 : ℂ) * (-p₀) - (b - p₀) * 1 ≠ 0 := by
    have hsub : b - p₀ ≠ 0 := sub_ne_zero.mpr hb_ne_p₀
    intro h0
    apply hsub
    linear_combination -h0
  have hinf₁ :
      OnePoint.infty ∉ Complex.mobiusMap 0 (b - p₀) 1 (-p₀) ''
        (Complex.mobiusMap 0 1 1 (-z_u) '' Ω) := by
    rintro ⟨q, hq, hqinf⟩
    rw [← hΩ₁_im] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [Complex.mobiusMap_coe] at hqinf
    split_ifs at hqinf with hden
    · have hzp₀ : z = p₀ := by linear_combination hden
      have hz_norm : ‖z‖ ≤ δ⁻¹ := mem_closedBall_zero_iff.mp (hΩ₁_bdd hz)
      rw [hzp₀, hp₀_norm] at hz_norm
      linarith
    · simp at hqinf
  let Ω₂ : Set ℂ :=
    planarPreimage
      (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω))
  have hΩ₂_sph_open :
      IsOpen (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω)) :=
    (Complex.mobiusHomeomorph hD₁).isOpen_image.mpr hΩ₁_sph_open
  have hΩ₂_sph_conn :
      IsConnected (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) ''
        (Complex.mobiusMap 0 1 1 (-z_u) '' Ω)) :=
    hΩ₁_sph_conn.image _ (Complex.mobiusHomeomorph hD₁).continuous.continuousOn
  obtain ⟨hΩ₂_open, hΩ₂_conn, hΩ₂_im⟩ :=
    planarPreimage_props_of_notMem_infty hΩ₂_sph_open hΩ₂_sph_conn hinf₁
  have hΩ₂_eq : Ω₂ = (fun z ↦ (b - p₀) / (z - p₀)) '' Ω₁ := by
    ext w
    dsimp only [Ω₂]
    rw [mem_planarPreimage_iff]
    constructor
    · rintro ⟨q, hq, hqw⟩
      rw [← hΩ₁_im] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      rw [Complex.mobiusMap_coe] at hqw
      split_ifs at hqw with hden
      · simp at hqw
      · refine ⟨z, hz, ?_⟩
        have := OnePoint.coe_eq_coe.mp hqw
        simpa [sub_eq_add_neg] using this
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z : OnePoint ℂ), ?_, ?_⟩
      · rw [← hΩ₁_im]
        exact ⟨z, hz, rfl⟩
      · have hz_ne : z - p₀ ≠ 0 := by
          intro h0
          have hz_eq : z = p₀ := sub_eq_zero.mp h0
          have hz_norm : ‖z‖ ≤ δ⁻¹ := mem_closedBall_zero_iff.mp (hΩ₁_bdd hz)
          rw [hz_eq, hp₀_norm] at hz_norm
          linarith
        have hden : (1 : ℂ) * z + -p₀ ≠ 0 := by rwa [one_mul, ← sub_eq_add_neg]
        simp only [Complex.mobiusMap_coe, hden, ↓reduceIte, OnePoint.coe_eq_coe]
        ring
  have hΩ₂_sub : Ω₂ ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [hΩ₂_eq] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [mem_ball_zero_iff, norm_div, ← dist_eq_norm, ← dist_eq_norm]
    have hlt := hb_strict z hz
    have hpos : 0 < dist z p₀ := lt_of_le_of_lt (by linarith) hlt
    exact (div_lt_one hpos).mpr hlt
  have h1_cl_Ω₂ : (1 : ℂ) ∈ closure Ω₂ := by
    have hcont : ContinuousAt (fun z : ℂ ↦ (b - p₀) / (z - p₀)) b :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hb_ne_p₀)
    have him_mem := mem_closure_image_of_continuousAt hb_cl hcont
    have hval : (b - p₀) / (b - p₀) = 1 := div_self (sub_ne_zero.mpr hb_ne_p₀)
    rw [hval, ← hΩ₂_eq] at him_mem
    exact him_mem
  obtain ⟨p, hp_mem⟩ := hΩ₂_conn.nonempty
  have hp_lt : ‖p‖ < 1 := mem_ball_zero_iff.mp (hΩ₂_sub hp_mem)
  have hp_ne_one : 1 - p ≠ 0 := by
    intro h
    have hp1 : p = 1 := (sub_eq_zero.mp h).symm
    simp [hp1] at hp_lt
  have hconj_ne_one : 1 - conj p ≠ 0 := by
    intro h0
    apply hp_ne_one
    have : conj (1 - conj p) = conj (0 : ℂ) := congrArg conj h0
    simpa using this
  have h1cp_p : 1 - conj p * p ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hp_lt.le hp_lt
  let a₂ : ℂ := 1 - conj p
  let b₂ : ℂ := -(1 - conj p) * p
  let c₂ : ℂ := -(1 - p) * conj p
  let d₂ : ℂ := 1 - p
  have hD₂ : a₂ * d₂ - b₂ * c₂ ≠ 0 := by
    have hfac : a₂ * d₂ - b₂ * c₂ = (1 - conj p) * (1 - p) * (1 - conj p * p) := by
      dsimp [a₂, b₂, c₂, d₂]
      ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero hconj_ne_one hp_ne_one) h1cp_p
  have hden₂ : ∀ z ∈ closedBall (0 : ℂ) 1, c₂ * z + d₂ ≠ 0 := fun z hz ↦ by
    have hfac : c₂ * z + d₂ = (1 - p) * (1 - conj p * z) := by
      dsimp [c₂, d₂]
      ring
    rw [hfac]
    exact mul_ne_zero hp_ne_one
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) hp_lt)
  have hinf₂ :
      OnePoint.infty ∉ Complex.mobiusMap a₂ b₂ c₂ d₂ ''
        (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω)) := by
    rintro ⟨q, hq, hqinf⟩
    rw [← hΩ₂_im] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [Complex.mobiusMap_coe] at hqinf
    split_ifs at hqinf with hden
    · exact hden₂ z (ball_subset_closedBall (hΩ₂_sub hz)) hden
    · simp at hqinf
  let Ω₃ : Set ℂ :=
    planarPreimage
      (Complex.mobiusMap a₂ b₂ c₂ d₂ ''
        (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω)))
  have hΩ₃_sph_open :
      IsOpen (Complex.mobiusMap a₂ b₂ c₂ d₂ ''
        (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω))) :=
    (Complex.mobiusHomeomorph hD₂).isOpen_image.mpr hΩ₂_sph_open
  have hΩ₃_sph_conn :
      IsConnected (Complex.mobiusMap a₂ b₂ c₂ d₂ ''
        (Complex.mobiusMap 0 (b - p₀) 1 (-p₀) '' (Complex.mobiusMap 0 1 1 (-z_u) '' Ω))) :=
    hΩ₂_sph_conn.image _ (Complex.mobiusHomeomorph hD₂).continuous.continuousOn
  obtain ⟨hΩ₃_open, hΩ₃_conn, hΩ₃_im⟩ :=
    planarPreimage_props_of_notMem_infty hΩ₃_sph_open hΩ₃_sph_conn hinf₂
  have hΩ₃_eq : Ω₃ = (fun z ↦ (a₂ * z + b₂) / (c₂ * z + d₂)) '' Ω₂ := by
    ext w
    dsimp only [Ω₃]
    rw [mem_planarPreimage_iff]
    constructor
    · rintro ⟨q, hq, hqw⟩
      rw [← hΩ₂_im] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      rw [Complex.mobiusMap_coe] at hqw
      split_ifs at hqw with hden
      · simp at hqw
      · exact ⟨z, hz, OnePoint.coe_eq_coe.mp hqw⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z : OnePoint ℂ), ?_, ?_⟩
      · rw [← hΩ₂_im]
        exact ⟨z, hz, rfl⟩
      · have hden : c₂ * z + d₂ ≠ 0 := hden₂ z (ball_subset_closedBall (hΩ₂_sub hz))
        simp only [Complex.mobiusMap_coe, hden, ↓reduceIte]
  have hΩ₃_sub : Ω₃ ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [hΩ₃_eq] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have h1cpz : 1 - conj p * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hΩ₂_sub hz)
        (mem_ball_zero_iff.mpr hp_lt)
    have hform : (a₂ * z + b₂) / (c₂ * z + d₂) =
        ((1 - conj p) / (1 - p)) * ((z - p) / (1 - conj p * z)) := by
      have hden' : c₂ * z + d₂ = (1 - p) * (1 - conj p * z) := by
        dsimp [c₂, d₂]
        ring
      rw [hden']
      dsimp [a₂, b₂]
      field_simp [hp_ne_one, h1cpz]
      ring
    have hrot : ‖(1 - conj p) / (1 - p)‖ = 1 := by
      rw [norm_div, show 1 - conj p = conj (1 - p) by simp, norm_conj,
        div_self (norm_ne_zero_iff.mpr hp_ne_one)]
    have hmob := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hp_lt (hΩ₂_sub hz)
    dsimp only
    rw [mem_ball_zero_iff, hform, norm_mul, hrot, one_mul]
    exact mem_ball_zero_iff.mp hmob
  have hΩ₃_hyp : Complex.IsHyperbolicDomain Ω₃ := by
    have h2 : (2 : ℂ) ∉ Ω₃ := fun h ↦ by
      have := mem_ball_zero_iff.mp (hΩ₃_sub h)
      norm_num at this
    have h3 : (3 : ℂ) ∉ Ω₃ := fun h ↦ by
      have := mem_ball_zero_iff.mp (hΩ₃_sub h)
      norm_num at this
    exact Complex.isHyperbolicDomain_of_omits_two_points hΩ₃_open hΩ₃_conn (by norm_num) h2 h3
  have h0_mem : (0 : ℂ) ∈ Ω₃ := by
    rw [hΩ₃_eq]
    refine ⟨p, hp_mem, ?_⟩
    dsimp only
    have hnum : a₂ * p + b₂ = 0 := by dsimp [a₂, b₂]; ring
    rw [hnum, zero_div]
  have h1_fr : (1 : ℂ) ∈ frontier Ω₃ := by
    have h1_mem_cl : (1 : ℂ) ∈ closure Ω₃ := by
      have h1_closedBall : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      have hcont : ContinuousAt (fun z ↦ (a₂ * z + b₂) / (c₂ * z + d₂)) 1 :=
        (continuousAt_const.mul continuousAt_id |>.add continuousAt_const).div
          (continuousAt_const.mul continuousAt_id |>.add continuousAt_const) (hden₂ 1 h1_closedBall)
      have him_mem := mem_closure_image_of_continuousAt h1_cl_Ω₂ hcont
      have hval : (a₂ * 1 + b₂) / (c₂ * 1 + d₂) = 1 := by
        have hden1 : c₂ * 1 + d₂ ≠ 0 := hden₂ 1 h1_closedBall
        have hnum : a₂ * 1 + b₂ = c₂ * 1 + d₂ := by
          dsimp [a₂, b₂, c₂, d₂]
          ring
        rw [hnum, div_self hden1]
      rw [hval, ← hΩ₃_eq] at him_mem
      exact him_mem
    have h1_nmem : (1 : ℂ) ∉ Ω₃ := fun h ↦ by
      have := mem_ball_zero_iff.mp (hΩ₃_sub h)
      norm_num at this
    rw [frontier, hΩ₃_open.interior_eq]
    exact ⟨h1_mem_cl, h1_nmem⟩
  have hH_eq : sphericalHarmonicInnerRadius Ω = Complex.harmonicInnerRadius Ω₃ := by
    rw [← sphericalHarmonicInnerRadius_coe_image hΩ₃_hyp, hΩ₃_im,
      sphericalHarmonicInnerRadius_mobiusMap hD₂, sphericalHarmonicInnerRadius_mobiusMap hD₁,
      sphericalHarmonicInnerRadius_mobiusMap hD₀]
  have hS_eq : sphericalInnerRadius Ω = Complex.innerRadius Ω₃ := by
    rw [← sphericalInnerRadius_coe_image hΩ₃_hyp, hΩ₃_im,
      sphericalInnerRadius_mobiusMap hD₂, sphericalInnerRadius_mobiusMap hD₁,
      sphericalInnerRadius_mobiusMap hD₀]
  exact ⟨Ω₃, hΩ₃_hyp, h0_mem, hΩ₃_sub, h1_fr, hH_eq, hS_eq⟩

/-- Möbius transport of a normalized subdomain `Ω₃ ⊆ Metric.ball (0 : ℂ) 1` (`0 ∈ Ω₃`,
`1 ∈ closure Ω₃`) to a hyperbolic subdomain `Ω_hat ⊆ Metric.ball (0 : ℂ) 1` containing any two
distinct points `z₁ ≠ z₂` in `Metric.ball (0 : ℂ) 1`, preserving both planar inner radii. -/
theorem exists_moebius_subset_ball_containing {Ω₃ : Set ℂ}
    (hΩ₃ : Complex.IsHyperbolicDomain Ω₃) (h0 : (0 : ℂ) ∈ Ω₃)
    (hsub : Ω₃ ⊆ Metric.ball (0 : ℂ) 1) (h1 : (1 : ℂ) ∈ closure Ω₃)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) 1)
    (hz₂ : z₂ ∈ Metric.ball (0 : ℂ) 1) (hne : z₁ ≠ z₂) :
    ∃ Ω_hat : Set ℂ,
      Complex.IsHyperbolicDomain Ω_hat ∧
      Ω_hat ⊆ Metric.ball (0 : ℂ) 1 ∧
      z₁ ∈ Ω_hat ∧
      z₂ ∈ Ω_hat ∧
      Complex.harmonicInnerRadius Ω_hat = Complex.harmonicInnerRadius Ω₃ ∧
      Complex.innerRadius Ω_hat = Complex.innerRadius Ω₃ := by
  let w : ℂ := (z₂ - z₁) / (1 - conj z₁ * z₂)
  have h1z₁z₂ : 1 - conj z₁ * z₂ ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz₂ hz₁
  have hw_ball : w ∈ ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₁) hz₂
  have hw_ne : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) h1z₁z₂
  let x : ℝ := ‖w‖
  have hx_pos : 0 < x := norm_pos_iff.mpr hw_ne
  have hx_lt : x < 1 := mem_ball_zero_iff.mp hw_ball
  let u : ℂ := w / (x : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, div_self hx_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hux : u * (x : ℂ) = w := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')
  obtain ⟨z₀, hz₀, hz₀_dist⟩ := Metric.mem_closure_iff.mp h1 ((1 - x) / 2) (by linarith)
  have hz₀_norm_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hsub hz₀)
  have hz₀_gt : (1 + x) / 2 < ‖z₀‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖z₀‖ ≤ ‖1 - z₀‖ := norm_sub_norm_le 1 z₀
    rw [norm_one, ← dist_eq_norm] at htri
    linarith
  have hx_lt_z₀ : x < ‖z₀‖ := by linarith
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let aψ : ℂ := (x : ℂ) / z₀
  let ψ : ℂ → ℂ := fun z ↦ (aψ * z + 0) / (0 * z + 1)
  have hDψ : aψ * 1 - 0 * 0 ≠ 0 := by
    simp only [mul_one, mul_zero, sub_zero, ne_eq]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne') hz₀_ne
  have hψ_eq : ∀ z, ψ z = ((x : ℂ) / z₀) * z := fun z ↦ by simp [ψ, aψ]
  have hψ_sub : ψ '' Ω₃ ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hψ_eq, mem_ball_zero_iff, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hx_pos.le]
    have haψ_lt : x / ‖z₀‖ < 1 := (div_lt_one (by linarith)).mpr hx_lt_z₀
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hsub hz)
    nlinarith [norm_nonneg z, div_nonneg hx_pos.le (norm_nonneg z₀)]
  have hψ_hyp : Complex.IsHyperbolicDomain (ψ '' Ω₃) :=
    Complex.isHyperbolicDomain_image_moebius hΩ₃ hDψ (fun _ _ ↦ by norm_num)
  let φInv : ℂ → ℂ := fun ζ ↦ (u * ζ + z₁) / ((conj z₁ * u) * ζ + 1)
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hDφ : u * 1 - z₁ * (conj z₁ * u) ≠ 0 := by
    have hfac : u * 1 - z₁ * (conj z₁ * u) = u * ((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    rw [hfac]
    have hpos : (0 : ℝ) < 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
    exact mul_ne_zero hu_ne (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hdenφ : ∀ ζ ∈ ball (0 : ℂ) 1, (conj z₁ * u) * ζ + 1 ≠ 0 := fun ζ hζ ↦ by
    have huζ : ‖u * ζ‖ < 1 := by
      rw [norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hζ
    have hnz : 1 - conj (-z₁) * (u * ζ) ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one huζ.le
        (by simpa using hz₁_lt)
    convert hnz using 1
    simp only [map_neg]
    ring
  have hφ_maps : MapsTo φInv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun ζ hζ ↦ by
    have huζ : u * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hζ
    have hnz₁ : ‖-z₁‖ < 1 := by simpa using hz₁_lt
    have hmob := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnz₁ huζ
    convert hmob using 1
    simp only [φInv, map_neg]
    ring
  let Ω_hat : Set ℂ := φInv '' (ψ '' Ω₃)
  have hΩ_hat_sub : Ω_hat ⊆ ball (0 : ℂ) 1 := fun _ ⟨ζ, hζ, hζ_eq⟩ ↦
    hζ_eq ▸ hφ_maps (hψ_sub hζ)
  have hΩ_hat_hyp : Complex.IsHyperbolicDomain Ω_hat :=
    Complex.isHyperbolicDomain_image_moebius hψ_hyp hDφ (fun ζ hζ ↦ hdenφ ζ (hψ_sub hζ))
  have hz₁_hat : z₁ ∈ Ω_hat := by
    refine ⟨ψ 0, ⟨0, h0, rfl⟩, ?_⟩
    simp [φInv, hψ_eq]
  have hz₂_hat : z₂ ∈ Ω_hat := by
    refine ⟨ψ z₀, ⟨z₀, hz₀, rfl⟩, ?_⟩
    have hψz₀ : ψ z₀ = (x : ℂ) := by
      rw [hψ_eq, div_mul_cancel₀ _ hz₀_ne]
    rw [hψz₀]
    have hleft := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz₁_lt hz₂
    have heq : φInv (x : ℂ) =
        ((w - (-z₁)) / (1 - conj (-z₁) * w)) := by
      simp only [φInv, map_neg, ← hux]
      ring_nf
    rw [heq]
    exact hleft
  have hH_hat : Complex.harmonicInnerRadius Ω_hat = Complex.harmonicInnerRadius Ω₃ := by
    rw [Complex.harmonicInnerRadius_congr_moebius hψ_hyp hDφ (fun ζ hζ ↦ hdenφ ζ (hψ_sub hζ)),
      Complex.harmonicInnerRadius_congr_moebius hΩ₃ hDψ (fun _ _ ↦ by norm_num)]
  have hS_hat : Complex.innerRadius Ω_hat = Complex.innerRadius Ω₃ := by
    rw [Complex.innerRadius_congr_moebius hψ_hyp hDφ (fun ζ hζ ↦ hdenφ ζ (hψ_sub hζ)),
      Complex.innerRadius_congr_moebius hΩ₃ hDψ (fun _ _ ↦ by norm_num)]
  exact ⟨Ω_hat, hΩ_hat_hyp, hΩ_hat_sub, hz₁_hat, hz₂_hat, hH_hat, hS_hat⟩

end Papers.arxiv_2604_00269
