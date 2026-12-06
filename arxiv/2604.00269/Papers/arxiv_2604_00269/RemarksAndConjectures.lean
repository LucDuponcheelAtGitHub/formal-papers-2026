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

import PaperLib.Analysis.Complex.UnivalentDistortion.Nehari
import Papers.arxiv_2604_00269.DomainNormalization
import Papers.arxiv_2604_00269.ExampleFamily
import Papers.arxiv_2604_00269.Lehtinen
import Papers.arxiv_2604_00269.PunctureDensity
import Papers.arxiv_2604_00269.PuncturePositivity
import Papers.arxiv_2604_00269.SphericalInnerRadius
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Holomorphic Lehtinen Bound, Puncture-Filling Monotonicity, and Extremal Conjectures

This module formalizes Remarks 1 and 2 and Section 3 of I. Efraimidis and R. Hernández,
*"Harmonic mappings, univalence criteria and a theorem of Lehtinen"* (`arXiv:2604.00269v2`),
strictly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_00269.sphericalInnerRadius_ball_zero_one`,
  `Papers.arxiv_2604_00269.remark1_sphericalInnerRadius_le_ball`,
  `Papers.arxiv_2604_00269.remark1_sphericalInnerRadius_le_two`: the holomorphic Lehtinen
  monotonicity and bound $\sigma(\Omega) \le \sigma(\mathbb{D}) = 2$ for every spherical domain
  omitting a nonempty open set.
* `Papers.arxiv_2604_00269.remark2_puncture_filling_subset`,
  `Papers.arxiv_2604_00269.remark2_puncture_filling`,
  `Papers.arxiv_2604_00269.remark2_puncture_harmonicInnerRadius_le`,
  `Papers.arxiv_2604_00269.remark2_puncture_sphericalInnerRadius_pos`,
  `Papers.arxiv_2604_00269.remark2_sphericalInnerRadius_compl_zero_one_eq_top`,
  `Papers.arxiv_2604_00269.remark2_puncture_chain`: finite-puncture filling monotonicity
  $\sigma(\overline{\mathbb{C}} \setminus P_2) \le \sigma(\overline{\mathbb{C}} \setminus P_1)$
  for $P_1 \subseteq P_2$ with $|P_1| \ge 3$, strict positivity
  $0 < \sigma(\overline{\mathbb{C}} \setminus P)$, the twice-punctured-plane evaluation
  $\sigma(\mathbb{C}_{0,1}) = \top$ under the Section 1 holomorphic definition, and the combined
  chain $0 < \sigma(\overline{\mathbb{C}} \setminus P) \le \sigma(\mathbb{C}_{0,1})$.
* `Papers.arxiv_2604_00269.injOn_exampleF_one_closedBall`,
  `Papers.arxiv_2604_00269.injOn_exampleF_one`,
  `Papers.arxiv_2604_00269.harmonicSchwarzianNorm_exampleF_one`,
  `Papers.arxiv_2604_00269.conjecture2_implies_conjecture1`: global injectivity of $f_1$ on
  $\overline{\mathbb{D}}$, exact evaluation $\|S_{f_1}\|_{\mathbb{D}} = 3 / 2$, and the
  implication between the homeomorphic-extension conjecture and $\sigma_H(\mathbb{D}) = 3 / 2$.

## Source correspondence

* Remark 1 (L194--L196): `sphericalInnerRadius_ball_zero_one`,
  `remark1_sphericalInnerRadius_le_ball`, `remark1_sphericalInnerRadius_le_two`.
* Remark 2 (L199--L203): `remark2_puncture_filling_subset`, `remark2_puncture_filling`,
  `remark2_puncture_harmonicInnerRadius_le`, `remark2_puncture_sphericalInnerRadius_pos`,
  `remark2_sphericalInnerRadius_compl_zero_one_eq_top`, `remark2_puncture_chain`.
* Section 3 (Conjectures 1--2, L226--L242): `injOn_exampleF_one_closedBall`,
  `injOn_exampleF_one`, `harmonicSchwarzianNorm_exampleF_one`, `conjecture2_implies_conjecture1`.
-/

public section

namespace Papers.arxiv_2604_00269

open Complex Filter Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### Remarks 1 and 2: Holomorphic Lehtinen bound and puncture filling -/

section Remarks

/-- The spherical inner radius of the embedded unit disc equals `2`. -/
theorem sphericalInnerRadius_ball_zero_one :
    sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) = 2 := by
  rw [sphericalInnerRadius_coe_image Complex.isHyperbolicDomain_ball_zero_one,
    Complex.innerRadius_ball_zero_one]

/-- **Holomorphic Lehtinen monotonicity**: every spherical domain `Ω ⊆ OnePoint ℂ` omitting a
nonempty open set satisfies
`sphericalInnerRadius Ω ≤ sphericalInnerRadius ((↑) '' Metric.ball (0 : ℂ) 1)`. -/
theorem remark1_sphericalInnerRadius_le_ball {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    sphericalInnerRadius Ω ≤
      sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
  rw [sphericalInnerRadius_coe_image Complex.isHyperbolicDomain_ball_zero_one]
  obtain ⟨Ω₃, hΩ₃_hyp, h0_mem, hΩ₃_sub, h1_fr, _, hS_eq⟩ :=
    exists_normalized_domain_of_omitsOpenSet hΩ homits
  rw [hS_eq]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hex : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      Complex.schwarzianNorm f (ball (0 : ℂ) 1) ≤ (r : ℝ≥0∞) ∧
      ¬ InjOn f (ball (0 : ℂ) 1) := by
    by_contra hall
    push Not at hall
    have hle : (r : ℝ≥0∞) ≤ Complex.innerRadius (ball (0 : ℂ) 1) := by
      rw [Complex.innerRadius_def]
      exact le_iSup₂_of_le r hall le_rfl
    exact not_lt_of_ge hle hr_gt
  obtain ⟨f, hf, hdf, hS, hnot_inj⟩ := hex
  have hpair : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, f z₁ = f z₂ ∧ z₁ ≠ z₂ := by
    by_contra hnone
    push Not at hnone
    exact hnot_inj fun z₁ hz₁ z₂ hz₂ hfeq ↦ hnone z₁ hz₁ z₂ hz₂ hfeq
  obtain ⟨z₁, hz₁, z₂, hz₂, hfeq, hne⟩ := hpair
  obtain ⟨Ω_hat, hΩ_hat_hyp, hΩ_hat_sub, hz₁_hat, hz₂_hat, _, hS_hat⟩ :=
    exists_moebius_subset_ball_containing hΩ₃_hyp h0_mem hΩ₃_sub
      (frontier_subset_closure h1_fr) hz₁ hz₂ hne
  have hS_norm : Complex.schwarzianNorm f Ω_hat < Complex.innerRadius Ω_hat := by
    calc Complex.schwarzianNorm f Ω_hat
        ≤ Complex.schwarzianNorm f (ball (0 : ℂ) 1) :=
          Complex.schwarzianNorm_mono hΩ_hat_hyp Complex.isHyperbolicDomain_ball_zero_one
            hΩ_hat_sub
      _ ≤ (r : ℝ≥0∞) := hS
      _ < Complex.innerRadius Ω₃ := hr_lt
      _ = Complex.innerRadius Ω_hat := hS_hat.symm
  have hinj := Complex.injOn_of_schwarzianNorm_lt_innerRadius
    (hf.mono hΩ_hat_sub) (fun z hz ↦ hdf z (hΩ_hat_sub hz)) hS_norm
  exact hne (hinj hz₁_hat hz₂_hat hfeq)

/-- **Holomorphic Lehtinen inequality**: every spherical domain `Ω ⊆ OnePoint ℂ` omitting a
nonempty open set satisfies `sphericalInnerRadius Ω ≤ 2`. -/
theorem remark1_sphericalInnerRadius_le_two {Ω : Set (OnePoint ℂ)}
    (hΩ : IsSphericalDomain Ω) (homits : OmitsOpenSet Ω) :
    sphericalInnerRadius Ω ≤ 2 :=
  (remark1_sphericalInnerRadius_le_ball hΩ homits).trans_eq sphericalInnerRadius_ball_zero_one

private lemma exists_three_distinct_of_three_le_card {P : Finset (OnePoint ℂ)}
    (hP : 3 ≤ P.card) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  classical
  have hcard1 : 0 < P.card := by omega
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp hcard1
  have hcard2 : 0 < (P.erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁]
    omega
  obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp hcard2
  have hp₂ : p₂ ∈ P := (Finset.mem_erase.mp hp₂_er).2
  have h12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂_er).1.symm
  have hcard3 : 0 < ((P.erase p₁).erase p₂).card := by
    rw [Finset.card_erase_of_mem hp₂_er, Finset.card_erase_of_mem hp₁]
    omega
  obtain ⟨p₃, hp₃_er⟩ := Finset.card_pos.mp hcard3
  have hp₃_er1 := (Finset.mem_erase.mp hp₃_er).2
  have hp₃ : p₃ ∈ P := (Finset.mem_erase.mp hp₃_er1).2
  have h23 : p₂ ≠ p₃ := (Finset.mem_erase.mp hp₃_er).1.symm
  have h13 : p₁ ≠ p₃ := (Finset.mem_erase.mp hp₃_er1).1.symm
  exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩

private lemma mobius_punctured_chart_innerRadius [DecidableEq (OnePoint ℂ)] [DecidableEq ℂ]
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) {P : Finset (OnePoint ℂ)}
    (h0 : ((0 : ℂ) : OnePoint ℂ) ∈ P.image (Complex.mobiusMap d (-b) (-c) a))
    (h1 : ((1 : ℂ) : OnePoint ℂ) ∈ P.image (Complex.mobiusMap d (-b) (-c) a))
    (hinf : OnePoint.infty ∈ P.image (Complex.mobiusMap d (-b) (-c) a)) :
    let F : Finset ℂ :=
      (P.image (Complex.mobiusMap d (-b) (-c) a)).preimage
        ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
    Complex.IsHyperbolicDomain (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) ∧
      sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) =
        Complex.innerRadius (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) := by
  have hD' : d * a - (-b) * (-c) ≠ 0 := by convert hD using 1; ring
  let T : OnePoint ℂ → OnePoint ℂ := Complex.mobiusMap d (-b) (-c) a
  let P' : Finset (OnePoint ℂ) := P.image T
  have him_compl : T '' ((P : Set (OnePoint ℂ))ᶜ) = (P' : Set (OnePoint ℂ))ᶜ := by
    ext q
    simp only [Set.mem_image, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, P', not_exists,
      not_and]
    constructor
    · rintro ⟨x, hx, rfl⟩ y hy heq
      have hyx : y = x := (Complex.mobiusEquiv hD').injective heq
      exact hx (hyx ▸ hy)
    · intro hq
      refine ⟨Complex.mobiusMap a b c d q, ?_, Complex.mobiusMap_inv_left hD q⟩
      intro hm
      exact hq _ hm (Complex.mobiusMap_inv_left hD q)
  have hinf_not : OnePoint.infty ∉ Complex.mobiusMap d (-b) (-c) a '' (P : Set (OnePoint ℂ))ᶜ := by
    change OnePoint.infty ∉ T '' ((P : Set (OnePoint ℂ))ᶜ)
    rw [him_compl]
    exact fun h ↦ h hinf
  let F : Finset ℂ := P'.preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
  have hchart_eq :
      planarChart d (-b) (-c) a ((P : Set (OnePoint ℂ))ᶜ) =
        ({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ) := by
    ext z
    rw [mem_planarChart_iff]
    change (z : OnePoint ℂ) ∈ T '' ((P : Set (OnePoint ℂ))ᶜ) ↔ _
    rw [him_compl]
    simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, F, Finset.mem_preimage]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [P', T, h0]
    · rcases eq_or_ne z 1 with rfl | hz1
      · simp [P', T, h1]
      · simp [hz0, hz1]
  have hpair_hyp : Complex.IsHyperbolicDomain ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
    Complex.isHyperbolicDomain_compl_pair zero_ne_one
  have hdom_hyp : Complex.IsHyperbolicDomain (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) := by
    have hopen : IsOpen (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) :=
      hpair_hyp.isOpen.sdiff F.finite_toSet.isClosed
    have hconn : IsConnected (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) :=
      Complex.isConnected_sdiff_finset hpair_hyp.isOpen hpair_hyp.isConnected F
    exact Complex.isHyperbolicDomain_of_omits_two_points hopen hconn zero_ne_one
      (by simp) (by simp)
  have hchart_hyp :
      Complex.IsHyperbolicDomain (planarChart d (-b) (-c) a ((P : Set (OnePoint ℂ))ᶜ)) :=
    hchart_eq ▸ hdom_hyp
  refine ⟨hdom_hyp, ?_⟩
  rw [sphericalInnerRadius_eq_innerRadius_of_chart hD' hinf_not hchart_hyp, hchart_eq]

private lemma exists_punctured_chart_of_three_le_card [DecidableEq (OnePoint ℂ)]
    {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      ((0 : ℂ) : OnePoint ℂ) ∈ P.image (Complex.mobiusMap d (-b) (-c) a) ∧
      ((1 : ℂ) : OnePoint ℂ) ∈ P.image (Complex.mobiusMap d (-b) (-c) a) ∧
      OnePoint.infty ∈ P.image (Complex.mobiusMap d (-b) (-c) a) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
    exists_three_distinct_of_three_le_card hP
  obtain ⟨a, b, c, d, hD, h0, h1, hinf⟩ := Complex.exists_mobius_zero_one_infty_eq h12 h13 h23
  let T : OnePoint ℂ → OnePoint ℂ := Complex.mobiusMap d (-b) (-c) a
  have hTp₁ : T p₁ = ((0 : ℂ) : OnePoint ℂ) := by
    have h := Complex.mobiusMap_inv_left hD ((0 : ℂ) : OnePoint ℂ)
    rwa [h0] at h
  have hTp₂ : T p₂ = ((1 : ℂ) : OnePoint ℂ) := by
    have h := Complex.mobiusMap_inv_left hD ((1 : ℂ) : OnePoint ℂ)
    rwa [h1] at h
  have hTp₃ : T p₃ = OnePoint.infty := by
    have h := Complex.mobiusMap_inv_left hD OnePoint.infty
    rwa [hinf] at h
  exact ⟨a, b, c, d, hD, Finset.mem_image.mpr ⟨p₁, hp₁, hTp₁⟩,
    Finset.mem_image.mpr ⟨p₂, hp₂, hTp₂⟩, Finset.mem_image.mpr ⟨p₃, hp₃, hTp₃⟩⟩

/-- **General finite-puncture filling monotonicity**: for finite puncture sets
`P₁ ⊆ P₂` in `OnePoint ℂ` with `3 ≤ P₁.card`, filling in punctures does not decrease the spherical
inner radius:
`sphericalInnerRadius ((P₂ : Set (OnePoint ℂ))ᶜ) ≤ sphericalInnerRadius ((P₁ : Set (OnePoint ℂ))ᶜ)`.
-/
theorem remark2_puncture_filling_subset {P₁ P₂ : Finset (OnePoint ℂ)}
    (hP₁ : 3 ≤ P₁.card) (hsub : P₁ ⊆ P₂) :
    sphericalInnerRadius ((P₂ : Set (OnePoint ℂ))ᶜ) ≤
      sphericalInnerRadius ((P₁ : Set (OnePoint ℂ))ᶜ) := by
  classical
  obtain ⟨a, b, c, d, hD, h0_P₁, h1_P₁, hinf_P₁⟩ := exists_punctured_chart_of_three_le_card hP₁
  let T : OnePoint ℂ → OnePoint ℂ := Complex.mobiusMap d (-b) (-c) a
  have him_sub : P₁.image T ⊆ P₂.image T := Finset.image_subset_image hsub
  obtain ⟨hhyp₁, heq₁⟩ := mobius_punctured_chart_innerRadius hD h0_P₁ h1_P₁ hinf_P₁
  obtain ⟨_, heq₂⟩ :=
    mobius_punctured_chart_innerRadius hD (him_sub h0_P₁) (him_sub h1_P₁) (him_sub hinf_P₁)
  let F₁ : Finset ℂ :=
    (P₁.image T).preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
  let F₂ : Finset ℂ :=
    (P₂.image T).preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
  have hF_sub : F₁ ⊆ F₂ := by
    intro z hz
    simp only [F₁, F₂, Finset.mem_sdiff, Finset.mem_preimage] at hz ⊢
    exact ⟨him_sub hz.1, hz.2⟩
  have hsdiff_eq :
      (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F₁ : Set ℂ)) \ ((F₂ \ F₁ : Finset ℂ) : Set ℂ) =
        ({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F₂ : Set ℂ) := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hz01, hz1⟩, hz21⟩
      exact ⟨hz01, fun hz2 ↦ hz21 ⟨hz2, hz1⟩⟩
    · rintro ⟨hz01, hz2⟩
      exact ⟨⟨hz01, fun hz1 ↦ hz2 (hF_sub hz1)⟩, fun h ↦ hz2 h.1⟩
  calc sphericalInnerRadius ((P₂ : Set (OnePoint ℂ))ᶜ)
      = Complex.innerRadius (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F₂ : Set ℂ)) := heq₂
    _ = Complex.innerRadius
          ((({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F₁ : Set ℂ)) \ ((F₂ \ F₁ : Finset ℂ) : Set ℂ)) := by
        rw [hsdiff_eq]
    _ ≤ Complex.innerRadius (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F₁ : Set ℂ)) :=
        Complex.innerRadius_sdiff_le hhyp₁ (F₂ \ F₁)
    _ = sphericalInnerRadius ((P₁ : Set (OnePoint ℂ))ᶜ) := heq₁.symm

/-- **Puncture-filling monotonicity**: for any finite set `P : Finset (OnePoint ℂ)` with at least
three points, the spherical inner radius of `(P : Set (OnePoint ℂ))ᶜ` is bounded above by that of
the twice-punctured plane `ℂ \ {0, 1}`. -/
theorem remark2_puncture_filling {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) :
    sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) ≤
      sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) := by
  classical
  obtain ⟨a, b, c, d, hD, h0_P, h1_P, hinf_P⟩ := exists_punctured_chart_of_three_le_card hP
  let T : OnePoint ℂ → OnePoint ℂ := Complex.mobiusMap d (-b) (-c) a
  obtain ⟨_, heq⟩ := mobius_punctured_chart_innerRadius hD h0_P h1_P hinf_P
  let F : Finset ℂ :=
    (P.image T).preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
  have hpair_hyp : Complex.IsHyperbolicDomain ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
    Complex.isHyperbolicDomain_compl_pair zero_ne_one
  calc sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ)
      = Complex.innerRadius (({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ)) := heq
    _ ≤ Complex.innerRadius ({(0 : ℂ), 1}ᶜ : Set ℂ) :=
        Complex.innerRadius_sdiff_le hpair_hyp F
    _ = sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) :=
        (sphericalInnerRadius_coe_image hpair_hyp).symm

/-- For any finite set `P : Finset (OnePoint ℂ)` with at least three points, the spherical harmonic
inner radius of `(P : Set (OnePoint ℂ))ᶜ` is bounded above by the spherical inner radius of the
twice-punctured plane `ℂ \ {0, 1}`. -/
theorem remark2_puncture_harmonicInnerRadius_le {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) :
    sphericalHarmonicInnerRadius ((P : Set (OnePoint ℂ))ᶜ) ≤
      sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) :=
  (sphericalHarmonicInnerRadius_le_sphericalInnerRadius _).trans (remark2_puncture_filling hP)

/-- **Strict positivity for finitely punctured spheres (`L202`):** every sphere with finitely many
punctures `P : Finset (OnePoint ℂ)` (`3 ≤ P.card`) has strictly positive spherical inner radius
`0 < sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ)`. -/
theorem remark2_puncture_sphericalInnerRadius_pos {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) :
    0 < sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) := by
  classical
  obtain ⟨a, b, c, d, hD, h0_P, h1_P, hinf_P⟩ := exists_punctured_chart_of_three_le_card hP
  let T : OnePoint ℂ → OnePoint ℂ := Complex.mobiusMap d (-b) (-c) a
  obtain ⟨_, heq⟩ := mobius_punctured_chart_innerRadius hD h0_P h1_P hinf_P
  let F : Finset ℂ :=
    (P.image T).preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn \ {0, 1}
  let S : Finset ℂ := ({(0 : ℂ), 1} : Finset ℂ) ∪ F
  have hS_card : 2 ≤ S.card := by
    have h01 : ({(0 : ℂ), 1} : Finset ℂ).card = 2 := Finset.card_pair zero_ne_one
    exact h01 ▸ Finset.card_le_card Finset.subset_union_left
  have hset : ({(0 : ℂ), 1}ᶜ : Set ℂ) \ (F : Set ℂ) = (S : Set ℂ)ᶜ := by
    ext z
    simp only [S, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [heq, hset]
  exact innerRadius_sdiff_finset_pos hS_card

/-- **Exact spherical inner radius of `ℂ \ {0, 1}` under the holomorphic Section 1 definition:**
every single-valued locally univalent holomorphic function on `ℂ \ {0, 1}` with finite Schwarzian
norm is a Möbius transformation, so
`sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) = ⊤`. -/
theorem remark2_sphericalInnerRadius_compl_zero_one_eq_top :
    sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) = ⊤ := by
  rw [sphericalInnerRadius_coe_image (Complex.isHyperbolicDomain_compl_pair zero_ne_one),
    innerRadius_compl_zero_one_eq_top]

/-- **Full Remark 2 puncture chain (`L202`):** for any finite set `P : Finset (OnePoint ℂ)` with at
least three points,
`0 < sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ)` and
`sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) ≤ sphericalInnerRadius ((↑) '' ({0, 1}ᶜ))`. -/
theorem remark2_puncture_chain {P : Finset (OnePoint ℂ)} (hP : 3 ≤ P.card) :
    0 < sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) ∧
      sphericalInnerRadius ((P : Set (OnePoint ℂ))ᶜ) ≤
        sphericalInnerRadius (((↑) : ℂ → OnePoint ℂ) '' ({(0 : ℂ), 1}ᶜ : Set ℂ)) :=
  ⟨remark2_puncture_sphericalInnerRadius_pos hP, remark2_puncture_filling hP⟩

end Remarks

/-! ### Extremal mapping $f_1$ and implication between conjectures -/

section Conjectures

/-- Global injectivity of `exampleF 1` on the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
theorem injOn_exampleF_one_closedBall : InjOn (exampleF 1) (closedBall (0 : ℂ) 1) := by
  intro z hz w hw hfeq
  by_contra hne
  rw [exampleF_one, exampleF_one] at hfeq
  have hrel : z - w = -(1 / 2 : ℂ) * conj ((z + w) * (z - w)) := by
    have hsq : z ^ 2 - w ^ 2 = (z + w) * (z - w) := by ring
    rw [← hsq, map_sub]
    linear_combination hfeq
  have hnorm_eq : ‖z - w‖ = (1 / 2 : ℝ) * ‖z + w‖ * ‖z - w‖ := by
    have h := congrArg norm hrel
    rw [norm_mul, norm_neg, norm_conj, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
    linarith
  have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsum_norm : ‖z + w‖ = 2 := by
    have h1 : (1 - (1 / 2 : ℝ) * ‖z + w‖) * ‖z - w‖ = 0 := by linarith
    have h2 : 1 - (1 / 2 : ℝ) * ‖z + w‖ = 0 := (mul_eq_zero.mp h1).resolve_right hzw_pos.ne'
    linarith
  have hpara : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  rw [hsum_norm] at hpara
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hw_le : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
  nlinarith [norm_nonneg z, norm_nonneg w, sq_pos_of_pos hzw_pos]

/-- Global injectivity of `exampleF 1` on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_exampleF_one : InjOn (exampleF 1) (ball (0 : ℂ) 1) :=
  injOn_exampleF_one_closedBall.mono ball_subset_closedBall

/-- Exact evaluation of the harmonic Schwarzian norm of `exampleF 1` on `Metric.ball (0 : ℂ) 1`:
$\|S_{f_1}\|_{\mathbb{D}} = 3 / 2$. -/
theorem harmonicSchwarzianNorm_exampleF_one :
    Complex.harmonicSchwarzianNorm (exampleF 1) (ball (0 : ℂ) 1) = ENNReal.ofReal (3 / 2) := by
  refine le_antisymm ?_ ?_
  · simpa using harmonicSchwarzianNorm_exampleF_le (le_refl 1)
  · by_contra hlt
    push Not at hlt
    obtain ⟨c, hc_gt, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    let q : ℝ≥0 := ⟨3 / 2, by norm_num⟩
    have hq_real : (q : ℝ) = 3 / 2 := rfl
    have hq_eq : ENNReal.ofReal (3 / 2) = (q : ℝ≥0∞) := by
      rw [← hq_real, ENNReal.ofReal_coe_nnreal]
    have hc_real_lt : (c : ℝ) < 3 / 2 := by
      rw [hq_eq, ENNReal.coe_lt_coe] at hc_lt
      exact NNReal.coe_lt_coe.mpr hc_lt
    let δ : ℝ := min (1 / 2) ((3 / 2 - (c : ℝ)) / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ (3 / 2 - (c : ℝ)) / 4 := min_le_right _ _
    let r : ℝ := 1 - δ
    have hr_pos : 0 < r := by linarith
    have hr_lt : r < 1 := by linarith
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt
    have hS_val :
        Complex.harmonicSchwarzian (exampleF 1) (r : ℂ) =
          -(3 / 2 : ℂ) * ((r : ℂ) / ((1 - r ^ 2 : ℝ) : ℂ)) ^ 2 := by
      have hnorm : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [harmonicSchwarzian_exampleF zero_lt_one hr_ball, hnorm]
      simp only [Complex.ofReal_one, one_pow, sub_self, zero_div, zero_mul, add_zero, zero_sub,
        Complex.conj_ofReal]
      ring
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hnorm_ratio :
        ‖Complex.harmonicSchwarzian (exampleF 1) (r : ℂ)‖ /
            Complex.hyperbolicDensity (ball (0 : ℂ) 1) (r : ℂ) ^ 2 =
          (3 / 2 : ℝ) * r ^ 2 := by
      have hnorm_r : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [Complex.hyperbolicDensity_ball_zero_one hr_ball, hnorm_r, inv_pow, div_inv_eq_mul,
        hS_val, norm_mul, norm_neg, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num, norm_pow, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Real.norm_of_nonneg h1r2_pos.le]
      field_simp [h1r2_pos.ne']
    have hle_sup :
        ENNReal.ofReal ((3 / 2 : ℝ) * r ^ 2) ≤
          Complex.harmonicSchwarzianNorm (exampleF 1) (ball (0 : ℂ) 1) := by
      rw [← hnorm_ratio, Complex.harmonicSchwarzianNorm_def]
      exact le_iSup₂_of_le (r : ℂ) hr_ball le_rfl
    have hgt_c : (c : ℝ) < (3 / 2 : ℝ) * r ^ 2 := by
      have hr2 : 1 - 2 * δ ≤ r ^ 2 := by
        dsimp [r]
        nlinarith [sq_nonneg δ]
      nlinarith
    have hlt_enn : (c : ℝ≥0∞) < ENNReal.ofReal ((3 / 2 : ℝ) * r ^ 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hgt_c
    exact not_lt_of_ge hle_sup (hc_gt.trans hlt_enn)

/-- `Complex.HarmonicSchwarzianHomeomorphExtensionConjecture` implies
`Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture`. -/
theorem conjecture2_implies_conjecture1 :
    Complex.HarmonicSchwarzianHomeomorphExtensionConjecture →
      Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture := by
  intro hconj
  rw [Complex.harmonicInnerRadiusBallEqThreeHalvesConjecture_iff]
  exact le_antisymm harmonicInnerRadius_ball_zero_one_le_three_halves
    (Complex.le_harmonicInnerRadius_of_homeomorphExtension hconj)

end Conjectures

end Papers.arxiv_2604_00269
