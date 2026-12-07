module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiaqi Liao, Guiying Yan, "An Erdős-Ko-Rado result for some principal series representations",
arXiv:2604.01953 (v2), https://arxiv.org/abs/2604.01953. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2604_01953.CharacterTable
public import PaperLib.Combinatorics.SpectralGraph.NormalCayley

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Cayley Graph Eigenvalues of the Derangement Conjugacy Families

This module expresses `SimpleGraph.normalCayleySetEigenvalue` on each of the four derangement
conjugacy families $\mathfrak{C}_1, \mathfrak{C}_2, \mathfrak{C}_3, \mathfrak{C}_4$ across all
four irreducible representation families (**O**, **S**, **P**, **W**) of $\mathrm{GL}_2(q)$ in
terms of the character sums $\sigma_C$, $\sigma_D$, $\sigma_E^{(1)}$, and $\sigma_E^{(2)}$.

## Main declarations

- **Linear characters (O)**:
  `normalCayleySetEigenvalue_derangementClass1_linear`,
  `normalCayleySetEigenvalue_derangementClass2_linear`,
  `normalCayleySetEigenvalue_derangementClass3_linear`,
  `normalCayleySetEigenvalue_derangementClass4_linear`.
- **Steinberg twists (S)**:
  `normalCayleySetEigenvalue_derangementClass1_steinbergTwist`,
  `normalCayleySetEigenvalue_derangementClass2_steinbergTwist`,
  `normalCayleySetEigenvalue_derangementClass3_steinbergTwist`,
  `normalCayleySetEigenvalue_derangementClass4_steinbergTwist`.
- **Principal series (P)**:
  `normalCayleySetEigenvalue_derangementClass1_principalSeries`,
  `normalCayleySetEigenvalue_derangementClass2_principalSeries`,
  `normalCayleySetEigenvalue_derangementClass3_principalSeries`,
  `normalCayleySetEigenvalue_derangementClass4_principalSeries`.
- **Cuspidal characters (W)**:
  `normalCayleySetEigenvalue_derangementClass1_cuspidal`,
  `normalCayleySetEigenvalue_derangementClass2_cuspidal`,
  `normalCayleySetEigenvalue_derangementClass3_cuspidal`,
  `normalCayleySetEigenvalue_derangementClass4_cuspidal`.

## Source correspondence

- `EPS260402.tex` (`arXiv:2604.01953v2`):
  - Section 4.3, unnumbered Lemma (`Eigenvalues for the four Cayley graphs`, lines 569–588).
-/

@[expose] public section

namespace Papers.arxiv_2604_01953

open scoped BigOperators

section CayleyIndicatorSums

variable (F : Type) [Field F] [Fintype F] {ε : Fˣ}

private noncomputable def conjRep {G : Type*} [Monoid G] (C : ConjClasses G) : G :=
  Classical.choose (ConjClasses.exists_rep C)

private lemma mk_conjRep {G : Type*} [Monoid G] (C : ConjClasses G) :
    ConjClasses.mk (conjRep C) = C :=
  Classical.choose_spec (ConjClasses.exists_rep C)

private lemma sum_indicator_derangementClass1 [DecidableEq F]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (χ : GL (Fin 2) F → ℂ) :
    ∑ g : GL (Fin 2) F,
        ((derangementClass1 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
      ∑ x ∈ cFinset F hε ℓ, χ (c1 x) := by
  classical
  have hind : ∀ g : GL (Fin 2) F,
      ((derangementClass1 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
        if g ∈ derangementClass1 F hε ℓ then χ g else 0 := fun g ↦ by
    by_cases hg : g ∈ derangementClass1 F hε ℓ <;> simp [hg]
  simp_rw [hind, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun x _ ↦ c1 x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_derangementClass1_iff F hε ℓ (c1 x)).mpr ⟨x, (mem_cFinset_iff F hε ℓ x).mp hx, rfl⟩⟩)
    (fun x₁ _ x₂ _ h ↦ (isConj_c1_iff x₁ x₂).mp (h ▸ IsConj.refl _))
    (fun g hg ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_derangementClass1_iff F hε ℓ g).mp (Finset.mem_filter.mp hg).2
      exact ⟨x, (mem_cFinset_iff F hε ℓ x).mpr hx, rfl⟩)
    fun _ _ ↦ rfl).symm

private lemma sum_indicator_derangementClass2 [DecidableEq F]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (χ : GL (Fin 2) F → ℂ)
    (hχ : ∀ a b : GL (Fin 2) F, IsConj a b → χ a = χ b) :
    ∑ g : GL (Fin 2) F,
        ((derangementClass2 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
      ((Fintype.card F : ℂ) ^ 2 - 1) * ∑ x ∈ cFinset F hε ℓ, χ (c2 x) := by
  classical
  have hind : ∀ g : GL (Fin 2) F,
      ((derangementClass2 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
        if g ∈ derangementClass2 F hε ℓ then χ g else 0 := fun g ↦ by
    by_cases hg : g ∈ derangementClass2 F hε ℓ <;> simp [hg]
  simp_rw [hind, ← Finset.sum_filter]
  let fiber : Fˣ → Finset (GL (Fin 2) F) :=
    fun x ↦ Finset.univ.filter fun g ↦ IsConj g (c2 x)
  have hpart : Finset.univ.filter (· ∈ derangementClass2 F hε ℓ) =
      (cFinset F hε ℓ).biUnion fiber := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_derangementClass2_iff,
      Finset.mem_biUnion, mem_cFinset_iff, fiber]
  have hdisj : Set.PairwiseDisjoint (cFinset F hε ℓ : Set Fˣ) fiber := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun g hx hy ↦ ?_
    simp only [fiber, Finset.mem_filter] at hx hy
    exact hxy ((isConj_c2_iff x y).mp (hx.2.symm.trans hy.2))
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ g ∈ fiber x, χ g = χ (c2 x) := fun g hg ↦
    hχ g (c2 x) (Finset.mem_filter.mp hg).2
  have hcard : (fiber x).card = Fintype.card F ^ 2 - 1 := by
    have hset : (fiber x : Set (GL (Fin 2) F)) = (ConjClasses.mk (c2 x)).carrier := by
      ext g
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, fiber,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    rw [← Set.ncard_coe_finset, hset, ncard_carrier_mk_c2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_pow 2 _ Fintype.card_pos), Nat.cast_pow, Nat.cast_one]

private lemma sum_indicator_derangementClass3 [DecidableEq F]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (χ : GL (Fin 2) F → ℂ)
    (hχ : ∀ a b : GL (Fin 2) F, IsConj a b → χ a = χ b) :
    ∑ g : GL (Fin 2) F,
        ((derangementClass3 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
      ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) *
        ∑ p ∈ dFinset F hε ℓ, χ (c3 p.1 p.2) := by
  classical
  have hind : ∀ g : GL (Fin 2) F,
      ((derangementClass3 F hε ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
        if g ∈ derangementClass3 F hε ℓ then χ g else 0 := fun g ↦ by
    by_cases hg : g ∈ derangementClass3 F hε ℓ <;> simp [hg]
  simp_rw [hind, ← Finset.sum_filter]
  let f : Fˣ × Fˣ → ConjClasses (GL (Fin 2) F) := fun p ↦ ConjClasses.mk (c3 p.1 p.2)
  let cls := (dFinset F hε ℓ).image f
  let fiber : ConjClasses (GL (Fin 2) F) → Finset (GL (Fin 2) F) :=
    fun C ↦ Finset.univ.filter fun g ↦ ConjClasses.mk g = C
  have hpart : Finset.univ.filter (· ∈ derangementClass3 F hε ℓ) = cls.biUnion fiber := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_derangementClass3_iff,
      Finset.mem_biUnion, Finset.mem_image, mem_dFinset_iff, fiber, cls, f]
    constructor
    · rintro ⟨x, y, hxy, hmod, hx, hconj⟩
      exact ⟨ConjClasses.mk (c3 x y), ⟨(x, y), ⟨hxy, hmod, hx⟩, rfl⟩,
        ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩
    · rintro ⟨_, ⟨⟨x, y⟩, ⟨hxy, hmod, hx⟩, rfl⟩, hconj⟩
      exact ⟨x, y, hxy, hmod, hx, ConjClasses.mk_eq_mk_iff_isConj.mp hconj⟩
  have hdisj : Set.PairwiseDisjoint (cls : Set (ConjClasses (GL (Fin 2) F))) fiber := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
    simp only [fiber, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcls_val : ∀ C ∈ cls,
      ∑ g ∈ fiber C, χ g = ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) *
        χ (conjRep C) := fun C hC ↦ by
    obtain ⟨⟨x, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hC
    have hxy : x ≠ y := (mem_dFinset_iff F hε ℓ _).mp hmem |>.1
    have hterm : ∀ g ∈ fiber (ConjClasses.mk (c3 x y)),
        χ g = χ (conjRep (ConjClasses.mk (c3 x y))) := fun g hg ↦
      hχ g _ (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((Finset.mem_filter.mp hg).2.trans (mk_conjRep _).symm))
    have hcard : (fiber (ConjClasses.mk (c3 x y))).card = Fintype.card F ^ 2 + Fintype.card F := by
      have hset : (fiber (ConjClasses.mk (c3 x y)) : Set (GL (Fin 2) F)) =
          (ConjClasses.mk (c3 x y)).carrier := by
        ext g
        simp [fiber, ConjClasses.mem_carrier_iff_mk_eq]
      rw [← Set.ncard_coe_finset, hset, ncard_carrier_mk_c3 F hxy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; rfl
  have hdouble : (2 : ℂ) * ∑ C ∈ cls,
        ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (conjRep C) =
      ∑ p ∈ dFinset F hε ℓ,
        ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (c3 p.1 p.2) := by
    have hfib : ∀ C ∈ cls, ((dFinset F hε ℓ).filter (fun p ↦ f p = C)).card = 2 := by
      intro C hC
      obtain ⟨⟨x, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hxy, hmod, hx⟩ := (mem_dFinset_iff F hε ℓ _).mp hmem
      have hy : ¬ ℓ ∣ TauCeti.cyclicLog ε hε y := fun hy0 ↦
        hx (Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hy0)))
      have hfilt : (dFinset F hε ℓ).filter (fun p ↦ f p = f (x, y)) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, mem_dFinset_iff, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, f, ConjClasses.mk_eq_mk_iff_isConj, isConj_c3_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hxy, hmod, hx⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hxy.symm, hmod.symm, hy⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt]
      exact Finset.card_pair (fun h ↦ hxy (congrArg Prod.fst h))
    rw [Finset.mul_sum]
    refine Finset.sum_image'
      (fun p : Fˣ × Fˣ ↦
        ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (c3 p.1 p.2))
      fun p hp ↦ ?_
    have hsum_eq : ∑ q ∈ (dFinset F hε ℓ).filter (fun q ↦ f q = f p),
          ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (c3 q.1 q.2) =
        ∑ _q ∈ (dFinset F hε ℓ).filter (fun q ↦ f q = f p),
          ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (conjRep (f p)) :=
      Finset.sum_congr rfl fun q hq ↦ by
        rw [hχ (c3 q.1 q.2) (conjRep (f p))
          (ConjClasses.mk_eq_mk_iff_isConj.mp ((Finset.mem_filter.mp hq).2.trans
            (mk_conjRep _).symm))]
    rw [hsum_eq, Finset.sum_const, hfib (f p) (Finset.mem_image_of_mem f hp), nsmul_eq_mul,
      Nat.cast_two]
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hcls_val]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have heq : ∑ C ∈ cls, ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (conjRep C) =
      ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) / 2 *
        ∑ p ∈ dFinset F hε ℓ, χ (c3 p.1 p.2) := by
    apply mul_left_cancel₀ h2
    calc
      (2 : ℂ) * ∑ C ∈ cls,
          ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (conjRep C)
          = ∑ p ∈ dFinset F hε ℓ,
              ((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) * χ (c3 p.1 p.2) := hdouble
      _ = (2 : ℂ) * (((Fintype.card F : ℂ) ^ 2 + (Fintype.card F : ℂ)) / 2 *
            ∑ p ∈ dFinset F hε ℓ, χ (c3 p.1 p.2)) := by
          rw [← Finset.mul_sum]; ring
  rw [heq]
  ring

private lemma pow_card_mem_eFinset_iff [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (z : (Kq F ε)ˣ) :
    z ^ Fintype.card F ∈ eFinset F ε hω ℓ ↔ z ∈ eFinset F ε hω ℓ := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hnot_F : ((z ^ Fintype.card F : (Kq F ε)ˣ) : Kq F ε) ∉
      Set.range (algebraMap F (Kq F ε)) ↔
      (z : Kq F ε) ∉ Set.range (algebraMap F (Kq F ε)) := by
    rw [Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
    refine ⟨fun hpow hin ↦ hpow ?_, fun hnot ↦
      TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hnot⟩
    obtain ⟨a, ha⟩ := (TauCeti.mem_range_iff_exists_units_map_eq (algebraMap F (Kq F ε)) z).mp hin
    have hfix : (z : Kq F ε) ^ Nat.card F = z := by
      rw [← Units.val_pow_eq_pow_val, ← ha,
        TauCeti.FiniteField.units_map_algebraMap_pow_natCard]
    rwa [hfix]
  have hlog : TauCeti.cyclicLog ω hω (z ^ Fintype.card F) =
      (Fintype.card F * TauCeti.cyclicLog ω hω z) % (Fintype.card F ^ 2 - 1) := by
    conv_lhs => rw [← TauCeti.pow_cyclicLog ω hω z, ← pow_mul, mul_comm,
      TauCeti.cyclicLog_pow, orderOf_generator_kq_units hω]
  have hℓ_dvd_q1 : ℓ ∣ Fintype.card F - 1 := ⟨m, hfactor⟩
  have hℓ_dvd_q2 : ℓ ∣ Fintype.card F ^ 2 - 1 := by
    rw [sq, mul_self_tsub_one]
    exact dvd_mul_of_dvd_right hℓ_dvd_q1 _
  have hmod_q : Fintype.card F ≡ 1 [MOD ℓ] :=
    ((Nat.modEq_iff_dvd' hq).mpr hℓ_dvd_q1).symm
  have hdiv_iff : ℓ ∣ TauCeti.cyclicLog ω hω (z ^ Fintype.card F) ↔
      ℓ ∣ TauCeti.cyclicLog ω hω z := by
    rw [hlog, Nat.dvd_mod_iff hℓ_dvd_q2]
    have hmul_mod : Fintype.card F * TauCeti.cyclicLog ω hω z ≡
        1 * TauCeti.cyclicLog ω hω z [MOD ℓ] := hmod_q.mul_right _
    rw [one_mul] at hmul_mod
    exact ⟨fun h ↦ Nat.dvd_iff_mod_eq_zero.mpr (hmul_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)),
      fun h ↦ Nat.dvd_iff_mod_eq_zero.mpr (hmul_mod.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
  simp only [mem_eFinset_iff, hnot_F, hdiv_iff]

private lemma sum_indicator_derangementClass4 [DecidableEq F]
    [Fact (¬ IsSquare (ε : F))] {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (χ : GL (Fin 2) F → ℂ)
    (hχ : ∀ a b : GL (Fin 2) F, IsConj a b → χ a = χ b) :
    ∑ g : GL (Fin 2) F,
        ((derangementClass4 F ε hω ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
      ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) *
        ∑ z ∈ eFinset F ε hω ℓ, χ (c4 ε z) := by
  classical
  have hind : ∀ g : GL (Fin 2) F,
      ((derangementClass4 F ε hω ℓ).indicator (1 : GL (Fin 2) F → ℂ) g) * χ g =
        if g ∈ derangementClass4 F ε hω ℓ then χ g else 0 := fun g ↦ by
    by_cases hg : g ∈ derangementClass4 F ε hω ℓ <;> simp [hg]
  simp_rw [hind, ← Finset.sum_filter]
  let f : (Kq F ε)ˣ → ConjClasses (GL (Fin 2) F) := fun z ↦ ConjClasses.mk (c4 ε z)
  let cls := (eFinset F ε hω ℓ).image f
  let fiber : ConjClasses (GL (Fin 2) F) → Finset (GL (Fin 2) F) :=
    fun C ↦ Finset.univ.filter fun g ↦ ConjClasses.mk g = C
  have hpart : Finset.univ.filter (· ∈ derangementClass4 F ε hω ℓ) = cls.biUnion fiber := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_derangementClass4_iff,
      Finset.mem_biUnion, Finset.mem_image, mem_eFinset_iff, fiber, cls, f]
    constructor
    · rintro ⟨z, hz, hlog, hconj⟩
      exact ⟨ConjClasses.mk (c4 ε z), ⟨z, ⟨hz, hlog⟩, rfl⟩,
        ConjClasses.mk_eq_mk_iff_isConj.mpr hconj⟩
    · rintro ⟨_, ⟨z, ⟨hz, hlog⟩, rfl⟩, hconj⟩
      exact ⟨z, hz, hlog, ConjClasses.mk_eq_mk_iff_isConj.mp hconj⟩
  have hdisj : Set.PairwiseDisjoint (cls : Set (ConjClasses (GL (Fin 2) F))) fiber := by
    intro C₁ _ C₂ _ hne
    refine Finset.disjoint_left.mpr fun g h₁ h₂ ↦ ?_
    simp only [fiber, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcls_val : ∀ C ∈ cls,
      ∑ g ∈ fiber C, χ g = ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) *
        χ (conjRep C) := fun C hC ↦ by
    obtain ⟨z, hmem, rfl⟩ := Finset.mem_image.mp hC
    have hz := ((mem_eFinset_iff F ε hω ℓ z).mp hmem).1
    have hterm : ∀ g ∈ fiber (ConjClasses.mk (c4 ε z)),
        χ g = χ (conjRep (ConjClasses.mk (c4 ε z))) := fun g hg ↦
      hχ g _ (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((Finset.mem_filter.mp hg).2.trans (mk_conjRep _).symm))
    have hcard : (fiber (ConjClasses.mk (c4 ε z))).card = Fintype.card F ^ 2 - Fintype.card F := by
      have hset : (fiber (ConjClasses.mk (c4 ε z)) : Set (GL (Fin 2) F)) =
          (ConjClasses.mk (c4 ε z)).carrier := by
        ext g; simp [fiber, ConjClasses.mem_carrier_iff_mk_eq]
      rw [← Set.ncard_coe_finset, hset, ncard_carrier_mk_c4 F hz]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by rw [sq]; exact Nat.le_mul_self _), Nat.cast_pow]
  have hfib : ∀ C ∈ cls, ((eFinset F ε hω ℓ).filter (fun z ↦ f z = C)).card = 2 := by
    intro C hC
    obtain ⟨z, hmem, rfl⟩ := Finset.mem_image.mp hC
    have hz := ((mem_eFinset_iff F ε hω ℓ z).mp hmem).1
    have hpow_mem : z ^ Fintype.card F ∈ eFinset F ε hω ℓ :=
      (pow_card_mem_eFinset_iff F hω hfactor z).mpr hmem
    have hpow_ne : z ^ Fintype.card F ≠ z := by
      intro heq
      have hfix : (z : Kq F ε) ^ Fintype.card F = z := by
        rw [← Units.val_pow_eq_pow_val, heq]
      exact hz ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
        (K := F) (L := Kq F ε) (z : Kq F ε)).mp hfix)
    have hfilt : (eFinset F ε hω ℓ).filter (fun w ↦ f w = f z) = {z, z ^ Fintype.card F} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f,
        ConjClasses.mk_eq_mk_iff_isConj]
      have hiff : IsConj (c4 ε w) (c4 ε z) ↔ w = z ∨ w = z ^ Fintype.card F := by
        rw [isConj_comm, isConj_c4_iff hz w, Nat.card_eq_fintype_card]
      rw [hiff]
      constructor
      · rintro ⟨_, h⟩; exact h
      · rintro (rfl | rfl)
        · exact ⟨hmem, Or.inl rfl⟩
        · exact ⟨hpow_mem, Or.inr rfl⟩
    rw [hfilt]
    exact Finset.card_pair hpow_ne.symm
  have hdouble : (2 : ℂ) * ∑ C ∈ cls,
        ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (conjRep C) =
      ∑ z ∈ eFinset F ε hω ℓ,
        ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (c4 ε z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_image'
      (fun z ↦ ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (c4 ε z))
      fun z hz ↦ ?_
    have hsum_eq : ∑ w ∈ (eFinset F ε hω ℓ).filter (fun w ↦ f w = f z),
          ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (c4 ε w) =
        ∑ _w ∈ (eFinset F ε hω ℓ).filter (fun w ↦ f w = f z),
          ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (conjRep (f z)) :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [hχ (c4 ε w) (conjRep (f z))
          (ConjClasses.mk_eq_mk_iff_isConj.mp ((Finset.mem_filter.mp hw).2.trans
            (mk_conjRep _).symm))]
    rw [hsum_eq, Finset.sum_const, hfib (f z) (Finset.mem_image_of_mem f hz), nsmul_eq_mul,
      Nat.cast_two]
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hcls_val]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have heq : ∑ C ∈ cls, ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (conjRep C) =
      ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) / 2 *
        ∑ z ∈ eFinset F ε hω ℓ, χ (c4 ε z) := by
    apply mul_left_cancel₀ h2
    calc
      (2 : ℂ) * ∑ C ∈ cls,
          ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (conjRep C)
          = ∑ z ∈ eFinset F ε hω ℓ,
              ((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) * χ (c4 ε z) := hdouble
      _ = (2 : ℂ) * (((Fintype.card F : ℂ) ^ 2 - (Fintype.card F : ℂ)) / 2 *
            ∑ z ∈ eFinset F ε hω ℓ, χ (c4 ε z)) := by
          rw [← Finset.mul_sum]; ring
  rw [heq]
  ring

end CayleyIndicatorSums

section CayleyClassEigenvalues

private lemma normalCayleySetEigenvalue_eq_div_degree {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (GL (Fin 2) F) V)
    {p : TauCeti.GL2CharacterParam F (Kq F ε)}
    (hchar : ρ.character = (p.classFunction : GL (Fin 2) F → ℂ)) (S : Set (GL (Fin 2) F)) :
    SimpleGraph.normalCayleySetEigenvalue S ρ =
      (p.degree : ℂ)⁻¹ * ∑ g : GL (Fin 2) F,
        (S.indicator (1 : GL (Fin 2) F → ℂ) g) * (p.classFunction : GL (Fin 2) F → ℂ) g := by
  classical
  have hfin : (Module.finrank ℂ V : ℂ) = p.degree := by
    have h1 := congrFun hchar 1
    rwa [ρ.char_one, TauCeti.GL2CharacterParam.classFunction_apply_one] at h1
  rw [SimpleGraph.normalCayleySetEigenvalue_def, SimpleGraph.normalCayleyEigenvalue_def, hfin,
    hchar]

private lemma classFunction_isConj {F : Type} [Field F] [Fintype F] {ε : Fˣ}
    [Fact (¬ IsSquare (ε : F))] (p : TauCeti.GL2CharacterParam F (Kq F ε))
    (a b : GL (Fin 2) F) (hab : IsConj a b) :
    (p.classFunction : GL (Fin 2) F → ℂ) a = (p.classFunction : GL (Fin 2) F → ℂ) b :=
  TauCeti.ClassFunction.eq_of_isConj p.classFunction hab

/-- Eigenvalue of `Cay(GL₂(q), C₁)` on a linear character `μ_r ∘ det`: `σ_C(2r)`. -/
theorem normalCayleySetEigenvalue_derangementClass1_linear (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass1 F hε ℓ) ρ = sigmaC F hε ℓ (2 * r) := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_linear,
    Nat.cast_one, inv_one, one_mul, sum_indicator_derangementClass1, sigmaC_def]
  exact Finset.sum_congr rfl fun x _ ↦ classFunction_linear_c1 F hε r x

/-- Eigenvalue of `Cay(GL₂(q), C₂)` on a linear character `μ_r ∘ det`: `(q² - 1) * σ_C(2r)`. -/
theorem normalCayleySetEigenvalue_derangementClass2_linear (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass2 F hε ℓ) ρ =
      ((Fintype.card F : ℂ) ^ 2 - 1) * sigmaC F hε ℓ (2 * r) := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_linear,
    Nat.cast_one, inv_one, one_mul, sum_indicator_derangementClass2 F hε ℓ _
      (classFunction_isConj _), sigmaC_def]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ classFunction_linear_c2 F hε r x

/-- Eigenvalue of `Cay(GL₂(q), C₃)` on a linear character `μ_r ∘ det`:
`q * (q + 1) / 2 * σ_D(r, r)`. -/
theorem normalCayleySetEigenvalue_derangementClass3_linear (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass3 F hε ℓ) ρ =
      ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2) * sigmaD F hε ℓ r r := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_linear,
    Nat.cast_one, inv_one, one_mul, sum_indicator_derangementClass3 F hε ℓ _
      (classFunction_isConj _), sigmaD_def]
  congr 1
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [classFunction_linear_c3 F hε r x y, map_mul, Units.val_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₄)` on a linear character `μ_r ∘ det`:
`q * (q - 1) / 2 * σ_E^{(2)}(r)`. -/
theorem normalCayleySetEigenvalue_derangementClass4_linear (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.linear (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass4 F ε hω ℓ) ρ =
      ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2) * sigmaE2 F hε hω ℓ r := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_linear,
    Nat.cast_one, inv_one, one_mul, sum_indicator_derangementClass4 F hω hfactor _
      (classFunction_isConj _), sigmaE2_def]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ classFunction_linear_c4 F hε r z

/-- Eigenvalue of `Cay(GL₂(q), C₁)` on a Steinberg twist `(μ_r ∘ det) ⊗ St`: `σ_C(2r)`. -/
theorem normalCayleySetEigenvalue_derangementClass1_steinbergTwist (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass1 F hε ℓ) ρ = sigmaC F hε ℓ (2 * r) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_steinbergTwist, sum_indicator_derangementClass1, sigmaC_def]
  have hsum : ∑ x ∈ cFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
          GL (Fin 2) F → ℂ) (c1 x) =
      (Fintype.card F : ℂ) * ∑ x ∈ cFinset F hε ℓ, (muChar F hε (2 * r) x : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ classFunction_steinbergTwist_c1 F hε r x
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₂)` on a Steinberg twist `(μ_r ∘ det) ⊗ St`: `0`. -/
theorem normalCayleySetEigenvalue_derangementClass2_steinbergTwist (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass2 F hε ℓ) ρ = 0 := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    sum_indicator_derangementClass2 F hε ℓ _ (classFunction_isConj _)]
  have h0 : ∑ x ∈ cFinset F hε ℓ,
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ) (c2 x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ classFunction_steinbergTwist_c2 F hε r x
  rw [h0, mul_zero, mul_zero]

/-- Eigenvalue of `Cay(GL₂(q), C₃)` on a Steinberg twist `(μ_r ∘ det) ⊗ St`:
`(q + 1) / 2 * σ_D(r, r)`. -/
theorem normalCayleySetEigenvalue_derangementClass3_steinbergTwist (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass3 F hε ℓ) ρ =
      (((Fintype.card F : ℂ) + 1) / 2) * sigmaD F hε ℓ r r := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_steinbergTwist,
    sum_indicator_derangementClass3 F hε ℓ _ (classFunction_isConj _), sigmaD_def]
  have hsum : ∑ p ∈ dFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
          GL (Fin 2) F → ℂ) (c3 p.1 p.2) =
      ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε r p.2 : ℂ) := by
    refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
    rw [classFunction_steinbergTwist_c3 F hε r ((mem_dFinset_iff F hε ℓ _).mp hxy).1,
      map_mul, Units.val_mul]
  rw [hsum]
  calc
    (Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 *
        ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε r p.2 : ℂ))
        = ((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)) * (((Fintype.card F : ℂ) + 1) / 2 *
            ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε r p.2 : ℂ)) := by ring
    _ = (((Fintype.card F : ℂ) + 1) / 2) *
          ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.1 : ℂ) * (muChar F hε r p.2 : ℂ) := by
        rw [inv_mul_cancel₀ hq, one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₄)` on a Steinberg twist `(μ_r ∘ det) ⊗ St`:
`-(q - 1) / 2 * σ_E^{(2)}(r)`. -/
theorem normalCayleySetEigenvalue_derangementClass4_steinbergTwist (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass4 F ε hω ℓ) ρ =
      -(((Fintype.card F : ℂ) - 1) / 2) * sigmaE2 F hε hω ℓ r := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_steinbergTwist,
    sum_indicator_derangementClass4 F hω hfactor _ (classFunction_isConj _), sigmaE2_def]
  have hsum : ∑ z ∈ eFinset F ε hω ℓ,
        ((TauCeti.GL2CharacterParam.steinbergTwist (E := Kq F ε) (muChar F hε r)).classFunction :
          GL (Fin 2) F → ℂ) (c4 ε z) =
      -∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    exact classFunction_steinbergTwist_c4 F hε r ((mem_eFinset_iff F ε hω ℓ z).mp hz).1
  rw [hsum]
  calc
    (Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 *
        (-∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ)))
        = -((Fintype.card F : ℂ)⁻¹ * (Fintype.card F : ℂ)) * (((Fintype.card F : ℂ) - 1) / 2 *
            ∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ)) := by ring
    _ = -(((Fintype.card F : ℂ) - 1) / 2) *
          ∑ z ∈ eFinset F ε hω ℓ, (muChar F hε r (TauCeti.Algebra.normUnits F z) : ℂ) := by
        rw [inv_mul_cancel₀ hq, neg_one_mul]
        ring

/-- Eigenvalue of `Cay(GL₂(q), C₁)` on a principal series `Ind(μ_r ⊗ μ_s)`: `σ_C(r + s)`. -/
theorem normalCayleySetEigenvalue_derangementClass1_principalSeries (F : Type) [Field F]
    [Fintype F] [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass1 F hε ℓ) ρ = sigmaC F hε ℓ (r + s) := by
  have hq1 : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_principalSeries, sum_indicator_derangementClass1, sigmaC_def]
  have hsum : ∑ x ∈ cFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
          s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c1 x) =
      ((Fintype.card F : ℂ) + 1) * ∑ x ∈ cFinset F hε ℓ, (muChar F hε (r + s) x : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ classFunction_principalSeries_c1 F hε r s hrs x
  rw [hsum, Nat.cast_add, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hq1, one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₂)` on a principal series `Ind(μ_r ⊗ μ_s)`:
`(q - 1) * σ_C(r + s)`. -/
theorem normalCayleySetEigenvalue_derangementClass2_principalSeries (F : Type) [Field F]
    [Fintype F] [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass2 F hε ℓ) ρ =
      ((Fintype.card F : ℂ) - 1) * sigmaC F hε ℓ (r + s) := by
  have hq1 : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_principalSeries,
    sum_indicator_derangementClass2 F hε ℓ _ (classFunction_isConj _), sigmaC_def]
  have hsum : ∑ x ∈ cFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
          s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c2 x) =
      ∑ x ∈ cFinset F hε ℓ, (muChar F hε (r + s) x : ℂ) :=
    Finset.sum_congr rfl fun x _ ↦ classFunction_principalSeries_c2 F hε r s hrs x
  rw [hsum, Nat.cast_add, Nat.cast_one]
  have hsq : ((Fintype.card F : ℂ) ^ 2 - 1) =
      ((Fintype.card F : ℂ) + 1) * ((Fintype.card F : ℂ) - 1) := by ring
  rw [hsq, ← mul_assoc, ← mul_assoc _ ((Fintype.card F : ℂ) + 1), inv_mul_cancel₀ hq1, one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₃)` on a principal series `Ind(μ_r ⊗ μ_s)`: `q * σ_D(r, s)`. -/
theorem normalCayleySetEigenvalue_derangementClass3_principalSeries (F : Type) [Field F]
    [Fintype F] [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) (ℓ : ℕ) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass3 F hε ℓ) ρ =
      (Fintype.card F : ℂ) * sigmaD F hε ℓ r s := by
  have hq1 : (Fintype.card F : ℂ) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card F)
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    TauCeti.GL2CharacterParam.degree_principalSeries,
    sum_indicator_derangementClass3 F hε ℓ _ (classFunction_isConj _)]
  have hsum : ∑ p ∈ dFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
          s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c3 p.1 p.2) =
      2 * sigmaD F hε ℓ r s := by
    have hcongr : ∑ p ∈ dFinset F hε ℓ,
          ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
            s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c3 p.1 p.2) =
        ∑ p ∈ dFinset F hε ℓ, ((muChar F hε r p.1 : ℂ) * (muChar F hε s p.2 : ℂ) +
          (muChar F hε r p.2 : ℂ) * (muChar F hε s p.1 : ℂ)) :=
      Finset.sum_congr rfl fun p hp ↦
        classFunction_principalSeries_c3 F hε r s hrs ((mem_dFinset_iff F hε ℓ p).mp hp).1
    rw [hcongr, Finset.sum_add_distrib, ← sigmaD_def]
    have hsym : ∑ p ∈ dFinset F hε ℓ, (muChar F hε r p.2 : ℂ) * (muChar F hε s p.1 : ℂ) =
        sigmaD F hε ℓ r s := by
      rw [sigmaD_symm]
      rw [sigmaD_def]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hsym, two_mul]
  rw [hsum, Nat.cast_add, Nat.cast_one]
  calc
    ((Fintype.card F : ℂ) + 1)⁻¹ *
        ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) + 1) / 2 * (2 * sigmaD F hε ℓ r s))
        = (((Fintype.card F : ℂ) + 1)⁻¹ * ((Fintype.card F : ℂ) + 1)) *
            ((Fintype.card F : ℂ) * sigmaD F hε ℓ r s) := by ring
    _ = (Fintype.card F : ℂ) * sigmaD F hε ℓ r s := by rw [inv_mul_cancel₀ hq1, one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₄)` on a principal series `Ind(μ_r ⊗ μ_s)`: `0`. -/
theorem normalCayleySetEigenvalue_derangementClass4_principalSeries (F : Type) [Field F]
    [Fintype F] [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r s : ℤ)
    (hrs : ¬ s(muChar F hε r, muChar F hε s).IsDiag)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass4 F ε hω ℓ) ρ = 0 := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    sum_indicator_derangementClass4 F hω hfactor _ (classFunction_isConj _)]
  have h0 : ∑ z ∈ eFinset F ε hω ℓ,
      ((TauCeti.GL2CharacterParam.principalSeries (E := Kq F ε)
        s(muChar F hε r, muChar F hε s) hrs).classFunction : GL (Fin 2) F → ℂ) (c4 ε z) = 0 :=
    Finset.sum_eq_zero fun z hz ↦
      classFunction_principalSeries_c4 F hε r s hrs ((mem_eFinset_iff F ε hω ℓ z).mp hz).1
  rw [h0, mul_zero, mul_zero]

/-- Eigenvalue of `Cay(GL₂(q), C₁)` on a cuspidal representation attached to `λ_r`: `σ_C(r)`. -/
theorem normalCayleySetEigenvalue_derangementClass1_cuspidal (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (ℓ : ℕ) (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass1 F hε ℓ) ρ = sigmaC F hε ℓ r := by
  have hq1 : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_cuspidal,
    sum_indicator_derangementClass1, sigmaC_def]
  have hsum : ∑ x ∈ cFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.cuspidal
          (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
            Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
          GL (Fin 2) F → ℂ) (c1 x) =
      ((Fintype.card F : ℂ) - 1) * ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [classFunction_cuspidal_c1 F hω r hr x, lambdaChar_unitsMap_eq_muChar hε hω hωε]
  rw [hsum, Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← mul_assoc, inv_mul_cancel₀ hq1,
    one_mul]

/-- Eigenvalue of `Cay(GL₂(q), C₂)` on a cuspidal representation attached to `λ_r`:
`-(q + 1) * σ_C(r)`. -/
theorem normalCayleySetEigenvalue_derangementClass2_cuspidal (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω)
    (hωε : ω ^ (Fintype.card F + 1) = Units.map (algebraMap F (Kq F ε) : F →* Kq F ε) ε)
    (ℓ : ℕ) (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass2 F hε ℓ) ρ =
      -((Fintype.card F : ℂ) + 1) * sigmaC F hε ℓ r := by
  have hq1 : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_cuspidal,
    sum_indicator_derangementClass2 F hε ℓ _ (classFunction_isConj _), sigmaC_def]
  have hsum : ∑ x ∈ cFinset F hε ℓ,
        ((TauCeti.GL2CharacterParam.cuspidal
          (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
            Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
          GL (Fin 2) F → ℂ) (c2 x) =
      -∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [classFunction_cuspidal_c2 F hω r hr x, lambdaChar_unitsMap_eq_muChar hε hω hωε]
  rw [hsum, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsq : (Fintype.card F : ℂ) ^ 2 - 1 =
      ((Fintype.card F : ℂ) - 1) * ((Fintype.card F : ℂ) + 1) := by ring
  rw [hsq]
  calc
    ((Fintype.card F : ℂ) - 1)⁻¹ *
        (((Fintype.card F : ℂ) - 1) * ((Fintype.card F : ℂ) + 1) *
          (-∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ)))
        = -(((Fintype.card F : ℂ) - 1)⁻¹ * ((Fintype.card F : ℂ) - 1)) *
            (((Fintype.card F : ℂ) + 1) * ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ)) := by ring
    _ = -((Fintype.card F : ℂ) + 1) * ∑ x ∈ cFinset F hε ℓ, (muChar F hε r x : ℂ) := by
        rw [inv_mul_cancel₀ hq1, neg_one_mul]
        ring

/-- Eigenvalue of `Cay(GL₂(q), C₃)` on a cuspidal representation attached to `λ_r`: `0`. -/
theorem normalCayleySetEigenvalue_derangementClass3_cuspidal (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    (hε : ∀ x : Fˣ, x ∈ Subgroup.zpowers ε) {ω : (Kq F ε)ˣ}
    (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) (ℓ : ℕ) (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass3 F hε ℓ) ρ = 0 := by
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar,
    sum_indicator_derangementClass3 F hε ℓ _ (classFunction_isConj _)]
  have h0 : ∑ p ∈ dFinset F hε ℓ,
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ) (c3 p.1 p.2) = 0 :=
    Finset.sum_eq_zero fun p hp ↦
      classFunction_cuspidal_c3 F hω r hr ((mem_dFinset_iff F hε ℓ p).mp hp).1
  rw [h0, mul_zero, mul_zero]

/-- Eigenvalue of `Cay(GL₂(q), C₄)` on a cuspidal representation attached to `λ_r`:
`-q * σ_E^{(1)}(r)`. -/
theorem normalCayleySetEigenvalue_derangementClass4_cuspidal (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {ε : Fˣ} [Fact (¬ IsSquare (ε : F))]
    {ω : (Kq F ε)ˣ} (hω : ∀ z : (Kq F ε)ˣ, z ∈ Subgroup.zpowers ω) {ℓ m : ℕ}
    (hfactor : Fintype.card F - 1 = ℓ * m) (r : ℤ)
    (hr : (lambdaChar F ε hω r).comp (powMonoidHom (Fintype.card F)) ≠ lambdaChar F ε hω r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character =
      ((TauCeti.GL2CharacterParam.cuspidal
        (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
          Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
        GL (Fin 2) F → ℂ)) :
    SimpleGraph.normalCayleySetEigenvalue (derangementClass4 F ε hω ℓ) ρ =
      -(Fintype.card F : ℂ) * sigmaE1 F ε hω ℓ r := by
  have hq1 : (Fintype.card F : ℂ) - 1 ≠ 0 := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [normalCayleySetEigenvalue_eq_div_degree ρ hchar, TauCeti.GL2CharacterParam.degree_cuspidal,
    sum_indicator_derangementClass4 F hω hfactor _ (classFunction_isConj _), sigmaE1_def]
  have hsum_pow : ∑ z ∈ eFinset F ε hω ℓ,
      (lambdaChar F ε hω r (z ^ Fintype.card F) : ℂ) = sigmaE1 F ε hω ℓ r := by
    rw [sigmaE1_def]
    refine Finset.sum_bij (fun z _ ↦ z ^ Fintype.card F)
      (fun z hz ↦ (pow_card_mem_eFinset_iff F hω hfactor z).mpr hz)
      (fun z₁ _ z₂ _ h ↦ by
        have hz₁ := congrArg (· ^ Fintype.card F) h
        have hinv : ∀ z : (Kq F ε)ˣ, (z ^ Fintype.card F) ^ Fintype.card F = z := fun z ↦
          Units.ext (by
            rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
            exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) (z : Kq F ε))
        simpa [hinv] using hz₁)
      (fun w hw ↦ ⟨w ^ Fintype.card F, (pow_card_mem_eFinset_iff F hω hfactor w).mpr hw, by
        exact Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
          exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) (w : Kq F ε))⟩)
      fun _ _ ↦ rfl
  have hsum : ∑ z ∈ eFinset F ε hω ℓ,
        ((TauCeti.GL2CharacterParam.cuspidal
          (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
            Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
          GL (Fin 2) F → ℂ) (c4 ε z) =
      -(2 * sigmaE1 F ε hω ℓ r) := by
    have hcongr : ∑ z ∈ eFinset F ε hω ℓ,
          ((TauCeti.GL2CharacterParam.cuspidal
            (⟦⟨lambdaChar F ε hω r, hr⟩⟧ :
              Quotient (TauCeti.gl2CuspidalSetoid F (Kq F ε)))).classFunction :
            GL (Fin 2) F → ℂ) (c4 ε z) =
        ∑ z ∈ eFinset F ε hω ℓ,
          (-(lambdaChar F ε hω r z : ℂ) + -(lambdaChar F ε hω r (z ^ Fintype.card F) : ℂ)) :=
      Finset.sum_congr rfl fun z hz ↦ by
        rw [classFunction_cuspidal_c4 F hω r hr ((mem_eFinset_iff F ε hω ℓ z).mp hz).1,
          sub_eq_add_neg]
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hsum_pow,
      ← sigmaE1_def]
    ring
  rw [hsum, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  calc
    ((Fintype.card F : ℂ) - 1)⁻¹ *
        ((Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) / 2 * -(2 * sigmaE1 F ε hω ℓ r))
        = -(((Fintype.card F : ℂ) - 1)⁻¹ * ((Fintype.card F : ℂ) - 1)) *
            ((Fintype.card F : ℂ) * sigmaE1 F ε hω ℓ r) := by ring
    _ = -(Fintype.card F : ℂ) * sigmaE1 F ε hω ℓ r := by
        rw [inv_mul_cancel₀ hq1, neg_one_mul]
        ring

end CayleyClassEigenvalues

end Papers.arxiv_2604_01953
