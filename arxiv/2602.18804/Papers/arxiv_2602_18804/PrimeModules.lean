module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sholastica Luambano, David Ssevviiri,
   "Locally prime modules", arXiv:2602.18804, https://arxiv.org/abs/2602.18804v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sholastica Luambano and David Ssevviiri, "Locally prime modules", arXiv:2602.18804 (v1),
https://arxiv.org/abs/2602.18804v1. Original paper copyright (c) 2026 Sholastica Luambano and David
Ssevviiri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Field
public import Papers.arxiv_2602_18804.Defs

/-!
# Properties of `I`-Prime and `(I, J)`-Prime Modules, Implication Chart, and Counterexamples

Formalizes Section 2 of Sholastica Luambano and David Ssevviiri, *Locally prime modules*
(`arXiv:2602.18804v1`), developing equivalent torsion and hom-functorial characterizations of
`I`-prime and `(I, J)`-prime modules, canonical examples (annihilators, quotient modules, simple
modules, modules over simple rings, `I`-torsionfree modules), all twelve implication arrows
between globally prime, weakly prime, locally prime, and reduced/semiprime modules, submodules,
and colon ideals, submodule permanence, and concrete separating counterexamples over `k[X]` and
`ZMod 6`.

## Main declarations

- `Papers.arxiv_2602_18804.isIdealPrime_tfae`,
  `Papers.arxiv_2602_18804.isIdealPrime_iff_forall_submodule_smul_eq_bot`,
  `Papers.arxiv_2602_18804.isIdealPrime_iff_torsionBySet_eq_bot_or_top`,
  `Papers.arxiv_2602_18804.isIdealPrime_iff_homQuotient_subsingleton_or_equiv`,
  `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_torsionBySet_eq_bot_or_top`:
  four-way `List.TFAE` and pairwise equivalences for `IsIdealPrime I M`, together with the global
  colon-triviality characterization of `IsPrimeModule R M`.
- `Papers.arxiv_2602_18804.IsIdealPrime.torsionBySet_eq_top_of_ne_bot`,
  `Papers.arxiv_2602_18804.IsIdealPrime.smul_top_eq_bot_of_torsionBySet_ne_bot`,
  `Papers.arxiv_2602_18804.IsIdealPrime.powerTorsion_eq_top_of_torsionBySet_ne_bot`:
  nontrivial `(0 :_M I)` forces `I`-annihilation and `I`-torsion on an `I`-prime module.
- `Papers.arxiv_2602_18804.IsIdealPrime.instBot`,
  `Papers.arxiv_2602_18804.IsIdealPrime.instTop`,
  `Papers.arxiv_2602_18804.IsIdealPrime.instAnnihilator`,
  `Papers.arxiv_2602_18804.IsIdealPrime.instBotColonUniv`,
  `Papers.arxiv_2602_18804.IsIdealPrime.instQuotientIdeal`,
  `Papers.arxiv_2602_18804.IsIdealPrime.instQuotientColonUniv`,
  `Papers.arxiv_2602_18804.isIdealPrimeSubmodule_colon_univ`,
  `Papers.arxiv_2602_18804.IsPrimeModule.of_isSimpleModule`,
  `Papers.arxiv_2602_18804.IsPrimeModule.of_isSimpleRing`,
  `Papers.arxiv_2602_18804.IsIdealPrime.of_powerTorsion_eq_bot`:
  universal and structural families of `I`-prime and globally prime modules.
- `Papers.arxiv_2602_18804.isIdealPairPrime_tfae`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_iff_torsionBySet_mul_eq_or`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_iff_homQuotient_mul_equiv_or`:
  three-way `List.TFAE` and pairwise equivalences for `IsIdealPairPrime I J M`.
- `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealPairPrimeLeft`,
  `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealPairPrimeRight`,
  `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealReduced`,
  `Papers.arxiv_2602_18804.IsPrimeSubmodule.isWeaklyPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isPrimeSubmodule_colon_univ`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isPrime_colon_univ`,
  `Papers.arxiv_2602_18804.IsPrimeSubmodule.isIdealPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isIdealPairPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsPrimeSubmodule.isIdealPairPrimeIdeal_of_ideal`,
  `Papers.arxiv_2602_18804.isIdealPairPrimeIdeal_of_isPrime`,
  `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealPairPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsIdealPairPrimeSubmodule.isIdealPairPrimeIdeal_colon_univ`,
  `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealReduced_quotient`,
  `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealSemiprimeSubmodule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isReducedModule_quotient`,
  `Papers.arxiv_2602_18804.IsPrimeSubmodule.isRadical_colon_univ`,
  `Papers.arxiv_2602_18804.isRadical_colon_univ_of_isReducedModule_quotient`,
  `Papers.arxiv_2602_18804.isIdealSemiprimeIdeal_of_isRadical`,
  `Papers.arxiv_2602_18804.isIdealSemiprimeIdeal_colon_univ_of_isIdealReduced_quotient`:
  module-level instances and all twelve implication arrows for submodules and colon ideals.
- `Papers.arxiv_2602_18804.IsIdealPrime.of_injective`,
  `Papers.arxiv_2602_18804.IsIdealPrime.submodule`,
  `Papers.arxiv_2602_18804.IsPrimeModule.submodule`,
  `Papers.arxiv_2602_18804.IsIdealPairPrime.of_injective`,
  `Papers.arxiv_2602_18804.IsIdealPairPrime.submodule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.submodule`:
  closure of `I`-prime, `(I, J)`-prime, prime, and weakly prime modules under injective linear
  maps and submodules.
- `Papers.arxiv_2602_18804.isIdealPrime_span_X_sq_quotient_X_sq`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_span_X_sq_span_X_quotient_X_sq`,
  `Papers.arxiv_2602_18804.not_isIdealPrime_span_X_quotient_X_sq`,
  `Papers.arxiv_2602_18804.not_isPrimeModule_quotient_X_sq`,
  `Papers.arxiv_2602_18804.not_isWeaklyPrimeModule_quotient_X_sq`,
  `Papers.arxiv_2602_18804.not_isIdealReduced_span_X_quotient_X_sq`,
  `Papers.arxiv_2602_18804.torsionBySet_span_three_zmod_six_eq_span_two`,
  `Papers.arxiv_2602_18804.not_isIdealPrime_span_three_zmod_six`:
  separating counterexamples over `Polynomial k` and `ZMod 6`.

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`, Section 2, lines 236–448):
  - Proposition 2.1 (lines 242–254):
    `Papers.arxiv_2602_18804.isIdealPrime_tfae`,
    `Papers.arxiv_2602_18804.isIdealPrime_iff_forall_submodule_smul_eq_bot`,
    `Papers.arxiv_2602_18804.isIdealPrime_iff_torsionBySet_eq_bot_or_top`,
    `Papers.arxiv_2602_18804.isIdealPrime_iff_homQuotient_subsingleton_or_equiv`,
    `Papers.arxiv_2602_18804.torsionBySet_eq_bot_or_top_iff_homQuotient_subsingleton_or_equiv`.
  - Corollary 2.1 (lines 270–271):
    `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_torsionBySet_eq_bot_or_top`.
  - Equation (2) (lines 278–280): `Ideal.powerTorsion`
    (`PaperLib.RingTheory.Depth.LocalCohomology`).
  - Corollary 2.2 (lines 287–289):
    `Papers.arxiv_2602_18804.IsIdealPrime.torsionBySet_eq_top_of_ne_bot`,
    `Papers.arxiv_2602_18804.IsIdealPrime.smul_top_eq_bot_of_torsionBySet_ne_bot`,
    `Papers.arxiv_2602_18804.IsIdealPrime.powerTorsion_eq_top_of_torsionBySet_ne_bot`.
  - Example 2.1 (lines 297–299): `Papers.arxiv_2602_18804.IsIdealPrime.instBot`,
    `Papers.arxiv_2602_18804.IsIdealPrime.instTop`.
  - Proposition 2.2 (lines 303–309) & Corollary 2.3 (lines 312–319):
    `Papers.arxiv_2602_18804.IsIdealPrime.instAnnihilator`,
    `Papers.arxiv_2602_18804.IsIdealPrime.instBotColonUniv`,
    `Papers.arxiv_2602_18804.IsIdealPrime.instQuotientIdeal`,
    `Papers.arxiv_2602_18804.IsIdealPrime.instQuotientColonUniv`,
    `Papers.arxiv_2602_18804.isIdealPrimeSubmodule_colon_univ`.
  - Examples 2.2 & 2.3 (lines 320–327):
    `Papers.arxiv_2602_18804.IsPrimeModule.of_isSimpleModule`,
    `Papers.arxiv_2602_18804.IsPrimeModule.of_isSimpleRing`,
    `Papers.arxiv_2602_18804.IsIdealPrime.of_powerTorsion_eq_bot`.
  - Proposition 2.3 (lines 330–339): `Module.isIdealReduced_tfae`
    (`PaperLib.RingTheory.AdicCompletion.ReducedModule`).
  - Proposition 2.4 (lines 346–355):
    `Papers.arxiv_2602_18804.isIdealPairPrime_tfae`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_iff_torsionBySet_mul_eq_or`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_iff_homQuotient_mul_equiv_or`,
    `Papers.arxiv_2602_18804.torsionBySet_mul_eq_or_iff_homQuotient_mul_equiv_or`.
  - Proposition 2.5 & Chart 1 (lines 373–424):
    `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealPairPrimeLeft`,
    `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealPairPrimeRight`,
    `Papers.arxiv_2602_18804.IsIdealPrime.toIsIdealReduced`,
    `Papers.arxiv_2602_18804.IsPrimeSubmodule.isWeaklyPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isPrimeSubmodule_colon_univ`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isPrime_colon_univ`,
    `Papers.arxiv_2602_18804.IsPrimeSubmodule.isIdealPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isIdealPairPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsPrimeSubmodule.isIdealPairPrimeIdeal_of_ideal`,
    `Papers.arxiv_2602_18804.isIdealPairPrimeIdeal_of_isPrime`,
    `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealPairPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsIdealPairPrimeSubmodule.isIdealPairPrimeIdeal_colon_univ`,
    `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealReduced_quotient`,
    `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule.isIdealSemiprimeSubmodule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule.isReducedModule_quotient`,
    `Papers.arxiv_2602_18804.IsPrimeSubmodule.isRadical_colon_univ`,
    `Ideal.IsPrime.isRadical`,
    `Papers.arxiv_2602_18804.isRadical_colon_univ_of_isReducedModule_quotient`,
    `Module.IsReducedModule.instIsIdealReduced`,
    `Papers.arxiv_2602_18804.isIdealSemiprimeIdeal_of_isRadical`,
    `Papers.arxiv_2602_18804.isIdealSemiprimeIdeal_colon_univ_of_isIdealReduced_quotient`.
  - Proposition 2.6 (lines 429–434):
    `Papers.arxiv_2602_18804.IsIdealPrime.of_injective`,
    `Papers.arxiv_2602_18804.IsIdealPrime.submodule`,
    `Papers.arxiv_2602_18804.IsPrimeModule.submodule`,
    `Papers.arxiv_2602_18804.IsIdealPairPrime.of_injective`,
    `Papers.arxiv_2602_18804.IsIdealPairPrime.submodule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeModule.submodule`.
  - Example 2.4 (lines 441–442):
    `Papers.arxiv_2602_18804.isIdealPrime_span_X_sq_quotient_X_sq`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_span_X_sq_span_X_quotient_X_sq`,
    `Papers.arxiv_2602_18804.not_isIdealPrime_span_X_quotient_X_sq`,
    `Papers.arxiv_2602_18804.not_isPrimeModule_quotient_X_sq`,
    `Papers.arxiv_2602_18804.not_isWeaklyPrimeModule_quotient_X_sq`,
    `Papers.arxiv_2602_18804.not_isIdealReduced_span_X_quotient_X_sq`.
  - Example 2.5 (lines 444–446): `Module.isIdealReduced_span_three_zmod_six`,
    `Papers.arxiv_2602_18804.torsionBySet_span_three_zmod_six_eq_span_two`,
    `Papers.arxiv_2602_18804.not_isIdealPrime_span_three_zmod_six`.

## Formalization Notes

None in Section 2 (in Chart 1, the standard properness condition `P ≠ ⊤` needed for
the colon ideal `(P :_R M)` to satisfy `Ideal.IsPrime` is provided alongside the unconditional
`IsPrimeSubmodule (P.colon Set.univ)` formulation).
-/

public section

namespace Papers.arxiv_2602_18804

/-! ### 1. Auxiliary lemmas on scalar annihilation of quotient-hom spaces and submodule unions -/

section Aux

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Scalar action of `a : R` on a quotient class `Ideal.Quotient.mk I r`. -/
private lemma smul_quotient_mk (I : Ideal R) (a r : R) :
    a • Ideal.Quotient.mk I r = Ideal.Quotient.mk I (a * r) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

/-- Every element `a ∈ I` annihilates every `R`-linear map `f : (R ⧸ I) →ₗ[R] M`. -/
private lemma smul_homQuotient_eq_zero {I : Ideal R} {a : R} (ha : a ∈ I)
    (f : (R ⧸ I) →ₗ[R] M) : a • f = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.smul_apply, LinearMap.zero_apply, ← map_smul, smul_quotient_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right r ha), map_zero]

/-- `I • (⊤ : Submodule R M) = ⊥` holds if and only if `Submodule.torsionBySet R M I = ⊤`. -/
private lemma ideal_smul_top_eq_bot_iff_torsionBySet_eq_top {I : Ideal R} :
    I • (⊤ : Submodule R M) = ⊥ ↔ Submodule.torsionBySet R M I = ⊤ := by
  rw [ideal_smul_top_eq_bot_iff, eq_top_iff]
  refine ⟨fun h m _ ↦ (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦ h a ha m,
    fun h a ha m ↦ (Submodule.mem_torsionBySet_iff _ _).mp (h Submodule.mem_top) ⟨a, ha⟩⟩

/-- Convenience membership unfolding for `Submodule.torsionBySet R M I` with an ideal `I`. -/
private lemma mem_torsionBySet_ideal_iff {I : Ideal R} {m : M} :
    m ∈ Submodule.torsionBySet R M I ↔ ∀ a ∈ I, a • m = 0 := by
  rw [Submodule.mem_torsionBySet_iff]
  exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h ⟨a, ha⟩ ↦ h a ha⟩

/-- An `R`-submodule contained in the set-theoretic union of two `R`-submodules is contained in
one of them. -/
private lemma submodule_le_or_le_of_le_union {K L₁ L₂ : Submodule R M}
    (h : ∀ x ∈ K, x ∈ L₁ ∨ x ∈ L₂) : K ≤ L₁ ∨ K ≤ L₂ := by
  by_contra! hnot
  obtain ⟨hnot₁, hnot₂⟩ := hnot
  rw [IsConcreteLE.not_le_iff_exists] at hnot₁ hnot₂
  obtain ⟨x, hxK, hx₁⟩ := hnot₁
  obtain ⟨y, hyK, hy₂⟩ := hnot₂
  have hx₂ : x ∈ L₂ := (h x hxK).resolve_left hx₁
  have hy₁ : y ∈ L₁ := (h y hyK).resolve_right hy₂
  rcases h (x + y) (K.add_mem hxK hyK) with hxy₁ | hxy₂
  · exact hx₁ (by simpa only [add_sub_cancel_right] using L₁.sub_mem hxy₁ hy₁)
  · exact hy₂ (by simpa only [add_sub_cancel_left] using L₂.sub_mem hxy₂ hx₂)

end Aux

/-! ### 2. Equivalent characterizations of `I`-prime modules and corollaries -/

section IdealPrimeCharacterizations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is `I`-prime if and only if for every submodule `N` of `M`, `I • N = ⊥`
implies `N = ⊥` or `I • (⊤ : Submodule R M) = ⊥`. -/
theorem isIdealPrime_iff_forall_submodule_smul_eq_bot {I : Ideal R} :
    IsIdealPrime I M ↔
      ∀ N : Submodule R M, I • N = ⊥ → N = ⊥ ∨ I • (⊤ : Submodule R M) = ⊥ := by
  rw [isIdealPrime_iff]
  constructor
  · intro h N hIN
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · obtain ⟨m, hmN, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      have hm : ∀ a ∈ I, a • m = 0 := fun a ha ↦ ideal_smul_eq_bot_iff.mp hIN a ha m hmN
      exact Or.inr ((h hm).resolve_left hm0)
  · intro h m hm
    rcases h (Submodule.span R {m}) (ideal_smul_span_singleton_eq_bot_iff.mpr hm) with hbot | htop
    · left
      have hmem : m ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_span_singleton_self m
      rwa [Submodule.mem_bot] at hmem
    · exact Or.inr htop

/-- An `R`-module `M` is `I`-prime if and only if the `I`-annihilator submodule
`Submodule.torsionBySet R M I` is trivial (`⊥` or `⊤`). -/
theorem isIdealPrime_iff_torsionBySet_eq_bot_or_top {I : Ideal R} :
    IsIdealPrime I M ↔
      Submodule.torsionBySet R M I = ⊥ ∨ Submodule.torsionBySet R M I = ⊤ := by
  rw [isIdealPrime_iff_forall_submodule_smul_eq_bot]
  constructor
  · intro h
    have hsmul : I • Submodule.torsionBySet R M I = ⊥ :=
      ideal_smul_eq_bot_iff.mpr fun a ha m hm ↦ mem_torsionBySet_ideal_iff.mp hm a ha
    exact (h _ hsmul).imp id ideal_smul_top_eq_bot_iff_torsionBySet_eq_top.mp
  · intro h N hIN
    have hle : N ≤ Submodule.torsionBySet R M I := fun m hmN ↦
      mem_torsionBySet_ideal_iff.mpr fun a ha ↦ ideal_smul_eq_bot_iff.mp hIN a ha m hmN
    rcases h with hbot | htop
    · exact Or.inl (le_bot_iff.mp (hle.trans hbot.le))
    · exact Or.inr (ideal_smul_top_eq_bot_iff_torsionBySet_eq_top.mpr htop)

/-- An `R`-module `M` is `I`-prime if and only if `((R ⧸ I) →ₗ[R] M)` is either subsingleton or
`R`-linearly isomorphic to `M`. -/
theorem isIdealPrime_iff_homQuotient_subsingleton_or_equiv {I : Ideal R} :
    IsIdealPrime I M ↔
      Subsingleton ((R ⧸ I) →ₗ[R] M) ∨ Nonempty (((R ⧸ I) →ₗ[R] M) ≃ₗ[R] M) := by
  rw [isIdealPrime_iff_torsionBySet_eq_bot_or_top]
  constructor
  · rintro (hbot | htop)
    · left
      rw [(I.quotientLinearMapEquivTorsionBySet M).toEquiv.subsingleton_congr, hbot]
      infer_instance
    · right
      exact ⟨I.quotientLinearMapEquivTorsionBySet M ≪≫ₗ
        LinearEquiv.ofTop (Submodule.torsionBySet R M I) htop⟩
  · intro h
    cases h with
    | inl hsub =>
      left
      have hsub' : Subsingleton (Submodule.torsionBySet R M I) :=
        (I.quotientLinearMapEquivTorsionBySet M).toEquiv.subsingleton_congr.mp hsub
      exact Submodule.subsingleton_iff_eq_bot.mp hsub'
    | inr he =>
      refine he.elim fun e ↦ Or.inr ?_
      rw [← ideal_smul_top_eq_bot_iff_torsionBySet_eq_top, ideal_smul_top_eq_bot_iff]
      intro a ha m
      obtain ⟨f, rfl⟩ := e.surjective m
      rw [← map_smul, smul_homQuotient_eq_zero ha f, map_zero]

/-- Triviality of `Submodule.torsionBySet R M I` is equivalent to `((R ⧸ I) →ₗ[R] M)` being either
subsingleton or `R`-linearly isomorphic to `M`. -/
theorem torsionBySet_eq_bot_or_top_iff_homQuotient_subsingleton_or_equiv {I : Ideal R} :
    (Submodule.torsionBySet R M I = ⊥ ∨ Submodule.torsionBySet R M I = ⊤) ↔
      (Subsingleton ((R ⧸ I) →ₗ[R] M) ∨ Nonempty (((R ⧸ I) →ₗ[R] M) ≃ₗ[R] M)) :=
  isIdealPrime_iff_torsionBySet_eq_bot_or_top.symm.trans
    isIdealPrime_iff_homQuotient_subsingleton_or_equiv

variable (M) in
/-- Four-way characterization of `I`-prime modules over a commutative ring `R`. -/
theorem isIdealPrime_tfae (I : Ideal R) :
    List.TFAE
      [ IsIdealPrime I M,
        ∀ N : Submodule R M, I • N = ⊥ → N = ⊥ ∨ I • (⊤ : Submodule R M) = ⊥,
        Submodule.torsionBySet R M I = ⊥ ∨ Submodule.torsionBySet R M I = ⊤,
        Subsingleton ((R ⧸ I) →ₗ[R] M) ∨ Nonempty (((R ⧸ I) →ₗ[R] M) ≃ₗ[R] M) ] := by
  tfae_have 1 ↔ 2 := isIdealPrime_iff_forall_submodule_smul_eq_bot
  tfae_have 1 ↔ 3 := isIdealPrime_iff_torsionBySet_eq_bot_or_top
  tfae_have 1 ↔ 4 := isIdealPrime_iff_homQuotient_subsingleton_or_equiv
  tfae_finish

/-- An `R`-module `M` is globally prime if and only if `Submodule.torsionBySet R M I` is trivial
(`⊥` or `⊤`) for every ideal `I` of `R`. -/
theorem isPrimeModule_iff_forall_torsionBySet_eq_bot_or_top :
    IsPrimeModule R M ↔
      ∀ I : Ideal R, Submodule.torsionBySet R M I = ⊥ ∨ Submodule.torsionBySet R M I = ⊤ := by
  rw [isPrimeModule_iff_forall_isIdealPrime]
  exact forall_congr' fun _ ↦ isIdealPrime_iff_torsionBySet_eq_bot_or_top

/-- If `M` is `I`-prime and `Submodule.torsionBySet R M I ≠ ⊥`, then
`Submodule.torsionBySet R M I = ⊤`. -/
theorem IsIdealPrime.torsionBySet_eq_top_of_ne_bot {I : Ideal R} [IsIdealPrime I M]
    (h : Submodule.torsionBySet R M I ≠ ⊥) : Submodule.torsionBySet R M I = ⊤ :=
  (isIdealPrime_iff_torsionBySet_eq_bot_or_top.mp ‹_›).resolve_left h

/-- If `M` is `I`-prime and `Submodule.torsionBySet R M I ≠ ⊥`, then
`I • (⊤ : Submodule R M) = ⊥`. -/
theorem IsIdealPrime.smul_top_eq_bot_of_torsionBySet_ne_bot {I : Ideal R} [IsIdealPrime I M]
    (h : Submodule.torsionBySet R M I ≠ ⊥) : I • (⊤ : Submodule R M) = ⊥ :=
  ideal_smul_top_eq_bot_iff_torsionBySet_eq_top.mpr (IsIdealPrime.torsionBySet_eq_top_of_ne_bot h)

/-- If `M` is `I`-prime and `Submodule.torsionBySet R M I ≠ ⊥`, then `M` is `I`-torsion
(`I.powerTorsion M = ⊤`). -/
theorem IsIdealPrime.powerTorsion_eq_top_of_torsionBySet_ne_bot {I : Ideal R} [IsIdealPrime I M]
    (h : Submodule.torsionBySet R M I ≠ ⊥) : I.powerTorsion M = ⊤ :=
  top_unique ((IsIdealPrime.torsionBySet_eq_top_of_ne_bot h).symm.le.trans
    (I.torsionBySet_le_powerTorsion M))

/-! ### 3. Universal examples: `(0)`-prime, `R`-prime, annihilators, quotients, simple modules -/

/-- Every `R`-module is `(⊥ : Ideal R)`-prime. -/
instance IsIdealPrime.instBot : IsIdealPrime (⊥ : Ideal R) M :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot (Submodule.bot_smul _)).1

/-- Every `R`-module is `(⊤ : Ideal R)`-prime. -/
instance IsIdealPrime.instTop : IsIdealPrime (⊤ : Ideal R) M where
  eq_zero_or_smul_top_eq_bot _ hm :=
    Or.inl (by simpa only [one_smul] using hm 1 Submodule.mem_top)

/-- Every `R`-module `M` is `Module.annihilator R M`-prime. -/
instance IsIdealPrime.instAnnihilator : IsIdealPrime (Module.annihilator R M) M :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (ideal_smul_top_eq_bot_iff.mpr fun _ ha m ↦ Module.mem_annihilator.mp ha m)).1

/-- Every `R`-module `M` is `((⊥ : Submodule R M).colon Set.univ)`-prime. -/
instance IsIdealPrime.instBotColonUniv : IsIdealPrime ((⊥ : Submodule R M).colon Set.univ) M :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (ideal_smul_top_eq_bot_iff.mpr fun _ ha m ↦
      (Submodule.mem_bot R).mp (Submodule.mem_colon_univ_iff.mp ha m))).1

/-- For any ideal `I` of `R`, the quotient `R`-module `R ⧸ I` is `I`-prime. -/
instance IsIdealPrime.instQuotientIdeal (I : Ideal R) : IsIdealPrime I (R ⧸ I) :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (ideal_smul_top_eq_bot_iff.mpr fun a ha q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [smul_quotient_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right r ha)).1

/-- For any submodule `P` of an `R`-module `M`, the quotient module `M ⧸ P` is
`(P.colon Set.univ)`-prime. -/
instance IsIdealPrime.instQuotientColonUniv (P : Submodule R M) :
    IsIdealPrime (P.colon Set.univ) (M ⧸ P) :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (ideal_smul_top_eq_bot_iff.mpr fun a ha q ↦ by
      obtain ⟨m, rfl⟩ := P.mkQ_surjective q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_colon_univ_iff.mp ha m)).1

/-- Every submodule `P` of an `R`-module `M` is a `(P.colon Set.univ)`-prime submodule of `M`. -/
theorem isIdealPrimeSubmodule_colon_univ (P : Submodule R M) :
    IsIdealPrimeSubmodule (P.colon Set.univ) P := by
  rw [isIdealPrimeSubmodule_iff]
  infer_instance

/-- Every simple `R`-module is a prime `R`-module. -/
theorem IsPrimeModule.of_isSimpleModule [IsSimpleModule R M] : IsPrimeModule R M :=
  isPrimeModule_iff_forall_torsionBySet_eq_bot_or_top.mpr fun I ↦
    eq_bot_or_eq_top (Submodule.torsionBySet R M I)

/-- Every module over a simple commutative ring is a prime module. -/
theorem IsPrimeModule.of_isSimpleRing [IsSimpleRing R] : IsPrimeModule R M := by
  let _ : Field R := ((isSimpleRing_iff_isField R).mp ‹_›).toField
  rw [isPrimeModule_iff_forall_isIdealPrime]
  intro I
  rcases eq_bot_or_eq_top I with rfl | rfl <;> infer_instance

/-- Every `I`-torsionfree `R`-module (`I.powerTorsion M = ⊥`) is `I`-prime. -/
theorem IsIdealPrime.of_powerTorsion_eq_bot {I : Ideal R} (h : I.powerTorsion M = ⊥) :
    IsIdealPrime I M :=
  isIdealPrime_iff_torsionBySet_eq_bot_or_top.mpr <|
    Or.inl (le_bot_iff.mp ((I.torsionBySet_le_powerTorsion M).trans h.le))

end IdealPrimeCharacterizations

/-! ### 4. Equivalent characterizations of `(I, J)`-prime modules -/

section IdealPairPrimeCharacterizations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is `(I, J)`-prime if and only if `(0 :_M (I * J))` equals either `(0 :_M I)`
or `(0 :_M J)`. -/
theorem isIdealPairPrime_iff_torsionBySet_mul_eq_or {I J : Ideal R} :
    IsIdealPairPrime I J M ↔
      Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M I ∨
        Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M J := by
  rw [isIdealPairPrime_iff]
  constructor
  · intro h
    have hunion : ∀ m ∈ Submodule.torsionBySet R M ↑(I * J),
        m ∈ Submodule.torsionBySet R M I ∨ m ∈ Submodule.torsionBySet R M J := fun m hm ↦ by
      simp only [mem_torsionBySet_ideal_iff] at hm ⊢
      exact h hm
    rcases submodule_le_or_le_of_le_union hunion with hI | hJ
    · exact Or.inl (le_antisymm hI
        (Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.mul_le_left : I * J ≤ I)))
    · exact Or.inr (le_antisymm hJ
        (Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.mul_le_right : I * J ≤ J)))
  · rintro (hI | hJ) m hm
    · left
      have hmem : m ∈ Submodule.torsionBySet R M ↑(I * J) := mem_torsionBySet_ideal_iff.mpr hm
      exact mem_torsionBySet_ideal_iff.mp (hI ▸ hmem)
    · right
      have hmem : m ∈ Submodule.torsionBySet R M ↑(I * J) := mem_torsionBySet_ideal_iff.mpr hm
      exact mem_torsionBySet_ideal_iff.mp (hJ ▸ hmem)

/-- Auxiliary lemma: if `(R ⧸ (I * J)) →ₗ[R] M` is `R`-linearly isomorphic to `(R ⧸ K) →ₗ[R] M`
with `I * J ≤ K`, then `Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M K`. -/
private lemma torsionBySet_mul_eq_of_homQuotient_equiv {I J K : Ideal R} (hKJ : I * J ≤ K)
    (e : ((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ K) →ₗ[R] M)) :
    Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M K := by
  refine le_antisymm ?_ (Submodule.torsionBySet_le_torsionBySet_of_subset hKJ)
  intro m hm
  rw [mem_torsionBySet_ideal_iff]
  intro a ha
  let e' : Submodule.torsionBySet R M ↑(I * J) ≃ₗ[R] ((R ⧸ K) →ₗ[R] M) :=
    ((I * J).quotientLinearMapEquivTorsionBySet M).symm ≪≫ₗ e
  have hzero : a • (⟨m, hm⟩ : Submodule.torsionBySet R M ↑(I * J)) = 0 :=
    e'.injective (by rw [map_smul, map_zero, smul_homQuotient_eq_zero ha])
  exact congrArg Subtype.val hzero

/-- An `R`-module `M` is `(I, J)`-prime if and only if `(R ⧸ (I * J)) →ₗ[R] M` is `R`-linearly
isomorphic to `(R ⧸ I) →ₗ[R] M` or to `(R ⧸ J) →ₗ[R] M`. -/
theorem isIdealPairPrime_iff_homQuotient_mul_equiv_or {I J : Ideal R} :
    IsIdealPairPrime I J M ↔
      Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)) ∨
        Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ J) →ₗ[R] M)) := by
  rw [isIdealPairPrime_iff_torsionBySet_mul_eq_or]
  constructor
  · rintro (hI | hJ)
    · exact Or.inl ⟨(I * J).quotientLinearMapEquivTorsionBySet M ≪≫ₗ
        LinearEquiv.ofEq _ _ hI ≪≫ₗ (I.quotientLinearMapEquivTorsionBySet M).symm⟩
    · exact Or.inr ⟨(I * J).quotientLinearMapEquivTorsionBySet M ≪≫ₗ
        LinearEquiv.ofEq _ _ hJ ≪≫ₗ (J.quotientLinearMapEquivTorsionBySet M).symm⟩
  · intro h
    cases h with
    | inl hI =>
      exact hI.elim fun eI ↦
        Or.inl (torsionBySet_mul_eq_of_homQuotient_equiv (Ideal.mul_le_left : I * J ≤ I) eI)
    | inr hJ =>
      exact hJ.elim fun eJ ↦
        Or.inr (torsionBySet_mul_eq_of_homQuotient_equiv (Ideal.mul_le_right : I * J ≤ J) eJ)

/-- `(0 :_M (I * J))` equals `(0 :_M I)` or `(0 :_M J)` if and only if `(R ⧸ (I * J)) →ₗ[R] M` is
`R`-linearly isomorphic to `(R ⧸ I) →ₗ[R] M` or to `(R ⧸ J) →ₗ[R] M`. -/
theorem torsionBySet_mul_eq_or_iff_homQuotient_mul_equiv_or {I J : Ideal R} :
    (Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M I ∨
        Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M J) ↔
      (Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)) ∨
        Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ J) →ₗ[R] M))) :=
  isIdealPairPrime_iff_torsionBySet_mul_eq_or.symm.trans
    isIdealPairPrime_iff_homQuotient_mul_equiv_or

variable (M) in
/-- Three-way characterization of `(I, J)`-prime modules over a commutative ring `R`. -/
theorem isIdealPairPrime_tfae (I J : Ideal R) :
    List.TFAE
      [ IsIdealPairPrime I J M,
        Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M I ∨
          Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M J,
        Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ I) →ₗ[R] M)) ∨
          Nonempty (((R ⧸ (I * J)) →ₗ[R] M) ≃ₗ[R] ((R ⧸ J) →ₗ[R] M)) ] := by
  tfae_have 1 ↔ 2 := isIdealPairPrime_iff_torsionBySet_mul_eq_or
  tfae_have 1 ↔ 3 := isIdealPairPrime_iff_homQuotient_mul_equiv_or
  tfae_finish

end IdealPairPrimeCharacterizations

/-! ### 5. Module-level and submodule/colon-ideal implication hierarchy -/

section ImplicationChart

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every `I`-prime `R`-module is `(I, J)`-prime for any ideal `J` of `R`. -/
instance IsIdealPrime.toIsIdealPairPrimeLeft {I : Ideal R} (J : Ideal R) [IsIdealPrime I M] :
    IsIdealPairPrime I J M where
  smul_eq_zero_or_smul_eq_zero m hIJ := by
    have hsmul : I • (J • Submodule.span R {m}) = ⊥ := by
      rw [← mul_smul, ideal_smul_span_singleton_eq_bot_iff]
      exact hIJ
    rcases (isIdealPrime_iff_forall_submodule_smul_eq_bot.mp ‹_›) _ hsmul with hJ | hI
    · exact Or.inr (ideal_smul_span_singleton_eq_bot_iff.mp hJ)
    · exact Or.inl fun a ha ↦ ideal_smul_top_eq_bot_iff.mp hI a ha m

/-- Symmetrically, every `J`-prime `R`-module is `(I, J)`-prime for any ideal `I` of `R`. -/
instance IsIdealPrime.toIsIdealPairPrimeRight (I : Ideal R) {J : Ideal R} [IsIdealPrime J M] :
    IsIdealPairPrime I J M where
  smul_eq_zero_or_smul_eq_zero m hIJ := by
    rw [mul_comm] at hIJ
    exact (IsIdealPairPrime.smul_eq_zero_or_smul_eq_zero (I := J) (J := I) hIJ).symm

/-- Every `I`-prime `R`-module is `I`-reduced (`Module.IsIdealReduced I M`). -/
instance IsIdealPrime.toIsIdealReduced {I : Ideal R} [IsIdealPrime I M] :
    Module.IsIdealReduced I M :=
  isIdealPairPrime_self_iff_isIdealReduced.mp inferInstance

/-- Every prime submodule `P` of `M` is a weakly prime submodule. -/
theorem IsPrimeSubmodule.isWeaklyPrimeSubmodule {P : Submodule R M} (hP : IsPrimeSubmodule P) :
    IsWeaklyPrimeSubmodule P := by
  rw [isPrimeSubmodule_iff] at hP
  rw [isWeaklyPrimeSubmodule_iff]
  infer_instance

/-- If `P` is a weakly prime submodule of `M`, then its colon ideal `P.colon Set.univ` is a prime
submodule of `R` (`IsPrimeSubmodule (P.colon Set.univ)`). -/
theorem IsWeaklyPrimeSubmodule.isPrimeSubmodule_colon_univ {P : Submodule R M}
    (hP : IsWeaklyPrimeSubmodule P) : IsPrimeSubmodule (P.colon Set.univ) := by
  by_cases htop : P = ⊤
  · subst htop
    rw [Submodule.colon_univ_eq_top_iff.mpr rfl, isPrimeSubmodule_iff]
    infer_instance
  · refine (isPrimeSubmodule_and_ne_top_iff.mpr ?_).1
    rw [Submodule.isPrime_iff_idealIsPrime, Ideal.isPrime_iff]
    refine ⟨Submodule.colon_univ_ne_top_iff.mpr htop, fun {a b} hab ↦ ?_⟩
    by_contra! hnot
    obtain ⟨ha, hb⟩ := hnot
    rw [Submodule.mem_colon_univ_iff, not_forall] at ha hb
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    have hmul_mem : ∀ {u : R} {z : M},
        (∀ c ∈ Ideal.span {a} * Ideal.span {b}, c • z ∈ P) → u ∈ Ideal.span {a} → u • z ∈ P ∨
          b • z ∈ P := fun {u z} hz hu ↦ by
      rcases isWeaklyPrimeSubmodule_iff_mem.mp hP hz with hA | hB
      · exact Or.inl (hA u hu)
      · exact Or.inr (hB b (Ideal.mem_span_singleton_self b))
    have hspan_ab : ∀ z : M, ∀ c ∈ Ideal.span {a} * Ideal.span {b}, c • z ∈ P := by
      intro z c hc
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hc
      obtain ⟨d, rfl⟩ := hc
      rw [mul_comm, mul_smul]
      exact P.smul_mem d (Submodule.mem_colon_univ_iff.mp hab z)
    have hbx : b • x ∈ P :=
      (hmul_mem (hspan_ab x) (Ideal.mem_span_singleton_self a)).resolve_left hx
    have hay : a • y ∈ P := by
      rcases isWeaklyPrimeSubmodule_iff_mem.mp hP (hspan_ab y) with hA | hB
      · exact hA a (Ideal.mem_span_singleton_self a)
      · exact False.elim (hy (hB b (Ideal.mem_span_singleton_self b)))
    rcases isWeaklyPrimeSubmodule_iff_mem.mp hP (hspan_ab (x + y)) with hA | hB
    · have haxy := hA a (Ideal.mem_span_singleton_self a)
      rw [smul_add] at haxy
      exact hx (by simpa only [add_sub_cancel_right] using P.sub_mem haxy hay)
    · have hbxy := hB b (Ideal.mem_span_singleton_self b)
      rw [smul_add] at hbxy
      exact hy (by simpa only [add_sub_cancel_left] using P.sub_mem hbxy hbx)

/-- If `P` is a proper weakly prime submodule of `M` (`P ≠ ⊤`), then its colon ideal
`P.colon Set.univ` is a prime ideal of `R`. -/
theorem IsWeaklyPrimeSubmodule.isPrime_colon_univ {P : Submodule R M} (hP : P ≠ ⊤)
    (hw : IsWeaklyPrimeSubmodule P) : (P.colon Set.univ).IsPrime :=
  Submodule.isPrime_iff_idealIsPrime.mp <|
    isPrimeSubmodule_and_ne_top_iff.mp
      ⟨hw.isPrimeSubmodule_colon_univ, Submodule.colon_univ_ne_top_iff.mpr hP⟩

/-- Every prime submodule `P` of `M` is `I`-prime for every ideal `I` of `R`. -/
theorem IsPrimeSubmodule.isIdealPrimeSubmodule {P : Submodule R M} (hP : IsPrimeSubmodule P)
    (I : Ideal R) : IsIdealPrimeSubmodule I P := by
  rw [isPrimeSubmodule_iff] at hP
  rw [isIdealPrimeSubmodule_iff]
  infer_instance

/-- Every weakly prime submodule `P` of `M` is `(I, J)`-prime for all ideals `I, J` of `R`. -/
theorem IsWeaklyPrimeSubmodule.isIdealPairPrimeSubmodule {P : Submodule R M}
    (hP : IsWeaklyPrimeSubmodule P) (I J : Ideal R) : IsIdealPairPrimeSubmodule I J P := by
  rw [isWeaklyPrimeSubmodule_iff] at hP
  rw [isIdealPairPrimeSubmodule_iff]
  infer_instance

/-- Every ideal `Q` of `R` satisfying `IsPrimeSubmodule Q` is `(I, J)`-prime for all ideals `I, J`
of `R`. -/
theorem IsPrimeSubmodule.isIdealPairPrimeIdeal_of_ideal {Q : Ideal R} (hQ : IsPrimeSubmodule Q)
    (I J : Ideal R) : IsIdealPairPrimeIdeal I J Q :=
  isIdealPairPrimeIdeal_iff.mpr (hQ.isWeaklyPrimeSubmodule.isIdealPairPrimeSubmodule I J)

/-- Every prime ideal `Q` of `R` (`Q.IsPrime`) is `(I, J)`-prime for all ideals `I, J` of `R`. -/
theorem isIdealPairPrimeIdeal_of_isPrime {Q : Ideal R} (hQ : Q.IsPrime)
    (I J : Ideal R) : IsIdealPairPrimeIdeal I J Q :=
  ((isPrimeSubmodule_and_ne_top_iff.mpr
    (Submodule.isPrime_iff_idealIsPrime.mpr hQ)).1).isIdealPairPrimeIdeal_of_ideal I J

/-- Every `I`-prime submodule `P` of `M` is `(I, J)`-prime for any ideal `J` of `R`. -/
theorem IsIdealPrimeSubmodule.isIdealPairPrimeSubmodule {I : Ideal R} {P : Submodule R M}
    (hP : IsIdealPrimeSubmodule I P) (J : Ideal R) : IsIdealPairPrimeSubmodule I J P := by
  rw [isIdealPrimeSubmodule_iff] at hP
  rw [isIdealPairPrimeSubmodule_iff]
  infer_instance

/-- If `P` is an `(I, J)`-prime submodule of `M`, then its colon ideal `P.colon Set.univ` is an
`(I, J)`-prime ideal of `R`. -/
theorem IsIdealPairPrimeSubmodule.isIdealPairPrimeIdeal_colon_univ {I J : Ideal R}
    {P : Submodule R M} (hP : IsIdealPairPrimeSubmodule I J P) :
    IsIdealPairPrimeIdeal I J (P.colon Set.univ) := by
  rw [isIdealPairPrimeSubmodule_iff, isIdealPairPrime_iff_torsionBySet_mul_eq_or] at hP
  rw [isIdealPairPrimeIdeal_iff_mem]
  rcases hP with hI | hJ
  · intro r hr
    left
    intro a ha
    rw [Submodule.mem_colon_univ_iff]
    intro m
    have hrm : r • P.mkQ m ∈ Submodule.torsionBySet R (M ⧸ P) ↑(I * J) := by
      rw [mem_torsionBySet_ideal_iff]
      intro c hc
      rw [← mul_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_colon_univ_iff.mp (hr c hc) m
    have hrmI : r • P.mkQ m ∈ Submodule.torsionBySet R (M ⧸ P) I := hI ▸ hrm
    have ham := mem_torsionBySet_ideal_iff.mp hrmI a ha
    rwa [← mul_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ham
  · intro r hr
    right
    intro b hb
    rw [Submodule.mem_colon_univ_iff]
    intro m
    have hrm : r • P.mkQ m ∈ Submodule.torsionBySet R (M ⧸ P) ↑(I * J) := by
      rw [mem_torsionBySet_ideal_iff]
      intro c hc
      rw [← mul_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_colon_univ_iff.mp (hr c hc) m
    have hrmJ : r • P.mkQ m ∈ Submodule.torsionBySet R (M ⧸ P) J := hJ ▸ hrm
    have hbm := mem_torsionBySet_ideal_iff.mp hrmJ b hb
    rwa [← mul_smul, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hbm

/-- If `P` is an `I`-prime submodule of `M`, then `M ⧸ P` is an `I`-reduced `R`-module. -/
theorem IsIdealPrimeSubmodule.isIdealReduced_quotient {I : Ideal R} {P : Submodule R M}
    (hP : IsIdealPrimeSubmodule I P) : Module.IsIdealReduced I (M ⧸ P) := by
  rw [isIdealPrimeSubmodule_iff] at hP
  infer_instance

/-- Every `I`-prime submodule `P` of `M` is an `I`-semiprime submodule of `M`. -/
theorem IsIdealPrimeSubmodule.isIdealSemiprimeSubmodule {I : Ideal R} {P : Submodule R M}
    (hP : IsIdealPrimeSubmodule I P) : IsIdealSemiprimeSubmodule I P :=
  hP.isIdealReduced_quotient

/-- If `P` is a weakly prime submodule of `M`, then `M ⧸ P` is a reduced `R`-module. -/
theorem IsWeaklyPrimeSubmodule.isReducedModule_quotient {P : Submodule R M}
    (hP : IsWeaklyPrimeSubmodule P) : Module.IsReducedModule R (M ⧸ P) := by
  rw [isWeaklyPrimeSubmodule_iff] at hP
  infer_instance

/-- If `M ⧸ P` is a reduced `R`-module, then the colon ideal `P.colon Set.univ` is a radical ideal
of `R`. -/
theorem isRadical_colon_univ_of_isReducedModule_quotient {P : Submodule R M}
    (hred : Module.IsReducedModule R (M ⧸ P)) : (P.colon Set.univ).IsRadical := by
  by_cases htop : P = ⊤
  · subst htop
    rw [Submodule.colon_univ_eq_top_iff.mpr rfl]
    exact fun _ _ ↦ Submodule.mem_top
  · exact (Submodule.isSemiprime_iff_isReducedModule_quotient.mpr
      ⟨htop, hred⟩).isRadical_colon_univ

/-- For any prime submodule `P` of `M` (including `P = ⊤`), `P.colon Set.univ` is a radical ideal
of `R`. -/
theorem IsPrimeSubmodule.isRadical_colon_univ {P : Submodule R M} (hP : IsPrimeSubmodule P) :
    (P.colon Set.univ).IsRadical :=
  isRadical_colon_univ_of_isReducedModule_quotient
    hP.isWeaklyPrimeSubmodule.isReducedModule_quotient

/-- Every radical ideal `Q` of `R` is `I`-semiprime for every ideal `I` of `R`. -/
theorem isIdealSemiprimeIdeal_of_isRadical {Q : Ideal R} (hQ : Q.IsRadical)
    (I : Ideal R) : IsIdealSemiprimeIdeal I Q :=
  fun hsq _ ha ↦ hQ ⟨2, hsq (Ideal.pow_mem_pow ha 2)⟩

/-- If `M ⧸ P` is an `I`-reduced `R`-module, then the colon ideal `P.colon Set.univ` is an
`I`-semiprime ideal of `R`. -/
theorem isIdealSemiprimeIdeal_colon_univ_of_isIdealReduced_quotient {I : Ideal R}
    {P : Submodule R M} (hred : Module.IsIdealReduced I (M ⧸ P)) :
    IsIdealSemiprimeIdeal I (P.colon Set.univ) :=
  fun hsq ↦ @Module.IsIdealReduced.le_colon_univ_of_sq_le R _ I M _ _ P hred hsq

end ImplicationChart

/-! ### 6. Closure under injective linear maps and submodules -/

section SubmoduleClosure

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `IsIdealPrime I` descends along any injective `R`-linear map `f : N →ₗ[R] M`. -/
theorem IsIdealPrime.of_injective {I : Ideal R} [IsIdealPrime I M] (f : N →ₗ[R] M)
    (hf : Function.Injective f) : IsIdealPrime I N where
  eq_zero_or_smul_top_eq_bot n hn := by
    have hfn : ∀ a ∈ I, a • f n = 0 := fun a ha ↦ by rw [← map_smul, hn a ha, map_zero]
    rcases IsIdealPrime.eq_zero_or_smul_top_eq_bot hfn with h0 | htop
    · exact Or.inl (hf (h0.trans (map_zero f).symm))
    · right
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha x
      refine hf ?_
      rw [map_smul, map_zero]
      exact ideal_smul_top_eq_bot_iff.mp htop a ha (f x)

/-- Submodules of an `I`-prime `R`-module are `I`-prime. -/
instance IsIdealPrime.submodule {I : Ideal R} [IsIdealPrime I M] (K : Submodule R M) :
    IsIdealPrime I K :=
  IsIdealPrime.of_injective K.subtype K.injective_subtype

/-- Submodules of a globally prime `R`-module are globally prime. -/
instance IsPrimeModule.submodule [IsPrimeModule R M] (K : Submodule R M) : IsPrimeModule R K :=
  isPrimeModule_iff_forall_isIdealPrime.mpr fun _ ↦ inferInstance

/-- `IsIdealPairPrime I J` descends along any injective `R`-linear map `f : N →ₗ[R] M`. -/
theorem IsIdealPairPrime.of_injective {I J : Ideal R} [IsIdealPairPrime I J M] (f : N →ₗ[R] M)
    (hf : Function.Injective f) : IsIdealPairPrime I J N where
  smul_eq_zero_or_smul_eq_zero n hIJ := by
    have hfn : ∀ c ∈ I * J, c • f n = 0 := fun c hc ↦ by rw [← map_smul, hIJ c hc, map_zero]
    rcases IsIdealPairPrime.smul_eq_zero_or_smul_eq_zero hfn with hI | hJ
    · exact Or.inl fun a ha ↦ hf (by rw [map_smul, map_zero]; exact hI a ha)
    · exact Or.inr fun b hb ↦ hf (by rw [map_smul, map_zero]; exact hJ b hb)

/-- Submodules of an `(I, J)`-prime `R`-module are `(I, J)`-prime. -/
instance IsIdealPairPrime.submodule {I J : Ideal R} [IsIdealPairPrime I J M] (K : Submodule R M) :
    IsIdealPairPrime I J K :=
  IsIdealPairPrime.of_injective K.subtype K.injective_subtype

/-- Submodules of a globally weakly prime `R`-module are globally weakly prime. -/
instance IsWeaklyPrimeModule.submodule [IsWeaklyPrimeModule R M] (K : Submodule R M) :
    IsWeaklyPrimeModule R K :=
  isWeaklyPrimeModule_iff_forall_isIdealPairPrime.mpr fun _ _ ↦ inferInstance

end SubmoduleClosure

/-! ### 7. Concrete separating counterexamples over `k[X]` and `ZMod 6` -/

section Counterexamples

open Polynomial

section PolynomialExample

variable (k : Type*) [Field k]

/-- Over a field `k`, `Polynomial.X` does not belong to `Ideal.span {Polynomial.X ^ 2}`. -/
private lemma X_notMem_span_X_sq :
    (X : k[X]) ∉ Ideal.span {(X ^ 2 : k[X])} := by
  intro hmem
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hp
    exact X_ne_zero hp
  have hdeg := congrArg Polynomial.natDegree hp
  rw [natDegree_X, natDegree_mul (pow_ne_zero 2 X_ne_zero) hp0, natDegree_X_pow] at hdeg
  omega

/-- Over a field `k`, the `k[X]`-module `k[X] ⧸ (X ^ 2)` is `(X ^ 2)`-prime. -/
theorem isIdealPrime_span_X_sq_quotient_X_sq :
    IsIdealPrime (Ideal.span {(X ^ 2 : k[X])}) (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) :=
  inferInstance

/-- Over a field `k`, the `k[X]`-module `k[X] ⧸ (X ^ 2)` is `((X ^ 2), (X))`-prime. -/
theorem isIdealPairPrime_span_X_sq_span_X_quotient_X_sq :
    IsIdealPairPrime (Ideal.span {(X ^ 2 : k[X])}) (Ideal.span {(X : k[X])})
      (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) :=
  inferInstance

/-- Over a field `k`, the `k[X]`-module `k[X] ⧸ (X ^ 2)` is not `(X)`-prime, showing that
`((X ^ 2), (X))`-primality does not imply `(X)`-primality. -/
theorem not_isIdealPrime_span_X_quotient_X_sq :
    ¬ IsIdealPrime (Ideal.span {(X : k[X])}) (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := by
  rw [isIdealPrime_iff]
  intro h
  let xbar : k[X] ⧸ Ideal.span {(X ^ 2 : k[X])} := Ideal.Quotient.mk _ X
  have hann : ∀ a ∈ Ideal.span {(X : k[X])}, a • xbar = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    change Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) ((X * q) * X) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨q, by ring⟩
  rcases h hann with hx0 | htop
  · exact X_notMem_span_X_sq k (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
  · have h1 := ideal_smul_top_eq_bot_iff.mp htop X (Ideal.mem_span_singleton_self X)
      (Ideal.Quotient.mk _ 1)
    change Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) (X * 1) = 0 at h1
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact X_notMem_span_X_sq k h1

/-- Over a field `k`, `k[X] ⧸ (X ^ 2)` is not a globally prime `k[X]`-module, separating
`IsIdealPrime` from `IsPrimeModule`. -/
theorem not_isPrimeModule_quotient_X_sq :
    ¬ IsPrimeModule k[X] (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) :=
  fun h ↦ not_isIdealPrime_span_X_quotient_X_sq k
    ((isPrimeModule_iff_forall_isIdealPrime.mp h) _)

/-- Over a field `k`, `k[X] ⧸ (X ^ 2)` is not `(X)`-reduced as a `k[X]`-module. -/
theorem not_isIdealReduced_span_X_quotient_X_sq :
    ¬ Module.IsIdealReduced (Ideal.span {(X : k[X])}) (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := by
  rw [Module.isIdealReduced_iff]
  intro h
  have hsq : ∀ a ∈ (Ideal.span {(X : k[X])}) ^ 2,
      a • (Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) 1) = 0 := by
    intro a ha
    rw [Ideal.span_singleton_pow] at ha
    change Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) (a * 1) = 0
    rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem]
  have hX := h hsq X (Ideal.mem_span_singleton_self X)
  change Ideal.Quotient.mk (Ideal.span {(X ^ 2 : k[X])}) (X * 1) = 0 at hX
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem] at hX
  exact X_notMem_span_X_sq k hX

/-- Over a field `k`, `k[X] ⧸ (X ^ 2)` is not a weakly prime `k[X]`-module, separating
`IsIdealPairPrime` from `IsWeaklyPrimeModule`. -/
theorem not_isWeaklyPrimeModule_quotient_X_sq :
    ¬ IsWeaklyPrimeModule k[X] (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := by
  intro h
  have hred : Module.IsReducedModule k[X] (k[X] ⧸ Ideal.span {(X ^ 2 : k[X])}) := inferInstance
  exact not_isIdealReduced_span_X_quotient_X_sq k (hred.isIdealReduced _)

end PolynomialExample

section ZModSixExample

/-- In `ZMod 6`, `3 * x = 0` implies `∃ c : ZMod 6, c * 2 = x`. -/
private lemma exists_mul_two_of_three_mul_eq_zero_zmod_six :
    ∀ x : ZMod 6, 3 * x = 0 → ∃ c : ZMod 6, c * 2 = x := by decide

/-- In `ZMod 6`, the `(3)`-annihilator submodule `(0 :_{ZMod 6} (3))` equals
`Ideal.span {(2)}`. -/
theorem torsionBySet_span_three_zmod_six_eq_span_two :
    Submodule.torsionBySet (ZMod 6) (ZMod 6) (Ideal.span {(3 : ZMod 6)}) =
      Ideal.span {(2 : ZMod 6)} := by
  ext x
  rw [mem_torsionBySet_ideal_iff]
  constructor
  · intro hx
    rw [Ideal.mem_span_singleton']
    exact exists_mul_two_of_three_mul_eq_zero_zmod_six x (hx 3 (Ideal.mem_span_singleton_self 3))
  · intro hx a ha
    rw [Ideal.mem_span_singleton] at hx ha
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := ha
    change (3 * d) * (2 * c) = 0
    have h6 : (3 : ZMod 6) * 2 = 0 := by decide
    calc
      (3 * d) * (2 * c) = (3 * 2) * (d * c) := by ring
      _ = 0 := by rw [h6, zero_mul]

/-- `ZMod 6` is `(3)`-reduced (see `Module.isIdealReduced_span_three_zmod_six`) yet not
`(3)`-prime, separating `Module.IsIdealReduced` from
`Papers.arxiv_2602_18804.IsIdealPrime`. -/
theorem not_isIdealPrime_span_three_zmod_six :
    ¬ IsIdealPrime (Ideal.span {(3 : ZMod 6)}) (ZMod 6) := by
  rw [isIdealPrime_iff_torsionBySet_eq_bot_or_top]
  rintro (hbot | htop)
  · exact Module.torsionBySet_span_three_zmod_six_ne_bot hbot
  · exact Module.torsionBySet_span_three_zmod_six_ne_top htop

end ZModSixExample

end Counterexamples

end Papers.arxiv_2602_18804
