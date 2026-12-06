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

public import PaperLib.RingTheory.Azumaya.Progenerator
public import PaperLib.RingTheory.Morita.Cogenerator
public import Papers.arxiv_2602_18804.CoprimeModules
public import Papers.arxiv_2602_18804.PrimeModules

import PaperLib.RingTheory.MatlisDuality.TorsionDual

/-!
# Hom Dualities, Cogenerators, and Progenerators for Locally Prime Modules

Formalizes the `Hom` dualities, cogenerator reflections, progenerator transfers, and global
corollaries from Section 5 of Sholastica Luambano and David Ssevviiri, *Locally prime modules*
(`arXiv:2602.18804v1`), over an arbitrary commutative ring `R` under standard Lean axioms
(localization properties from Proposition 5.3 and Corollary 5.1(3) are formalized in
`Papers.arxiv_2602_18804.Localization`):

1. **Contravariant `Hom(-, N)` adjunction between coprime and prime modules**:
   - Forward transfer (`Papers.arxiv_2602_18804.IsIdealPairCoprime.hom`,
     `Papers.arxiv_2602_18804.IsIdealCoprime.hom`) for arbitrary `N`, and converse reflection
     (`Papers.arxiv_2602_18804.isIdealPairPrime_hom_iff`,
     `Papers.arxiv_2602_18804.isIdealPrime_hom_iff`) when `N` is a cogenerator
     (`[Module.IsCogenerator R N]`, strictly generalizing injective cogenerators).
2. **Duality from prime to coprime via `Hom(-, N)`**:
   - When `I` and `J` are finitely generated and `N` is injective (`[Module.Injective R N]`),
     `(I, J)`-primality (resp. `I`-primality) of `M` yields `(I, J)`-coprimality (resp.
     `I`-coprimality) of `M →ₗ[R] N`
     (`Papers.arxiv_2602_18804.IsIdealPairPrime.hom_isIdealPairCoprime`,
     `Papers.arxiv_2602_18804.IsIdealPrime.hom_isIdealCoprime`), and conversely when `N` is
     also a cogenerator (`Papers.arxiv_2602_18804.isIdealPairCoprime_hom_iff`,
     `Papers.arxiv_2602_18804.isIdealCoprime_hom_iff`).
3. **Cogenerator and progenerator duality**:
   - A cogenerator module (`[Module.IsCogenerator R N]`) that is `I`-reduced (resp.
     `(I, J)`-prime, `I`-prime) is `I`-coreduced (resp. `(I, J)`-coprime, `I`-coprime).
   - A generator (`[TauCeti.Module.IsGenerator R M]`), and in particular a progenerator
     (`[Module.IsProgenerator R M]`), that is `I`-coreduced (resp. `(I, J)`-coprime,
     `I`-coprime) is `I`-reduced (resp. `(I, J)`-prime, `I`-prime).
4. **Global functoriality and concrete examples over `ℤ`**:
   - Global dualities `Papers.arxiv_2602_18804.isPrimeModule_hom_iff` and
     `Papers.arxiv_2602_18804.isCoprimeModule_hom_iff` (retrieving Yassemi's `Hom` duality over
     Noetherian rings into injective cogenerators), global cogenerator and progenerator transfers,
     and concrete examples over `ℤ` (`ℚ ⧸ ℤ`, `ℤ ⧸ (2)`, and `Fin 2 → ℤ`).

## Main declarations

- `Papers.arxiv_2602_18804.mem_torsionBySet_hom_iff`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime.hom`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.hom`,
  `Papers.arxiv_2602_18804.isIdealPairCoprime_of_isIdealPairPrime_hom`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_hom_iff`,
  `Papers.arxiv_2602_18804.isIdealCoprime_of_isIdealPrime_hom`,
  `Papers.arxiv_2602_18804.isIdealPrime_hom_iff`
- `Papers.arxiv_2602_18804.IsIdealPairPrime.hom_isIdealPairCoprime`,
  `Papers.arxiv_2602_18804.IsIdealPrime.hom_isIdealCoprime`,
  `Papers.arxiv_2602_18804.isIdealPairCoprime_hom_iff`,
  `Papers.arxiv_2602_18804.isIdealCoprime_hom_iff`
- `Papers.arxiv_2602_18804.isIdealCoreduced_of_isIdealReduced`,
  `Papers.arxiv_2602_18804.isIdealPairCoprime_of_isIdealPairPrime`,
  `Papers.arxiv_2602_18804.isIdealCoprime_of_isIdealPrime`,
  `Papers.arxiv_2602_18804.isIdealReduced_of_isGenerator`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_of_isGenerator`,
  `Papers.arxiv_2602_18804.isIdealPrime_of_isGenerator`,
  `Papers.arxiv_2602_18804.isIdealReduced_of_isProgenerator`,
  `Papers.arxiv_2602_18804.isIdealPairPrime_of_isProgenerator`,
  `Papers.arxiv_2602_18804.isIdealPrime_of_isProgenerator`
- `Papers.arxiv_2602_18804.IsCoprimeModule.hom`,
  `Papers.arxiv_2602_18804.isCoprimeModule_of_isPrimeModule_hom`,
  `Papers.arxiv_2602_18804.isPrimeModule_hom_iff`,
  `Papers.arxiv_2602_18804.IsPrimeModule.hom_isCoprimeModule`,
  `Papers.arxiv_2602_18804.isCoprimeModule_hom_iff`,
  `Papers.arxiv_2602_18804.isCoreducedModule_of_isReducedModule`,
  `Papers.arxiv_2602_18804.isWeaklyCoprimeModule_of_isWeaklyPrimeModule`,
  `Papers.arxiv_2602_18804.isReducedModule_of_isGenerator`,
  `Papers.arxiv_2602_18804.isWeaklyPrimeModule_of_isGenerator`,
  `Papers.arxiv_2602_18804.isReducedModule_of_isProgenerator`,
  `Papers.arxiv_2602_18804.isWeaklyPrimeModule_of_isProgenerator`
- `Papers.arxiv_2602_18804.isPrimeModule_and_isCoprimeModule_quotient_two_int`,
  `Papers.arxiv_2602_18804.hom_quotient_two_rat_quotient_one_witness`,
  `Papers.arxiv_2602_18804.progenerator_fin_two_int_witness`

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`, Section 5, lines 705–761):
  - Proposition 5.1 (lines 707–712):
    `Papers.arxiv_2602_18804.IsIdealPairCoprime.hom`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.hom`,
    `Papers.arxiv_2602_18804.isIdealPairCoprime_of_isIdealPairPrime_hom`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_hom_iff`,
    `Papers.arxiv_2602_18804.isIdealCoprime_of_isIdealPrime_hom`,
    `Papers.arxiv_2602_18804.isIdealPrime_hom_iff`.
  - Proposition 5.2 (lines 713–718):
    `Papers.arxiv_2602_18804.IsIdealPairPrime.hom_isIdealPairCoprime`,
    `Papers.arxiv_2602_18804.IsIdealPrime.hom_isIdealCoprime`,
    `Papers.arxiv_2602_18804.isIdealPairCoprime_hom_iff`,
    `Papers.arxiv_2602_18804.isIdealCoprime_hom_iff`.
  - Proposition 5.4 (lines 727–732):
    `Papers.arxiv_2602_18804.isIdealCoreduced_of_isIdealReduced`,
    `Papers.arxiv_2602_18804.isIdealPairCoprime_of_isIdealPairPrime`,
    `Papers.arxiv_2602_18804.isIdealCoprime_of_isIdealPrime`.
  - Proposition 5.5 (lines 734–740):
    `Papers.arxiv_2602_18804.isIdealReduced_of_isGenerator`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_of_isGenerator`,
    `Papers.arxiv_2602_18804.isIdealPrime_of_isGenerator`,
    `Papers.arxiv_2602_18804.isIdealReduced_of_isProgenerator`,
    `Papers.arxiv_2602_18804.isIdealPairPrime_of_isProgenerator`,
    `Papers.arxiv_2602_18804.isIdealPrime_of_isProgenerator`.
  - Corollary 5.1(1),(2),(4),(5) (lines 745–757) and Remark 5.1 (lines 759–761):
    `Papers.arxiv_2602_18804.IsCoprimeModule.hom`,
    `Papers.arxiv_2602_18804.isCoprimeModule_of_isPrimeModule_hom`,
    `Papers.arxiv_2602_18804.isPrimeModule_hom_iff`,
    `Papers.arxiv_2602_18804.IsPrimeModule.hom_isCoprimeModule`,
    `Papers.arxiv_2602_18804.isCoprimeModule_hom_iff`,
    `Papers.arxiv_2602_18804.isCoreducedModule_of_isReducedModule`,
    `Papers.arxiv_2602_18804.isWeaklyCoprimeModule_of_isWeaklyPrimeModule`,
    `Papers.arxiv_2602_18804.isReducedModule_of_isGenerator`,
    `Papers.arxiv_2602_18804.isWeaklyPrimeModule_of_isGenerator`,
    `Papers.arxiv_2602_18804.isReducedModule_of_isProgenerator`,
    `Papers.arxiv_2602_18804.isWeaklyPrimeModule_of_isProgenerator`.

## Formalization Notes

None in this module (see `Papers.arxiv_2602_18804.Localization` and
`README.md#formalization-notes` for Proposition 5.3).
-/

public section

open scoped Pointwise TensorProduct

namespace Papers.arxiv_2602_18804

universe u v w

/-! ### 1. Dualizing `I`-coprime and `(I, J)`-coprime via `Hom_R(-, N)` -/

section HomReversed1

variable {R : Type u} [CommRing R]

/-- A linear map `f : M →ₗ[R] N` lies in `(0 :_{Hom_R(M, N)} A)` if and only if `A • ⊤ ≤ ker f`. -/
theorem mem_torsionBySet_hom_iff {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {A : Ideal R} {f : M →ₗ[R] N} :
    f ∈ Submodule.torsionBySet R (M →ₗ[R] N) A ↔
      A • (⊤ : Submodule R M) ≤ LinearMap.ker f := by
  rw [Submodule.mem_torsionBySet_iff, Submodule.smul_le]
  refine ⟨fun h a ha m _ ↦ ?_, fun h ⟨a, ha⟩ ↦ LinearMap.ext fun m ↦ ?_⟩
  · have h := LinearMap.congr_fun (h ⟨a, ha⟩) m
    simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.map_smul,
      LinearMap.zero_apply] using h
  · change a • f m = 0
    rw [← map_smul]
    exact LinearMap.mem_ker.mp (h a ha m Submodule.mem_top)

/-- If `M` is `(I, J)`-coprime, then `M →ₗ[R] N` is `(I, J)`-prime for any `R`-module `N`. -/
theorem IsIdealPairCoprime.hom {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {I J : Ideal R} [IsIdealPairCoprime I J M] :
    IsIdealPairPrime I J (M →ₗ[R] N) := by
  rw [isIdealPairPrime_iff_torsionBySet_mul_eq_or]
  rcases IsIdealPairCoprime.mul_smul_top_eq_or_eq (I := I) (J := J) (M := M) with hI | hJ
  · left
    ext f
    simp only [mem_torsionBySet_hom_iff (N := N), hI]
  · right
    ext f
    simp only [mem_torsionBySet_hom_iff (N := N), hJ]

/-- If `M` is `I`-coprime, then `M →ₗ[R] N` is `I`-prime for any `R`-module `N`. -/
theorem IsIdealCoprime.hom {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {I : Ideal R} [IsIdealCoprime I M] :
    IsIdealPrime I (M →ₗ[R] N) := by
  rw [isIdealPrime_iff_torsionBySet_eq_bot_or_top]
  rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
  · right
    rw [eq_top_iff]
    intro f _
    rw [mem_torsionBySet_hom_iff (N := N), hbot]
    exact bot_le
  · left
    rw [eq_bot_iff]
    intro f hf
    rw [mem_torsionBySet_hom_iff (N := N), htop, top_le_iff] at hf
    exact LinearMap.ext fun m ↦ LinearMap.mem_ker.mp (hf ▸ Submodule.mem_top)

section CogeneratorConverse

variable {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [PaperLib.Module.IsCogenerator R N]

private lemma smul_top_eq_of_torsionBySet_hom_eq {A B : Ideal R}
    (h : Submodule.torsionBySet R (M →ₗ[R] N) A = Submodule.torsionBySet R (M →ₗ[R] N) B) :
    A • (⊤ : Submodule R M) = B • (⊤ : Submodule R M) := by
  refine PaperLib.Module.IsCogenerator.submodule_eq_of_forall_le_ker (E := N) fun f ↦ ?_
  have hf := SetLike.ext_iff.mp h f
  simpa only [mem_torsionBySet_hom_iff] using hf

/-- If `M →ₗ[R] N` is `(I, J)`-prime and `N` is a cogenerator, then `M` is `(I, J)`-coprime. -/
theorem isIdealPairCoprime_of_isIdealPairPrime_hom {I J : Ideal R}
    [IsIdealPairPrime I J (M →ₗ[R] N)] : IsIdealPairCoprime I J M := by
  rw [isIdealPairCoprime_iff]
  rcases isIdealPairPrime_iff_torsionBySet_mul_eq_or.mp ‹_› with hI | hJ
  · exact Or.inl (smul_top_eq_of_torsionBySet_hom_eq hI)
  · exact Or.inr (smul_top_eq_of_torsionBySet_hom_eq hJ)

/-- For any cogenerator `N : Type v` and `M : Type v`, `M →ₗ[R] N` is `(I, J)`-prime if and only
if `M` is `(I, J)`-coprime. -/
theorem isIdealPairPrime_hom_iff {I J : Ideal R} :
    IsIdealPairPrime I J (M →ₗ[R] N) ↔ IsIdealPairCoprime I J M :=
  ⟨fun _ ↦ isIdealPairCoprime_of_isIdealPairPrime_hom (N := N), fun _ ↦ IsIdealPairCoprime.hom⟩

/-- If `M →ₗ[R] N` is `I`-prime and `N` is a cogenerator, then `M` is `I`-coprime. -/
theorem isIdealCoprime_of_isIdealPrime_hom {I : Ideal R} [IsIdealPrime I (M →ₗ[R] N)] :
    IsIdealCoprime I M := by
  rw [isIdealCoprime_iff]
  rcases isIdealPrime_iff_torsionBySet_eq_bot_or_top.mp ‹_› with hbot | htop
  · right
    refine top_unique ?_
    refine PaperLib.Module.IsCogenerator.le_of_forall_le_ker (E := N) fun f hf ↦ ?_
    have hf0 : f = 0 := by
      rw [← Submodule.mem_bot R, ← hbot, mem_torsionBySet_hom_iff]
      exact hf
    simp [hf0]
  · left
    refine bot_unique ?_
    refine PaperLib.Module.IsCogenerator.le_of_forall_le_ker (E := N) fun f _ ↦ ?_
    have hmem : f ∈ Submodule.torsionBySet R (M →ₗ[R] N) I := htop ▸ Submodule.mem_top
    exact mem_torsionBySet_hom_iff.mp hmem

/-- For any cogenerator `N : Type v` and `M : Type v`, `M →ₗ[R] N` is `I`-prime if and only if
`M` is `I`-coprime. -/
theorem isIdealPrime_hom_iff {I : Ideal R} :
    IsIdealPrime I (M →ₗ[R] N) ↔ IsIdealCoprime I M :=
  ⟨fun _ ↦ isIdealCoprime_of_isIdealPrime_hom (N := N), fun _ ↦ IsIdealCoprime.hom⟩

end CogeneratorConverse

end HomReversed1

/-! ### 2. Dualizing `I`-prime and `(I, J)`-prime via `Hom_R(-, N)` for finitely generated ideals -/

section HomReversed2

variable {R : Type u} [CommRing R] {M N : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- If `I` and `J` are finitely generated ideals of `R`, `N` is an injective `R`-module, and `M` is
`(I, J)`-prime, then `M →ₗ[R] N` is `(I, J)`-coprime. -/
theorem IsIdealPairPrime.hom_isIdealPairCoprime {I J : Ideal R} (hI : I.FG) (hJ : J.FG)
    [Module.Injective R N] [IsIdealPairPrime I J M] :
    IsIdealPairCoprime I J (M →ₗ[R] N) := by
  rw [isIdealPairCoprime_iff_tensor_linearEquiv]
  rcases isIdealPairPrime_iff_homQuotient_mul_equiv_or.mp ‹_› with hI | hJ
  · left
    obtain ⟨e⟩ := hI
    refine ⟨Ideal.quotTensorDualEquivQuotientHomDual M N (hI.mul hJ) ≪≫ₗ
      (e.arrowCongr (LinearEquiv.refl R N)) ≪≫ₗ
      (Ideal.quotTensorDualEquivQuotientHomDual M N hI).symm⟩
  · right
    obtain ⟨e⟩ := hJ
    refine ⟨Ideal.quotTensorDualEquivQuotientHomDual M N (hI.mul hJ) ≪≫ₗ
      (e.arrowCongr (LinearEquiv.refl R N)) ≪≫ₗ
      (Ideal.quotTensorDualEquivQuotientHomDual M N hJ).symm⟩

/-- If `I` is a finitely generated ideal of `R`, `N` is an injective `R`-module, and `M` is
`I`-prime, then `M →ₗ[R] N` is `I`-coprime. -/
theorem IsIdealPrime.hom_isIdealCoprime {I : Ideal R} (hI : I.FG)
    [Module.Injective R N] [IsIdealPrime I M] :
    IsIdealCoprime I (M →ₗ[R] N) := by
  rw [isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton]
  rcases isIdealPrime_iff_homQuotient_subsingleton_or_equiv.mp ‹_› with hsub | hne
  · right
    exact (Ideal.quotTensorDualEquivQuotientHomDual M N hI).toEquiv.subsingleton_congr.mpr
      inferInstance
  · left
    obtain ⟨e⟩ := hne
    exact ⟨Ideal.quotTensorDualEquivQuotientHomDual M N hI ≪≫ₗ
      (e.arrowCongr (LinearEquiv.refl R N))⟩

section InjectiveCogeneratorConverse

variable [Module.Injective R N] [PaperLib.Module.IsCogenerator R N]

private lemma torsionBySet_mul_eq_of_smul_top_mul_eq {I J K : Ideal R} (hK : K.FG)
    (hKJ : I * J ≤ K)
    (h : (I * J) • (⊤ : Submodule R (M →ₗ[R] N)) = K • (⊤ : Submodule R (M →ₗ[R] N))) :
    Submodule.torsionBySet R M ↑(I * J) = Submodule.torsionBySet R M K := by
  let ι : Submodule.torsionBySet R M K →ₗ[R] Submodule.torsionBySet R M ↑(I * J) :=
    Submodule.inclusion (Submodule.torsionBySet_le_torsionBySet_of_subset hKJ)
  have hbij_dual : Function.Bijective (ι.lcomp R N) := by
    let eK := Ideal.quotSMulDualEquivTorsionBySetDual M N hK
    let eIJ := TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) (I * J) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ h ≪≫ₗ
      (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) K).symm
    let π : ((R ⧸ (I * J)) ⊗[R] (M →ₗ[R] N)) →ₗ[R]
        (Submodule.torsionBySet R M ↑(I * J) →ₗ[R] N) :=
      (((I * J) • (⊤ : Submodule R (M →ₗ[R] N))).liftQ
          ((Submodule.torsionBySet R M ↑(I * J)).subtype.lcomp R N)
          (Ideal.smul_top_le_ker_lcomp_torsionBySet_subtype (I * J) M N)).comp
        (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) (I * J)).toLinearMap
    have hcomp : ι.lcomp R N ∘ₗ π = (eK.toLinearMap ∘ₗ
        (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) K).toLinearMap) ∘ₗ eIJ.toLinearMap := by
      refine TensorProduct.ext' fun q f ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      ext ⟨x, hx⟩
      simp [π, eIJ, eK, ι]
    have heK_bij : Function.Bijective
        (eK.toLinearMap ∘ₗ (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) K).toLinearMap) :=
      (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] N) K ≪≫ₗ eK).bijective
    have hcomp_bij : Function.Bijective (ι.lcomp R N ∘ₗ π) := by
      rw [hcomp]
      exact heK_bij.comp eIJ.bijective
    have hπ_surj : Function.Surjective π := by
      intro g
      obtain ⟨f, hf⟩ := Ideal.surjective_lcomp_torsionBySet_subtype M N (I * J) g
      refine ⟨1 ⊗ₜ[R] f, ?_⟩
      ext x
      simpa [π] using LinearMap.congr_fun hf x
    have hinj : Function.Injective (ι.lcomp R N) :=
      Function.Injective.of_comp_right hcomp_bij.injective hπ_surj
    have hsurj : Function.Surjective (ι.lcomp R N) := fun y ↦ by
      obtain ⟨z, hz⟩ := hcomp_bij.surjective y
      exact ⟨π z, hz⟩
    exact ⟨hinj, hsurj⟩
  have hbij := PaperLib.Module.IsCogenerator.bijective_of_lcomp_bijective (E := N) hbij_dual
  have htop : Submodule.torsionBySet R M K = Submodule.torsionBySet R M ↑(I * J) := by
    refine le_antisymm (Submodule.torsionBySet_le_torsionBySet_of_subset hKJ) fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := hbij.surjective ⟨x, hx⟩
    have hyx : y.1 = x := congrArg Subtype.val hy
    exact hyx ▸ y.2
  exact htop.symm

/-- For finitely generated ideals `I, J` and an injective cogenerator `N : Type v`, `M →ₗ[R] N` is
`(I, J)`-coprime if and only if `M` is `(I, J)`-prime. -/
theorem isIdealPairCoprime_hom_iff {I J : Ideal R} (hI : I.FG) (hJ : J.FG) :
    IsIdealPairCoprime I J (M →ₗ[R] N) ↔ IsIdealPairPrime I J M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsIdealPairPrime.hom_isIdealPairCoprime hI hJ⟩
  rw [isIdealPairPrime_iff_torsionBySet_mul_eq_or]
  rcases h.mul_smul_top_eq_or_eq with hIeq | hJeq
  · exact Or.inl (torsionBySet_mul_eq_of_smul_top_mul_eq hI Ideal.mul_le_left hIeq)
  · exact Or.inr (torsionBySet_mul_eq_of_smul_top_mul_eq hJ Ideal.mul_le_right hJeq)

/-- For a finitely generated ideal `I` and an injective cogenerator `N : Type v`, `M →ₗ[R] N` is
`I`-coprime if and only if `M` is `I`-prime. -/
theorem isIdealCoprime_hom_iff {I : Ideal R} (hI : I.FG) :
    IsIdealCoprime I (M →ₗ[R] N) ↔ IsIdealPrime I M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsIdealPrime.hom_isIdealCoprime hI⟩
  rw [isIdealPrime_iff_torsionBySet_eq_bot_or_top]
  rcases h.smul_top_eq_bot_or_top with hbot | htop
  · right
    let e : (Submodule.torsionBySet R M I →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] N) :=
      (Ideal.quotSMulDualEquivTorsionBySetDual M N hI).symm ≪≫ₗ
        (Submodule.quotEquivOfEqBot _ hbot)
    have hcomp : ((Submodule.torsionBySet R M I).subtype.lcomp R N) = e.symm.toLinearMap := by
      ext f x
      simp [e]
    have hbij_dual : Function.Bijective ((Submodule.torsionBySet R M I).subtype.lcomp R N) := by
      rw [hcomp]
      exact e.symm.bijective
    have hbij := PaperLib.Module.IsCogenerator.bijective_of_lcomp_bijective (E := N) hbij_dual
    rw [eq_top_iff]
    intro m _
    obtain ⟨x, hx⟩ := hbij.surjective m
    exact hx ▸ x.2
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨g, hg⟩ := PaperLib.Module.IsCogenerator.exists_apply_ne_zero (R := R) (E := N) hne
    have hmem : g ∈ I • (⊤ : Submodule R (M →ₗ[R] N)) := by
      rw [htop]
      exact Submodule.mem_top
    have hker := Ideal.smul_top_le_ker_lcomp_torsionBySet_subtype I M N hmem
    exact hg (LinearMap.congr_fun (LinearMap.mem_ker.mp hker) ⟨x, hx⟩)

end InjectiveCogeneratorConverse

end HomReversed2

/-! ### 3. Cogenerator and progenerator duality for local classes -/

section CogeneratorAndProgenerator

variable {R : Type u} [CommRing R]

section Cogenerator

variable {N : Type v} [AddCommGroup N] [Module R N] [PaperLib.Module.IsCogenerator R N]

private lemma smul_top_le_of_torsionBySet_le {A B : Ideal R}
    (h : Submodule.torsionBySet R N B ≤ Submodule.torsionBySet R N A) :
    A • (⊤ : Submodule R N) ≤ B • (⊤ : Submodule R N) := by
  refine PaperLib.Module.IsCogenerator.le_of_forall_le_ker (E := N) fun f hf ↦ ?_
  have hrange : LinearMap.range f ≤ Submodule.torsionBySet R N B := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨b, hb⟩
    change b • f x = 0
    rw [← map_smul]
    exact LinearMap.mem_ker.mp (hf (Submodule.smul_mem_smul hb Submodule.mem_top))
  rw [Submodule.smul_le]
  intro a ha x _
  rw [LinearMap.mem_ker]
  have hfx := (Submodule.mem_torsionBySet_iff _ _).mp
    (h (hrange (LinearMap.mem_range_self f x))) ⟨a, ha⟩
  simpa only [← map_smul] using hfx

private lemma smul_top_eq_of_torsionBySet_eq {A B : Ideal R}
    (h : Submodule.torsionBySet R N A = Submodule.torsionBySet R N B) :
    A • (⊤ : Submodule R N) = B • (⊤ : Submodule R N) :=
  le_antisymm (smul_top_le_of_torsionBySet_le h.symm.le) (smul_top_le_of_torsionBySet_le h.le)

/-- A cogenerator `R`-module `N` that is `I`-reduced is `I`-coreduced. -/
theorem isIdealCoreduced_of_isIdealReduced {I : Ideal R} [Module.IsIdealReduced I N] :
    Module.IsIdealCoreduced I N := by
  rw [Module.isIdealCoreduced_iff]
  exact smul_top_eq_of_torsionBySet_eq (Module.isIdealReduced_iff_torsionBySet_eq.mp ‹_›)

/-- A cogenerator `R`-module `N` that is `(I, J)`-prime is `(I, J)`-coprime. -/
theorem isIdealPairCoprime_of_isIdealPairPrime {I J : Ideal R} [IsIdealPairPrime I J N] :
    IsIdealPairCoprime I J N := by
  rw [isIdealPairCoprime_iff]
  rcases isIdealPairPrime_iff_torsionBySet_mul_eq_or.mp ‹_› with hI | hJ
  · exact Or.inl (smul_top_eq_of_torsionBySet_eq hI)
  · exact Or.inr (smul_top_eq_of_torsionBySet_eq hJ)

/-- A cogenerator `R`-module `N` that is `I`-prime is `I`-coprime. -/
theorem isIdealCoprime_of_isIdealPrime {I : Ideal R} [IsIdealPrime I N] :
    IsIdealCoprime I N := by
  rw [isIdealCoprime_iff]
  rcases isIdealPrime_iff_torsionBySet_eq_bot_or_top.mp ‹_› with hbot | htop
  · right
    refine top_unique ?_
    refine PaperLib.Module.IsCogenerator.le_of_forall_le_ker (E := N) fun f hf ↦ ?_
    have hrange : LinearMap.range f ≤ Submodule.torsionBySet R N I := by
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      change a • f x = 0
      rw [← map_smul]
      exact LinearMap.mem_ker.mp (hf (Submodule.smul_mem_smul ha Submodule.mem_top))
    have hzero : f = 0 := LinearMap.ext fun x ↦ by
      have hx : f x ∈ (⊥ : Submodule R N) := hbot ▸ hrange (LinearMap.mem_range_self f x)
      exact (Submodule.mem_bot R).mp hx
    simp [hzero]
  · left
    rw [ideal_smul_top_eq_bot_iff]
    intro a ha x
    have hx : x ∈ Submodule.torsionBySet R N I := htop ▸ Submodule.mem_top
    exact (Submodule.mem_torsionBySet_iff _ _).mp hx ⟨a, ha⟩

end Cogenerator

section GeneratorAndProgenerator

variable {M : Type v} [AddCommGroup M] [Module R M]

private lemma ideal_le_of_smul_top_le_of_isGenerator [TauCeti.Module.IsGenerator R M]
    {A B : Ideal R} (h : A • (⊤ : Submodule R M) ≤ B • (⊤ : Submodule R M)) : A ≤ B := by
  obtain ⟨n, φ, g, hsum⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := R) (M := M)
  intro a ha
  have hmem : ∀ j : Fin n, φ j (a • g j) ∈ B := fun j ↦ by
    have hB : a • g j ∈ B • (⊤ : Submodule R M) := h (Submodule.smul_mem_smul ha Submodule.mem_top)
    refine Submodule.smul_induction_on hB (fun b hb x _ ↦ ?_) fun _ _ hx hy ↦ by
      rw [map_add]
      exact B.add_mem hx hy
    rw [map_smul, smul_eq_mul]
    exact B.mul_mem_right _ hb
  have ha_eq : a = ∑ j : Fin n, φ j (a • g j) := by
    calc a = a * ∑ j : Fin n, φ j (g j) := by rw [hsum, mul_one]
      _ = ∑ j : Fin n, a * φ j (g j) := Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, φ j (a • g j) := by simp [smul_eq_mul]
  rw [ha_eq]
  exact B.sum_mem fun j _ ↦ hmem j

private lemma ideal_eq_of_smul_top_eq_of_isGenerator [TauCeti.Module.IsGenerator R M]
    {A B : Ideal R} (h : A • (⊤ : Submodule R M) = B • (⊤ : Submodule R M)) : A = B :=
  le_antisymm (ideal_le_of_smul_top_le_of_isGenerator h.le)
    (ideal_le_of_smul_top_le_of_isGenerator h.symm.le)

/-- A generator `R`-module `M` that is `I`-coreduced is `I`-reduced. -/
theorem isIdealReduced_of_isGenerator [TauCeti.Module.IsGenerator R M]
    {I : Ideal R} [Module.IsIdealCoreduced I M] : Module.IsIdealReduced I M := by
  have hsq : I = I ^ 2 :=
    ideal_eq_of_smul_top_eq_of_isGenerator
      (Module.IsIdealCoreduced.smul_top_eq_sq_smul_top (I := I) (M := M))
  exact ⟨fun m hm a ha ↦ hm a (hsq ▸ ha)⟩

/-- A generator `R`-module `M` that is `(I, J)`-coprime is `(I, J)`-prime. -/
theorem isIdealPairPrime_of_isGenerator [TauCeti.Module.IsGenerator R M]
    {I J : Ideal R} [IsIdealPairCoprime I J M] : IsIdealPairPrime I J M := by
  rw [isIdealPairPrime_iff_torsionBySet_mul_eq_or]
  rcases IsIdealPairCoprime.mul_smul_top_eq_or_eq (I := I) (J := J) (M := M) with hI | hJ
  · exact Or.inl (by rw [ideal_eq_of_smul_top_eq_of_isGenerator hI])
  · exact Or.inr (by rw [ideal_eq_of_smul_top_eq_of_isGenerator hJ])

/-- A generator `R`-module `M` that is `I`-coprime is `I`-prime. -/
theorem isIdealPrime_of_isGenerator [TauCeti.Module.IsGenerator R M]
    {I : Ideal R} [IsIdealCoprime I M] : IsIdealPrime I M := by
  rw [isIdealPrime_iff_torsionBySet_eq_bot_or_top]
  rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
  · right
    rw [eq_top_iff]
    intro m _
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    exact ideal_smul_top_eq_bot_iff.mp hbot a ha m
  · left
    have hI : I = ⊤ :=
      ideal_eq_of_smul_top_eq_of_isGenerator (by simpa [Submodule.top_smul] using htop)
    subst hI
    refine Submodule.subsingleton_iff_eq_bot.mp ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx0 : x.1 = 0 := by
      simpa only [one_smul] using
        (Submodule.mem_torsionBySet_iff _ _).mp x.2 ⟨1, Submodule.mem_top⟩
    have hy0 : y.1 = 0 := by
      simpa only [one_smul] using
        (Submodule.mem_torsionBySet_iff _ _).mp y.2 ⟨1, Submodule.mem_top⟩
    rw [hx0, hy0]

/-- Every progenerator `R`-module that is `I`-coreduced is `I`-reduced. -/
theorem isIdealReduced_of_isProgenerator [Module.IsProgenerator R M]
    {I : Ideal R} [Module.IsIdealCoreduced I M] : Module.IsIdealReduced I M :=
  have : TauCeti.Module.IsGenerator R M := Module.IsProgenerator.toIsGenerator
  isIdealReduced_of_isGenerator

/-- Every progenerator `R`-module that is `(I, J)`-coprime is `(I, J)`-prime. -/
theorem isIdealPairPrime_of_isProgenerator [Module.IsProgenerator R M]
    {I J : Ideal R} [IsIdealPairCoprime I J M] : IsIdealPairPrime I J M :=
  have : TauCeti.Module.IsGenerator R M := Module.IsProgenerator.toIsGenerator
  isIdealPairPrime_of_isGenerator

/-- Every progenerator `R`-module that is `I`-coprime is `I`-prime. -/
theorem isIdealPrime_of_isProgenerator [Module.IsProgenerator R M]
    {I : Ideal R} [IsIdealCoprime I M] : IsIdealPrime I M :=
  have : TauCeti.Module.IsGenerator R M := Module.IsProgenerator.toIsGenerator
  isIdealPrime_of_isGenerator

end GeneratorAndProgenerator

end CogeneratorAndProgenerator

/-! ### 4. Global Hom, cogenerator, and progenerator functoriality -/

section GlobalFunctoriality

variable {R : Type u} [CommRing R]

/-- If `M` is a coprime `R`-module and `N` is any `R`-module, then `M →ₗ[R] N` is a prime
`R`-module. -/
theorem IsCoprimeModule.hom {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsCoprimeModule R M] : IsPrimeModule R (M →ₗ[R] N) :=
  isPrimeModule_iff_forall_isIdealPrime.mpr fun _ ↦ IsIdealCoprime.hom

/-- If `N : Type v` is a cogenerator and `M →ₗ[R] N` is a prime `R`-module, then `M : Type v` is a
coprime `R`-module. -/
theorem isCoprimeModule_of_isPrimeModule_hom {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [PaperLib.Module.IsCogenerator R N]
    [IsPrimeModule R (M →ₗ[R] N)] :
    IsCoprimeModule R M :=
  isCoprimeModule_iff_forall_isIdealCoprime.mpr fun _ ↦ isIdealCoprime_of_isIdealPrime_hom (N := N)

/-- For any cogenerator `N : Type v` and `M : Type v`, `M →ₗ[R] N` is a prime `R`-module if and
only if `M` is a coprime `R`-module. -/
theorem isPrimeModule_hom_iff {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [PaperLib.Module.IsCogenerator R N] :
    IsPrimeModule R (M →ₗ[R] N) ↔ IsCoprimeModule R M :=
  ⟨fun _ ↦ isCoprimeModule_of_isPrimeModule_hom (N := N), fun _ ↦ IsCoprimeModule.hom⟩

/-- Over a Noetherian commutative ring `R`, if `N : Type v` is an injective `R`-module and
`M : Type v` is a prime `R`-module, then `M →ₗ[R] N` is a coprime `R`-module. -/
theorem IsPrimeModule.hom_isCoprimeModule {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsNoetherianRing R] [Module.Injective R N] [IsPrimeModule R M] :
    IsCoprimeModule R (M →ₗ[R] N) :=
  isCoprimeModule_iff_forall_isIdealCoprime.mpr fun I ↦
    IsIdealPrime.hom_isIdealCoprime (IsNoetherian.noetherian I)

/-- Over a Noetherian commutative ring `R` and any injective cogenerator `N : Type v`, `M →ₗ[R] N`
is a coprime `R`-module if and only if `M : Type v` is a prime `R`-module. -/
theorem isCoprimeModule_hom_iff {M N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsNoetherianRing R] [Module.Injective R N]
    [PaperLib.Module.IsCogenerator R N] :
    IsCoprimeModule R (M →ₗ[R] N) ↔ IsPrimeModule R M := by
  simp only [isCoprimeModule_iff_forall_isIdealCoprime, isPrimeModule_iff_forall_isIdealPrime]
  exact forall_congr' fun I ↦ isIdealCoprime_hom_iff (IsNoetherian.noetherian I)

section GlobalCogeneratorAndProgenerator

/-- Every cogenerator `R`-module that is reduced is coreduced. -/
theorem isCoreducedModule_of_isReducedModule {N : Type v} [AddCommGroup N] [Module R N]
    [PaperLib.Module.IsCogenerator R N] [Module.IsReducedModule R N] :
    Module.IsCoreducedModule R N :=
  ⟨fun _ ↦ isIdealCoreduced_of_isIdealReduced⟩

/-- Every cogenerator `R`-module that is weakly prime is weakly coprime. -/
theorem isWeaklyCoprimeModule_of_isWeaklyPrimeModule {N : Type v} [AddCommGroup N] [Module R N]
    [PaperLib.Module.IsCogenerator R N] [IsWeaklyPrimeModule R N] : IsWeaklyCoprimeModule R N :=
  isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime.mpr fun _ _ ↦
    isIdealPairCoprime_of_isIdealPairPrime

/-- Every generator `R`-module that is coreduced is reduced. -/
theorem isReducedModule_of_isGenerator {M : Type v} [AddCommGroup M] [Module R M]
    [TauCeti.Module.IsGenerator R M] [Module.IsCoreducedModule R M] : Module.IsReducedModule R M :=
  ⟨fun _ ↦ isIdealReduced_of_isGenerator⟩

/-- Every generator `R`-module that is weakly coprime is weakly prime. -/
theorem isWeaklyPrimeModule_of_isGenerator {M : Type v} [AddCommGroup M] [Module R M]
    [TauCeti.Module.IsGenerator R M] [IsWeaklyCoprimeModule R M] : IsWeaklyPrimeModule R M :=
  isWeaklyPrimeModule_iff_forall_isIdealPairPrime.mpr fun _ _ ↦ isIdealPairPrime_of_isGenerator

/-- Every progenerator `R`-module that is coreduced is reduced. -/
theorem isReducedModule_of_isProgenerator {M : Type v} [AddCommGroup M] [Module R M]
    [Module.IsProgenerator R M] [Module.IsCoreducedModule R M] : Module.IsReducedModule R M :=
  have : TauCeti.Module.IsGenerator R M := Module.IsProgenerator.toIsGenerator
  isReducedModule_of_isGenerator

/-- Every progenerator `R`-module that is weakly coprime is weakly prime. -/
theorem isWeaklyPrimeModule_of_isProgenerator {M : Type v} [AddCommGroup M] [Module R M]
    [Module.IsProgenerator R M] [IsWeaklyCoprimeModule R M] : IsWeaklyPrimeModule R M :=
  have : TauCeti.Module.IsGenerator R M := Module.IsProgenerator.toIsGenerator
  isWeaklyPrimeModule_of_isGenerator

end GlobalCogeneratorAndProgenerator

end GlobalFunctoriality

/-! ### 5. Concrete joint examples over `ℤ` -/

section Witnesses

private lemma smul_top_span_two_zmod_eq (x : ℤ) :
    (Ideal.span {(x : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) = ⊥ ∨
      (Ideal.span {(x : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) = ⊤ := by
  by_cases h2 : (2 : ℤ) ∣ x
  · left
    rw [ideal_smul_top_eq_bot_iff]
    intro a ha q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨k, rfl⟩ := h2
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) ((2 * k * c) * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨k * c * r, by ring⟩
  · right
    rw [eq_top_iff]
    intro q _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hx_odd : x % 2 = 1 := by omega
    let u : ℤ := 1
    let v : ℤ := (1 - x) / 2
    have huv : x * u + 2 * v = 1 := by omega
    have heq : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) r =
        x • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (u * r) := by
      change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) r =
        Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (x * (u * r))
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨v * r, ?_⟩
      calc r - x * (u * r) = r * (1 - x * u) := by ring
        _ = r * (2 * v) := by rw [← huv]; ring
        _ = 2 * (v * r) := by ring
    rw [heq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top

/-- `ℤ ⧸ (2)` is simultaneously a nontrivial prime and coprime `ℤ`-module. -/
theorem isPrimeModule_and_isCoprimeModule_quotient_two_int :
    Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      IsPrimeModule ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      IsCoprimeModule ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  refine ⟨Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨k, hk⟩ := htop
      omega,
    ?_, ⟨fun r ↦ by
      rw [← span_singleton_smul_eq_pointwise_smul]
      exact smul_top_span_two_zmod_eq r⟩⟩
  have hp : (Ideal.span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  exact isPrimeSubmodule_iff.mp
    (isPrimeSubmodule_and_ne_top_iff.mpr (Submodule.isPrime_iff_idealIsPrime.mpr hp)).1

/-- Over the Noetherian ring `ℤ`, `Hom_ℤ(ℤ ⧸ (2), ℚ ⧸ ℤ)` is nontrivial, prime, and coprime. -/
theorem hom_quotient_two_rat_quotient_one_witness :
    Nontrivial ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (ℚ ⧸ (1 : Submodule ℤ ℚ))) ∧
      IsPrimeModule ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (ℚ ⧸ (1 : Submodule ℤ ℚ))) ∧
      IsCoprimeModule ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (ℚ ⧸ (1 : Submodule ℤ ℚ))) := by
  have : Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) := PaperLib.Rat.injective_int_quotient_one
  obtain ⟨hnt, hprime, hcop⟩ := isPrimeModule_and_isCoprimeModule_quotient_two_int
  have hsub : ¬ Subsingleton ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (ℚ ⧸ (1 : Submodule ℤ ℚ))) := by
    rw [PaperLib.Module.IsCogenerator.subsingleton_hom_iff (E := ℚ ⧸ (1 : Submodule ℤ ℚ))]
    exact not_subsingleton _
  exact ⟨not_subsingleton_iff_nontrivial.mp hsub, IsCoprimeModule.hom,
    IsPrimeModule.hom_isCoprimeModule⟩

/-- The rank-2 free `ℤ`-module `Fin 2 → ℤ` is a non-cyclic progenerator satisfying
`IsWeaklyPrimeModule` (in fact `IsPrimeModule`). -/
theorem progenerator_fin_two_int_witness :
    Module.IsProgenerator ℤ (Fin 2 → ℤ) ∧
      IsPrimeModule ℤ (Fin 2 → ℤ) ∧ IsWeaklyPrimeModule ℤ (Fin 2 → ℤ) := by
  have hprime : IsPrimeModule ℤ (Fin 2 → ℤ) := by
    rw [isPrimeModule_iff_forall_smul_eq_zero]
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inr (by subst hr; simp)
    · refine Or.inl (funext fun i ↦ ?_)
      have hri := congrFun hrx i
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hri
      exact (mul_eq_zero.mp hri).resolve_left hr
  exact ⟨inferInstance, hprime, inferInstance⟩

end Witnesses

end Papers.arxiv_2602_18804
