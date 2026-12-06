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

public import PaperLib.RingTheory.AdicCompletion.TorsionAdjunction
public import Papers.arxiv_2602_18804.CoprimeModules
public import Papers.arxiv_2602_18804.PrimeModules

/-!
# Greenlees–May Duality and Matlis–Greenlees–May Equivalence for Locally Prime Modules

Formalizes Section 1.5 and Section 4 of Sholastica Luambano and David Ssevviiri, *Locally prime
modules* (`arXiv:2602.18804v1`), restricting the unconditional module-level Greenlees–May
adjunction between `I`-adic completion `Λ_I` and `I`-power torsion `Γ_I` (from `I`-coreduced and
`I`-reduced modules) to the full subcategories of `I`-coprime and `I`-prime modules, and
establishing the five-way module-level and categorical Matlis–Greenlees–May equivalence without
Noetherian, finite-generation, or weak proregularity assumptions on `R` or `I`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2602_18804`:

- `Papers.arxiv_2602_18804.idealPrimeObjProp`,
  `Papers.arxiv_2602_18804.idealCoprimeObjProp`,
  `Papers.arxiv_2602_18804.idealPrimeObjProp_le_idealReducedObjProp`,
  `Papers.arxiv_2602_18804.idealCoprimeObjProp_le_idealCoreducedObjProp`:
  full-subcategory `ObjectProperty` predicates on `ModuleCat.{v} R` cutting out `I`-prime and
  `I`-coprime modules together with their inclusion relations into `Module.idealReducedObjProp`
  and `Module.idealCoreducedObjProp`.
- `Papers.arxiv_2602_18804.IsIdealPrime.instIsIdealCoprimePowerTorsion`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.instIsIdealPrimeAdicCompletion`,
  `Papers.arxiv_2602_18804.powerTorsionFunctorToCoprime`,
  `Papers.arxiv_2602_18804.adicCompletionFunctorToPrime`:
  preservation of local primality/coprimality by `Γ_I` and `Λ_I`, and the restricted functors
  between `(idealPrimeObjProp I).FullSubcategory` and `(idealCoprimeObjProp I).FullSubcategory`.
- `Papers.arxiv_2602_18804.adicCompletionCoprimeHomEquivPowerTorsionPrimeHom`,
  `Papers.arxiv_2602_18804.adicCompletionCoprimeAdjunctionPowerTorsionPrime`,
  `Papers.arxiv_2602_18804.instIsLeftAdjointAdicCompletionFunctorToPrime`,
  `Papers.arxiv_2602_18804.instIsRightAdjointPowerTorsionFunctorToCoprime`,
  `Papers.arxiv_2602_18804.ιOfLECompAdicCompletionFunctorToReducedIsoPrime`,
  `Papers.arxiv_2602_18804.ιOfLECompPowerTorsionFunctorToCoreducedIsoCoprime`:
  multi-universe `R`-linear Greenlees–May hom-equivalence
  `(AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N)` for `I`-coprime `M` and
  `I`-prime `N`, categorical adjunction
  `adicCompletionFunctorToPrime I ⊣ powerTorsionFunctorToCoprime I`, left/right adjoint typeclass
  instances, and commutative-square natural isomorphisms with the `(I-cor, I-red)` adjunction.
- `Papers.arxiv_2602_18804.powerTorsion_eq_torsionBySet_of_smul_top_eq_bot`,
  `Papers.arxiv_2602_18804.powerTorsion_eq_top_of_smul_top_eq_bot`,
  `Papers.arxiv_2602_18804.bijective_of_adicCompletion_of_smul_top_eq_bot`,
  `Papers.arxiv_2602_18804.isAdicComplete_of_smul_top_eq_bot`,
  `Papers.arxiv_2602_18804.adicCompletionHomEquivPowerTorsionHomOfSmulTopEqBot`,
  `Papers.arxiv_2602_18804.isIdealPrime_span_two_int`,
  `Papers.arxiv_2602_18804.powerTorsion_span_two_int_eq_bot`,
  `Papers.arxiv_2602_18804.adicCompletionSpanTwoQuotientHomEquivPowerTorsionInt`:
  explicit `I • ⊤ = ⊥` specialization of the adjunction and concrete arithmetic specialization
  over `ℤ` at `I = Ideal.span {(2 : ℤ)}`.
- `Papers.arxiv_2602_18804.isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot`,
  `Papers.arxiv_2602_18804.isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot`,
  `isIdealPrime_and_powerTorsion_eq_top_iff_isIdealCoprime_and_isAdicComplete`,
  `Papers.arxiv_2602_18804.mgm_locally_prime_tfae`,
  `Papers.arxiv_2602_18804.idealCoprimeCompleteObjProp`,
  `Papers.arxiv_2602_18804.idealPrimeTorsionObjProp`,
  `Papers.arxiv_2602_18804.adicCompletionFunctorToPrimeTorsion`,
  `Papers.arxiv_2602_18804.powerTorsionFunctorToCoprimeComplete`,
  `Papers.arxiv_2602_18804.adicCompletionCoprimeCompleteAdjunctionPrimeTorsion`,
  `Papers.arxiv_2602_18804.mgmCoprimeCompleteEquivPrimeTorsion`:
  five-way Matlis–Greenlees–May `List.TFAE` characterization and full-subcategory equivalence
  `(idealCoprimeCompleteObjProp I).FullSubcategory ≌
  (idealPrimeTorsionObjProp I).FullSubcategory`.

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`):
  - Section 1.5 (Eq. (1), lines 218–229):
    `Papers.arxiv_2602_18804.adicCompletionCoprimeHomEquivPowerTorsionPrimeHom`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeAdjunctionPowerTorsionPrime`,
    `Papers.arxiv_2602_18804.instIsLeftAdjointAdicCompletionFunctorToPrime`,
    `Papers.arxiv_2602_18804.instIsRightAdjointPowerTorsionFunctorToCoprime`.
  - Section 4, opening paragraph (lines 603–606):
    `Papers.arxiv_2602_18804.idealPrimeObjProp`,
    `Papers.arxiv_2602_18804.idealCoprimeObjProp` (together with
    `Module.idealReducedObjProp` and `Module.idealCoreducedObjProp` from
    `PaperLib.RingTheory.AdicCompletion.TorsionAdjunction`).
  - Proposition 4.1 (Eqs. (4)–(5), lines 609–623):
    `Papers.arxiv_2602_18804.IsIdealPrime.instIsIdealCoprimePowerTorsion`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.instIsIdealPrimeAdicCompletion`,
    `Papers.arxiv_2602_18804.powerTorsionFunctorToCoprime`,
    `Papers.arxiv_2602_18804.adicCompletionFunctorToPrime`.
  - Equations (6)–(7) (lines 636–642):
    `Ideal.powerTorsionFunctorToCoreduced`, `Ideal.adicCompletionFunctorToReduced`,
    `Ideal.adicCompletionCoreducedAdjunctionPowerTorsionReduced`
    (`PaperLib.RingTheory.AdicCompletion.TorsionAdjunction`).
  - Theorem 4.1 & Chart 3 (lines 645–677):
    `Papers.arxiv_2602_18804.idealPrimeObjProp_le_idealReducedObjProp`,
    `Papers.arxiv_2602_18804.idealCoprimeObjProp_le_idealCoreducedObjProp`,
    `Papers.arxiv_2602_18804.ιOfLECompAdicCompletionFunctorToReducedIsoPrime`,
    `Papers.arxiv_2602_18804.ιOfLECompPowerTorsionFunctorToCoreducedIsoCoprime`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeAdjunctionPowerTorsionPrime`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeAdjunctionPowerTorsionPrime_unit_app_hom_hom`,
    `adicCompletionCoprimeAdjunctionPowerTorsionPrime_counit_app_hom_hom`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeAdjunctionPowerTorsionPrime_homEquiv_hom_hom`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeHomEquivPowerTorsionPrimeHom`.
  - Example 4.1 (lines 680–682):
    `Papers.arxiv_2602_18804.isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot` (`Defs`),
    `Papers.arxiv_2602_18804.powerTorsion_eq_torsionBySet_of_smul_top_eq_bot`,
    `Papers.arxiv_2602_18804.powerTorsion_eq_top_of_smul_top_eq_bot`,
    `Papers.arxiv_2602_18804.bijective_of_adicCompletion_of_smul_top_eq_bot`,
    `Papers.arxiv_2602_18804.isAdicComplete_of_smul_top_eq_bot`,
    `Papers.arxiv_2602_18804.adicCompletionHomEquivPowerTorsionHomOfSmulTopEqBot`,
    `Papers.arxiv_2602_18804.isIdealPrime_span_two_int`,
    `Papers.arxiv_2602_18804.powerTorsion_span_two_int_eq_bot`,
    `Papers.arxiv_2602_18804.adicCompletionSpanTwoQuotientHomEquivPowerTorsionInt`.
  - Theorem 4.2 (lines 689–701):
    `Papers.arxiv_2602_18804.isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot`,
    `Papers.arxiv_2602_18804.isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot`,
    `isIdealPrime_and_powerTorsion_eq_top_iff_isIdealCoprime_and_isAdicComplete`,
    `Papers.arxiv_2602_18804.mgm_locally_prime_tfae`,
    `Papers.arxiv_2602_18804.idealCoprimeCompleteObjProp`,
    `Papers.arxiv_2602_18804.idealPrimeTorsionObjProp`,
    `Papers.arxiv_2602_18804.adicCompletionFunctorToPrimeTorsion`,
    `Papers.arxiv_2602_18804.powerTorsionFunctorToCoprimeComplete`,
    `Papers.arxiv_2602_18804.adicCompletionCoprimeCompleteAdjunctionPrimeTorsion`,
    `Papers.arxiv_2602_18804.mgmCoprimeCompleteEquivPrimeTorsion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18804

universe u v w v' w'

open CategoryTheory

/-! ### 1. Module-level `Γ_I` / `Λ_I` preservation and Greenlees–May hom-equivalence -/

section ModuleLevelGM

variable {R : Type u} [CommRing R]

/-- If `M` is an `I`-prime `R`-module, then its `I`-power torsion submodule `I.powerTorsion M` is
an `I`-coprime `R`-module. -/
instance IsIdealPrime.instIsIdealCoprimePowerTorsion {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealPrime I M] : IsIdealCoprime I (I.powerTorsion M) :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (Module.IsIdealReduced.smul_top_powerTorsion_eq_bot (I := I) (M := M))).2

/-- If `M` is an `I`-coprime `R`-module, then its `I`-adic completion `AdicCompletion I M` is an
`I`-prime `R`-module. -/
instance IsIdealCoprime.instIsIdealPrimeAdicCompletion {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] [IsIdealCoprime I M] : IsIdealPrime I (AdicCompletion I M) :=
  (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot
    (Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot (I := I) (M := M))).1

/-- Module-level Greenlees–May hom-isomorphism for locally coprime and locally prime modules: for
any `I`-coprime `R`-module `M` and any `I`-prime `R`-module `N` (over an arbitrary commutative
ring `R` and arbitrary ideal `I`), precomposition with `AdicCompletion.of I M` induces an
`R`-linear equivalence `(AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adicCompletionCoprimeHomEquivPowerTorsionPrimeHom (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [IsIdealCoprime I M] (N : Type w) [AddCommGroup N] [Module R N]
    [IsIdealPrime I N] :
    (AdicCompletion I M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] I.powerTorsion N) :=
  Module.adicCompletionHomEquivPowerTorsionHom I M N

/-- Definitional unfolding of `adicCompletionCoprimeHomEquivPowerTorsionPrimeHom`. -/
theorem adicCompletionCoprimeHomEquivPowerTorsionPrimeHom_def (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [IsIdealCoprime I M] (N : Type w) [AddCommGroup N] [Module R N]
    [IsIdealPrime I N] :
    adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N =
      Module.adicCompletionHomEquivPowerTorsionHom I M N :=
  rfl

/-- Explicit subtype formula for `adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N ψ m`. -/
@[simp]
theorem adicCompletionCoprimeHomEquivPowerTorsionPrimeHom_apply {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] [IsIdealCoprime I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealPrime I N] (ψ : AdicCompletion I M →ₗ[R] N) (m : M) :
    adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N ψ m =
      ⟨ψ (AdicCompletion.of I M m), Module.IsIdealCoreduced.apply_of_mem_powerTorsion ψ m⟩ :=
  rfl

/-- Pointwise evaluation of `adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N ψ m` inside
`N`. -/
@[simp, grind =]
theorem coe_adicCompletionCoprimeHomEquivPowerTorsionPrimeHom_apply {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] [IsIdealCoprime I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealPrime I N] (ψ : AdicCompletion I M →ₗ[R] N) (m : M) :
    (adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N ψ m : N) =
      ψ (AdicCompletion.of I M m) :=
  rfl

/-- Pointwise action of `(adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N).symm φ` on
`AdicCompletion.of I M m`. -/
@[simp, grind =]
theorem adicCompletionCoprimeHomEquivPowerTorsionPrimeHom_symm_of {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] [IsIdealCoprime I M] {N : Type w} [AddCommGroup N] [Module R N]
    [IsIdealPrime I N] (φ : M →ₗ[R] I.powerTorsion N) (m : M) :
    (adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N).symm φ
      (AdicCompletion.of I M m) = (φ m : N) :=
  rfl

/-- Naturality of `adicCompletionCoprimeHomEquivPowerTorsionPrimeHom` in both the `I`-coprime
source `M` and the `I`-prime target `N`. -/
theorem adicCompletionCoprimeHomEquivPowerTorsionPrimeHom_naturality {I : Ideal R}
    {M' : Type v'} [AddCommGroup M'] [Module R M'] [IsIdealCoprime I M']
    {M : Type v} [AddCommGroup M] [Module R M] [IsIdealCoprime I M]
    {N : Type w} [AddCommGroup N] [Module R N] [IsIdealPrime I N]
    {N' : Type w'} [AddCommGroup N'] [Module R N'] [IsIdealPrime I N']
    (f : M' →ₗ[R] M) (g : N →ₗ[R] N') (ψ : AdicCompletion I M →ₗ[R] N) :
    adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M' N'
        (g ∘ₗ ψ ∘ₗ (AdicCompletion.map I f).restrictScalars R) =
      (g.restrict fun _ hx ↦ I.map_powerTorsion_le g (Submodule.mem_map_of_mem hx)) ∘ₗ
        adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M N ψ ∘ₗ f :=
  Module.adicCompletionHomEquivPowerTorsionHom_naturality f g ψ

end ModuleLevelGM

/-! ### 2. Module-level five-way MGM characterization and `I • ⊤ = ⊥` / `ℤ` examples -/

section ModuleLevelMGMAndExamples

variable {R : Type u} [CommRing R]

/-- An `R`-module `M` is both `I`-prime and `I`-torsion (`I.powerTorsion M = ⊤`) if and only if
`I • (⊤ : Submodule R M) = ⊥`. -/
theorem isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] :
    (IsIdealPrime I M ∧ I.powerTorsion M = ⊤) ↔ I • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun ⟨_, htor⟩ ↦
      Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mp ⟨inferInstance, htor⟩,
    fun hbot ↦ ⟨(isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot hbot).1,
      (Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr hbot).2⟩⟩

/-- An `R`-module `M` is both `I`-coprime and `I`-adically complete (`IsAdicComplete I M`) if and
only if `I • (⊤ : Submodule R M) = ⊥`. -/
theorem isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] :
    (IsIdealCoprime I M ∧ IsAdicComplete I M) ↔ I • (⊤ : Submodule R M) = ⊥ := by
  refine ⟨fun ⟨_, hcomp⟩ ↦
      Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.mp ⟨inferInstance, hcomp⟩,
    fun hbot ↦ ⟨(isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot hbot).2,
      (Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.mpr hbot).2⟩⟩

/-- An `R`-module `M` is `I`-prime and `I`-torsion if and only if `M` is `I`-coprime and
`I`-adically complete. -/
theorem isIdealPrime_and_powerTorsion_eq_top_iff_isIdealCoprime_and_isAdicComplete {I : Ideal R}
    {M : Type v} [AddCommGroup M] [Module R M] :
    (IsIdealPrime I M ∧ I.powerTorsion M = ⊤) ↔ (IsIdealCoprime I M ∧ IsAdicComplete I M) :=
  isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot.trans
    isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot.symm

/-- Five-way module-level Matlis–Greenlees–May characterization for locally prime and locally
coprime modules over an arbitrary commutative ring `R` and arbitrary ideal `I`. -/
theorem mgm_locally_prime_tfae (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] :
    List.TFAE
      [ IsIdealPrime I M ∧ I.powerTorsion M = ⊤,
        IsIdealCoprime I M ∧ IsAdicComplete I M,
        Module.IsIdealReduced I M ∧ I.powerTorsion M = ⊤,
        Module.IsIdealCoreduced I M ∧ IsAdicComplete I M,
        I • (⊤ : Submodule R M) = ⊥ ] := by
  tfae_have 1 ↔ 5 := isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot
  tfae_have 2 ↔ 5 := isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot
  tfae_have 3 ↔ 5 := Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot
  tfae_have 4 ↔ 5 := Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot
  tfae_finish

/-- When `I • (⊤ : Submodule R M) = ⊥`, the `I`-power torsion submodule `I.powerTorsion M`
coincides with `Submodule.torsionBySet R M I`. -/
theorem powerTorsion_eq_torsionBySet_of_smul_top_eq_bot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] (hM : I • (⊤ : Submodule R M) = ⊥) :
    I.powerTorsion M = Submodule.torsionBySet R M I := by
  have : Module.IsIdealReduced I M := Module.IsIdealReduced.of_smul_top_eq_bot hM
  exact Module.IsIdealReduced.powerTorsion_eq_torsionBySet

/-- When `I • (⊤ : Submodule R M) = ⊥`, `M` is `I`-torsion (`I.powerTorsion M = ⊤`). -/
theorem powerTorsion_eq_top_of_smul_top_eq_bot {I : Ideal R} {M : Type v} [AddCommGroup M]
    [Module R M] (hM : I • (⊤ : Submodule R M) = ⊥) : I.powerTorsion M = ⊤ :=
  (isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr hM).2

/-- When `I • (⊤ : Submodule R N) = ⊥`, `N` is `I`-adically complete (`IsAdicComplete I N`). -/
theorem isAdicComplete_of_smul_top_eq_bot {I : Ideal R} {N : Type w} [AddCommGroup N] [Module R N]
    (hN : I • (⊤ : Submodule R N) = ⊥) : IsAdicComplete I N :=
  (isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot.mpr hN).2

/-- When `I • (⊤ : Submodule R N) = ⊥`, the canonical completion map `AdicCompletion.of I N` is
bijective (`AdicCompletion I N ≃ₗ[R] N`). -/
theorem bijective_of_adicCompletion_of_smul_top_eq_bot {I : Ideal R} {N : Type w} [AddCommGroup N]
    [Module R N] (hN : I • (⊤ : Submodule R N) = ⊥) :
    Function.Bijective (AdicCompletion.of I N) := by
  have : IsAdicComplete I N := isAdicComplete_of_smul_top_eq_bot hN
  exact AdicCompletion.of_bijective_iff.mpr inferInstance

/-- Explicit Greenlees–May `R`-linear hom-equivalence `(AdicCompletion I N →ₗ[R] M) ≃ₗ[R]
(N →ₗ[R] I.powerTorsion M)` for any two `R`-modules `M` and `N` annihilated by `I`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adicCompletionHomEquivPowerTorsionHomOfSmulTopEqBot {I : Ideal R} {M : Type v}
    [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (hM : I • (⊤ : Submodule R M) = ⊥) (hN : I • (⊤ : Submodule R N) = ⊥) :
    (AdicCompletion I N →ₗ[R] M) ≃ₗ[R] (N →ₗ[R] I.powerTorsion M) :=
  have : IsIdealPrime I M := (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot hM).1
  have : IsIdealCoprime I N := (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot hN).2
  adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I N M

end ModuleLevelMGMAndExamples

section ConcreteIntSanityCheck

/-- `ℤ` is `(2)`-prime as a `ℤ`-module (a non-annihilated concrete `I`-prime witness). -/
theorem isIdealPrime_span_two_int : IsIdealPrime (Ideal.span {(2 : ℤ)}) ℤ := by
  have : IsPrimeModule ℤ ℤ := (isPrimeModule_self_iff_isDomain ℤ).mpr inferInstance
  infer_instance

/-- The `(2)`-power torsion submodule of `ℤ` is `⊥` (`Γ_{(2)}(ℤ) = 0`). -/
theorem powerTorsion_span_two_int_eq_bot : (Ideal.span {(2 : ℤ)}).powerTorsion ℤ = ⊥ := by
  have : IsIdealPrime (Ideal.span {(2 : ℤ)}) ℤ := isIdealPrime_span_two_int
  rw [Module.IsIdealReduced.powerTorsion_eq_torsionBySet, eq_bot_iff]
  intro m hm
  rw [Submodule.mem_torsionBySet_iff] at hm
  have h2m : (2 : ℤ) * m = 0 := hm ⟨2, Ideal.mem_span_singleton_self 2⟩
  exact (Submodule.mem_bot ℤ).mpr (by omega)

/-- `ℤ ⧸ Ideal.span {(2 : ℤ)}` is `(2)`-coprime as a `ℤ`-module. -/
theorem isIdealCoprime_span_two_quotient_two_int :
    IsIdealCoprime (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  refine (isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot ?_).2
  rw [ideal_smul_top_eq_bot_iff]
  intro a ha q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (a * x) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right x _ ha)

/-- Concrete non-annihilated Greenlees–May hom-equivalence pairing the `(2)`-coprime module
`ℤ ⧸ (2)` with the non-annihilated `(2)`-prime module `ℤ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adicCompletionSpanTwoQuotientHomEquivPowerTorsionInt :
    (AdicCompletion (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] ℤ) ≃ₗ[ℤ]
      ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] (Ideal.span {(2 : ℤ)}).powerTorsion ℤ) :=
  have : IsIdealCoprime (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    isIdealCoprime_span_two_quotient_two_int
  have : IsIdealPrime (Ideal.span {(2 : ℤ)}) ℤ := isIdealPrime_span_two_int
  adicCompletionCoprimeHomEquivPowerTorsionPrimeHom (Ideal.span {(2 : ℤ)})
    (ℤ ⧸ Ideal.span {(2 : ℤ)}) ℤ

end ConcreteIntSanityCheck

/-! ### 3. Full-subcategory `ObjectProperty` predicates on `ModuleCat` -/

section ObjProps

variable {R : Type u} [CommRing R]

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `I`-prime `R`-modules. -/
@[expose, nolint defsWithUnderscore]
def idealPrimeObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealPrime I M

/-- Definitional unfolding of `idealPrimeObjProp`. -/
theorem idealPrimeObjProp_def (I : Ideal R) :
    idealPrimeObjProp.{u, v} I = fun M : ModuleCat.{v} R ↦ IsIdealPrime I M := rfl

/-- Evaluation of `idealPrimeObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealPrimeObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealPrimeObjProp I M ↔ IsIdealPrime I M := Iff.rfl

/-- Objects in `(idealPrimeObjProp I).FullSubcategory` carry an `IsIdealPrime I` instance. -/
instance instIsIdealPrimeFullSubcategoryObj {I : Ideal R}
    (N : (idealPrimeObjProp.{u, v} I).FullSubcategory) : IsIdealPrime I N.obj :=
  N.property

/-- Inclusion `idealPrimeObjProp I ≤ Module.idealReducedObjProp I`: every `I`-prime module is
`I`-reduced. -/
theorem idealPrimeObjProp_le_idealReducedObjProp (I : Ideal R) :
    idealPrimeObjProp.{u, v} I ≤ Module.idealReducedObjProp.{u, v} I :=
  fun M hM ↦ @IsIdealPrime.toIsIdealReduced R M _ _ _ I hM

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `I`-coprime `R`-modules. -/
@[expose, nolint defsWithUnderscore]
def idealCoprimeObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealCoprime I M

/-- Definitional unfolding of `idealCoprimeObjProp`. -/
theorem idealCoprimeObjProp_def (I : Ideal R) :
    idealCoprimeObjProp.{u, v} I = fun M : ModuleCat.{v} R ↦ IsIdealCoprime I M := rfl

/-- Evaluation of `idealCoprimeObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealCoprimeObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealCoprimeObjProp I M ↔ IsIdealCoprime I M := Iff.rfl

/-- Objects in `(idealCoprimeObjProp I).FullSubcategory` carry an `IsIdealCoprime I` instance. -/
instance instIsIdealCoprimeFullSubcategoryObj {I : Ideal R}
    (M : (idealCoprimeObjProp.{u, v} I).FullSubcategory) : IsIdealCoprime I M.obj :=
  M.property

/-- Inclusion `idealCoprimeObjProp I ≤ Module.idealCoreducedObjProp I`: every `I`-coprime module
is `I`-coreduced. -/
theorem idealCoprimeObjProp_le_idealCoreducedObjProp (I : Ideal R) :
    idealCoprimeObjProp.{u, v} I ≤ Module.idealCoreducedObjProp.{u, v} I :=
  fun M hM ↦ @IsIdealCoprime.toIsIdealCoreduced R M _ _ _ I hM

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `R`-modules that are both `I`-coprime
and `I`-adically complete. -/
@[expose, nolint defsWithUnderscore]
def idealCoprimeCompleteObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealCoprime I M ∧ IsAdicComplete I M

/-- Definitional unfolding of `idealCoprimeCompleteObjProp`. -/
theorem idealCoprimeCompleteObjProp_def (I : Ideal R) :
    idealCoprimeCompleteObjProp.{u, v} I =
      fun M : ModuleCat.{v} R ↦ IsIdealCoprime I M ∧ IsAdicComplete I M := rfl

/-- Evaluation of `idealCoprimeCompleteObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealCoprimeCompleteObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealCoprimeCompleteObjProp I M ↔ IsIdealCoprime I M ∧ IsAdicComplete I M := Iff.rfl

/-- Inclusion `idealCoprimeCompleteObjProp I ≤ idealCoprimeObjProp I`. -/
theorem idealCoprimeCompleteObjProp_le_idealCoprimeObjProp (I : Ideal R) :
    idealCoprimeCompleteObjProp.{u, v} I ≤ idealCoprimeObjProp.{u, v} I := fun _ h ↦ h.1

/-- Inclusion `idealCoprimeCompleteObjProp I ≤ Module.idealCoreducedObjProp I`. -/
theorem idealCoprimeCompleteObjProp_le_idealCoreducedObjProp (I : Ideal R) :
    idealCoprimeCompleteObjProp.{u, v} I ≤ Module.idealCoreducedObjProp.{u, v} I :=
  (idealCoprimeCompleteObjProp_le_idealCoprimeObjProp I).trans
    (idealCoprimeObjProp_le_idealCoreducedObjProp I)

/-- Equality of `ObjectProperty` predicates: `idealCoprimeCompleteObjProp I` coincides with
`Module.idealCoreducedCompleteObjProp I`. -/
theorem idealCoprimeCompleteObjProp_eq_idealCoreducedCompleteObjProp (I : Ideal R) :
    idealCoprimeCompleteObjProp.{u, v} I = Module.idealCoreducedCompleteObjProp.{u, v} I := by
  ext M
  exact isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot.trans
    Module.isIdealCoreduced_and_isAdicComplete_iff_smul_top_eq_bot.symm

/-- Objects in `(idealCoprimeCompleteObjProp I).FullSubcategory` are `I`-coprime. -/
instance instIsIdealCoprimeCoprimeCompleteObj {I : Ideal R}
    (M : (idealCoprimeCompleteObjProp.{u, v} I).FullSubcategory) : IsIdealCoprime I M.obj :=
  M.property.1

/-- Objects in `(idealCoprimeCompleteObjProp I).FullSubcategory` are `I`-adically complete. -/
instance instIsAdicCompleteCoprimeCompleteObj {I : Ideal R}
    (M : (idealCoprimeCompleteObjProp.{u, v} I).FullSubcategory) : IsAdicComplete I M.obj :=
  M.property.2

/-- The `ObjectProperty` on `ModuleCat.{v} R` cutting out `R`-modules that are both `I`-prime and
`I`-torsion (`I.powerTorsion M = ⊤`). -/
@[expose, nolint defsWithUnderscore]
def idealPrimeTorsionObjProp (I : Ideal R) : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ IsIdealPrime I M ∧ I.powerTorsion M = ⊤

/-- Definitional unfolding of `idealPrimeTorsionObjProp`. -/
theorem idealPrimeTorsionObjProp_def (I : Ideal R) :
    idealPrimeTorsionObjProp.{u, v} I =
      fun M : ModuleCat.{v} R ↦ IsIdealPrime I M ∧ I.powerTorsion M = ⊤ := rfl

/-- Evaluation of `idealPrimeTorsionObjProp` on `M : ModuleCat.{v} R`. -/
@[simp, grind =]
theorem idealPrimeTorsionObjProp_iff {I : Ideal R} (M : ModuleCat.{v} R) :
    idealPrimeTorsionObjProp I M ↔ IsIdealPrime I M ∧ I.powerTorsion M = ⊤ := Iff.rfl

/-- Inclusion `idealPrimeTorsionObjProp I ≤ idealPrimeObjProp I`. -/
theorem idealPrimeTorsionObjProp_le_idealPrimeObjProp (I : Ideal R) :
    idealPrimeTorsionObjProp.{u, v} I ≤ idealPrimeObjProp.{u, v} I := fun _ h ↦ h.1

/-- Inclusion `idealPrimeTorsionObjProp I ≤ Module.idealReducedObjProp I`. -/
theorem idealPrimeTorsionObjProp_le_idealReducedObjProp (I : Ideal R) :
    idealPrimeTorsionObjProp.{u, v} I ≤ Module.idealReducedObjProp.{u, v} I :=
  (idealPrimeTorsionObjProp_le_idealPrimeObjProp I).trans
    (idealPrimeObjProp_le_idealReducedObjProp I)

/-- Equality of `ObjectProperty` predicates: `idealPrimeTorsionObjProp I` coincides with
`Module.idealReducedTorsionObjProp I`. -/
theorem idealPrimeTorsionObjProp_eq_idealReducedTorsionObjProp (I : Ideal R) :
    idealPrimeTorsionObjProp.{u, v} I = Module.idealReducedTorsionObjProp.{u, v} I := by
  ext M
  exact isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot.trans
    Module.isIdealReduced_and_powerTorsion_eq_top_iff_smul_top_eq_bot.symm

/-- Equality of `ObjectProperty` predicates: `idealPrimeTorsionObjProp I` coincides with
`idealCoprimeCompleteObjProp I`. -/
theorem idealPrimeTorsionObjProp_eq_idealCoprimeCompleteObjProp (I : Ideal R) :
    idealPrimeTorsionObjProp.{u, v} I = idealCoprimeCompleteObjProp.{u, v} I := by
  ext M
  exact isIdealPrime_and_powerTorsion_eq_top_iff_isIdealCoprime_and_isAdicComplete

/-- Objects in `(idealPrimeTorsionObjProp I).FullSubcategory` are `I`-prime. -/
instance instIsIdealPrimePrimeTorsionObj {I : Ideal R}
    (N : (idealPrimeTorsionObjProp.{u, v} I).FullSubcategory) : IsIdealPrime I N.obj :=
  N.property.1

end ObjProps

/-! ### 4. Categorical Greenlees–May adjunction and Matlis–Greenlees–May equivalence -/

section CategoricalGMAndMGM

variable {R : Type u} [CommRing R]

/-- Restriction of `I.powerTorsionFunctor` to a functor from `(idealPrimeObjProp I)` to
`(idealCoprimeObjProp I)` via `ObjectProperty.lift`. -/
@[expose, nolint defsWithUnderscore]
def powerTorsionFunctorToCoprime (I : Ideal R) :
    (idealPrimeObjProp.{u, u} I).FullSubcategory ⥤
      (idealCoprimeObjProp.{u, u} I).FullSubcategory :=
  (idealCoprimeObjProp.{u, u} I).lift
    ((idealPrimeObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
    fun N ↦ by change IsIdealCoprime I (I.powerTorsion N.obj); infer_instance

/-- Definitional unfolding of `powerTorsionFunctorToCoprime`. -/
theorem powerTorsionFunctorToCoprime_def (I : Ideal R) :
    powerTorsionFunctorToCoprime I =
      (idealCoprimeObjProp.{u, u} I).lift
        ((idealPrimeObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
        (fun N ↦ by change IsIdealCoprime I (I.powerTorsion N.obj); infer_instance) :=
  rfl

/-- Underlying `ModuleCat` object of `(powerTorsionFunctorToCoprime I).obj N`. -/
@[simp]
theorem powerTorsionFunctorToCoprime_obj_obj (I : Ideal R)
    (N : (idealPrimeObjProp.{u, u} I).FullSubcategory) :
    ((powerTorsionFunctorToCoprime I).obj N).obj = I.powerTorsionFunctor.obj N.obj := rfl

/-- Underlying `ModuleCat` morphism of `(powerTorsionFunctorToCoprime I).map g`. -/
@[simp]
theorem powerTorsionFunctorToCoprime_map_hom (I : Ideal R)
    {N N' : (idealPrimeObjProp.{u, u} I).FullSubcategory} (g : N ⟶ N') :
    ((powerTorsionFunctorToCoprime I).map g).hom = I.powerTorsionFunctor.map g.hom := rfl

/-- Restriction of `I.adicCompletionFunctor` to a functor from `(idealCoprimeObjProp I)` to
`(idealPrimeObjProp I)` via `ObjectProperty.lift`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adicCompletionFunctorToPrime (I : Ideal R) :
    (idealCoprimeObjProp.{u, u} I).FullSubcategory ⥤
      (idealPrimeObjProp.{u, u} I).FullSubcategory :=
  (idealPrimeObjProp.{u, u} I).lift
    ((idealCoprimeObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
    fun M ↦ by change IsIdealPrime I (AdicCompletion I M.obj); infer_instance

/-- Definitional unfolding of `adicCompletionFunctorToPrime`. -/
theorem adicCompletionFunctorToPrime_def (I : Ideal R) :
    adicCompletionFunctorToPrime I =
      (idealPrimeObjProp.{u, u} I).lift
        ((idealCoprimeObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
        (fun M ↦ by change IsIdealPrime I (AdicCompletion I M.obj); infer_instance) :=
  rfl

/-- Underlying `ModuleCat` object of `(adicCompletionFunctorToPrime I).obj M`. -/
@[simp]
theorem adicCompletionFunctorToPrime_obj_obj (I : Ideal R)
    (M : (idealCoprimeObjProp.{u, u} I).FullSubcategory) :
    ((adicCompletionFunctorToPrime I).obj M).obj = I.adicCompletionFunctor.obj M.obj := rfl

/-- Underlying `ModuleCat` morphism of `(adicCompletionFunctorToPrime I).map f`. -/
@[simp]
theorem adicCompletionFunctorToPrime_map_hom (I : Ideal R)
    {M M' : (idealCoprimeObjProp.{u, u} I).FullSubcategory} (f : M ⟶ M') :
    ((adicCompletionFunctorToPrime I).map f).hom = I.adicCompletionFunctor.map f.hom := rfl

/-- Commutative-square natural isomorphism witnessing that `adicCompletionFunctorToPrime I`
intertwines `I.adicCompletionFunctorToReduced` along `ObjectProperty.ιOfLE`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ιOfLECompAdicCompletionFunctorToReducedIsoPrime (I : Ideal R) :
    ObjectProperty.ιOfLE (idealCoprimeObjProp_le_idealCoreducedObjProp.{u, u} I) ⋙
        I.adicCompletionFunctorToReduced ≅
      adicCompletionFunctorToPrime I ⋙
        ObjectProperty.ιOfLE (idealPrimeObjProp_le_idealReducedObjProp.{u, u} I) :=
  I.ιOfLECompAdicCompletionFunctorToReducedIso
    (idealCoprimeObjProp_le_idealCoreducedObjProp I)
    (idealPrimeObjProp_le_idealReducedObjProp I)
    _

/-- Commutative-square natural isomorphism witnessing that `powerTorsionFunctorToCoprime I`
intertwines `I.powerTorsionFunctorToCoreduced` along `ObjectProperty.ιOfLE`. -/
@[expose, nolint defsWithUnderscore]
def ιOfLECompPowerTorsionFunctorToCoreducedIsoCoprime (I : Ideal R) :
    ObjectProperty.ιOfLE (idealPrimeObjProp_le_idealReducedObjProp.{u, u} I) ⋙
        I.powerTorsionFunctorToCoreduced ≅
      powerTorsionFunctorToCoprime I ⋙
        ObjectProperty.ιOfLE (idealCoprimeObjProp_le_idealCoreducedObjProp.{u, u} I) :=
  I.ιOfLECompPowerTorsionFunctorToCoreducedIso
    (idealCoprimeObjProp_le_idealCoreducedObjProp I)
    (idealPrimeObjProp_le_idealReducedObjProp I)
    _

/-- Categorical Greenlees–May adjunction `Λ_I ⊣ Γ_I` restricted to the full subcategories of
`I`-coprime modules and `I`-prime modules over an arbitrary commutative ring `R` and arbitrary
ideal `I`. -/
@[nolint defsWithUnderscore]
noncomputable def adicCompletionCoprimeAdjunctionPowerTorsionPrime (I : Ideal R) :
    adicCompletionFunctorToPrime I ⊣ powerTorsionFunctorToCoprime I :=
  I.restrictAdicCompletionCoreducedAdjunction
    (idealCoprimeObjProp_le_idealCoreducedObjProp I)
    (idealPrimeObjProp_le_idealReducedObjProp I)
    _ _

/-- `adicCompletionFunctorToPrime I` is a left adjoint (in particular, it preserves colimits and
is right exact on the full subcategory of `I`-coprime modules). -/
instance instIsLeftAdjointAdicCompletionFunctorToPrime (I : Ideal R) :
    (adicCompletionFunctorToPrime.{u} I).IsLeftAdjoint :=
  (adicCompletionCoprimeAdjunctionPowerTorsionPrime I).isLeftAdjoint

/-- `powerTorsionFunctorToCoprime I` is a right adjoint (in particular, it preserves limits on
the full subcategory of `I`-prime modules). -/
instance instIsRightAdjointPowerTorsionFunctorToCoprime (I : Ideal R) :
    (powerTorsionFunctorToCoprime.{u} I).IsRightAdjoint :=
  (adicCompletionCoprimeAdjunctionPowerTorsionPrime I).isRightAdjoint

/-- Underlying linear map of the unit of `adicCompletionCoprimeAdjunctionPowerTorsionPrime` at
`M`. -/
@[simp]
theorem adicCompletionCoprimeAdjunctionPowerTorsionPrime_unit_app_hom_hom (I : Ideal R)
    (M : (idealCoprimeObjProp.{u, u} I).FullSubcategory) :
    (((adicCompletionCoprimeAdjunctionPowerTorsionPrime I).unit.app M).hom).hom =
      Module.toPowerTorsionAdicCompletion I M.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_unit_app_hom_hom _ _ _ _ M

/-- Pointwise formula for the unit of `adicCompletionCoprimeAdjunctionPowerTorsionPrime` at
`M`. -/
theorem coe_adicCompletionCoprimeAdjunctionPowerTorsionPrime_unit_app_apply (I : Ideal R)
    (M : (idealCoprimeObjProp.{u, u} I).FullSubcategory) (m : M.obj) :
    (((adicCompletionCoprimeAdjunctionPowerTorsionPrime I).unit.app M).hom m).1 =
      AdicCompletion.of I M.obj m :=
  congrArg Subtype.val <| LinearMap.congr_fun
    (adicCompletionCoprimeAdjunctionPowerTorsionPrime_unit_app_hom_hom I M) m

/-- Underlying linear map of the counit of `adicCompletionCoprimeAdjunctionPowerTorsionPrime` at
`N`. -/
@[simp]
theorem adicCompletionCoprimeAdjunctionPowerTorsionPrime_counit_app_hom_hom (I : Ideal R)
    (N : (idealPrimeObjProp.{u, u} I).FullSubcategory) :
    (((adicCompletionCoprimeAdjunctionPowerTorsionPrime I).counit.app N).hom).hom =
      Module.fromAdicCompletionPowerTorsion I N.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_counit_app_hom_hom _ _ _ _ N

/-- Pointwise formula for the counit of `adicCompletionCoprimeAdjunctionPowerTorsionPrime` on
`AdicCompletion.of I _ y`. -/
theorem adicCompletionCoprimeAdjunctionPowerTorsionPrime_counit_app_of (I : Ideal R)
    (N : (idealPrimeObjProp.{u, u} I).FullSubcategory) (y : I.powerTorsion N.obj) :
    ((adicCompletionCoprimeAdjunctionPowerTorsionPrime I).counit.app N).hom
      (AdicCompletion.of I (I.powerTorsion N.obj) y) = (y : N.obj) :=
  LinearMap.congr_fun
    (adicCompletionCoprimeAdjunctionPowerTorsionPrime_counit_app_hom_hom I N)
    (AdicCompletion.of I (I.powerTorsion N.obj) y)

/-- Underlying linear map of `(adicCompletionCoprimeAdjunctionPowerTorsionPrime I).homEquiv`. -/
@[simp]
theorem adicCompletionCoprimeAdjunctionPowerTorsionPrime_homEquiv_hom_hom (I : Ideal R)
    (M : (idealCoprimeObjProp.{u, u} I).FullSubcategory)
    (N : (idealPrimeObjProp.{u, u} I).FullSubcategory)
    (ψ : (adicCompletionFunctorToPrime I).obj M ⟶ N) :
    ((((adicCompletionCoprimeAdjunctionPowerTorsionPrime I).homEquiv M N) ψ).hom).hom =
      adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M.obj N.obj ψ.hom.hom :=
  I.restrictAdicCompletionCoreducedAdjunction_homEquiv_hom_hom _ _ _ _ M N ψ

/-! ### 5. Full-subcategory Matlis–Greenlees–May equivalence for locally prime/coprime modules -/

/-- Restriction of `I.adicCompletionFunctor` to `(idealCoprimeCompleteObjProp I)` landing in
`(idealPrimeTorsionObjProp I)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def adicCompletionFunctorToPrimeTorsion (I : Ideal R) :
    (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory ⥤
      (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory :=
  (idealPrimeTorsionObjProp.{u, u} I).lift
    ((idealCoprimeCompleteObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
    fun M ↦ isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr
      (Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot (M := M.obj))

/-- Definitional unfolding of `adicCompletionFunctorToPrimeTorsion`. -/
theorem adicCompletionFunctorToPrimeTorsion_def (I : Ideal R) :
    adicCompletionFunctorToPrimeTorsion I =
      (idealPrimeTorsionObjProp.{u, u} I).lift
        ((idealCoprimeCompleteObjProp.{u, u} I).ι ⋙ I.adicCompletionFunctor)
        (fun M ↦ isIdealPrime_and_powerTorsion_eq_top_iff_smul_top_eq_bot.mpr
          (Module.IsIdealCoreduced.smul_top_adicCompletion_eq_bot (M := M.obj))) :=
  rfl

/-- Underlying `ModuleCat` object of `(adicCompletionFunctorToPrimeTorsion I).obj M`. -/
@[simp]
theorem adicCompletionFunctorToPrimeTorsion_obj_obj (I : Ideal R)
    (M : (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory) :
    ((adicCompletionFunctorToPrimeTorsion I).obj M).obj = I.adicCompletionFunctor.obj M.obj :=
  rfl

/-- Underlying `ModuleCat` morphism of `(adicCompletionFunctorToPrimeTorsion I).map f`. -/
@[simp]
theorem adicCompletionFunctorToPrimeTorsion_map_hom (I : Ideal R)
    {M M' : (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory} (f : M ⟶ M') :
    ((adicCompletionFunctorToPrimeTorsion I).map f).hom = I.adicCompletionFunctor.map f.hom :=
  rfl

/-- Restriction of `I.powerTorsionFunctor` to `(idealPrimeTorsionObjProp I)` landing in
`(idealCoprimeCompleteObjProp I)`. -/
@[expose, nolint defsWithUnderscore]
def powerTorsionFunctorToCoprimeComplete (I : Ideal R) :
    (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory ⥤
      (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory :=
  (idealCoprimeCompleteObjProp.{u, u} I).lift
    ((idealPrimeTorsionObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
    fun N ↦ isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot.mpr
      (Module.IsIdealReduced.smul_top_powerTorsion_eq_bot (M := N.obj))

/-- Definitional unfolding of `powerTorsionFunctorToCoprimeComplete`. -/
theorem powerTorsionFunctorToCoprimeComplete_def (I : Ideal R) :
    powerTorsionFunctorToCoprimeComplete I =
      (idealCoprimeCompleteObjProp.{u, u} I).lift
        ((idealPrimeTorsionObjProp.{u, u} I).ι ⋙ I.powerTorsionFunctor)
        (fun N ↦ isIdealCoprime_and_isAdicComplete_iff_smul_top_eq_bot.mpr
          (Module.IsIdealReduced.smul_top_powerTorsion_eq_bot (M := N.obj))) :=
  rfl

/-- Underlying `ModuleCat` object of `(powerTorsionFunctorToCoprimeComplete I).obj N`. -/
@[simp]
theorem powerTorsionFunctorToCoprimeComplete_obj_obj (I : Ideal R)
    (N : (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory) :
    ((powerTorsionFunctorToCoprimeComplete I).obj N).obj = I.powerTorsionFunctor.obj N.obj :=
  rfl

/-- Underlying `ModuleCat` morphism of `(powerTorsionFunctorToCoprimeComplete I).map g`. -/
@[simp]
theorem powerTorsionFunctorToCoprimeComplete_map_hom (I : Ideal R)
    {N N' : (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory} (g : N ⟶ N') :
    ((powerTorsionFunctorToCoprimeComplete I).map g).hom = I.powerTorsionFunctor.map g.hom :=
  rfl

/-- Restriction of the Greenlees–May adjunction to `I`-coprime `I`-adically complete modules and
`I`-prime `I`-torsion modules. -/
@[nolint defsWithUnderscore]
noncomputable def adicCompletionCoprimeCompleteAdjunctionPrimeTorsion (I : Ideal R) :
    adicCompletionFunctorToPrimeTorsion I ⊣ powerTorsionFunctorToCoprimeComplete I :=
  I.restrictAdicCompletionCoreducedAdjunction
    (idealCoprimeCompleteObjProp_le_idealCoreducedObjProp I)
    (idealPrimeTorsionObjProp_le_idealReducedObjProp I)
    _ _

/-- Underlying linear map of the unit of `adicCompletionCoprimeCompleteAdjunctionPrimeTorsion` at
`M`. -/
@[simp]
theorem adicCompletionCoprimeCompleteAdjunctionPrimeTorsion_unit_app_hom_hom (I : Ideal R)
    (M : (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory) :
    (((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).unit.app M).hom).hom =
      Module.toPowerTorsionAdicCompletion I M.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_unit_app_hom_hom _ _ _ _ M

/-- Underlying linear map of the counit of `adicCompletionCoprimeCompleteAdjunctionPrimeTorsion`
at `N`. -/
@[simp]
theorem adicCompletionCoprimeCompleteAdjunctionPrimeTorsion_counit_app_hom_hom (I : Ideal R)
    (N : (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory) :
    (((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).counit.app N).hom).hom =
      Module.fromAdicCompletionPowerTorsion I N.obj :=
  I.restrictAdicCompletionCoreducedAdjunction_counit_app_hom_hom _ _ _ _ N

/-- Underlying linear map of
`(adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).homEquiv`. -/
@[simp]
theorem adicCompletionCoprimeCompleteAdjunctionPrimeTorsion_homEquiv_hom_hom (I : Ideal R)
    (M : (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory)
    (N : (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory)
    (ψ : (adicCompletionFunctorToPrimeTorsion I).obj M ⟶ N) :
    ((((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).homEquiv M N) ψ).hom).hom =
      adicCompletionCoprimeHomEquivPowerTorsionPrimeHom I M.obj N.obj ψ.hom.hom :=
  I.restrictAdicCompletionCoreducedAdjunction_homEquiv_hom_hom _ _ _ _ M N ψ

/-- Every unit component of `adicCompletionCoprimeCompleteAdjunctionPrimeTorsion` is an
isomorphism. -/
instance instIsIsoUnitAdicCompletionCoprimeCompleteAdjunction (I : Ideal R)
    (M : (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory) :
    IsIso ((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).unit.app M) := by
  rw [← ObjectProperty.isIso_hom_iff]
  have hbij : Function.Bijective
      (((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).unit.app M).hom).hom := by
    rw [adicCompletionCoprimeCompleteAdjunctionPrimeTorsion_unit_app_hom_hom]
    exact Module.bijective_toPowerTorsionAdicCompletion M.obj
  exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom

/-- Every counit component of `adicCompletionCoprimeCompleteAdjunctionPrimeTorsion` is an
isomorphism. -/
instance instIsIsoCounitAdicCompletionCoprimeCompleteAdjunction (I : Ideal R)
    (N : (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory) :
    IsIso ((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).counit.app N) := by
  rw [← ObjectProperty.isIso_hom_iff]
  have hbij : Function.Bijective
      (((adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).counit.app N).hom).hom := by
    rw [adicCompletionCoprimeCompleteAdjunctionPrimeTorsion_counit_app_hom_hom]
    exact Module.bijective_fromAdicCompletionPowerTorsion N.property.2
  exact (LinearEquiv.ofBijective _ hbij).toModuleIso.isIso_hom

/-- Unconditional module-level Matlis–Greenlees–May categorical equivalence between `I`-coprime
`I`-adically complete `R`-modules and `I`-prime `I`-torsion `R`-modules via `Λ_I` and `Γ_I`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mgmCoprimeCompleteEquivPrimeTorsion (I : Ideal R) :
    (idealCoprimeCompleteObjProp.{u, u} I).FullSubcategory ≌
      (idealPrimeTorsionObjProp.{u, u} I).FullSubcategory :=
  (adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).toEquivalence

/-- Definitional unfolding of `mgmCoprimeCompleteEquivPrimeTorsion`. -/
theorem mgmCoprimeCompleteEquivPrimeTorsion_def (I : Ideal R) :
    mgmCoprimeCompleteEquivPrimeTorsion I =
      (adicCompletionCoprimeCompleteAdjunctionPrimeTorsion I).toEquivalence := rfl

/-- The forward functor of `mgmCoprimeCompleteEquivPrimeTorsion` is
`adicCompletionFunctorToPrimeTorsion I`. -/
@[simp]
theorem mgmCoprimeCompleteEquivPrimeTorsion_functor (I : Ideal R) :
    (mgmCoprimeCompleteEquivPrimeTorsion I).functor =
      adicCompletionFunctorToPrimeTorsion I := rfl

/-- The inverse functor of `mgmCoprimeCompleteEquivPrimeTorsion` is
`powerTorsionFunctorToCoprimeComplete I`. -/
@[simp]
theorem mgmCoprimeCompleteEquivPrimeTorsion_inverse (I : Ideal R) :
    (mgmCoprimeCompleteEquivPrimeTorsion I).inverse =
      powerTorsionFunctorToCoprimeComplete I := rfl

end CategoricalGMAndMGM

end Papers.arxiv_2602_18804
