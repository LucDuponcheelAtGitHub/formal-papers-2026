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

public import PaperLib.RingTheory.AdicCompletion.ReducedModule
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Foundational Definitions of Globally and Locally Prime and Coprime Modules

Formalizes the foundational module, submodule, and ideal primality and coprimality predicates from
Sections 1.1–1.2, 2.2, and 3.1–3.2 of Sholastica Luambano and David Ssevviiri, *Locally prime
modules* (`arXiv:2602.18804v1`), over an arbitrary commutative ring `R`, reusing
`Module.IsIdealReduced`, `Module.IsReducedModule`, `Module.IsIdealCoreduced`, and
`Module.IsCoreducedModule` from `PaperLib.RingTheory.AdicCompletion.ReducedModule` and
`Submodule.IsPrime` and `Submodule.IsSemiprime` from `PaperLib.RingTheory.Submodule.Prime`.

## Main declarations

- `Papers.arxiv_2602_18804.IsPrimeModule`, `Papers.arxiv_2602_18804.IsPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeModule`,
  `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule`:
  global prime and weakly prime modules and submodules, together with the
  elementwise characterization `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_smul_eq_zero`,
  the bridge `Papers.arxiv_2602_18804.isPrimeSubmodule_and_ne_top_iff` to `Submodule.IsPrime`,
  and the self-module integral-domain characterizations
  `Papers.arxiv_2602_18804.isPrimeModule_self_iff_isWeaklyPrimeModule_self`,
  `Papers.arxiv_2602_18804.isPrimeModule_self_iff_isDomain`, and
  `Papers.arxiv_2602_18804.isWeaklyPrimeModule_self_iff_isDomain`.
- `Papers.arxiv_2602_18804.IsIdealPrime`, `Papers.arxiv_2602_18804.IsIdealPairPrime`,
  `Papers.arxiv_2602_18804.IsIdealSemiprimeSubmodule`,
  `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule`,
  `Papers.arxiv_2602_18804.IsIdealPairPrimeSubmodule`:
  locally prime (`I`-prime and `(I, J)`-prime) modules and submodules, together with the
  local-to-global characterizations
  `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_isIdealPrime` and
  `Papers.arxiv_2602_18804.isWeaklyPrimeModule_iff_forall_isIdealPairPrime`.
- `Papers.arxiv_2602_18804.IsIdealPrimeIdeal`,
  `Papers.arxiv_2602_18804.IsIdealPairPrimeIdeal`,
  `Papers.arxiv_2602_18804.IsIdealSemiprimeIdeal`:
  `I`-prime, `(I, J)`-prime, and `I`-semiprime ideals of `R` (Section 2.2).
- `Papers.arxiv_2602_18804.IsCoprimeModule`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule`,
  `Papers.arxiv_2602_18804.IsIdealCoprime`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime`:
  global and local coprime (`I`-coprime and `(I, J)`-coprime) and weakly coprime modules
  (Sections 3.1–3.2, Definition 3.1), together with `R`-linear equivalence transfers for all
  module classes.

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`):
  - Section 1.1 (lines 172–178): `Papers.arxiv_2602_18804.IsPrimeModule`,
    `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_smul_eq_zero`,
    `Papers.arxiv_2602_18804.IsPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeModule`,
    `Papers.arxiv_2602_18804.IsWeaklyPrimeSubmodule`,
    `Papers.arxiv_2602_18804.isPrimeSubmodule_and_ne_top_iff`,
    `Papers.arxiv_2602_18804.isPrimeModule_self_iff_isWeaklyPrimeModule_self`,
    `Papers.arxiv_2602_18804.isDomain_iff_nontrivial_and_isPrimeModule_self`,
    `Papers.arxiv_2602_18804.isDomain_iff_nontrivial_and_isWeaklyPrimeModule_self`,
    `Papers.arxiv_2602_18804.isPrimeModule_self_iff_isDomain`,
    `Papers.arxiv_2602_18804.isWeaklyPrimeModule_self_iff_isDomain`
    (and `Module.isReducedModule_self_iff`).
  - Section 1.2 (Definitions 1.1–1.2, lines 190–206):
    `Module.IsIdealReduced`, `Papers.arxiv_2602_18804.IsIdealPrime`,
    `Papers.arxiv_2602_18804.IsIdealPairPrime`,
    `Papers.arxiv_2602_18804.IsIdealSemiprimeSubmodule`,
    `Papers.arxiv_2602_18804.IsIdealPrimeSubmodule`,
    `Papers.arxiv_2602_18804.IsIdealPairPrimeSubmodule`,
    `Papers.arxiv_2602_18804.isPrimeModule_iff_forall_isIdealPrime`,
    `Papers.arxiv_2602_18804.isWeaklyPrimeModule_iff_forall_isIdealPairPrime`.
  - Section 2.2 (Definitions 2.1–2.2, lines 364–369):
    `Papers.arxiv_2602_18804.IsIdealPrimeIdeal`,
    `Papers.arxiv_2602_18804.IsIdealPairPrimeIdeal`,
    `Papers.arxiv_2602_18804.IsIdealSemiprimeIdeal`.
  - Section 3.1–3.2 (Definition 3.1, lines 455–488):
    `Papers.arxiv_2602_18804.IsCoprimeModule`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule`, `Module.IsIdealCoreduced`,
    `Papers.arxiv_2602_18804.IsIdealCoprime`,
    `Papers.arxiv_2602_18804.IsIdealPairCoprime`,
    `Papers.arxiv_2602_18804.isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime`.

## Formalization Notes

None in this module (in Section 1.1 line 177, the standard convention that an integral domain is a
nonzero ring is made explicit via `[Nontrivial R]` alongside the unconditional equivalence
`IsDomain R ↔ Nontrivial R ∧ IsPrimeModule R R`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2602_18804

/-! ### 1. Helper lemmas on ideal-submodule and pointwise scalar multiplication -/

section Helpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An ideal `I` annihilates every element of a submodule `N` if and only if `I • N = ⊥`. -/
theorem ideal_smul_eq_bot_iff {I : Ideal R} {N : Submodule R M} :
    I • N = ⊥ ↔ ∀ a ∈ I, ∀ x ∈ N, a • x = 0 := by
  rw [eq_bot_iff, Submodule.smul_le]
  simp only [Submodule.mem_bot]

/-- An ideal `I` annihilates the whole module `M` (`I • ⊤ = ⊥`) if and only if every `a ∈ I` and
`m : M` satisfy `a • m = 0`. -/
theorem ideal_smul_top_eq_bot_iff {I : Ideal R} :
    I • (⊤ : Submodule R M) = ⊥ ↔ ∀ a ∈ I, ∀ m : M, a • m = 0 := by
  rw [ideal_smul_eq_bot_iff]
  simp

/-- An ideal `I` maps `M` into a submodule `P` (`I • ⊤ ≤ P`) if and only if `a • m ∈ P` for all
`a ∈ I` and `m : M`. -/
theorem ideal_smul_top_le_iff {I : Ideal R} {P : Submodule R M} :
    I • (⊤ : Submodule R M) ≤ P ↔ ∀ a ∈ I, ∀ m : M, a • m ∈ P := by
  rw [Submodule.smul_le]
  simp

/-- An element `m : M` is annihilated by every element of an ideal `I` if and only if
`I • Submodule.span R {m} = ⊥`. -/
theorem ideal_smul_span_singleton_eq_bot_iff {I : Ideal R} {m : M} :
    I • Submodule.span R {m} = ⊥ ↔ ∀ a ∈ I, a • m = 0 := by
  rw [ideal_smul_eq_bot_iff]
  refine ⟨fun h a ha ↦ h a ha m (Submodule.mem_span_singleton_self m), fun h a ha x hx ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [smul_comm, h a ha, smul_zero]

/-- Scalar multiplication of a submodule `N` by the principal ideal `Ideal.span {r}` coincides with
pointwise scalar multiplication `r • N` (`r N = (r) N`). -/
theorem span_singleton_smul_eq_pointwise_smul (r : R) (N : Submodule R M) :
    Ideal.span {r} • N = r • N := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.smul_le]
    intro a ha x hx
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [mul_comm, mul_smul]
    exact (r • N).smul_mem b (Submodule.smul_mem_pointwise_smul x r N hx)
  · intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) hx

/-- Scalar product `a • P.mkQ m` vanishes in `M ⧸ P` if and only if `a • m ∈ P`. -/
private theorem mkQ_smul_eq_zero_iff {P : Submodule R M} {a : R} {m : M} :
    a • P.mkQ m = 0 ↔ a • m ∈ P := by
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end Helpers

/-! ### 2. Globally prime and weakly prime modules and submodules -/

section GlobalPrime

/-- An `R`-module `M` over a commutative ring `R` is *prime* (Dauns 1978) if for every ideal `I` of
`R` and every submodule `N` of `M`, `I • N = ⊥` implies `N = ⊥` or `I • (⊤ : Submodule R M) = ⊥`. -/
class IsPrimeModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop where
  /-- Vanishing of `I • N` forces either `N = ⊥` or `I • ⊤ = ⊥`. -/
  eq_bot_or_smul_top_eq_bot :
    ∀ ⦃I : Ideal R⦄ ⦃N : Submodule R M⦄, I • N = ⊥ → N = ⊥ ∨ I • (⊤ : Submodule R M) = ⊥

/-- An `R`-module `M` over a commutative ring `R` is *weakly prime* (Behboodi--Koohy 2004, also
called classical prime) if for all ideals `I` and `J` of `R` and every element `m : M`,
`(I * J) m = 0` implies `I m = 0` or `J m = 0`. -/
class IsWeaklyPrimeModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop where
  /-- Scalar annihilation of `m` by `I * J` forces annihilation of `m` by `I` or by `J`. -/
  smul_eq_zero_or_smul_eq_zero :
    ∀ ⦃I J : Ideal R⦄ ⦃m : M⦄,
      (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Definitional equality for `IsPrimeModule`. -/
theorem isPrimeModule_def :
    IsPrimeModule R M =
      (∀ ⦃I : Ideal R⦄ ⦃N : Submodule R M⦄,
        I • N = ⊥ → N = ⊥ ∨ I • (⊤ : Submodule R M) = ⊥) :=
  propext ⟨fun h ↦ h.eq_bot_or_smul_top_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsPrimeModule`. -/
@[simp, grind =]
theorem isPrimeModule_iff :
    IsPrimeModule R M ↔
      ∀ ⦃I : Ideal R⦄ ⦃N : Submodule R M⦄,
        I • N = ⊥ → N = ⊥ ∨ I • (⊤ : Submodule R M) = ⊥ :=
  ⟨fun h ↦ h.eq_bot_or_smul_top_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Elementwise characterization of `IsPrimeModule`: an `R`-module `M` is globally prime if and
only if `r • x = 0` forces `x = 0` or `r • (⊤ : Submodule R M) = ⊥` for every `r : R` and
`x : M`. -/
theorem isPrimeModule_iff_forall_smul_eq_zero :
    IsPrimeModule R M ↔
      ∀ (r : R) (x : M), r • x = 0 → x = 0 ∨ r • (⊤ : Submodule R M) = ⊥ := by
  rw [isPrimeModule_iff]
  refine ⟨fun h r x hrx ↦ ?_, fun h I N hIN ↦ ?_⟩
  · have hsmul : Ideal.span {r} • Submodule.span R {x} = ⊥ := by
      rw [ideal_smul_span_singleton_eq_bot_iff]
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [mul_comm, mul_smul, hrx, smul_zero]
    rcases h hsmul with hx0 | hr0
    · exact Or.inl ((Submodule.mem_bot R).mp (hx0 ▸ Submodule.mem_span_singleton_self x))
    · exact Or.inr (by rw [← span_singleton_smul_eq_pointwise_smul]; exact hr0)
  · by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      rw [ideal_smul_top_eq_bot_iff]
      intro r hr m
      have hrtop := (h r x (ideal_smul_eq_bot_iff.mp hIN r hr x hxN)).resolve_left hx0
      have hmem : r • m ∈ r • (⊤ : Submodule R M) :=
        Submodule.smul_mem_pointwise_smul m r ⊤ Submodule.mem_top
      rwa [hrtop, Submodule.mem_bot] at hmem

/-- Definitional equality for `IsWeaklyPrimeModule`. -/
theorem isWeaklyPrimeModule_def :
    IsWeaklyPrimeModule R M =
      (∀ ⦃I J : Ideal R⦄ ⦃m : M⦄,
        (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0)) :=
  propext ⟨fun h ↦ h.smul_eq_zero_or_smul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsWeaklyPrimeModule`. -/
@[simp, grind =]
theorem isWeaklyPrimeModule_iff :
    IsWeaklyPrimeModule R M ↔
      ∀ ⦃I J : Ideal R⦄ ⦃m : M⦄,
        (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0) :=
  ⟨fun h ↦ h.smul_eq_zero_or_smul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Subsingleton modules are vacuously prime. -/
instance IsPrimeModule.instOfSubsingleton [Subsingleton M] : IsPrimeModule R M where
  eq_bot_or_smul_top_eq_bot _ _ _ := Or.inl (Subsingleton.elim _ _)

/-- Subsingleton modules are vacuously weakly prime. -/
instance IsWeaklyPrimeModule.instOfSubsingleton [Subsingleton M] : IsWeaklyPrimeModule R M where
  smul_eq_zero_or_smul_eq_zero _ _ _ _ := Or.inl fun _ _ ↦ Subsingleton.elim _ _

/-- Every prime `R`-module is a weakly prime `R`-module. -/
instance IsPrimeModule.toIsWeaklyPrimeModule [IsPrimeModule R M] : IsWeaklyPrimeModule R M where
  smul_eq_zero_or_smul_eq_zero I J m hIJ := by
    have hsmul : I • (J • Submodule.span R {m}) = ⊥ := by
      rw [← mul_smul, ideal_smul_span_singleton_eq_bot_iff]
      exact hIJ
    rcases IsPrimeModule.eq_bot_or_smul_top_eq_bot hsmul with hJ | hI
    · exact Or.inr (ideal_smul_span_singleton_eq_bot_iff.mp hJ)
    · exact Or.inl fun a ha ↦ ideal_smul_top_eq_bot_iff.mp hI a ha m

/-- Every weakly prime `R`-module is a reduced `R`-module. -/
instance IsWeaklyPrimeModule.toIsReducedModule [IsWeaklyPrimeModule R M] :
    Module.IsReducedModule R M where
  isIdealReduced I := ⟨fun m hsq ↦ by
    have hmul : ∀ c ∈ I * I, c • m = 0 := by rwa [← sq]
    rcases IsWeaklyPrimeModule.smul_eq_zero_or_smul_eq_zero hmul with hI | hI <;> exact hI⟩

/-- Transfer `IsPrimeModule` along an `R`-linear equivalence. -/
theorem IsPrimeModule.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] [IsPrimeModule R M]
    (e : M ≃ₗ[R] N) : IsPrimeModule R N where
  eq_bot_or_smul_top_eq_bot I K hIK := by
    have hcomap : I • K.comap e.toLinearMap = ⊥ := by
      rw [ideal_smul_eq_bot_iff]
      intro a ha x hx
      apply e.injective
      rw [map_zero, map_smul]
      exact ideal_smul_eq_bot_iff.mp hIK a ha (e x) hx
    rcases IsPrimeModule.eq_bot_or_smul_top_eq_bot hcomap with hbot | htop
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ (⊥ : Submodule R M) := hbot ▸ hy
      rw [Submodule.mem_bot] at hx ⊢
      simp [hx]
    · right
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_smul, ideal_smul_top_eq_bot_iff.mp htop a ha x, map_zero]

/-- `R`-linear equivalences preserve and reflect `IsPrimeModule`. -/
theorem LinearEquiv.isPrimeModule_iff {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsPrimeModule R M ↔ IsPrimeModule R N :=
  ⟨fun h ↦ @IsPrimeModule.of_linearEquiv _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsPrimeModule.of_linearEquiv _ _ _ _ _ _ _ _ h e.symm⟩

/-- Transfer `IsWeaklyPrimeModule` along an `R`-linear equivalence. -/
theorem IsWeaklyPrimeModule.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N]
    [IsWeaklyPrimeModule R M] (e : M ≃ₗ[R] N) : IsWeaklyPrimeModule R N where
  smul_eq_zero_or_smul_eq_zero I J y hIJ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : ∀ c ∈ I * J, c • x = 0 := fun c hc ↦
      e.injective (by rw [map_smul, map_zero]; exact hIJ c hc)
    rcases IsWeaklyPrimeModule.smul_eq_zero_or_smul_eq_zero hx with hI | hJ
    · exact Or.inl fun a ha ↦ by rw [← map_smul, hI a ha, map_zero]
    · exact Or.inr fun b hb ↦ by rw [← map_smul, hJ b hb, map_zero]

/-- `R`-linear equivalences preserve and reflect `IsWeaklyPrimeModule`. -/
theorem LinearEquiv.isWeaklyPrimeModule_iff {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsWeaklyPrimeModule R M ↔ IsWeaklyPrimeModule R N :=
  ⟨fun h ↦ @IsWeaklyPrimeModule.of_linearEquiv _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsWeaklyPrimeModule.of_linearEquiv _ _ _ _ _ _ _ _ h e.symm⟩

/-- A submodule `P` of `M` is a *prime submodule* (in the quotient-module sense, without requiring
`P ≠ ⊤`) if the quotient module `M ⧸ P` is a prime `R`-module. -/
@[expose, nolint defsWithUnderscore]
def IsPrimeSubmodule (P : Submodule R M) : Prop :=
  IsPrimeModule R (M ⧸ P)

/-- Definitional unfolding of `IsPrimeSubmodule`. -/
theorem isPrimeSubmodule_def (P : Submodule R M) :
    IsPrimeSubmodule P = IsPrimeModule R (M ⧸ P) := rfl

/-- Unfolding equivalence for `IsPrimeSubmodule`. -/
@[simp, grind =]
theorem isPrimeSubmodule_iff {P : Submodule R M} :
    IsPrimeSubmodule P ↔ IsPrimeModule R (M ⧸ P) := Iff.rfl

/-- Bridge to `Submodule.IsPrime`: a submodule `P` of `M` is a proper prime submodule
(`IsPrimeSubmodule P ∧ P ≠ ⊤`) if and only if `P` satisfies `Submodule.IsPrime`. -/
theorem isPrimeSubmodule_and_ne_top_iff {P : Submodule R M} :
    IsPrimeSubmodule P ∧ P ≠ ⊤ ↔ P.IsPrime := by
  rw [isPrimeSubmodule_iff, isPrimeModule_iff, Submodule.isPrime_iff]
  constructor
  · rintro ⟨hprime, hne⟩
    refine ⟨hne, fun {r x} hrx ↦ ?_⟩
    have hsmul : Ideal.span {r} • Submodule.span R {P.mkQ x} = ⊥ := by
      rw [ideal_smul_span_singleton_eq_bot_iff]
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [mul_comm, mul_smul, ← map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero P).mpr hrx, smul_zero]
    rcases hprime hsmul with hx0 | hr0
    · left
      have hmem : P.mkQ x ∈ (⊥ : Submodule R (M ⧸ P)) :=
        hx0 ▸ Submodule.mem_span_singleton_self (P.mkQ x)
      rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
    · right
      rw [Submodule.mem_colon_univ_iff]
      intro y
      have hy := ideal_smul_top_eq_bot_iff.mp hr0 r (Ideal.mem_span_singleton_self r) (P.mkQ y)
      rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  · rintro ⟨hne, hmem⟩
    refine ⟨fun I N hIN ↦ ?_, hne⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      obtain ⟨q, hqN, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      obtain ⟨x, rfl⟩ := P.mkQ_surjective q
      have hxP : x ∉ P := fun hx ↦ hq0 ((Submodule.Quotient.mk_eq_zero P).mpr hx)
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha z
      obtain ⟨y, rfl⟩ := P.mkQ_surjective z
      have hax : a • x ∈ P := by
        have h0 := ideal_smul_eq_bot_iff.mp hIN a ha (P.mkQ x) hqN
        rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      have ha_col : a ∈ P.colon Set.univ := (hmem hax).resolve_left hxP
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_colon_univ_iff.mp ha_col y

/-- A submodule `P` of `M` is a *weakly prime submodule* if the quotient module `M ⧸ P` is a weakly
prime `R`-module. -/
@[expose, nolint defsWithUnderscore]
def IsWeaklyPrimeSubmodule (P : Submodule R M) : Prop :=
  IsWeaklyPrimeModule R (M ⧸ P)

/-- Definitional unfolding of `IsWeaklyPrimeSubmodule`. -/
theorem isWeaklyPrimeSubmodule_def (P : Submodule R M) :
    IsWeaklyPrimeSubmodule P = IsWeaklyPrimeModule R (M ⧸ P) := rfl

/-- Unfolding equivalence for `IsWeaklyPrimeSubmodule`. -/
@[simp, grind =]
theorem isWeaklyPrimeSubmodule_iff {P : Submodule R M} :
    IsWeaklyPrimeSubmodule P ↔ IsWeaklyPrimeModule R (M ⧸ P) := Iff.rfl

/-- Elementwise characterization of `IsWeaklyPrimeSubmodule P` directly in `M`: whenever
`(I * J) m ⊆ P`, either `I m ⊆ P` or `J m ⊆ P`. -/
theorem isWeaklyPrimeSubmodule_iff_mem {P : Submodule R M} :
    IsWeaklyPrimeSubmodule P ↔
      ∀ ⦃I J : Ideal R⦄ ⦃m : M⦄,
        (∀ c ∈ I * J, c • m ∈ P) → (∀ a ∈ I, a • m ∈ P) ∨ (∀ b ∈ J, b • m ∈ P) := by
  rw [isWeaklyPrimeSubmodule_iff, isWeaklyPrimeModule_iff]
  constructor
  · intro h I J m hIJ
    have hq : ∀ c ∈ I * J, c • P.mkQ m = 0 := fun c hc ↦ mkQ_smul_eq_zero_iff.mpr (hIJ c hc)
    rcases h hq with hI | hJ
    · exact Or.inl fun a ha ↦ mkQ_smul_eq_zero_iff.mp (hI a ha)
    · exact Or.inr fun b hb ↦ mkQ_smul_eq_zero_iff.mp (hJ b hb)
  · intro h I J q hIJ
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    have hm : ∀ c ∈ I * J, c • m ∈ P := fun c hc ↦ mkQ_smul_eq_zero_iff.mp (hIJ c hc)
    rcases h hm with hI | hJ
    · exact Or.inl fun a ha ↦ mkQ_smul_eq_zero_iff.mpr (hI a ha)
    · exact Or.inr fun b hb ↦ mkQ_smul_eq_zero_iff.mpr (hJ b hb)

end GlobalPrime

section RingSelf

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `R` is a prime `R`-module if and only if `R` is a weakly prime
`R`-module. -/
theorem isPrimeModule_self_iff_isWeaklyPrimeModule_self :
    IsPrimeModule R R ↔ IsWeaklyPrimeModule R R := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ⟨fun I N hIN ↦ ?_⟩⟩
  have hmul : ∀ c ∈ I * N, c • (1 : R) = 0 := fun c hc ↦ by
    have hmem : c ∈ I • N := by rwa [smul_eq_mul]
    rw [hIN, Submodule.mem_bot] at hmem
    simp [hmem]
  rcases h.smul_eq_zero_or_smul_eq_zero hmul with hI | hN
  · right
    rw [ideal_smul_top_eq_bot_iff]
    intro a ha r
    have ha0 : a = 0 := by simpa using hI a ha
    simp [ha0]
  · left
    rw [eq_bot_iff]
    intro b hb
    have hb0 : b = 0 := by simpa using hN b hb
    simp [hb0]

/-- A commutative ring `R` is an integral domain if and only if `R` is nontrivial and a prime
module over itself. -/
theorem isDomain_iff_nontrivial_and_isPrimeModule_self :
    IsDomain R ↔ Nontrivial R ∧ IsPrimeModule R R := by
  constructor
  · intro _
    refine ⟨inferInstance, ⟨fun I N hIN ↦ ?_⟩⟩
    by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      obtain ⟨b, hbN, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha r
      have hab : a * b = 0 := ideal_smul_eq_bot_iff.mp hIN a ha b hbN
      rcases mul_eq_zero.mp hab with rfl | hcon
      · simp
      · exact False.elim (hb0 hcon)
  · rintro ⟨_, hprime⟩
    have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
      have hsmul : Ideal.span {a} • Ideal.span {b} = (⊥ : Ideal R) := by
        rw [smul_eq_mul, Ideal.span_singleton_mul_span_singleton, hab, Ideal.span_singleton_eq_bot]
      rcases hprime.eq_bot_or_smul_top_eq_bot hsmul with hb | ha
      · exact Or.inr (Ideal.span_singleton_eq_bot.mp hb)
      · left
        have := ideal_smul_top_eq_bot_iff.mp ha a (Ideal.mem_span_singleton_self a) 1
        simpa using this⟩
    exact IsDomain.mk

/-- A commutative ring `R` is an integral domain if and only if `R` is nontrivial and a weakly
prime module over itself. -/
theorem isDomain_iff_nontrivial_and_isWeaklyPrimeModule_self :
    IsDomain R ↔ Nontrivial R ∧ IsWeaklyPrimeModule R R := by
  rw [isDomain_iff_nontrivial_and_isPrimeModule_self,
    isPrimeModule_self_iff_isWeaklyPrimeModule_self]

/-- Over a nontrivial commutative ring `R`, `R` is a prime module over itself if and only if `R`
is an integral domain. -/
theorem isPrimeModule_self_iff_isDomain [Nontrivial R] :
    IsPrimeModule R R ↔ IsDomain R := by
  rw [isDomain_iff_nontrivial_and_isPrimeModule_self]
  exact ⟨fun h ↦ ⟨‹_›, h⟩, And.right⟩

/-- Over a nontrivial commutative ring `R`, `R` is a weakly prime module over itself if and only
if `R` is an integral domain. -/
theorem isWeaklyPrimeModule_self_iff_isDomain [Nontrivial R] :
    IsWeaklyPrimeModule R R ↔ IsDomain R := by
  rw [isDomain_iff_nontrivial_and_isWeaklyPrimeModule_self]
  exact ⟨fun h ↦ ⟨‹_›, h⟩, And.right⟩

end RingSelf

/-! ### 3. Locally prime modules and submodules -/

section LocalPrime

/-- For a fixed ideal `I` of `R`, an `R`-module `M` is *`I`-prime* if for every `m : M`, `I m = 0`
implies `m = 0` or `I • (⊤ : Submodule R M) = ⊥`. -/
class IsIdealPrime {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop where
  /-- Scalar annihilation of `m` by `I` forces `m = 0` or `I • ⊤ = ⊥`. -/
  eq_zero_or_smul_top_eq_bot :
    ∀ ⦃m : M⦄, (∀ a ∈ I, a • m = 0) → m = 0 ∨ I • (⊤ : Submodule R M) = ⊥

/-- For a fixed pair of ideals `(I, J)` of `R`, an `R`-module `M` is *`(I, J)`-prime* if for every
`m : M`, `(I * J) m = 0` implies `I m = 0` or `J m = 0`. -/
class IsIdealPairPrime {R : Type*} [CommRing R] (I J : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop where
  /-- Scalar annihilation of `m` by `I * J` forces annihilation of `m` by `I` or by `J`. -/
  smul_eq_zero_or_smul_eq_zero :
    ∀ ⦃m : M⦄, (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
/-- Definitional equality for `IsIdealPrime`. -/
theorem isIdealPrime_def (I : Ideal R) :
    IsIdealPrime I M =
      (∀ ⦃m : M⦄, (∀ a ∈ I, a • m = 0) → m = 0 ∨ I • (⊤ : Submodule R M) = ⊥) :=
  propext ⟨fun h ↦ h.eq_zero_or_smul_top_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsIdealPrime`. -/
@[simp, grind =]
theorem isIdealPrime_iff {I : Ideal R} :
    IsIdealPrime I M ↔
      ∀ ⦃m : M⦄, (∀ a ∈ I, a • m = 0) → m = 0 ∨ I • (⊤ : Submodule R M) = ⊥ :=
  ⟨fun h ↦ h.eq_zero_or_smul_top_eq_bot, fun h ↦ ⟨h⟩⟩

variable (M) in
/-- Definitional equality for `IsIdealPairPrime`. -/
theorem isIdealPairPrime_def (I J : Ideal R) :
    IsIdealPairPrime I J M =
      (∀ ⦃m : M⦄, (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0)) :=
  propext ⟨fun h ↦ h.smul_eq_zero_or_smul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsIdealPairPrime`. -/
@[simp, grind =]
theorem isIdealPairPrime_iff {I J : Ideal R} :
    IsIdealPairPrime I J M ↔
      ∀ ⦃m : M⦄, (∀ c ∈ I * J, c • m = 0) → (∀ a ∈ I, a • m = 0) ∨ (∀ b ∈ J, b • m = 0) :=
  ⟨fun h ↦ h.smul_eq_zero_or_smul_eq_zero, fun h ↦ ⟨h⟩⟩

/-- Subsingleton modules are vacuously `I`-prime. -/
instance IsIdealPrime.instOfSubsingleton (I : Ideal R) [Subsingleton M] : IsIdealPrime I M where
  eq_zero_or_smul_top_eq_bot _ _ := Or.inl (Subsingleton.elim _ _)

/-- Subsingleton modules are vacuously `(I, J)`-prime. -/
instance IsIdealPairPrime.instOfSubsingleton (I J : Ideal R) [Subsingleton M] :
    IsIdealPairPrime I J M where
  smul_eq_zero_or_smul_eq_zero _ _ := Or.inl fun _ _ ↦ Subsingleton.elim _ _

/-- Transfer `IsIdealPrime I` along an `R`-linear equivalence. -/
theorem IsIdealPrime.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}
    [IsIdealPrime I M] (e : M ≃ₗ[R] N) : IsIdealPrime I N where
  eq_zero_or_smul_top_eq_bot y hy := by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : ∀ a ∈ I, a • x = 0 := fun a ha ↦
      e.injective (by rw [map_smul, map_zero]; exact hy a ha)
    rcases IsIdealPrime.eq_zero_or_smul_top_eq_bot hx with rfl | htop
    · exact Or.inl (map_zero e)
    · right
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha z
      obtain ⟨w, rfl⟩ := e.surjective z
      rw [← map_smul, ideal_smul_top_eq_bot_iff.mp htop a ha w, map_zero]

/-- `R`-linear equivalences preserve and reflect `IsIdealPrime I`. -/
theorem LinearEquiv.isIdealPrime_iff {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}
    (e : M ≃ₗ[R] N) : IsIdealPrime I M ↔ IsIdealPrime I N :=
  ⟨fun h ↦ @IsIdealPrime.of_linearEquiv _ _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsIdealPrime.of_linearEquiv _ _ _ _ _ _ _ _ _ h e.symm⟩

/-- Transfer `IsIdealPairPrime I J` along an `R`-linear equivalence. -/
theorem IsIdealPairPrime.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] {I J : Ideal R}
    [IsIdealPairPrime I J M] (e : M ≃ₗ[R] N) : IsIdealPairPrime I J N where
  smul_eq_zero_or_smul_eq_zero y hIJ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : ∀ c ∈ I * J, c • x = 0 := fun c hc ↦
      e.injective (by rw [map_smul, map_zero]; exact hIJ c hc)
    rcases IsIdealPairPrime.smul_eq_zero_or_smul_eq_zero hx with hI | hJ
    · exact Or.inl fun a ha ↦ by rw [← map_smul, hI a ha, map_zero]
    · exact Or.inr fun b hb ↦ by rw [← map_smul, hJ b hb, map_zero]

/-- `R`-linear equivalences preserve and reflect `IsIdealPairPrime I J`. -/
theorem LinearEquiv.isIdealPairPrime_iff {N : Type*} [AddCommGroup N] [Module R N] {I J : Ideal R}
    (e : M ≃ₗ[R] N) : IsIdealPairPrime I J M ↔ IsIdealPairPrime I J N :=
  ⟨fun h ↦ @IsIdealPairPrime.of_linearEquiv _ _ _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsIdealPairPrime.of_linearEquiv _ _ _ _ _ _ _ _ _ _ h e.symm⟩

/-- Every globally prime `R`-module is `I`-prime for every ideal `I`. -/
instance IsPrimeModule.instIsIdealPrime [IsPrimeModule R M] (I : Ideal R) : IsIdealPrime I M where
  eq_zero_or_smul_top_eq_bot m hm := by
    have hsmul : I • Submodule.span R {m} = ⊥ := ideal_smul_span_singleton_eq_bot_iff.mpr hm
    rcases IsPrimeModule.eq_bot_or_smul_top_eq_bot hsmul with hbot | htop
    · left
      have hmem : m ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_span_singleton_self m
      rwa [Submodule.mem_bot] at hmem
    · exact Or.inr htop

/-- Local-to-global characterization of prime modules: an `R`-module `M` is prime if and only if
`M` is `I`-prime for every ideal `I` of `R`. -/
theorem isPrimeModule_iff_forall_isIdealPrime :
    IsPrimeModule R M ↔ ∀ I : Ideal R, IsIdealPrime I M := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun I N hIN ↦ ?_⟩⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨m, hmN, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hm : ∀ a ∈ I, a • m = 0 := fun a ha ↦ ideal_smul_eq_bot_iff.mp hIN a ha m hmN
    exact ((h I).eq_zero_or_smul_top_eq_bot hm).resolve_left hm0

/-- Every globally weakly prime `R`-module is `(I, J)`-prime for all ideals `I, J`. -/
instance IsWeaklyPrimeModule.instIsIdealPairPrime [IsWeaklyPrimeModule R M] (I J : Ideal R) :
    IsIdealPairPrime I J M where
  smul_eq_zero_or_smul_eq_zero _ hIJ := IsWeaklyPrimeModule.smul_eq_zero_or_smul_eq_zero hIJ

/-- Local-to-global characterization of weakly prime modules: an `R`-module `M` is weakly prime if
and only if `M` is `(I, J)`-prime for all ideals `I` and `J` of `R`. -/
theorem isWeaklyPrimeModule_iff_forall_isIdealPairPrime :
    IsWeaklyPrimeModule R M ↔ ∀ I J : Ideal R, IsIdealPairPrime I J M :=
  ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ⟨fun I J _ hIJ ↦ (h I J).smul_eq_zero_or_smul_eq_zero hIJ⟩⟩

/-- `(I, I)`-primality coincides with `I`-reducedness (`Module.IsIdealReduced I M`). -/
theorem isIdealPairPrime_self_iff_isIdealReduced {I : Ideal R} :
    IsIdealPairPrime I I M ↔ Module.IsIdealReduced I M := by
  rw [isIdealPairPrime_iff, Module.isIdealReduced_iff]
  refine ⟨fun h m hsq ↦ ?_, fun h m hmul ↦ Or.inl (h (by rwa [sq]))⟩
  have hmul : ∀ c ∈ I * I, c • m = 0 := by rwa [← sq]
  exact (h hmul).elim id id

/-- A submodule `P` of `M` is *`I`-semiprime* if the quotient module `M ⧸ P` is `I`-reduced. -/
@[expose, nolint defsWithUnderscore]
def IsIdealSemiprimeSubmodule (I : Ideal R) (P : Submodule R M) : Prop :=
  Module.IsIdealReduced I (M ⧸ P)

/-- Definitional unfolding of `IsIdealSemiprimeSubmodule`. -/
theorem isIdealSemiprimeSubmodule_def (I : Ideal R) (P : Submodule R M) :
    IsIdealSemiprimeSubmodule I P = Module.IsIdealReduced I (M ⧸ P) := rfl

/-- Unfolding equivalence for `IsIdealSemiprimeSubmodule`. -/
@[simp, grind =]
theorem isIdealSemiprimeSubmodule_iff {I : Ideal R} {P : Submodule R M} :
    IsIdealSemiprimeSubmodule I P ↔ Module.IsIdealReduced I (M ⧸ P) := Iff.rfl

/-- Elementwise characterization of `IsIdealSemiprimeSubmodule I P` directly in `M`. -/
theorem isIdealSemiprimeSubmodule_iff_mem {I : Ideal R} {P : Submodule R M} :
    IsIdealSemiprimeSubmodule I P ↔
      ∀ ⦃m : M⦄, (∀ a ∈ I ^ 2, a • m ∈ P) → ∀ a ∈ I, a • m ∈ P := by
  rw [isIdealSemiprimeSubmodule_iff, Module.isIdealReduced_iff]
  constructor
  · intro h m hsq a ha
    have hq : ∀ c ∈ I ^ 2, c • P.mkQ m = 0 := fun c hc ↦ mkQ_smul_eq_zero_iff.mpr (hsq c hc)
    exact mkQ_smul_eq_zero_iff.mp (h hq a ha)
  · intro h q hsq a ha
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    have hm : ∀ c ∈ I ^ 2, c • m ∈ P := fun c hc ↦ mkQ_smul_eq_zero_iff.mp (hsq c hc)
    exact mkQ_smul_eq_zero_iff.mpr (h hm a ha)

/-- A submodule `P` of `M` is *`I`-prime* if the quotient module `M ⧸ P` is `I`-prime. -/
@[expose, nolint defsWithUnderscore]
def IsIdealPrimeSubmodule (I : Ideal R) (P : Submodule R M) : Prop :=
  IsIdealPrime I (M ⧸ P)

/-- Definitional unfolding of `IsIdealPrimeSubmodule`. -/
theorem isIdealPrimeSubmodule_def (I : Ideal R) (P : Submodule R M) :
    IsIdealPrimeSubmodule I P = IsIdealPrime I (M ⧸ P) := rfl

/-- Unfolding equivalence for `IsIdealPrimeSubmodule`. -/
@[simp, grind =]
theorem isIdealPrimeSubmodule_iff {I : Ideal R} {P : Submodule R M} :
    IsIdealPrimeSubmodule I P ↔ IsIdealPrime I (M ⧸ P) := Iff.rfl

/-- Elementwise characterization of `IsIdealPrimeSubmodule I P` directly in `M`. -/
theorem isIdealPrimeSubmodule_iff_mem {I : Ideal R} {P : Submodule R M} :
    IsIdealPrimeSubmodule I P ↔
      ∀ ⦃m : M⦄, (∀ a ∈ I, a • m ∈ P) → m ∈ P ∨ I • (⊤ : Submodule R M) ≤ P := by
  rw [isIdealPrimeSubmodule_iff, isIdealPrime_iff]
  constructor
  · intro h m hm
    have hq : ∀ a ∈ I, a • P.mkQ m = 0 := fun a ha ↦ mkQ_smul_eq_zero_iff.mpr (hm a ha)
    rcases h hq with hm0 | htop
    · exact Or.inl ((Submodule.Quotient.mk_eq_zero P).mp hm0)
    · right
      rw [ideal_smul_top_le_iff]
      intro a ha x
      exact mkQ_smul_eq_zero_iff.mp (ideal_smul_top_eq_bot_iff.mp htop a ha (P.mkQ x))
  · intro h q hq
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    have hm : ∀ a ∈ I, a • m ∈ P := fun a ha ↦ mkQ_smul_eq_zero_iff.mp (hq a ha)
    rcases h hm with hmP | hIP
    · exact Or.inl ((Submodule.Quotient.mk_eq_zero P).mpr hmP)
    · right
      rw [ideal_smul_top_eq_bot_iff]
      intro a ha z
      obtain ⟨x, rfl⟩ := P.mkQ_surjective z
      exact mkQ_smul_eq_zero_iff.mpr (ideal_smul_top_le_iff.mp hIP a ha x)

/-- A submodule `P` of `M` is *`(I, J)`-prime* if the quotient module `M ⧸ P` is `(I, J)`-prime. -/
@[expose, nolint defsWithUnderscore]
def IsIdealPairPrimeSubmodule (I J : Ideal R) (P : Submodule R M) : Prop :=
  IsIdealPairPrime I J (M ⧸ P)

/-- Definitional unfolding of `IsIdealPairPrimeSubmodule`. -/
theorem isIdealPairPrimeSubmodule_def (I J : Ideal R) (P : Submodule R M) :
    IsIdealPairPrimeSubmodule I J P = IsIdealPairPrime I J (M ⧸ P) := rfl

/-- Unfolding equivalence for `IsIdealPairPrimeSubmodule`. -/
@[simp, grind =]
theorem isIdealPairPrimeSubmodule_iff {I J : Ideal R} {P : Submodule R M} :
    IsIdealPairPrimeSubmodule I J P ↔ IsIdealPairPrime I J (M ⧸ P) := Iff.rfl

/-- Elementwise characterization of `IsIdealPairPrimeSubmodule I J P` directly in `M`. -/
theorem isIdealPairPrimeSubmodule_iff_mem {I J : Ideal R} {P : Submodule R M} :
    IsIdealPairPrimeSubmodule I J P ↔
      ∀ ⦃m : M⦄,
        (∀ c ∈ I * J, c • m ∈ P) → (∀ a ∈ I, a • m ∈ P) ∨ (∀ b ∈ J, b • m ∈ P) := by
  rw [isIdealPairPrimeSubmodule_iff, isIdealPairPrime_iff]
  constructor
  · intro h m hIJ
    have hq : ∀ c ∈ I * J, c • P.mkQ m = 0 := fun c hc ↦ mkQ_smul_eq_zero_iff.mpr (hIJ c hc)
    rcases h hq with hI | hJ
    · exact Or.inl fun a ha ↦ mkQ_smul_eq_zero_iff.mp (hI a ha)
    · exact Or.inr fun b hb ↦ mkQ_smul_eq_zero_iff.mp (hJ b hb)
  · intro h q hIJ
    obtain ⟨m, rfl⟩ := P.mkQ_surjective q
    have hm : ∀ c ∈ I * J, c • m ∈ P := fun c hc ↦ mkQ_smul_eq_zero_iff.mp (hIJ c hc)
    rcases h hm with hI | hJ
    · exact Or.inl fun a ha ↦ mkQ_smul_eq_zero_iff.mpr (hI a ha)
    · exact Or.inr fun b hb ↦ mkQ_smul_eq_zero_iff.mpr (hJ b hb)

/-! ### 4. Locally prime and `I`-semiprime ideals of `R` -/

/-- An ideal `P` of `R` is *`I`-prime* if `P` is an `I`-prime submodule of `R` as an `R`-module. -/
@[expose, nolint defsWithUnderscore]
def IsIdealPrimeIdeal (I P : Ideal R) : Prop :=
  IsIdealPrimeSubmodule I P

/-- Definitional unfolding of `IsIdealPrimeIdeal`. -/
theorem isIdealPrimeIdeal_def (I P : Ideal R) :
    IsIdealPrimeIdeal I P = IsIdealPrimeSubmodule I P := rfl

/-- Unfolding equivalence for `IsIdealPrimeIdeal`. -/
@[simp, grind =]
theorem isIdealPrimeIdeal_iff {I P : Ideal R} :
    IsIdealPrimeIdeal I P ↔ IsIdealPrimeSubmodule I P := Iff.rfl

/-- Elementwise characterization of an `I`-prime ideal `P` of `R`. -/
theorem isIdealPrimeIdeal_iff_mem {I P : Ideal R} :
    IsIdealPrimeIdeal I P ↔
      ∀ ⦃r : R⦄, (∀ a ∈ I, a * r ∈ P) → r ∈ P ∨ I ≤ P := by
  rw [isIdealPrimeIdeal_iff, isIdealPrimeSubmodule_iff_mem]
  simp only [smul_eq_mul, Ideal.mul_top]

/-- An ideal `P` of `R` is *`(I, J)`-prime* if `P` is an `(I, J)`-prime submodule of `R` as an
`R`-module. -/
@[expose, nolint defsWithUnderscore]
def IsIdealPairPrimeIdeal (I J P : Ideal R) : Prop :=
  IsIdealPairPrimeSubmodule I J P

/-- Definitional unfolding of `IsIdealPairPrimeIdeal`. -/
theorem isIdealPairPrimeIdeal_def (I J P : Ideal R) :
    IsIdealPairPrimeIdeal I J P = IsIdealPairPrimeSubmodule I J P := rfl

/-- Unfolding equivalence for `IsIdealPairPrimeIdeal`. -/
@[simp, grind =]
theorem isIdealPairPrimeIdeal_iff {I J P : Ideal R} :
    IsIdealPairPrimeIdeal I J P ↔ IsIdealPairPrimeSubmodule I J P := Iff.rfl

/-- Elementwise characterization of an `(I, J)`-prime ideal `P` of `R`. -/
theorem isIdealPairPrimeIdeal_iff_mem {I J P : Ideal R} :
    IsIdealPairPrimeIdeal I J P ↔
      ∀ ⦃r : R⦄, (∀ c ∈ I * J, c * r ∈ P) → (∀ a ∈ I, a * r ∈ P) ∨ (∀ b ∈ J, b * r ∈ P) := by
  rw [isIdealPairPrimeIdeal_iff, isIdealPairPrimeSubmodule_iff_mem]
  simp only [smul_eq_mul]

/-- An ideal `P` of `R` is *`I`-semiprime* if `I ^ 2 ≤ P` implies `I ≤ P`. -/
@[expose, nolint defsWithUnderscore]
def IsIdealSemiprimeIdeal (I P : Ideal R) : Prop :=
  I ^ 2 ≤ P → I ≤ P

/-- Definitional unfolding of `IsIdealSemiprimeIdeal`. -/
theorem isIdealSemiprimeIdeal_def (I P : Ideal R) :
    IsIdealSemiprimeIdeal I P = (I ^ 2 ≤ P → I ≤ P) := rfl

/-- Unfolding equivalence for `IsIdealSemiprimeIdeal`. -/
@[simp, grind =]
theorem isIdealSemiprimeIdeal_iff {I P : Ideal R} :
    IsIdealSemiprimeIdeal I P ↔ (I ^ 2 ≤ P → I ≤ P) := Iff.rfl

end LocalPrime

/-! ### 5. Globally and locally coprime modules -/

section Coprime

/-- An `R`-module `M` over a commutative ring `R` is *coprime* (also called *second*, Yassemi 2001)
if for every `r : R`, either `r • (⊤ : Submodule R M) = ⊥` or `r • (⊤ : Submodule R M) = ⊤`. -/
class IsCoprimeModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop where
  /-- Scalar multiplication of `M` by `r` yields either `⊥` or `⊤`. -/
  smul_top_eq_bot_or_top :
    ∀ r : R, r • (⊤ : Submodule R M) = ⊥ ∨ r • (⊤ : Submodule R M) = ⊤

/-- An `R`-module `M` over a commutative ring `R` is *weakly coprime* if for all ideals `I` and `J`
of `R`, either `(I * J) • ⊤ = I • ⊤` or `(I * J) • ⊤ = J • ⊤`. -/
class IsWeaklyCoprimeModule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop where
  /-- Multiplication of `M` by `I * J` equals either `I • ⊤` or `J • ⊤`. -/
  mul_smul_top_eq_or_eq :
    ∀ I J : Ideal R,
      (I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
        (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)

/-- For a fixed ideal `I` of `R`, an `R`-module `M` is *`I`-coprime* if either
`I • (⊤ : Submodule R M) = ⊥` or `I • (⊤ : Submodule R M) = ⊤`. -/
class IsIdealCoprime {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop where
  /-- Scalar multiplication of `M` by `I` yields a trivial submodule (`⊥` or `⊤`). -/
  smul_top_eq_bot_or_top : I • (⊤ : Submodule R M) = ⊥ ∨ I • (⊤ : Submodule R M) = ⊤

/-- For a fixed pair of ideals `(I, J)` of `R`, an `R`-module `M` is *`(I, J)`-coprime* if either
`(I * J) • ⊤ = I • ⊤` or `(I * J) • ⊤ = J • ⊤`. -/
class IsIdealPairCoprime {R : Type*} [CommRing R] (I J : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop where
  /-- Multiplication of `M` by `I * J` equals either `I • ⊤` or `J • ⊤`. -/
  mul_smul_top_eq_or_eq :
    (I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
      (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Definitional equality for `IsCoprimeModule`. -/
theorem isCoprimeModule_def :
    IsCoprimeModule R M =
      (∀ r : R, r • (⊤ : Submodule R M) = ⊥ ∨ r • (⊤ : Submodule R M) = ⊤) :=
  propext ⟨fun h ↦ h.smul_top_eq_bot_or_top, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsCoprimeModule`. -/
@[simp, grind =]
theorem isCoprimeModule_iff :
    IsCoprimeModule R M ↔
      ∀ r : R, r • (⊤ : Submodule R M) = ⊥ ∨ r • (⊤ : Submodule R M) = ⊤ :=
  ⟨fun h ↦ h.smul_top_eq_bot_or_top, fun h ↦ ⟨h⟩⟩

/-- Definitional equality for `IsWeaklyCoprimeModule`. -/
theorem isWeaklyCoprimeModule_def :
    IsWeaklyCoprimeModule R M =
      (∀ I J : Ideal R,
        (I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
          (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) :=
  propext ⟨fun h ↦ h.mul_smul_top_eq_or_eq, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsWeaklyCoprimeModule`. -/
@[simp, grind =]
theorem isWeaklyCoprimeModule_iff :
    IsWeaklyCoprimeModule R M ↔
      ∀ I J : Ideal R,
        (I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
          (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.mul_smul_top_eq_or_eq, fun h ↦ ⟨h⟩⟩

variable (M) in
/-- Definitional equality for `IsIdealCoprime`. -/
theorem isIdealCoprime_def (I : Ideal R) :
    IsIdealCoprime I M = (I • (⊤ : Submodule R M) = ⊥ ∨ I • (⊤ : Submodule R M) = ⊤) :=
  propext ⟨fun h ↦ h.smul_top_eq_bot_or_top, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsIdealCoprime`. -/
@[simp, grind =]
theorem isIdealCoprime_iff {I : Ideal R} :
    IsIdealCoprime I M ↔ I • (⊤ : Submodule R M) = ⊥ ∨ I • (⊤ : Submodule R M) = ⊤ :=
  ⟨fun h ↦ h.smul_top_eq_bot_or_top, fun h ↦ ⟨h⟩⟩

variable (M) in
/-- Definitional equality for `IsIdealPairCoprime`. -/
theorem isIdealPairCoprime_def (I J : Ideal R) :
    IsIdealPairCoprime I J M =
      ((I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
        (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) :=
  propext ⟨fun h ↦ h.mul_smul_top_eq_or_eq, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `IsIdealPairCoprime`. -/
@[simp, grind =]
theorem isIdealPairCoprime_iff {I J : Ideal R} :
    IsIdealPairCoprime I J M ↔
      (I * J) • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) ∨
        (I * J) • (⊤ : Submodule R M) = J • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.mul_smul_top_eq_or_eq, fun h ↦ ⟨h⟩⟩

/-- Subsingleton modules are vacuously coprime. -/
instance IsCoprimeModule.instOfSubsingleton [Subsingleton M] : IsCoprimeModule R M where
  smul_top_eq_bot_or_top _ :=
    Or.inl (@Subsingleton.elim (Submodule R M) inferInstance _ _)

/-- Subsingleton modules are vacuously weakly coprime. -/
instance IsWeaklyCoprimeModule.instOfSubsingleton [Subsingleton M] : IsWeaklyCoprimeModule R M where
  mul_smul_top_eq_or_eq _ _ :=
    Or.inl (@Subsingleton.elim (Submodule R M) inferInstance _ _)

/-- Subsingleton modules are vacuously `I`-coprime. -/
instance IsIdealCoprime.instOfSubsingleton (I : Ideal R) [Subsingleton M] : IsIdealCoprime I M where
  smul_top_eq_bot_or_top :=
    Or.inl (@Subsingleton.elim (Submodule R M) inferInstance _ _)

/-- Subsingleton modules are vacuously `(I, J)`-coprime. -/
instance IsIdealPairCoprime.instOfSubsingleton (I J : Ideal R) [Subsingleton M] :
    IsIdealPairCoprime I J M where
  mul_smul_top_eq_or_eq :=
    Or.inl (@Subsingleton.elim (Submodule R M) inferInstance _ _)

/-- Every globally weakly coprime `R`-module is `(I, J)`-coprime for all ideals `I, J`. -/
instance IsWeaklyCoprimeModule.instIsIdealPairCoprime [IsWeaklyCoprimeModule R M] (I J : Ideal R) :
    IsIdealPairCoprime I J M where
  mul_smul_top_eq_or_eq := IsWeaklyCoprimeModule.mul_smul_top_eq_or_eq I J

/-- Local-to-global characterization of weakly coprime modules: an `R`-module `M` is weakly coprime
if and only if `M` is `(I, J)`-coprime for all ideals `I` and `J` of `R`. -/
theorem isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime :
    IsWeaklyCoprimeModule R M ↔ ∀ I J : Ideal R, IsIdealPairCoprime I J M :=
  ⟨fun _ _ _ ↦ inferInstance, fun h ↦ ⟨fun I J ↦ (h I J).mul_smul_top_eq_or_eq⟩⟩

/-- `(I, I)`-coprimality coincides with `I`-coreducedness (`Module.IsIdealCoreduced I M`). -/
theorem isIdealPairCoprime_self_iff_isIdealCoreduced {I : Ideal R} :
    IsIdealPairCoprime I I M ↔ Module.IsIdealCoreduced I M := by
  rw [isIdealPairCoprime_iff, Module.isIdealCoreduced_iff, ← sq, or_self]
  exact eq_comm

/-- Every weakly coprime `R`-module is coreduced (`Module.IsCoreducedModule R M`). -/
instance IsWeaklyCoprimeModule.toIsCoreducedModule [IsWeaklyCoprimeModule R M] :
    Module.IsCoreducedModule R M where
  isIdealCoreduced _ := isIdealPairCoprime_self_iff_isIdealCoreduced.mp inferInstance

/-- If `I • (⊤ : Submodule R M) = ⊥`, then `M` is both `I`-prime and `I`-coprime. -/
theorem isIdealPrime_and_isIdealCoprime_of_smul_top_eq_bot {I : Ideal R}
    (hI : I • (⊤ : Submodule R M) = ⊥) : IsIdealPrime I M ∧ IsIdealCoprime I M :=
  ⟨⟨fun _ _ ↦ Or.inr hI⟩, ⟨Or.inl hI⟩⟩

/-- Pushing `(⊤ : Submodule R M)` forward along an `R`-linear equivalence `e : M ≃ₗ[R] N` yields
`⊤` and commutes with ideal scalar multiplication. -/
private theorem map_ideal_smul_top_equiv {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (I : Ideal R) :
    (I • (⊤ : Submodule R M)).map e.toLinearMap = I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

/-- Transfer `IsIdealCoprime I` along an `R`-linear equivalence. -/
theorem IsIdealCoprime.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}
    [IsIdealCoprime I M] (e : M ≃ₗ[R] N) : IsIdealCoprime I N := by
  rw [isIdealCoprime_iff]
  rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
  · left
    rw [← map_ideal_smul_top_equiv e I, hbot, Submodule.map_bot]
  · right
    rw [← map_ideal_smul_top_equiv e I, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]

/-- `R`-linear equivalences preserve and reflect `IsIdealCoprime I`. -/
theorem LinearEquiv.isIdealCoprime_iff {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R}
    (e : M ≃ₗ[R] N) : IsIdealCoprime I M ↔ IsIdealCoprime I N :=
  ⟨fun h ↦ @IsIdealCoprime.of_linearEquiv _ _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsIdealCoprime.of_linearEquiv _ _ _ _ _ _ _ _ _ h e.symm⟩

/-- Transfer `IsIdealPairCoprime I J` along an `R`-linear equivalence. -/
theorem IsIdealPairCoprime.of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N]
    {I J : Ideal R} [IsIdealPairCoprime I J M] (e : M ≃ₗ[R] N) : IsIdealPairCoprime I J N := by
  rw [isIdealPairCoprime_iff]
  rcases IsIdealPairCoprime.mul_smul_top_eq_or_eq (I := I) (J := J) (M := M) with hI | hJ
  · left
    rw [← map_ideal_smul_top_equiv e (I * J), ← map_ideal_smul_top_equiv e I, hI]
  · right
    rw [← map_ideal_smul_top_equiv e (I * J), ← map_ideal_smul_top_equiv e J, hJ]

/-- `R`-linear equivalences preserve and reflect `IsIdealPairCoprime I J`. -/
theorem LinearEquiv.isIdealPairCoprime_iff {N : Type*} [AddCommGroup N] [Module R N]
    {I J : Ideal R} (e : M ≃ₗ[R] N) : IsIdealPairCoprime I J M ↔ IsIdealPairCoprime I J N :=
  ⟨fun h ↦ @IsIdealPairCoprime.of_linearEquiv _ _ _ _ _ _ _ _ _ _ h e,
   fun h ↦ @IsIdealPairCoprime.of_linearEquiv _ _ _ _ _ _ _ _ _ _ h e.symm⟩

/-- `R`-linear equivalences preserve and reflect `IsCoprimeModule`. -/
theorem LinearEquiv.isCoprimeModule_iff {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    IsCoprimeModule R M ↔ IsCoprimeModule R N := by
  rw [Papers.arxiv_2602_18804.isCoprimeModule_iff,
    Papers.arxiv_2602_18804.isCoprimeModule_iff]
  refine forall_congr' fun r ↦ ?_
  rw [← span_singleton_smul_eq_pointwise_smul, ← span_singleton_smul_eq_pointwise_smul,
    ← Papers.arxiv_2602_18804.isIdealCoprime_iff,
    ← Papers.arxiv_2602_18804.isIdealCoprime_iff]
  exact LinearEquiv.isIdealCoprime_iff e

/-- `R`-linear equivalences preserve and reflect `IsWeaklyCoprimeModule`. -/
theorem LinearEquiv.isWeaklyCoprimeModule_iff {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : IsWeaklyCoprimeModule R M ↔ IsWeaklyCoprimeModule R N := by
  simp only [isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime]
  exact forall₂_congr fun _ _ ↦ LinearEquiv.isIdealPairCoprime_iff e

end Coprime

end Papers.arxiv_2602_18804
