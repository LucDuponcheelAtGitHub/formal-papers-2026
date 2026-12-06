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

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Defs
public import Papers.arxiv_2602_18804.Defs

import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Globally and Locally Coprime Modules

Formalizes the characterizations, implication chart, separating counterexamples, and quotient
permanence of globally and locally coprime modules from Section 3 of Sholastica Luambano and David
Ssevviiri, *Locally prime modules* (`arXiv:2602.18804v1`), over an arbitrary commutative ring `R`,
building on `Papers.arxiv_2602_18804.IsCoprimeModule`,
`Papers.arxiv_2602_18804.IsWeaklyCoprimeModule`,
`Papers.arxiv_2602_18804.IsIdealCoprime`, and `Papers.arxiv_2602_18804.IsIdealPairCoprime`
from `Papers.arxiv_2602_18804.Defs` and `Module.IsIdealCoreduced` and
`Module.IsCoreducedModule` from `PaperLib.RingTheory.AdicCompletion.ReducedModule`.

## Main declarations

- `Papers.arxiv_2602_18804.forall_pointwise_smul_top_eq_bot_or_top_iff`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.instIsIdealCoprime`,
  `Papers.arxiv_2602_18804.isCoprimeModule_iff_forall_isIdealCoprime`:
  equivalence between elementwise and idealwise coprimality (`rM = 0 ∨ rM = M` for all `r : R`
  iff `IM = 0 ∨ IM = M` for all ideals `I : Ideal R`).
- `Papers.arxiv_2602_18804.isIdealCoprime_tfae`,
  `Papers.arxiv_2602_18804.isIdealCoprime_iff_quotient_linearEquiv_or_subsingleton`,
  `Papers.arxiv_2602_18804.isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton`:
  three-way characterization of `I`-coprime modules via quotient modules `M ⧸ (I • ⊤)` and tensor
  products `(R ⧸ I) ⊗[R] M`.
- `Papers.arxiv_2602_18804.IsIdealCoprime.instBot`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.instTop`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.of_isSimpleModule`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.of_isSimpleRing`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_sq_eq_self`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_isIdempotentElem`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_sq_eq_bot`:
  canonical examples of coprime and `I`-coprime modules (simple modules, modules over simple
  rings, idempotent ideals, and square-zero ideals).
- `Papers.arxiv_2602_18804.isIdealPairCoprime_tfae`,
  `Papers.arxiv_2602_18804.isIdealPairCoprime_iff_quotient_linearEquiv`,
  `Papers.arxiv_2602_18804.isIdealPairCoprime_iff_tensor_linearEquiv`:
  three-way characterization of `(I, J)`-coprime modules via quotient modules and tensor products.
- `Papers.arxiv_2602_18804.IsCoprimeModule.toIsWeaklyCoprimeModule`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealPairCoprimeLeft`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealPairCoprimeRight`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealCoreduced`:
  all arrows in the implication chart between coprime, weakly coprime, coreduced, `I`-coprime,
  `(I, J)`-coprime, and `I`-coreduced modules (together with
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.instIsIdealPairCoprime`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.toIsCoreducedModule`, and
  `Module.IsCoreducedModule.instIsIdealCoreduced`).
- Separating counterexamples refuting the converse implications:
  - `ℤ ⧸ (6)` with `I = (6)` and `J = (2)`
    (`Papers.arxiv_2602_18804.isIdealCoprime_span_six_quotient_six_int`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_two_quotient_six_int`,
    `Papers.arxiv_2602_18804.not_isCoprimeModule_quotient_six_int`),
  - `ℤ ⧸ (4)` with `I = (4)`, `J = (3)`, and `K = (2)`
    (`Papers.arxiv_2602_18804.isIdealPairCoprime_span_four_span_three_quotient_four_int`,
    `Papers.arxiv_2602_18804.sq_span_two_smul_top_quotient_four_eq_bot`,
    `Papers.arxiv_2602_18804.span_two_smul_top_quotient_four_ne_bot`,
    `Papers.arxiv_2602_18804.not_isWeaklyCoprimeModule_quotient_four_int`),
  - `ℤ` with `I = (2)` and `J = ⊤`
    (`Papers.arxiv_2602_18804.isIdealPairCoprime_span_two_top_int`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_two_int`),
  - General idempotent-ideal separator
    `Papers.arxiv_2602_18804.isIdealCoreduced_and_not_isIdealCoprime_of_sq_eq_self` and
    concrete `ZMod 6` witness (`Papers.arxiv_2602_18804.isIdealCoreduced_span_three_zmod_six`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_three_zmod_six`).
- `Papers.arxiv_2602_18804.IsIdealCoprime.of_surjective`,
  `Papers.arxiv_2602_18804.IsIdealCoprime.quotient`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.of_surjective`,
  `Papers.arxiv_2602_18804.IsCoprimeModule.quotient`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime.of_surjective`,
  `Papers.arxiv_2602_18804.IsIdealPairCoprime.quotient`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.of_surjective`,
  `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.quotient`:
  closure of coprime, weakly coprime, `I`-coprime, and `(I, J)`-coprime modules under surjective
  `R`-linear maps and quotient modules.

## Source correspondence

- `main.tex` (`arXiv:2602.18804v1`, Section 3, lines 450–601):
  - Proposition 3.1 (lines 457–467):
    `Papers.arxiv_2602_18804.forall_pointwise_smul_top_eq_bot_or_top_iff`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.instIsIdealCoprime`,
    `Papers.arxiv_2602_18804.isCoprimeModule_iff_forall_isIdealCoprime`.
  - Proposition 3.2 (lines 492–503):
    `Papers.arxiv_2602_18804.isIdealCoprime_iff_quotient_linearEquiv_or_subsingleton`,
    `Papers.arxiv_2602_18804.isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton`,
    `Papers.arxiv_2602_18804.isIdealCoprime_tfae`.
  - Example 3.1 (lines 504–506):
    `Papers.arxiv_2602_18804.IsIdealCoprime.instBot`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.instTop`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.of_isSimpleModule`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.of_isSimpleRing`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_sq_eq_self`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_isIdempotentElem`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.ideal_of_sq_eq_bot`.
  - Proposition 3.3 (lines 514–524, citing Ssevviiri 2024 Proposition 2.3):
    already formalized in full generality (without finite generation of `I`) as
    `Module.isIdealCoreduced_tfae` in `PaperLib.RingTheory.AdicCompletion.ReducedModule`.
  - Proposition 3.4 (lines 529–536):
    `Papers.arxiv_2602_18804.isIdealPairCoprime_iff_quotient_linearEquiv`,
    `Papers.arxiv_2602_18804.isIdealPairCoprime_iff_tensor_linearEquiv`,
    `Papers.arxiv_2602_18804.isIdealPairCoprime_tfae`.
  - Proposition 3.5 & Chart 2 (lines 537–567):
    `Papers.arxiv_2602_18804.IsCoprimeModule.toIsWeaklyCoprimeModule`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealPairCoprimeLeft`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealPairCoprimeRight`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.toIsIdealCoreduced`,
    together with `Papers.arxiv_2602_18804.IsCoprimeModule.instIsIdealCoprime`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.instIsIdealPairCoprime`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.toIsCoreducedModule`, and
    `Module.IsCoreducedModule.instIsIdealCoreduced`.
  - Example 3.2 (lines 573–575):
    `Papers.arxiv_2602_18804.isIdealCoprime_span_six_quotient_six_int`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_two_quotient_six_int`,
    `Papers.arxiv_2602_18804.not_isCoprimeModule_quotient_six_int`.
  - Example 3.3 (lines 582–584):
    `Papers.arxiv_2602_18804.isIdealPairCoprime_span_four_span_three_quotient_four_int`,
    `Papers.arxiv_2602_18804.sq_span_two_smul_top_quotient_four_eq_bot`,
    `Papers.arxiv_2602_18804.span_two_smul_top_quotient_four_ne_bot`,
    `Papers.arxiv_2602_18804.not_isWeaklyCoprimeModule_quotient_four_int`.
  - Example 3.4 (lines 586–588):
    `Papers.arxiv_2602_18804.isIdealPairCoprime_span_two_top_int`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_two_int`.
  - Example 3.5 (lines 589–591):
    `Papers.arxiv_2602_18804.isIdealCoreduced_and_not_isIdealCoprime_of_sq_eq_self`,
    `Papers.arxiv_2602_18804.isIdealCoreduced_span_three_zmod_six`,
    `Papers.arxiv_2602_18804.not_isIdealCoprime_span_three_zmod_six`.
  - Proposition 3.6 (lines 595–600):
    `Papers.arxiv_2602_18804.IsIdealCoprime.of_surjective`,
    `Papers.arxiv_2602_18804.IsIdealCoprime.quotient`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.of_surjective`,
    `Papers.arxiv_2602_18804.IsCoprimeModule.quotient`,
    `Papers.arxiv_2602_18804.IsIdealPairCoprime.of_surjective`,
    `Papers.arxiv_2602_18804.IsIdealPairCoprime.quotient`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.of_surjective`,
    `Papers.arxiv_2602_18804.IsWeaklyCoprimeModule.quotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18804

open scoped Pointwise TensorProduct

/-! ### 1. Elementwise versus idealwise coprimality -/

section GlobalCoprime

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For any commutative ring `R` and `R`-module `M`, every scalar `r : R` satisfies
`r • ⊤ = ⊥ ∨ r • ⊤ = ⊤` if and only if every ideal `I : Ideal R` satisfies
`I • ⊤ = ⊥ ∨ I • ⊤ = ⊤`. -/
theorem forall_pointwise_smul_top_eq_bot_or_top_iff :
    (∀ r : R, r • (⊤ : Submodule R M) = ⊥ ∨ r • (⊤ : Submodule R M) = ⊤) ↔
      (∀ I : Ideal R, I • (⊤ : Submodule R M) = ⊥ ∨ I • (⊤ : Submodule R M) = ⊤) := by
  refine ⟨fun h I ↦ ?_, fun h r ↦ ?_⟩
  · by_cases hbot : I • (⊤ : Submodule R M) = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ r ∈ I, r • (⊤ : Submodule R M) ≠ ⊥ := by
        by_contra! hall
        apply hbot
        rw [ideal_smul_top_eq_bot_iff]
        intro r hr m
        have hmem : r • m ∈ r • (⊤ : Submodule R M) :=
          Submodule.smul_mem_pointwise_smul m r ⊤ Submodule.mem_top
        rwa [hall r hr, Submodule.mem_bot] at hmem
      obtain ⟨r, hrI, hr0⟩ := hex
      have hrtop : r • (⊤ : Submodule R M) = ⊤ := (h r).resolve_left hr0
      rw [eq_top_iff]
      intro y hy
      rw [← hrtop, Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨x, _, rfl⟩ := hy
      exact Submodule.smul_mem_smul hrI Submodule.mem_top
  · rw [← span_singleton_smul_eq_pointwise_smul]
    exact h (Ideal.span {r})

/-- Every globally coprime `R`-module is `I`-coprime for every ideal `I` of `R`. -/
instance IsCoprimeModule.instIsIdealCoprime [IsCoprimeModule R M] (I : Ideal R) :
    IsIdealCoprime I M where
  smul_top_eq_bot_or_top :=
    forall_pointwise_smul_top_eq_bot_or_top_iff.mp IsCoprimeModule.smul_top_eq_bot_or_top I

/-- Local-to-global characterization of coprime modules: an `R`-module `M` is coprime if and only
if `M` is `I`-coprime for every ideal `I` of `R`. -/
theorem isCoprimeModule_iff_forall_isIdealCoprime :
    IsCoprimeModule R M ↔ ∀ I : Ideal R, IsIdealCoprime I M := by
  simp only [isCoprimeModule_iff, isIdealCoprime_iff]
  exact forall_pointwise_smul_top_eq_bot_or_top_iff

end GlobalCoprime

/-! ### 2. Quotient and tensor characterizations of `I`-coprime modules -/

section IdealCoprimeCharacterizations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `M ⧸ (P : Submodule R M)` is `R`-linearly isomorphic to `M ⧸ Q` and `J • ⊤ ≤ P`, then
`J • ⊤ ≤ Q` because `J` annihilates `M ⧸ P` and hence also `M ⧸ Q`. -/
private theorem smul_top_le_of_quotient_linearEquiv {J : Ideal R} {P Q : Submodule R M}
    (hJP : J • (⊤ : Submodule R M) ≤ P) (e : (M ⧸ P) ≃ₗ[R] (M ⧸ Q)) :
    J • (⊤ : Submodule R M) ≤ Q := by
  rw [Submodule.smul_le]
  intro a ha m _
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  let y : M ⧸ Q := Submodule.Quotient.mk m
  change a • y = 0
  have ha0 : a • e.symm y = 0 := by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective P (e.symm y)
    rw [← hx, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hJP (Submodule.smul_mem_smul ha Submodule.mem_top)
  rw [← e.apply_symm_apply y, ← map_smul, ha0, map_zero]

/-- If `M ⧸ (I • ⊤)` is `R`-linearly isomorphic to `M`, then `I • (⊤ : Submodule R M) = ⊥`. -/
private theorem smul_top_eq_bot_of_quotient_linearEquiv {I : Ideal R}
    (e : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] M) :
    I • (⊤ : Submodule R M) = ⊥ := by
  rw [eq_bot_iff]
  exact smul_top_le_of_quotient_linearEquiv le_rfl (e ≪≫ₗ (Submodule.quotEquivOfEqBot ⊥ rfl).symm)

/-- An `R`-module `M` is `I`-coprime if and only if either `M ⧸ (I • ⊤)` is `R`-linearly
isomorphic to `M` or `M ⧸ (I • ⊤)` is a subsingleton. -/
theorem isIdealCoprime_iff_quotient_linearEquiv_or_subsingleton {I : Ideal R} :
    IsIdealCoprime I M ↔
      Nonempty ((M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] M) ∨
        Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) := by
  rw [isIdealCoprime_iff, Submodule.Quotient.subsingleton_iff]
  exact ⟨fun h ↦ h.imp_left fun hbot ↦ ⟨Submodule.quotEquivOfEqBot _ hbot⟩,
    fun h ↦ h.imp_left fun ⟨e⟩ ↦ smul_top_eq_bot_of_quotient_linearEquiv e⟩

/-- An `R`-module `M` is `I`-coprime if and only if either `(R ⧸ I) ⊗[R] M` is `R`-linearly
isomorphic to `M` or `(R ⧸ I) ⊗[R] M` is a subsingleton. -/
theorem isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton {I : Ideal R} :
    IsIdealCoprime I M ↔
      Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R] M) ∨ Subsingleton ((R ⧸ I) ⊗[R] M) := by
  rw [isIdealCoprime_iff_quotient_linearEquiv_or_subsingleton]
  let eqv := TensorProduct.quotTensorEquivQuotSMul M I
  refine or_congr ⟨fun ⟨e⟩ ↦ ⟨eqv ≪≫ₗ e⟩, fun ⟨e⟩ ↦ ⟨eqv.symm ≪≫ₗ e⟩⟩
    eqv.symm.toEquiv.subsingleton_congr

variable (M) in
/-- Three-way characterization of `I`-coprime modules via quotient modules `M ⧸ (I • ⊤)` and
tensor products `(R ⧸ I) ⊗[R] M`. -/
theorem isIdealCoprime_tfae (I : Ideal R) :
    List.TFAE
      [ IsIdealCoprime I M,
        Nonempty ((M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] M) ∨
          Subsingleton (M ⧸ (I • (⊤ : Submodule R M))),
        Nonempty (((R ⧸ I) ⊗[R] M) ≃ₗ[R] M) ∨ Subsingleton ((R ⧸ I) ⊗[R] M) ] := by
  tfae_have 1 ↔ 2 := isIdealCoprime_iff_quotient_linearEquiv_or_subsingleton
  tfae_have 1 ↔ 3 := isIdealCoprime_iff_tensor_linearEquiv_or_subsingleton
  tfae_finish

end IdealCoprimeCharacterizations

/-! ### 3. Canonical examples of coprime and `I`-coprime modules -/

section CanonicalExamples

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every `R`-module is `⊥`-coprime because `⊥ • ⊤ = ⊥`. -/
instance IsIdealCoprime.instBot : IsIdealCoprime (⊥ : Ideal R) M where
  smul_top_eq_bot_or_top :=
    Or.inl (ideal_smul_top_eq_bot_iff.mpr fun a ha m ↦ by
      rw [(Submodule.mem_bot R).mp ha, zero_smul])

/-- Every `R`-module is `⊤`-coprime because `⊤ • ⊤ = ⊤`. -/
instance IsIdealCoprime.instTop : IsIdealCoprime (⊤ : Ideal R) M where
  smul_top_eq_bot_or_top := Or.inr (Submodule.top_smul _)

/-- Every simple `R`-module is a coprime `R`-module. -/
theorem IsCoprimeModule.of_isSimpleModule [IsSimpleModule R M] : IsCoprimeModule R M where
  smul_top_eq_bot_or_top r := eq_bot_or_eq_top (r • (⊤ : Submodule R M))

/-- Every module over a simple commutative ring is a coprime module. -/
theorem IsCoprimeModule.of_isSimpleRing [IsSimpleRing R] : IsCoprimeModule R M := by
  rw [isCoprimeModule_iff_forall_isIdealCoprime]
  intro I
  rcases eq_bot_or_eq_top I with rfl | rfl <;> infer_instance

/-- Every idempotent ideal `I` (`I ^ 2 = I`) of `R` is `I`-coprime when viewed as an
`R`-module. -/
theorem IsIdealCoprime.ideal_of_sq_eq_self {I : Ideal R} (hI : I ^ 2 = I) :
    IsIdealCoprime I I := by
  refine ⟨Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  have hx2 : x.1 ∈ I * I := by
    rw [← sq, hI]
    exact x.2
  have hmem : ∀ z ∈ I * I, ∃ hz : z ∈ I, (⟨z, hz⟩ : I) ∈ I • (⊤ : Submodule R I) := fun z hz ↦ by
    refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) ?_
    · refine ⟨I.mul_mem_left a hb, ?_⟩
      have hsmul : (⟨a * b, I.mul_mem_left a hb⟩ : I) = a • (⟨b, hb⟩ : I) := rfl
      rw [hsmul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · rintro u v ⟨hu, hmem_u⟩ ⟨hv, hmem_v⟩
      exact ⟨I.add_mem hu hv, add_mem hmem_u hmem_v⟩
  obtain ⟨_, hmem_x⟩ := hmem x.1 hx2
  exact hmem_x

/-- Every idempotent ideal `I` (`IsIdempotentElem I`) of `R` is `I`-coprime as an `R`-module. -/
theorem IsIdealCoprime.ideal_of_isIdempotentElem {I : Ideal R} (hI : IsIdempotentElem I) :
    IsIdealCoprime I I :=
  IsIdealCoprime.ideal_of_sq_eq_self (by rw [sq, hI.eq])

/-- Every square-zero ideal `I` (`I ^ 2 = ⊥`) of `R` is `I`-coprime when viewed as an
`R`-module. -/
theorem IsIdealCoprime.ideal_of_sq_eq_bot {I : Ideal R} (hI : I ^ 2 = ⊥) :
    IsIdealCoprime I I := by
  refine ⟨Or.inl (ideal_smul_top_eq_bot_iff.mpr fun a ha ⟨b, hb⟩ ↦ Subtype.ext ?_)⟩
  have hab : a * b ∈ I ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha hb
  rwa [hI, Submodule.mem_bot] at hab

end CanonicalExamples

/-! ### 4. Quotient and tensor characterizations of `(I, J)`-coprime modules -/

section IdealPairCoprimeCharacterizations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is `(I, J)`-coprime if and only if `M ⧸ ((I * J) • ⊤)` is `R`-linearly
isomorphic either to `M ⧸ (I • ⊤)` or to `M ⧸ (J • ⊤)`. -/
theorem isIdealPairCoprime_iff_quotient_linearEquiv {I J : Ideal R} :
    IsIdealPairCoprime I J M ↔
      Nonempty ((M ⧸ ((I * J) • (⊤ : Submodule R M))) ≃ₗ[R]
        (M ⧸ (I • (⊤ : Submodule R M)))) ∨
      Nonempty ((M ⧸ ((I * J) • (⊤ : Submodule R M))) ≃ₗ[R]
        (M ⧸ (J • (⊤ : Submodule R M)))) := by
  rw [isIdealPairCoprime_iff]
  refine or_congr
    ⟨fun h ↦ ⟨Submodule.quotEquivOfEq _ _ h⟩, fun ⟨e⟩ ↦ le_antisymm
      (Submodule.smul_mono_left Ideal.mul_le_left)
      (smul_top_le_of_quotient_linearEquiv le_rfl e.symm)⟩
    ⟨fun h ↦ ⟨Submodule.quotEquivOfEq _ _ h⟩, fun ⟨e⟩ ↦ le_antisymm
      (Submodule.smul_mono_left Ideal.mul_le_right)
      (smul_top_le_of_quotient_linearEquiv le_rfl e.symm)⟩

/-- An `R`-module `M` is `(I, J)`-coprime if and only if `(R ⧸ (I * J)) ⊗[R] M` is `R`-linearly
isomorphic either to `(R ⧸ I) ⊗[R] M` or to `(R ⧸ J) ⊗[R] M`. -/
theorem isIdealPairCoprime_iff_tensor_linearEquiv {I J : Ideal R} :
    IsIdealPairCoprime I J M ↔
      Nonempty (((R ⧸ (I * J)) ⊗[R] M) ≃ₗ[R] ((R ⧸ I) ⊗[R] M)) ∨
        Nonempty (((R ⧸ (I * J)) ⊗[R] M) ≃ₗ[R] ((R ⧸ J) ⊗[R] M)) := by
  rw [isIdealPairCoprime_iff_quotient_linearEquiv]
  let eIJ := TensorProduct.quotTensorEquivQuotSMul M (I * J)
  let eI := TensorProduct.quotTensorEquivQuotSMul M I
  let eJ := TensorProduct.quotTensorEquivQuotSMul M J
  exact or_congr
    ⟨fun ⟨e⟩ ↦ ⟨eIJ ≪≫ₗ e ≪≫ₗ eI.symm⟩, fun ⟨e⟩ ↦ ⟨eIJ.symm ≪≫ₗ e ≪≫ₗ eI⟩⟩
    ⟨fun ⟨e⟩ ↦ ⟨eIJ ≪≫ₗ e ≪≫ₗ eJ.symm⟩, fun ⟨e⟩ ↦ ⟨eIJ.symm ≪≫ₗ e ≪≫ₗ eJ⟩⟩

variable (M) in
/-- Three-way characterization of `(I, J)`-coprime modules via quotient modules and tensor
products. -/
theorem isIdealPairCoprime_tfae (I J : Ideal R) :
    List.TFAE
      [ IsIdealPairCoprime I J M,
        Nonempty ((M ⧸ ((I * J) • (⊤ : Submodule R M))) ≃ₗ[R]
          (M ⧸ (I • (⊤ : Submodule R M)))) ∨
        Nonempty ((M ⧸ ((I * J) • (⊤ : Submodule R M))) ≃ₗ[R]
          (M ⧸ (J • (⊤ : Submodule R M)))),
        Nonempty (((R ⧸ (I * J)) ⊗[R] M) ≃ₗ[R] ((R ⧸ I) ⊗[R] M)) ∨
          Nonempty (((R ⧸ (I * J)) ⊗[R] M) ≃ₗ[R] ((R ⧸ J) ⊗[R] M)) ] := by
  tfae_have 1 ↔ 2 := isIdealPairCoprime_iff_quotient_linearEquiv
  tfae_have 1 ↔ 3 := isIdealPairCoprime_iff_tensor_linearEquiv
  tfae_finish

end IdealPairCoprimeCharacterizations

/-! ### 5. Implication chart between global and local coprimality classes -/

section ImplicationChart

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every `I`-coprime `R`-module is `(I, J)`-coprime for every ideal `J` of `R`. -/
instance IsIdealCoprime.toIsIdealPairCoprimeLeft {I : Ideal R} [IsIdealCoprime I M]
    (J : Ideal R) : IsIdealPairCoprime I J M where
  mul_smul_top_eq_or_eq := by
    rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
    · left
      rw [mul_comm, mul_smul, hbot, Submodule.smul_bot]
    · right
      rw [mul_comm, mul_smul, htop]

/-- Every `I`-coprime `R`-module is `(J, I)`-coprime for every ideal `J` of `R`. -/
instance IsIdealCoprime.toIsIdealPairCoprimeRight {I : Ideal R} [IsIdealCoprime I M]
    (J : Ideal R) : IsIdealPairCoprime J I M where
  mul_smul_top_eq_or_eq := by
    rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
    · right
      rw [mul_smul, hbot, Submodule.smul_bot]
    · left
      rw [mul_smul, htop]

/-- Every `I`-coprime `R`-module is `I`-coreduced. -/
instance IsIdealCoprime.toIsIdealCoreduced {I : Ideal R} [IsIdealCoprime I M] :
    Module.IsIdealCoreduced I M :=
  isIdealPairCoprime_self_iff_isIdealCoreduced.mp inferInstance

/-- Every coprime `R`-module is weakly coprime (and therefore coreduced). -/
instance IsCoprimeModule.toIsWeaklyCoprimeModule [IsCoprimeModule R M] :
    IsWeaklyCoprimeModule R M :=
  isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime.mpr fun _ _ ↦ inferInstance

end ImplicationChart

/-! ### 6. Separating counterexamples for reverse implications -/

section SeparatingExamples

private theorem smul_quotient_mk_eq {R : Type*} [CommRing R] (I : Ideal R) (a r : R) :
    a • Ideal.Quotient.mk I r = Ideal.Quotient.mk I (a * r) := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]

private theorem ideal_smul_top_quotient_self_eq_bot {R : Type*} [CommRing R] (I : Ideal R) :
    I • (⊤ : Submodule R (R ⧸ I)) = ⊥ := by
  rw [ideal_smul_top_eq_bot_iff]
  intro a ha y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [smul_quotient_mk_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact I.mul_mem_right r ha

/-- `ℤ ⧸ (6)` is `(6)`-coprime as a `ℤ`-module because `(6) • ⊤ = ⊥`. -/
theorem isIdealCoprime_span_six_quotient_six_int :
    IsIdealCoprime (Ideal.span {(6 : ℤ)}) (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
  ⟨Or.inl (ideal_smul_top_quotient_self_eq_bot _)⟩

/-- `ℤ ⧸ (6)` is not `(2)`-coprime as a `ℤ`-module because `(2) • ⊤` is neither `⊥` nor `⊤`. -/
theorem not_isIdealCoprime_span_two_quotient_six_int :
    ¬ IsIdealCoprime (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(6 : ℤ)}) := by
  rw [isIdealCoprime_iff]
  rintro (hbot | htop)
  · have h2 := ideal_smul_top_eq_bot_iff.mp hbot 2 (Ideal.mem_span_singleton_self 2)
      (Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 1)
    rw [smul_quotient_mk_eq, mul_one, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h2
    omega
  · have h1 : Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 1 ∈
        (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})) := by
      rw [htop]
      exact Submodule.mem_top
    have hdiv : ∀ q ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) •
        (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})),
        ∃ k : ℤ, q = Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) (2 * k) := by
      intro q hq
      refine Submodule.smul_induction_on hq (fun a ha y _ ↦ ?_) ?_
      · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨c, rfl⟩ := ha
        exact ⟨c * r, by rw [smul_quotient_mk_eq, mul_assoc]⟩
      · rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₁ + k₂, by rw [← map_add, mul_add]⟩
    obtain ⟨k, hk⟩ := hdiv _ h1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hk
    omega

/-- `ℤ ⧸ (6)` is `(6)`-coprime yet not a coprime `ℤ`-module. -/
theorem not_isCoprimeModule_quotient_six_int :
    ¬ IsCoprimeModule ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
  fun _ ↦ not_isIdealCoprime_span_two_quotient_six_int inferInstance

/-- `ℤ ⧸ (4)` is `((4), (3))`-coprime as a `ℤ`-module. -/
theorem isIdealPairCoprime_span_four_span_three_quotient_four_int :
    IsIdealPairCoprime (Ideal.span {(4 : ℤ)}) (Ideal.span {(3 : ℤ)})
      (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  have : IsIdealCoprime (Ideal.span {(4 : ℤ)}) (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
    ⟨Or.inl (ideal_smul_top_quotient_self_eq_bot _)⟩
  infer_instance

/-- For `K = (2)` in `ℤ` and `M = ℤ ⧸ (4)`, `(K ^ 2) • ⊤ = ⊥`. -/
theorem sq_span_two_smul_top_quotient_four_eq_bot :
    ((Ideal.span {(2 : ℤ)} : Ideal ℤ) ^ 2) •
      (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) = ⊥ := by
  have hsq : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ^ 2 = Ideal.span {(4 : ℤ)} := by
    rw [Ideal.span_singleton_pow]
    norm_num
  rw [hsq]
  exact ideal_smul_top_quotient_self_eq_bot _

/-- For `K = (2)` in `ℤ` and `M = ℤ ⧸ (4)`, `K • ⊤ ≠ ⊥`. -/
theorem span_two_smul_top_quotient_four_ne_bot :
    (Ideal.span {(2 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) ≠ ⊥ := by
  intro hbot
  have h2 := ideal_smul_top_eq_bot_iff.mp hbot 2 (Ideal.mem_span_singleton_self 2)
    (Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) 1)
  rw [smul_quotient_mk_eq, mul_one, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h2
  omega

/-- `ℤ ⧸ (4)` is not a weakly coprime `ℤ`-module, separating `(I, J)`-coprimality from weak
coprimality. -/
theorem not_isWeaklyCoprimeModule_quotient_four_int :
    ¬ IsWeaklyCoprimeModule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
  intro _
  exact Module.not_isCoreducedModule_quotient_four_int inferInstance

/-- `ℤ` is `((2), ⊤)`-coprime as a `ℤ`-module. -/
theorem isIdealPairCoprime_span_two_top_int :
    IsIdealPairCoprime (Ideal.span {(2 : ℤ)}) (⊤ : Ideal ℤ) ℤ :=
  inferInstance

/-- `ℤ` is not `(2)`-coprime as a `ℤ`-module, separating `(I, J)`-coprimality from
`I`-coprimality. -/
theorem not_isIdealCoprime_span_two_int :
    ¬ IsIdealCoprime (Ideal.span {(2 : ℤ)}) ℤ :=
  fun _ ↦ Module.not_isIdealCoreduced_span_two_int inferInstance

/-- If `I` is an idempotent ideal (`I ^ 2 = I`) and `M` is an `R`-module with `I • ⊤ ≠ ⊥` and
`I • ⊤ ≠ ⊤`, then `M` is `I`-coreduced but not `I`-coprime. -/
theorem isIdealCoreduced_and_not_isIdealCoprime_of_sq_eq_self
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I ^ 2 = I) (hbot : I • (⊤ : Submodule R M) ≠ ⊥) (htop : I • (⊤ : Submodule R M) ≠ ⊤) :
    Module.IsIdealCoreduced I M ∧ ¬ IsIdealCoprime I M :=
  ⟨Module.IsIdealCoreduced.of_sq_eq_self hI,
    fun h ↦ h.smul_top_eq_bot_or_top.elim hbot htop⟩

/-- `ZMod 6` is `(3)`-coreduced over itself. -/
theorem isIdealCoreduced_span_three_zmod_six :
    Module.IsIdealCoreduced (Ideal.span {(3 : ZMod 6)}) (ZMod 6) :=
  Module.isIdealCoreduced_span_three_zmod_six

/-- `ZMod 6` is not `(3)`-coprime over itself, separating `I`-coreducedness from
`I`-coprimality. -/
theorem not_isIdealCoprime_span_three_zmod_six :
    ¬ IsIdealCoprime (Ideal.span {(3 : ZMod 6)}) (ZMod 6) := by
  rw [isIdealCoprime_iff, not_or]
  exact ⟨Module.smul_top_span_three_zmod_six_ne_bot, Module.smul_top_span_three_zmod_six_ne_top⟩

end SeparatingExamples

/-! ### 7. Closure under homomorphic images and quotient modules -/

section HomomorphicImages

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem map_ideal_smul_top_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (I : Ideal R) :
    (I • (⊤ : Submodule R M)).map f = I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- `I`-coprimality pushes forward along any surjective `R`-linear map. -/
theorem IsIdealCoprime.of_surjective {I : Ideal R} [IsIdealCoprime I M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsIdealCoprime I N := by
  rw [isIdealCoprime_iff]
  rcases IsIdealCoprime.smul_top_eq_bot_or_top (I := I) (M := M) with hbot | htop
  · left
    rw [← map_ideal_smul_top_of_surjective hf I, hbot, Submodule.map_bot]
  · right
    rw [← map_ideal_smul_top_of_surjective hf I, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]

/-- Every quotient module of an `I`-coprime `R`-module is `I`-coprime. -/
instance IsIdealCoprime.quotient {I : Ideal R} [IsIdealCoprime I M] (P : Submodule R M) :
    IsIdealCoprime I (M ⧸ P) :=
  IsIdealCoprime.of_surjective P.mkQ P.mkQ_surjective

/-- Global coprimality pushes forward along any surjective `R`-linear map. -/
theorem IsCoprimeModule.of_surjective [IsCoprimeModule R M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsCoprimeModule R N :=
  isCoprimeModule_iff_forall_isIdealCoprime.mpr fun _ ↦ IsIdealCoprime.of_surjective f hf

/-- Every quotient module of a coprime `R`-module is coprime. -/
instance IsCoprimeModule.quotient [IsCoprimeModule R M] (P : Submodule R M) :
    IsCoprimeModule R (M ⧸ P) :=
  IsCoprimeModule.of_surjective P.mkQ P.mkQ_surjective

/-- `(I, J)`-coprimality pushes forward along any surjective `R`-linear map. -/
theorem IsIdealPairCoprime.of_surjective {I J : Ideal R} [IsIdealPairCoprime I J M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsIdealPairCoprime I J N := by
  rw [isIdealPairCoprime_iff]
  rcases IsIdealPairCoprime.mul_smul_top_eq_or_eq (I := I) (J := J) (M := M) with hI | hJ
  · left
    rw [← map_ideal_smul_top_of_surjective hf (I * J),
      ← map_ideal_smul_top_of_surjective hf I, hI]
  · right
    rw [← map_ideal_smul_top_of_surjective hf (I * J),
      ← map_ideal_smul_top_of_surjective hf J, hJ]

/-- Every quotient module of an `(I, J)`-coprime `R`-module is `(I, J)`-coprime. -/
instance IsIdealPairCoprime.quotient {I J : Ideal R} [IsIdealPairCoprime I J M]
    (P : Submodule R M) : IsIdealPairCoprime I J (M ⧸ P) :=
  IsIdealPairCoprime.of_surjective P.mkQ P.mkQ_surjective

/-- Weak coprimality pushes forward along any surjective `R`-linear map. -/
theorem IsWeaklyCoprimeModule.of_surjective [IsWeaklyCoprimeModule R M]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : IsWeaklyCoprimeModule R N :=
  isWeaklyCoprimeModule_iff_forall_isIdealPairCoprime.mpr fun _ _ ↦
    IsIdealPairCoprime.of_surjective f hf

/-- Every quotient module of a weakly coprime `R`-module is weakly coprime. -/
instance IsWeaklyCoprimeModule.quotient [IsWeaklyCoprimeModule R M] (P : Submodule R M) :
    IsWeaklyCoprimeModule R (M ⧸ P) :=
  IsWeaklyCoprimeModule.of_surjective P.mkQ P.mkQ_surjective

end HomomorphicImages

end Papers.arxiv_2602_18804
