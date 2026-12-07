module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, Mishty Ray, "Average
   divisibility in character tables of $\mathrm{GL}_2(\mathbb{F}_q)$", arXiv:2606.28085 (v1),
   https://arxiv.org/abs/2606.28085v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28085.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
public import TauCeti.RepresentationTheory.Induction.Character
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Conjugacy Classes and Character Values of $\mathrm{GL}_2(\mathbb{F}_q)$

This file formalizes the four-family conjugacy-class parametrization and cardinalities of
`GL₂(𝔽_q)`, the four-family irreducible-representation parameter counts (including the norm
factorization of Frobenius-fixed characters of `𝔽_{q^2}ˣ`), the induced-character formula over
finite groups, all sixteen character-value formulas across the four representation families and
four conjugacy-class families (both on canonical representatives and on arbitrary conjugate group
elements), and the block-indexed character table `gl2BlockTable` under standard Lean axioms.

## Main declarations

* `gl2EllipticSetoid`, `GL2ConjClassParam`, `GL2ConjClassParam.toConjClass`
  (`toConjClass_bijective`), and `gl2ConjClassParamEquiv`: Frobenius orbit setoid on elliptic
  units `Eˣ \ Fˣ`, four-family conjugacy-class parameter type, and canonical bijection onto
  `ConjClasses (GL (Fin 2) F)`.
* `natCard_units_field`, `two_mul_natCard_splitSemisimpleParam`, `natCard_splitSemisimpleParam`,
  `natCard_ellipticUnits`, `natCard_ellipticUnits_eq_sq_sub`, `two_mul_natCard_ellipticParam`,
  `natCard_ellipticParam`, `natCard_ellipticParam_eq_mul_div`, `natCard_GL2ConjClassParam`,
  `natCard_GL2ConjClassParam_eq_sum`, and `card_conjClasses_GL2_decomp`: family counts and total
  conjugacy-class decomposition `(q - 1) + (q - 1)(q - 2)/2 + (q^2 - q)/2 + (q - 1) = q^2 - 1`.
* `natCard_monoidHom_units`, `natCard_monoidHom_quadraticUnits`,
  `two_mul_natCard_principalSeriesParam`, `natCard_principalSeriesParam`,
  `algebraMap_norm_eq_pow_card_add_one`, `unitsMap_algebraMap_normUnits_eq_pow`,
  `unitsMap_algebraMap_unitsMap_norm_eq_pow`, `normUnits_pow_card`, `normUnits_surjective`,
  `natCard_nonRegularChar`, `comp_powMonoidHom_eq_self_iff_exists_comp_normUnits`,
  `comp_powMonoidHom_eq_self_iff_exists_comp_unitsMap_norm`, `natCard_regularChar`,
  `natCard_regularChar_eq_sq_sub`, `two_mul_natCard_cuspidalParam`, `natCard_cuspidalParam`,
  `natCard_GL2CharacterParam_eq_sum`, and `natCard_GL2CharacterParam_decomp`.
* `gl2BlockTable` and entry-count bridges `nonDivEntryCount_GL2_eq_gl2BlockTable`,
  `divEntryCount_GL2_eq_gl2BlockTable`, `zeroEntryCount_GL2_eq_gl2BlockTable`,
  `nonzeroEntryCount_GL2_eq_gl2BlockTable`, and `argIntervalProportion_GL2_eq_gl2BlockTable`.
* `indClassFun_eq_inv_card_mul_sum_indTerm`, `indClassFun_eq_inv_card_mul_sum`,
  `ind_character_eq_inv_card_mul_sum_indTerm`, and `ind_character_eq_inv_card_mul_sum`.
* One-dimensional character values: `character_GL2Linear_scalar_eq`,
  `character_GL2Linear_of_isConj_scalar`, `character_GL2Linear_diagGL_eq`,
  `character_GL2Linear_of_isConj_diagGL`, `character_GL2Linear_jordanGL_one_eq`,
  `character_GL2Linear_of_isConj_jordanGL_one`, `character_GL2Linear_gl2NonSplitTorusHom_eq`,
  `character_GL2Linear_of_isConj_gl2NonSplitTorusHom`, and
  `character_GL2Linear_of_isConj_gl2NonSplitTorusHom_pow`.
* Principal-series character values: `character_GL2PrincipalSeries_scalar_eq`,
  `character_GL2PrincipalSeries_of_isConj_scalar`, `character_GL2PrincipalSeries_diagGL_eq`,
  `character_GL2PrincipalSeries_of_isConj_diagGL`, `character_GL2PrincipalSeries_jordanGL_one_eq`,
  `character_GL2PrincipalSeries_of_isConj_jordanGL_one`,
  `character_GL2PrincipalSeries_gl2NonSplitTorusHom_eq`, and
  `character_GL2PrincipalSeries_of_isConj_gl2NonSplitTorusHom`.
* Steinberg and Steinberg-twist character values: `character_GL2Steinberg_scalar_eq`,
  `character_GL2Steinberg_of_isConj_scalar`, `character_GL2Steinberg_diagGL_eq`,
  `character_GL2Steinberg_of_isConj_diagGL`, `character_GL2Steinberg_jordanGL_one_eq`,
  `character_GL2Steinberg_of_isConj_jordanGL_one`,
  `character_GL2Steinberg_gl2NonSplitTorusHom_eq`,
  `character_GL2Steinberg_of_isConj_gl2NonSplitTorusHom`,
  `character_GL2SteinbergTwist_scalar_eq`, `character_GL2SteinbergTwist_of_isConj_scalar`,
  `character_GL2SteinbergTwist_diagGL_eq`, `character_GL2SteinbergTwist_of_isConj_diagGL`,
  `character_GL2SteinbergTwist_jordanGL_one_eq`,
  `character_GL2SteinbergTwist_of_isConj_jordanGL_one`,
  `character_GL2SteinbergTwist_gl2NonSplitTorusHom_eq`, and
  `character_GL2SteinbergTwist_of_isConj_gl2NonSplitTorusHom`.
* Cuspidal character values: `GL2CuspidalVirtualCharacter_of_isConj_scalar`,
  `GL2CuspidalVirtualCharacter_of_isConj_diagGL`,
  `GL2CuspidalVirtualCharacter_of_isConj_jordanGL_one`,
  `GL2CuspidalVirtualCharacter_of_isConj_gl2NonSplitTorusHom`, `character_GL2Cuspidal_scalar`,
  `character_GL2Cuspidal_of_isConj_scalar`, `character_GL2Cuspidal_diagGL`,
  `character_GL2Cuspidal_of_isConj_diagGL`, `character_GL2Cuspidal_jordanGL_one`,
  `character_GL2Cuspidal_of_isConj_jordanGL_one`, `character_GL2Cuspidal_gl2NonSplitTorusHom`,
  and `character_GL2Cuspidal_of_isConj_gl2NonSplitTorusHom`, together with all sixteen `@[simp]`
  block evaluations `gl2BlockTable_*`.

## Source correspondence

* Section 2.1 and Table 2.1 (`\label{s 2.1}`,
  `v3.tex`, lines 344–369, `arXiv:2606.28085v1`): four families of
  conjugacy classes of `GL₂(𝔽_q)` and their cardinalities.
* Section 2.2 (`\label{s 2.2}`, `v3.tex`, lines 370–419): four families of irreducible complex
  representations of `GL₂(𝔽_q)`, norm factorization of Frobenius-invariant characters of
  `𝔽_{q^2}ˣ`, and family counts.
* Section 3 (`\label{char-formula}`, `v3.tex`,
  lines 580–981): induced-character formula `(3.1)` and all sixteen character-value formulas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_28085

open scoped BigOperators Matrix
open CategoryTheory Matrix

/-! ### Combinatorial and conjugation helpers -/

/-- Twice the number of off-diagonal unordered pairs in `α` is `Nat.card α * (Nat.card α - 1)`. -/
private theorem two_mul_natCard_sym2_not_isDiag (α : Type*) [Finite α] :
    2 * Nat.card {s : Sym2 α // ¬ s.IsDiag} = Nat.card α * (Nat.card α - 1) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let D : Finset (α × α) := (Finset.univ : Finset α).offDiag
  let f : α × α → Sym2 α := fun p => s(p.1, p.2)
  have himg : ∀ z : Sym2 α, z ∈ D.image f ↔ ¬ z.IsDiag := fun z => by
    induction z using Sym2.ind with
    | _ a b =>
      simp only [D, f, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Prod.exists, Sym2.eq_iff, Sym2.mk_isDiag_iff]
      exact ⟨fun ⟨x, y, hxy, h⟩ => h.elim (fun ⟨rfl, rfl⟩ => hxy) (fun ⟨rfl, rfl⟩ => hxy.symm),
        fun hab => ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩⟩
  have hcard_img : (D.image f).card = Nat.card {s : Sym2 α // ¬ s.IsDiag} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight himg)
  have hfib : ∀ z ∈ D.image f, (D.filter (fun p => f p = z)).card = 2 := fun z hz => by
    have hnd : ¬ z.IsDiag := (himg z).mp hz
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
      have hset : D.filter (fun p => f p = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [D, f, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset]
      exact Finset.card_pair fun h => hab (Prod.mk.inj h).1
  have hsum : D.card = (D.image f).card * 2 := by
    rw [Finset.card_eq_sum_card_image f, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hoff : D.card = Nat.card α * (Nat.card α - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, ← Nat.card_eq_fintype_card]
    cases Nat.card α with
    | zero => simp
    | succ m =>
      change (m + 1) * (m + 1) - (m + 1) = (m + 1) * m
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  omega

/-- Twice the cardinality of a quotient by a two-element orbit setoid `{x, σ x}` (`σ x ≠ x`). -/
private theorem two_mul_natCard_quotient_of_orbit {α : Type*} [Finite α] (s : Setoid α)
    (σ : α → α) (hne : ∀ x, σ x ≠ x) (hs : ∀ x y, s x y ↔ y = x ∨ y = σ x) :
    2 * Nat.card (Quotient s) = Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have : Finite (Quotient s) := Finite.of_surjective (Quotient.mk s) Quotient.mk_surjective
  let _ : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  let q : α → Quotient s := Quotient.mk s
  have himg : (Finset.univ : Finset α).image q = Finset.univ := by
    ext o
    simp only [q, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact Quotient.exists_rep o
  have hfib : ∀ o ∈ (Finset.univ : Finset α).image q,
      ((Finset.univ : Finset α).filter (fun y => q y = o)).card = 2 := fun o _ => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep o
    have hset : (Finset.univ : Finset α).filter (fun y => q y = q x) = {x, σ x} := by
      ext y
      simp only [q, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hyx => (hs x y).mp (s.symm hyx), fun hy => s.symm ((hs x y).mpr hy)⟩
    rw [hset]
    exact Finset.card_pair (hne x).symm
  have hsum : (Finset.univ : Finset α).card = ((Finset.univ : Finset α).image q).card * 2 := by
    rw [Finset.card_eq_sum_card_image q, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [himg, Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hsum
  omega

/-- Complement-subtype cardinality identity on a finite type. -/
private theorem natCard_compl_add {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // ¬ P x} + Nat.card {x : α // P x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))]

/-- Characters of finite-dimensional representations are constant on conjugacy classes. -/
private theorem character_eq_of_isConj {G : Type} [Group G] (V : FDRep ℂ G) {g h : G}
    (hgh : IsConj g h) : V.character g = V.character h := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hgh
  exact (V.char_conj g c).symm

/-! ### Four-family parametrization and counts of conjugacy classes of $\mathrm{GL}_2(F)$ -/

/-- Frobenius orbit equivalence relation on elliptic torus parameters `Eˣ \ Fˣ`: two elements `x`
and `y` are related when `y = x` or `y = x ^ |F|`. -/
def gl2EllipticSetoid (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Setoid {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)} where
  r x y := y.1 = x.1 ∨ y.1 = x.1 ^ Fintype.card F
  iseqv := by
    have hinv (u : Eˣ) : (u ^ Fintype.card F) ^ Fintype.card F = u := by
      rw [← Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.units_pow_natCard_pow_natCard (K := F) u
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (hy | hy)
      · exact Or.inl hy.symm
      · exact Or.inr (by rw [hy, hinv])
    · rintro x y z (hy | hy) (hz | hz)
      · exact Or.inl (hz.trans hy)
      · exact Or.inr (by rw [hz, hy])
      · exact Or.inr (hz.trans hy)
      · exact Or.inl (by rw [hz, hy, hinv])

/-- Unfolding characterization of `gl2EllipticSetoid`. -/
theorem gl2EllipticSetoid_def {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (x y : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}) :
    (gl2EllipticSetoid F E) x y ↔ y.1 = x.1 ∨ y.1 = x.1 ^ Fintype.card F := Iff.rfl

/-- Simp characterization of `gl2EllipticSetoid`. -/
@[simp] theorem gl2EllipticSetoid_apply {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E]
    {x y : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}} :
    (gl2EllipticSetoid F E) x y ↔ y.1 = x.1 ∨ y.1 = x.1 ^ Fintype.card F := Iff.rfl

/-- Classical four-family parameters for the conjugacy classes of $\mathrm{GL}_2(F)$ over a finite
field `F` with quadratic extension `E`. -/
inductive GL2ConjClassParam (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] where
  /-- Parameter of the central scalar class `a • I`. -/
  | scalar (a : Fˣ)
  /-- Parameter of the split regular semisimple class `diag(a, b)` (`a ≠ b`). -/
  | splitSemisimple (s : Sym2 Fˣ) (hs : ¬ s.IsDiag)
  /-- Parameter of the elliptic class represented by an orbit `{α, α ^ |F|}` in `Eˣ \ Fˣ`. -/
  | elliptic (o : Quotient (gl2EllipticSetoid F E))
  /-- Parameter of the non-semisimple Jordan class with eigenvalue `a` and upper-right entry `1`. -/
  | jordan (a : Fˣ)

namespace GL2ConjClassParam
variable {F : Type*} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- Conjugacy class in `ConjClasses (GL (Fin 2) F)` associated to `GL2ConjClassParam F E`. -/
noncomputable def toConjClass : GL2ConjClassParam F E → ConjClasses (GL (Fin 2) F)
  | scalar a => ConjClasses.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) a)
  | splitSemisimple s _ =>
      Sym2.lift ⟨fun a b => ConjClasses.mk (TauCeti.diagGL ![a, b]), fun a b =>
        ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((TauCeti.isConj_diagGL_iff a b b a).mpr (Or.inr ⟨rfl, rfl⟩))⟩ s
  | elliptic o =>
      Quotient.lift (fun x => ConjClasses.mk (TauCeti.GL2NonSplitTorusHom F E x.1))
        (fun x _ h => ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff x.2).mpr
            (by rw [Nat.card_eq_fintype_card]; exact (gl2EllipticSetoid_def x _).mp h))) o
  | jordan a => ConjClasses.mk (TauCeti.jordanGL a (1 : F))

/-- Unfolding equation for `GL2ConjClassParam.toConjClass`. -/
theorem toConjClass_def (c : GL2ConjClassParam F E) :
    c.toConjClass =
      match c with
      | scalar a => ConjClasses.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) a)
      | splitSemisimple s _ =>
          Sym2.lift ⟨fun a b => ConjClasses.mk (TauCeti.diagGL ![a, b]), fun a b =>
            ConjClasses.mk_eq_mk_iff_isConj.mpr
              ((TauCeti.isConj_diagGL_iff a b b a).mpr (Or.inr ⟨rfl, rfl⟩))⟩ s
      | elliptic o =>
          Quotient.lift (fun x => ConjClasses.mk (TauCeti.GL2NonSplitTorusHom F E x.1))
            (fun x _ h => ConjClasses.mk_eq_mk_iff_isConj.mpr
              ((TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff x.2).mpr
                (by rw [Nat.card_eq_fintype_card]; exact (gl2EllipticSetoid_def x _).mp h))) o
      | jordan a => ConjClasses.mk (TauCeti.jordanGL a (1 : F)) := (rfl)

/-- Conjugacy class of a scalar parameter `a`. -/
@[simp] theorem toConjClass_scalar (a : Fˣ) :
    (scalar (E := E) a).toConjClass =
      ConjClasses.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := (rfl)

/-- Conjugacy class of a split regular semisimple parameter `s(a, b)`. -/
@[simp] theorem toConjClass_splitSemisimple_mk (a b : Fˣ) (hs : ¬ s(a, b).IsDiag) :
    (splitSemisimple (E := E) s(a, b) hs).toConjClass =
      ConjClasses.mk (TauCeti.diagGL ![a, b]) := (rfl)

/-- Conjugacy class of an elliptic parameter `⟦x⟧`. -/
@[simp] theorem toConjClass_elliptic_mk (x : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}) :
    (elliptic ⟦x⟧).toConjClass = ConjClasses.mk (TauCeti.GL2NonSplitTorusHom F E x.1) := (rfl)

/-- Conjugacy class of a Jordan parameter `a`. -/
@[simp] theorem toConjClass_jordan (a : Fˣ) :
    (jordan (E := E) a).toConjClass = ConjClasses.mk (TauCeti.jordanGL a (1 : F)) := (rfl)

/-- Distinct parameters in `GL2ConjClassParam F E` determine distinct conjugacy classes. -/
theorem toConjClass_injective : Function.Injective (toConjClass (F := F) (E := E)) := by
  intro c₁ c₂ h
  rcases c₁ with a | ⟨s, hs⟩ | o | a <;> rcases c₂ with b | ⟨t, ht⟩ | o' | b
  all_goals
    try (induction s using Sym2.ind with | _ a₁ a₂ => _)
    try (induction t using Sym2.ind with | _ b₁ b₂ => _)
    try (induction o using Quotient.ind with | _ x => _)
    try (induction o' using Quotient.ind with | _ y => _)
    simp only [toConjClass_scalar, toConjClass_splitSemisimple_mk, toConjClass_elliptic_mk,
      toConjClass_jordan, ConjClasses.mk_eq_mk_iff_isConj] at h
  · exact congrArg scalar ((TauCeti.isConj_scalar_iff a b).mp h)
  · exact absurd h (TauCeti.not_isConj_scalar_diagGL a (Sym2.mk_isDiag_iff.not.mp ht))
  · exact absurd h (TauCeti.not_isConj_scalar_gl2NonSplitTorusHom a y.2)
  · exact absurd h (TauCeti.not_isConj_scalar_jordanGL_one a b)
  · exact absurd h.symm (TauCeti.not_isConj_scalar_diagGL b (Sym2.mk_isDiag_iff.not.mp hs))
  · simp only [splitSemisimple.injEq]
    exact Sym2.eq_iff.mpr ((TauCeti.isConj_diagGL_iff a₁ a₂ b₁ b₂).mp h)
  · exact absurd h (TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom a₁ a₂ y.2)
  · exact absurd h (TauCeti.not_isConj_diagGL_jordanGL_one a₁ a₂ b)
  · exact absurd h.symm (TauCeti.not_isConj_scalar_gl2NonSplitTorusHom b x.2)
  · exact absurd h.symm (TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom b₁ b₂ x.2)
  · simp only [elliptic.injEq]; refine Quotient.sound ?_
    change (gl2EllipticSetoid F E) x y
    rw [gl2EllipticSetoid_apply, ← Nat.card_eq_fintype_card]
    exact (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff x.2).mp h
  · exact absurd h.symm (TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom b x.1)
  · exact absurd h.symm (TauCeti.not_isConj_scalar_jordanGL_one b a)
  · exact absurd h.symm (TauCeti.not_isConj_diagGL_jordanGL_one b₁ b₂ a)
  · exact absurd h (TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom a y.1)
  · exact congrArg jordan ((TauCeti.isConj_jordanGL_one_iff a b).mp h)

/-- Every conjugacy class in $\mathrm{GL}_2(F)$ arises from `GL2ConjClassParam F E`. -/
theorem toConjClass_surjective : Function.Surjective (toConjClass (F := F) (E := E)) := by
  intro C; obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rcases TauCeti.exists_isConj_normalForm E g with
    ⟨a, ha⟩ | ⟨a, b, hab, hconj⟩ | ⟨a, hconj⟩ | ⟨x, hx, hconj⟩
  · exact ⟨scalar a, by rw [toConjClass_scalar, ha]⟩
  · exact ⟨splitSemisimple s(a, b) (Sym2.mk_isDiag_iff.not.mpr hab),
      by rw [toConjClass_splitSemisimple_mk, ConjClasses.mk_eq_mk_iff_isConj]; exact hconj.symm⟩
  · exact ⟨jordan a, by rw [toConjClass_jordan, ConjClasses.mk_eq_mk_iff_isConj]; exact hconj.symm⟩
  · exact ⟨elliptic ⟦⟨x, hx⟩⟧,
      by rw [toConjClass_elliptic_mk, ConjClasses.mk_eq_mk_iff_isConj]; exact hconj.symm⟩

/-- `GL2ConjClassParam.toConjClass` is a bijection onto `ConjClasses (GL (Fin 2) F)`. -/
theorem toConjClass_bijective : Function.Bijective (toConjClass (F := F) (E := E)) :=
  ⟨toConjClass_injective, toConjClass_surjective⟩

end GL2ConjClassParam

/-- Canonical equivalence between `GL2ConjClassParam F E` and `ConjClasses (GL (Fin 2) F)`. -/
noncomputable def gl2ConjClassParamEquiv (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    GL2ConjClassParam F E ≃ ConjClasses (GL (Fin 2) F) :=
  Equiv.ofBijective GL2ConjClassParam.toConjClass GL2ConjClassParam.toConjClass_bijective

/-- Unfolding equation for `gl2ConjClassParamEquiv`. -/
theorem gl2ConjClassParamEquiv_def (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    gl2ConjClassParamEquiv F E =
      Equiv.ofBijective GL2ConjClassParam.toConjClass GL2ConjClassParam.toConjClass_bijective :=
  (rfl)

/-- Forward evaluation of `gl2ConjClassParamEquiv` equals `GL2ConjClassParam.toConjClass`. -/
@[simp] theorem gl2ConjClassParamEquiv_apply {F : Type*} [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (c : GL2ConjClassParam F E) :
    gl2ConjClassParamEquiv F E c = c.toConjClass := (rfl)

/-- Inverse of `gl2ConjClassParamEquiv` on `c.toConjClass` recovers `c`. -/
@[simp] theorem gl2ConjClassParamEquiv_symm_toConjClass {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (c : GL2ConjClassParam F E) : (gl2ConjClassParamEquiv F E).symm c.toConjClass = c :=
  (gl2ConjClassParamEquiv F E).symm_apply_apply c

instance instFiniteGL2ConjClassParam (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] : Finite (GL2ConjClassParam F E) :=
  Finite.of_equiv _ (gl2ConjClassParamEquiv F E).symm

/-- Total cardinality of `GL2ConjClassParam F E` equals `|F| ^ 2 - 1`. -/
theorem natCard_GL2ConjClassParam (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (GL2ConjClassParam F E) = Fintype.card F ^ 2 - 1 := by
  rw [Nat.card_congr (gl2ConjClassParamEquiv F E), TauCeti.card_conjClasses_GL2,
    Nat.card_eq_fintype_card]

/-- Equivalence decomposing `GL2ConjClassParam F E` into its four parameter families. -/
private def gl2ConjClassParamSumEquiv (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    GL2ConjClassParam F E ≃
      ((Fˣ ⊕ {s : Sym2 Fˣ // ¬ s.IsDiag}) ⊕ Quotient (gl2EllipticSetoid F E)) ⊕ Fˣ where
  toFun c := match c with
    | .scalar a => .inl (.inl (.inl a)) | .splitSemisimple s hs => .inl (.inl (.inr ⟨s, hs⟩))
    | .elliptic o => .inl (.inr o) | .jordan a => .inr a
  invFun x := match x with
    | .inl (.inl (.inl a)) => .scalar a | .inl (.inl (.inr ⟨s, hs⟩)) => .splitSemisimple s hs
    | .inl (.inr o) => .elliptic o | .inr a => .jordan a
  left_inv c := by rcases c with _ | ⟨_, _⟩ | _ | _ <;> rfl
  right_inv x := by rcases x with ((_ | ⟨_, _⟩) | _) | _ <;> rfl

/-- Decomposition of `Nat.card (GL2ConjClassParam F E)` as the sum of its four family sizes. -/
theorem natCard_GL2ConjClassParam_eq_sum (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (GL2ConjClassParam F E) =
      Nat.card Fˣ + Nat.card {s : Sym2 Fˣ // ¬ s.IsDiag} +
        Nat.card (Quotient (gl2EllipticSetoid F E)) + Nat.card Fˣ := by
  have : Finite E := Module.finite_of_finite F
  have : Finite (Quotient (gl2EllipticSetoid F E)) :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  rw [Nat.card_congr (gl2ConjClassParamSumEquiv F E), Nat.card_sum, Nat.card_sum, Nat.card_sum]

/-- Cardinality of `Fˣ` (indexing both scalar classes and Jordan classes in $\mathrm{GL}_2(F)$). -/
theorem natCard_units_field (F : Type*) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by rw [Nat.card_units, Nat.card_eq_fintype_card]

/-- Twice the number of split regular semisimple conjugacy classes in $\mathrm{GL}_2(F)$. -/
theorem two_mul_natCard_splitSemisimpleParam (F : Type*) [Field F] [Fintype F] :
    2 * Nat.card {s : Sym2 Fˣ // ¬ s.IsDiag} = (Fintype.card F - 1) * (Fintype.card F - 2) := by
  rw [two_mul_natCard_sym2_not_isDiag, natCard_units_field, Nat.sub_sub]

/-- Number of split regular semisimple conjugacy classes: `(|F| - 1) * (|F| - 2) / 2`. -/
theorem natCard_splitSemisimpleParam (F : Type*) [Field F] [Fintype F] :
    Nat.card {s : Sym2 Fˣ // ¬ s.IsDiag} = (Fintype.card F - 1) * (Fintype.card F - 2) / 2 := by
  have h := two_mul_natCard_splitSemisimpleParam F; omega

/-- Equivalence between `Fˣ` and the units of a quadratic extension `E` lying in `F`. -/
private noncomputable def unitsEquivMemRangeAlgebraMap (F : Type*) [Field F] (E : Type*)
    [Field E] [Algebra F E] : Fˣ ≃ {x : Eˣ // (x : E) ∈ Set.range (algebraMap F E)} where
  toFun a := ⟨Units.map (algebraMap F E : F →* E) a, ⟨a, rfl⟩⟩
  invFun x := Units.mk0 x.2.choose fun h0 => x.1.ne_zero (by rw [← x.2.choose_spec, h0, map_zero])
  left_inv a := by
    apply Units.ext; apply (algebraMap F E).injective
    have ha := (⟨(a : F), rfl⟩ :
      ((Units.map (algebraMap F E : F →* E) a : Eˣ) : E) ∈ Set.range (algebraMap F E)).choose_spec
    rw [Units.val_mk0]; exact ha
  right_inv x := by apply Subtype.ext; apply Units.ext; simpa using x.2.choose_spec

/-- Number of elliptic units `Eˣ \ Fˣ` in a quadratic extension `E / F`: `|F| * (|F| - 1)`. -/
theorem natCard_ellipticUnits (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)} =
      Fintype.card F * (Fintype.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  have hcompl := natCard_compl_add (fun x : Eˣ => (x : E) ∈ Set.range (algebraMap F E))
  have hmem : Nat.card {x : Eˣ // (x : E) ∈ Set.range (algebraMap F E)} = Fintype.card F - 1 := by
    rw [← Nat.card_congr (unitsEquivMemRangeAlgebraMap F E), natCard_units_field]
  have hE : Nat.card Eˣ = Fintype.card F ^ 2 - 1 := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F),
      Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hsq : Fintype.card F ^ 2 - 1 =
      Fintype.card F * (Fintype.card F - 1) + (Fintype.card F - 1) := by
    zify [hpos, Nat.one_le_pow 2 (Fintype.card F) hpos]; ring
  omega

/-- Number of elliptic units `Eˣ \ Fˣ` in expanded form `|F| ^ 2 - |F|`. -/
theorem natCard_ellipticUnits_eq_sq_sub (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)} =
      Fintype.card F ^ 2 - Fintype.card F := by
  rw [natCard_ellipticUnits, Nat.mul_sub_left_distrib, mul_one, sq]

/-- Twice the number of elliptic conjugacy classes in $\mathrm{GL}_2(F)$ equals
`|F| * (|F| - 1)`. -/
theorem two_mul_natCard_ellipticParam (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    2 * Nat.card (Quotient (gl2EllipticSetoid F E)) =
      Fintype.card F * (Fintype.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  let σ : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)} →
      {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)} := fun x =>
    ⟨x.1 ^ Fintype.card F, by
      rw [Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
      exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap x.2⟩
  have hne : ∀ x, σ x ≠ x := fun x h => by
    have hx : (x.1 : E) ^ Fintype.card F = (x.1 : E) := by
      simpa only [σ, Units.ext_iff, Units.val_pow_eq_pow_val] using congrArg Subtype.val h
    exact x.2 ((TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (x.1 : E)).mp hx)
  have hs : ∀ x y, (gl2EllipticSetoid F E) x y ↔ y = x ∨ y = σ x := fun x y => by
    simp only [gl2EllipticSetoid_apply, σ, Subtype.ext_iff]
  rw [two_mul_natCard_quotient_of_orbit (gl2EllipticSetoid F E) σ hne hs, natCard_ellipticUnits]

/-- Number of elliptic conjugacy classes in $\mathrm{GL}_2(F)$: `(|F| ^ 2 - |F|) / 2`. -/
theorem natCard_ellipticParam (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (Quotient (gl2EllipticSetoid F E)) =
      (Fintype.card F ^ 2 - Fintype.card F) / 2 := by
  have h := two_mul_natCard_ellipticParam F E
  rw [Nat.mul_sub_left_distrib, mul_one, ← sq] at h; omega

/-- Number of elliptic conjugacy classes in factored form `|F| * (|F| - 1) / 2`. -/
theorem natCard_ellipticParam_eq_mul_div (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (Quotient (gl2EllipticSetoid F E)) =
      Fintype.card F * (Fintype.card F - 1) / 2 := by
  have h := two_mul_natCard_ellipticParam F E; omega

/-- Four-family sum formula for the total number of conjugacy classes of $\mathrm{GL}_2(F)$. -/
theorem card_conjClasses_GL2_decomp (F : Type) [Field F] [Fintype F] :
    (Fintype.card F - 1) + (Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
        (Fintype.card F ^ 2 - Fintype.card F) / 2 + (Fintype.card F - 1) =
      Fintype.card F ^ 2 - 1 ∧
    Nat.card (ConjClasses (GL (Fin 2) F)) =
      (Fintype.card F - 1) + (Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
        (Fintype.card F ^ 2 - Fintype.card F) / 2 + (Fintype.card F - 1) := by
  have htot := natCard_GL2ConjClassParam F (QuadraticExt F)
  have hsum := natCard_GL2ConjClassParam_eq_sum F (QuadraticExt F)
  rw [natCard_units_field, natCard_splitSemisimpleParam, natCard_ellipticParam] at hsum
  have hconj : Nat.card (ConjClasses (GL (Fin 2) F)) = Fintype.card F ^ 2 - 1 := by
    rw [TauCeti.card_conjClasses_GL2, Nat.card_eq_fintype_card]
  exact ⟨hsum.symm.trans htot, hconj.trans (hsum.symm.trans htot).symm⟩

/-! ### Four-family irreducible representation counts, norm factorization, and `gl2BlockTable` -/

/-- Number of characters `Fˣ →* ℂˣ` (indexing linear characters and Steinberg twists). -/
theorem natCard_monoidHom_units (F : Type*) [Field F] [Fintype F] :
    Nat.card (Fˣ →* ℂˣ) = Fintype.card F - 1 := by
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, natCard_units_field]

/-- Number of characters `Eˣ →* ℂˣ` for a quadratic extension `E / F`: `|F| ^ 2 - 1`. -/
theorem natCard_monoidHom_quadraticUnits (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (Eˣ →* ℂˣ) = Fintype.card F ^ 2 - 1 := by
  have : Finite E := Module.finite_of_finite F
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Nat.card_units,
    Module.natCard_eq_pow_finrank (K := F), Algebra.IsQuadraticExtension.finrank_eq_two F E,
    Nat.card_eq_fintype_card]

/-- Twice the number of principal series parameters `{χ₁, χ₂}` (`χ₁ ≠ χ₂`). -/
theorem two_mul_natCard_principalSeriesParam (F : Type*) [Field F] [Fintype F] :
    2 * Nat.card {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} =
      (Fintype.card F - 1) * (Fintype.card F - 2) := by
  rw [two_mul_natCard_sym2_not_isDiag, natCard_monoidHom_units, Nat.sub_sub]

/-- Number of principal series parameters `{χ₁, χ₂}` (`χ₁ ≠ χ₂`): `(|F| - 1)(|F| - 2) / 2`. -/
theorem natCard_principalSeriesParam (F : Type*) [Field F] [Fintype F] :
    Nat.card {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} =
      (Fintype.card F - 1) * (Fintype.card F - 2) / 2 := by
  have h := two_mul_natCard_principalSeriesParam F; omega

/-- In a quadratic extension `E / F` of a finite field `F`, `N_{E/F}(α)` embeds as
`α ^ (|F| + 1)`. -/
theorem algebraMap_norm_eq_pow_card_add_one (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (α : E) :
    algebraMap F E (Algebra.norm F α) = α ^ (Fintype.card F + 1) := by
  have : Finite E := Module.finite_of_finite F
  rw [FiniteField.algebraMap_norm_eq_prod_pow, Algebra.IsQuadraticExtension.finrank_eq_two F E,
    Finset.prod_range_succ, Finset.prod_range_one, Nat.card_eq_fintype_card]
  simp only [pow_zero, pow_one, ← pow_succ']

/-- On units of `E / F`, `TauCeti.Algebra.normUnits F α` embeds into `Eˣ` as `α ^ (|F| + 1)`. -/
theorem unitsMap_algebraMap_normUnits_eq_pow (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (α : Eˣ) :
    Units.map (algebraMap F E : F →* E) (TauCeti.Algebra.normUnits F α) =
      α ^ (Fintype.card F + 1) := by
  apply Units.ext
  rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.Algebra.coe_normUnits, Units.val_pow_eq_pow_val,
    algebraMap_norm_eq_pow_card_add_one]

/-- Equality between `Units.map (Algebra.norm F)` and `TauCeti.Algebra.normUnits F`. -/
private theorem unitsMap_norm_eq_normUnits (F : Type*) [Field F] (E : Type*) [Field E]
    [Algebra F E] :
    Units.map (Algebra.norm F : E →* F) = (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) :=
  MonoidHom.ext fun x => Units.ext (by simp)

/-- On units of `E / F`, `Units.map (Algebra.norm F) α` embeds into `Eˣ` as `α ^ (|F| + 1)`. -/
theorem unitsMap_algebraMap_unitsMap_norm_eq_pow (F : Type*) [Field F] [Fintype F] {E : Type*}
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (α : Eˣ) :
    Units.map (algebraMap F E : F →* E) (Units.map (Algebra.norm F) α) =
      α ^ (Fintype.card F + 1) := by
  rw [unitsMap_norm_eq_normUnits, unitsMap_algebraMap_normUnits_eq_pow]

/-- `TauCeti.Algebra.normUnits F` is invariant under the `|F|`-th Frobenius power. -/
theorem normUnits_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (α : Eˣ) :
    TauCeti.Algebra.normUnits F (α ^ Fintype.card F) = TauCeti.Algebra.normUnits F α := by
  apply Units.ext; apply (algebraMap F E).injective
  rw [TauCeti.Algebra.coe_normUnits, TauCeti.Algebra.coe_normUnits,
    algebraMap_norm_eq_pow_card_add_one, algebraMap_norm_eq_pow_card_add_one,
    Units.val_pow_eq_pow_val, pow_succ, pow_succ', ← Nat.card_eq_fintype_card,
    TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) (α : E), mul_comm]

/-- Surjectivity of `TauCeti.Algebra.normUnits F : Eˣ →* Fˣ` for a quadratic extension of finite
fields. -/
theorem normUnits_surjective (F : Type*) [Field F] [Finite F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Function.Surjective (TauCeti.Algebra.normUnits F : Eˣ →* Fˣ) := by
  have : Finite E := Module.finite_of_finite F
  intro a; obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective F E a
  exact ⟨x, Units.ext (by rw [TauCeti.Algebra.coe_normUnits]; exact congrArg Units.val hx)⟩

/-- Number of non-regular (Frobenius-fixed) characters of `Eˣ` equals `|F| - 1`. -/
theorem natCard_nonRegularChar (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) = θ} =
      Fintype.card F - 1 := by
  have : Finite E := Module.finite_of_finite F
  rw [IsCyclic.natCard_monoidHom_comp_powMonoidHom_eq_eq_gcd Eˣ ℂ Fintype.card_ne_zero]
  have hE : Nat.card Eˣ = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    rw [Nat.card_units, Module.natCard_eq_pow_finrank (K := F),
      Algebra.IsQuadraticExtension.finrank_eq_two F E, Nat.card_eq_fintype_card]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    zify [hpos, Nat.one_le_pow 2 (Fintype.card F) hpos]; ring
  rw [hE]; exact Nat.gcd_eq_right (dvd_mul_right (Fintype.card F - 1) (Fintype.card F + 1))

/-- Pullback of characters along `TauCeti.Algebra.normUnits F` is bijective onto Frobenius-fixed
characters of `Eˣ`. -/
private theorem pullback_normUnits_bijective (F : Type*) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Function.Bijective
      (fun χ : Fˣ →* ℂˣ =>
        (⟨χ.comp (TauCeti.Algebra.normUnits F),
          MonoidHom.ext fun α => by
            simp only [MonoidHom.comp_apply, powMonoidHom_apply, normUnits_pow_card]⟩ :
          {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) = θ})) := by
  have : Finite E := Module.finite_of_finite F
  have hinj : Function.Injective
      (fun χ : Fˣ →* ℂˣ =>
        (⟨χ.comp (TauCeti.Algebra.normUnits F),
          MonoidHom.ext fun α => by
            simp only [MonoidHom.comp_apply, powMonoidHom_apply, normUnits_pow_card]⟩ :
          {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) = θ})) := by
    intro χ₁ χ₂ h; have h' := congrArg Subtype.val h
    apply MonoidHom.ext; intro a; obtain ⟨α, rfl⟩ := normUnits_surjective F E a
    exact DFunLike.congr_fun h' α
  refine hinj.bijective_of_nat_card_le ?_
  rw [natCard_nonRegularChar, natCard_monoidHom_units]

/-- A character `θ : Eˣ →* ℂˣ` is non-regular (`θ ∘ (· ^ |F|) = θ`) if and only if it factors
through `TauCeti.Algebra.normUnits F : Eˣ →* Fˣ`. -/
theorem comp_powMonoidHom_eq_self_iff_exists_comp_normUnits {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (θ : Eˣ →* ℂˣ) :
    θ.comp (powMonoidHom (Fintype.card F)) = θ ↔
      ∃ χ : Fˣ →* ℂˣ, θ = χ.comp (TauCeti.Algebra.normUnits F) := by
  refine ⟨fun hθ => ?_, ?_⟩
  · obtain ⟨χ, hχ⟩ := (pullback_normUnits_bijective F E).surjective ⟨θ, hθ⟩
    exact ⟨χ, (congrArg Subtype.val hχ).symm⟩
  · rintro ⟨χ, rfl⟩; ext α; simp only [MonoidHom.comp_apply, powMonoidHom_apply, normUnits_pow_card]

/-- Norm factorization of Frobenius-fixed characters of `Eˣ` spelled directly with
`Units.map (Algebra.norm F)`. -/
theorem comp_powMonoidHom_eq_self_iff_exists_comp_unitsMap_norm {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (θ : Eˣ →* ℂˣ) :
    θ.comp (powMonoidHom (Fintype.card F)) = θ ↔
      ∃ χ : Fˣ →* ℂˣ, θ = χ.comp (Units.map (Algebra.norm F)) := by
  rw [unitsMap_norm_eq_normUnits]; exact comp_powMonoidHom_eq_self_iff_exists_comp_normUnits θ

/-- Number of regular characters of `Eˣ` (`θ ∘ (· ^ |F|) ≠ θ`) equals `|F| * (|F| - 1)`. -/
theorem natCard_regularChar (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} =
      Fintype.card F * (Fintype.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  have hcompl :=
    natCard_compl_add (fun θ : Eˣ →* ℂˣ => θ.comp (powMonoidHom (Fintype.card F)) = θ)
  rw [natCard_nonRegularChar F E, natCard_monoidHom_quadraticUnits F E] at hcompl
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hsq : Fintype.card F ^ 2 - 1 =
      Fintype.card F * (Fintype.card F - 1) + (Fintype.card F - 1) := by
    zify [hpos, Nat.one_le_pow 2 (Fintype.card F) hpos]; ring
  rw [hsq] at hcompl
  exact Nat.add_right_cancel hcompl

/-- Number of regular characters of `Eˣ` in expanded form `|F| ^ 2 - |F|`. -/
theorem natCard_regularChar_eq_sq_sub (F : Type*) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} =
      Fintype.card F ^ 2 - Fintype.card F := by
  rw [natCard_regularChar, Nat.mul_sub_left_distrib, mul_one, sq]

/-- Twice the number of cuspidal character parameters `{θ, θ ^ |F|}` equals `|F| * (|F| - 1)`. -/
theorem two_mul_natCard_cuspidalParam (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    2 * Nat.card (Quotient (TauCeti.gl2CuspidalSetoid F E)) =
      Fintype.card F * (Fintype.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  have hinv (θ : Eˣ →* ℂˣ) :
      (θ.comp (powMonoidHom (Fintype.card F))).comp (powMonoidHom (Fintype.card F)) = θ := by
    rw [MonoidHom.comp_assoc, ← Nat.card_eq_fintype_card,
      TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom (K := F), MonoidHom.comp_id]
  let σ : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} →
      {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ} := fun θ =>
    ⟨θ.1.comp (powMonoidHom (Fintype.card F)), by rw [hinv]; exact θ.2.symm⟩
  have hne : ∀ θ, σ θ ≠ θ := fun θ h => θ.2 (congrArg Subtype.val h)
  have hs : ∀ θ θ', (TauCeti.gl2CuspidalSetoid F E) θ θ' ↔ θ' = θ ∨ θ' = σ θ := fun θ θ' => by
    simp only [TauCeti.gl2CuspidalSetoid_apply, σ, Subtype.ext_iff]
  rw [two_mul_natCard_quotient_of_orbit (TauCeti.gl2CuspidalSetoid F E) σ hne hs,
    natCard_regularChar]

/-- Number of cuspidal character parameters `{θ, θ ^ |F|}`: `|F| * (|F| - 1) / 2`. -/
theorem natCard_cuspidalParam (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    Nat.card (Quotient (TauCeti.gl2CuspidalSetoid F E)) =
      Fintype.card F * (Fintype.card F - 1) / 2 := by
  have h := two_mul_natCard_cuspidalParam F E; omega

/-- Equivalence decomposing `TauCeti.GL2CharacterParam F E` into its four parameter families. -/
private def gl2CharacterParamSumEquiv (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    TauCeti.GL2CharacterParam F E ≃
      (((Fˣ →* ℂˣ) ⊕ (Fˣ →* ℂˣ)) ⊕ {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag}) ⊕
        Quotient (TauCeti.gl2CuspidalSetoid F E) where
  toFun
    | .linear α => Sum.inl (Sum.inl (Sum.inl α))
    | .steinbergTwist α => Sum.inl (Sum.inl (Sum.inr α))
    | .principalSeries s hs => Sum.inl (Sum.inr ⟨s, hs⟩)
    | .cuspidal o => Sum.inr o
  invFun
    | Sum.inl (Sum.inl (Sum.inl α)) => .linear α
    | Sum.inl (Sum.inl (Sum.inr α)) => .steinbergTwist α
    | Sum.inl (Sum.inr ⟨s, hs⟩) => .principalSeries s hs
    | Sum.inr o => .cuspidal o
  left_inv i := by rcases i with _ | _ | ⟨_, _⟩ | _ <;> rfl
  right_inv x := by rcases x with ((_ | _) | ⟨_, _⟩) | _ <;> rfl

/-- Decomposition of `Nat.card (TauCeti.GL2CharacterParam F E)` into its four family counts. -/
theorem natCard_GL2CharacterParam_eq_sum (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (TauCeti.GL2CharacterParam F E) =
      Nat.card (Fˣ →* ℂˣ) + Nat.card (Fˣ →* ℂˣ) +
        Nat.card {s : Sym2 (Fˣ →* ℂˣ) // ¬ s.IsDiag} +
        Nat.card (Quotient (TauCeti.gl2CuspidalSetoid F E)) := by
  have : Finite E := Module.finite_of_finite F
  have : Finite (Quotient (TauCeti.gl2CuspidalSetoid F E)) :=
    Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  rw [Nat.card_congr (gl2CharacterParamSumEquiv F E), Nat.card_sum, Nat.card_sum, Nat.card_sum]

/-- Explicit four-family sum formula for `Nat.card (TauCeti.GL2CharacterParam F E)`. -/
theorem natCard_GL2CharacterParam_decomp (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Nat.card (TauCeti.GL2CharacterParam F E) =
      (Fintype.card F - 1) + (Fintype.card F - 1) * (Fintype.card F - 2) / 2 +
        (Fintype.card F - 1) + Fintype.card F * (Fintype.card F - 1) / 2 := by
  rw [natCard_GL2CharacterParam_eq_sum, natCard_monoidHom_units, natCard_principalSeriesParam,
    natCard_cuspidalParam]; omega

/-- The `4 × 4` block-parametrized character table of $\mathrm{GL}_2(F)$, with rows indexed by
`TauCeti.GL2CharacterParam F E` and columns indexed by `GL2ConjClassParam F E`. -/
noncomputable def gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*) [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    Matrix (TauCeti.GL2CharacterParam F E) (GL2ConjClassParam F E) ℂ :=
  (TauCeti.GL2CharacterTable F E).submatrix id (gl2ConjClassParamEquiv F E)

/-- Unfolding equation for `gl2BlockTable`. -/
theorem gl2BlockTable_def (F : Type) [Field F] [Fintype F] (E : Type*) [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] :
    gl2BlockTable F E =
      (TauCeti.GL2CharacterTable F E).submatrix id (gl2ConjClassParamEquiv F E) := (rfl)

/-- Pointwise evaluation of `gl2BlockTable` via `TauCeti.GL2CharacterTable` and `toConjClass`. -/
theorem gl2BlockTable_apply {F : Type} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (i : TauCeti.GL2CharacterParam F E)
    (c : GL2ConjClassParam F E) :
    gl2BlockTable F E i c = TauCeti.GL2CharacterTable F E i c.toConjClass := (rfl)

/-- Reindexing of predicate counts from `TauCeti.GL2CharacterTable F E` to `gl2BlockTable F E`. -/
private theorem natCard_GL2CharacterTable_eq_gl2BlockTable (F : Type) [Field F] [Fintype F]
    (E : Type*) [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (P : ℂ → Prop) :
    Nat.card {p : TauCeti.GL2CharacterParam F E × ConjClasses (GL (Fin 2) F) //
        P (TauCeti.GL2CharacterTable F E p.1 p.2)} =
      Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
        P (gl2BlockTable F E p.1 p.2)} := by
  symm; refine Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.prodCongr (Equiv.refl _) (gl2ConjClassParamEquiv F E)) fun p => ?_)
  rw [gl2BlockTable_apply]; rfl

/-- `nonDivEntryCount (GL (Fin 2) F) n` equals the corresponding count on `gl2BlockTable F E`. -/
theorem nonDivEntryCount_GL2_eq_gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (n : ℕ) :
    nonDivEntryCount (GL (Fin 2) F) n =
      Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
        ¬ IsAlgIntDivisibleBy n (gl2BlockTable F E p.1 p.2)} :=
  (nonDivEntryCount_GL2_eq_GL2CharacterTable F E n).trans
    (natCard_GL2CharacterTable_eq_gl2BlockTable F E fun z => ¬ IsAlgIntDivisibleBy n z)

/-- `divEntryCount (GL (Fin 2) F) n` equals the corresponding count on `gl2BlockTable F E`. -/
theorem divEntryCount_GL2_eq_gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (n : ℕ) :
    divEntryCount (GL (Fin 2) F) n =
      Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
        IsAlgIntDivisibleBy n (gl2BlockTable F E p.1 p.2)} := by
  have hsum1 := nonDivEntryCount_add_divEntryCount (GL (Fin 2) F) n
  rw [TauCeti.card_conjClasses_GL2, Nat.card_eq_fintype_card,
    nonDivEntryCount_GL2_eq_gl2BlockTable F E n] at hsum1
  have hsum2 := natCard_compl_add
    (fun p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E =>
      IsAlgIntDivisibleBy n (gl2BlockTable F E p.1 p.2))
  rw [Nat.card_prod, TauCeti.natCard_GL2CharacterParam, natCard_GL2ConjClassParam, ← sq] at hsum2
  omega

/-- `zeroEntryCount (GL (Fin 2) F)` equals the zero-entry count on `gl2BlockTable F E`. -/
theorem zeroEntryCount_GL2_eq_gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    zeroEntryCount (GL (Fin 2) F) =
      Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
        gl2BlockTable F E p.1 p.2 = 0} :=
  (zeroEntryCount_GL2_eq_GL2CharacterTable F E).trans
    (natCard_GL2CharacterTable_eq_gl2BlockTable F E fun z => z = 0)

/-- `nonzeroEntryCount (GL (Fin 2) F)` equals the nonzero-entry count on `gl2BlockTable F E`. -/
theorem nonzeroEntryCount_GL2_eq_gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    nonzeroEntryCount (GL (Fin 2) F) =
      Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
        gl2BlockTable F E p.1 p.2 ≠ 0} :=
  (nonzeroEntryCount_GL2_eq_GL2CharacterTable F E).trans
    (natCard_GL2CharacterTable_eq_gl2BlockTable F E fun z => z ≠ 0)

/-- `argIntervalProportion (GL (Fin 2) F) I` rewritten directly over `gl2BlockTable F E`. -/
theorem argIntervalProportion_GL2_eq_gl2BlockTable (F : Type) [Field F] [Fintype F] (E : Type*)
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] (I : Set ℝ) :
    argIntervalProportion (GL (Fin 2) F) I =
      (Nat.card {p : TauCeti.GL2CharacterParam F E × GL2ConjClassParam F E //
          gl2BlockTable F E p.1 p.2 ≠ 0 ∧ argTwoPi (gl2BlockTable F E p.1 p.2) ∈ I} : ℝ) /
        (nonzeroEntryCount (GL (Fin 2) F) : ℝ) := by
  rw [argIntervalProportion_eq_characterTable]; congr 2
  let _ : Invertible (Nat.card (GL (Fin 2) F) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let σ : TauCeti.GL2CharacterParam F E ≃ Fin (Nat.card (ConjClasses (GL (Fin 2) F))) :=
    (TauCeti.GL2CharacterParam.equivIrreducibleCharacters F E).trans
      (TauCeti.finEquivIrreducibleCharacters ℂ (GL (Fin 2) F)).symm
  symm; refine Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.prodCongr σ (gl2ConjClassParamEquiv F E)) fun p => ?_)
  have hsub := congrFun
    (congrFun (TauCeti.GL2CharacterTable_eq_submatrix_characterTable F E) p.1)
    (gl2ConjClassParamEquiv F E p.2)
  rw [gl2BlockTable_apply, ← gl2ConjClassParamEquiv_apply, hsub]; rfl

/-! ### Averaged group-sum formula for induced characters -/

/-- Averaged group-sum formula for an induced class function `Ind_H^G σ` using
`Function.indTerm`. -/
theorem indClassFun_eq_inv_card_mul_sum_indTerm {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) {σ : H → ℂ} (hσ : σ ∈ TauCeti.ClassFunction ℂ H) (g : G) :
    Subgroup.indClassFun H σ g =
      (1 / (Nat.card H : ℂ)) * ∑ x : G, Function.indTerm σ g x := by
  have hH : IsUnit (Nat.card H : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [one_div, Subgroup.indClassFun_eq_natCard_inv_mul_sum H hH hσ g]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Function.indTerm_apply]

/-- Averaged group-sum formula for an induced class function `Ind_H^G σ` over a finite group `G`:
`(Ind_H^G σ)(g) = (1 / |H|) * ∑_{x ∈ G : x⁻¹ g x ∈ H} σ(x⁻¹ g x)`. -/
theorem indClassFun_eq_inv_card_mul_sum {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] {σ : H → ℂ} (hσ : σ ∈ TauCeti.ClassFunction ℂ H) (g : G) :
    Subgroup.indClassFun H σ g =
      (1 / (Nat.card H : ℂ)) *
        ∑ x : G, if h : x⁻¹ * g * x ∈ H then σ ⟨x⁻¹ * g * x, h⟩ else 0 := by
  rw [indClassFun_eq_inv_card_mul_sum_indTerm H hσ g]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Function.indTerm_apply]
  by_cases hx : x⁻¹ * g * x ∈ H
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx]

/-- Averaged group-sum formula for `(TauCeti.indFDRep σ).character` using `Function.indTerm`. -/
theorem ind_character_eq_inv_card_mul_sum_indTerm {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (σ : FDRep ℂ H) (g : G) :
    (TauCeti.indFDRep (k := ℂ) (G := G) σ).character g =
      (1 / (Nat.card H : ℂ)) * ∑ x : G, Function.indTerm σ.character g x := by
  rw [← Subgroup.indClassFun_ofFDRep_character H σ]
  exact indClassFun_eq_inv_card_mul_sum_indTerm H
    (TauCeti.ClassFunction.mem_iff.mpr fun s t => σ.char_conj s t) g

/-- Averaged group-sum formula for the character of an induced representation `TauCeti.indFDRep σ`:
`χ_{Ind_H^G σ}(g) = (1 / |H|) * ∑_{x ∈ G : x⁻¹ g x ∈ H} χ_σ(x⁻¹ g x)`. -/
theorem ind_character_eq_inv_card_mul_sum {G : Type} [Group G] [Fintype G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (σ : FDRep ℂ H) (g : G) :
    (TauCeti.indFDRep (k := ℂ) (G := G) σ).character g =
      (1 / (Nat.card H : ℂ)) *
        ∑ x : G, if h : x⁻¹ * g * x ∈ H then σ.character ⟨x⁻¹ * g * x, h⟩ else 0 := by
  rw [← Subgroup.indClassFun_ofFDRep_character H σ]
  exact indClassFun_eq_inv_card_mul_sum H
    (TauCeti.ClassFunction.mem_iff.mpr fun s t => σ.char_conj s t) g

/-! ### Character values of one-dimensional representations -/

section LinearValues

variable {F : Type} [Field F]

/-- Character of `ε ∘ det` at a scalar matrix `a • I`. -/
theorem character_GL2Linear_scalar_eq (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2Linear F ε).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      (ε (a ^ 2) : ℂ) := TauCeti.character_GL2Linear_scalar ε a

/-- Character of `ε ∘ det` on any element conjugate to `a • I`. -/
theorem character_GL2Linear_of_isConj_scalar (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2Linear F ε).character g = (ε (a ^ 2) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Linear_scalar]

/-- Character of `ε ∘ det` at `diag(a, b)`. -/
theorem character_GL2Linear_diagGL_eq (ε : Fˣ →* ℂˣ) (a b : Fˣ) :
    (TauCeti.GL2Linear F ε).character (TauCeti.diagGL ![a, b]) = (ε (a * b) : ℂ) :=
  TauCeti.character_GL2Linear_diagGL ε a b

/-- Character of `ε ∘ det` on any element conjugate to `diag(a, b)`. -/
theorem character_GL2Linear_of_isConj_diagGL (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {a b : Fˣ}
    (hg : IsConj g (TauCeti.diagGL ![a, b])) :
    (TauCeti.GL2Linear F ε).character g = (ε (a * b) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Linear_diagGL]

/-- Character of `ε ∘ det` at the Jordan block `jordanGL a 1`. -/
theorem character_GL2Linear_jordanGL_one_eq (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2Linear F ε).character (TauCeti.jordanGL a (1 : F)) = (ε (a ^ 2) : ℂ) :=
  TauCeti.character_GL2Linear_jordanGL ε a 1

/-- Character of `ε ∘ det` on any element conjugate to `jordanGL a 1`. -/
theorem character_GL2Linear_of_isConj_jordanGL_one (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (TauCeti.jordanGL a (1 : F))) :
    (TauCeti.GL2Linear F ε).character g = (ε (a ^ 2) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Linear_jordanGL]

/-- Character of `ε ∘ det` at an elliptic torus element `ι(α)` via `N_{E/F}(α)`. -/
theorem character_GL2Linear_gl2NonSplitTorusHom_eq {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (ε : Fˣ →* ℂˣ) (α : Eˣ) :
    (TauCeti.GL2Linear F ε).character (TauCeti.GL2NonSplitTorusHom F E α) =
      (ε (Units.map (Algebra.norm F) α) : ℂ) := by
  rw [unitsMap_norm_eq_normUnits, TauCeti.character_GL2Linear_gl2NonSplitTorusHom]

/-- Character of `ε ∘ det` on any element conjugate to `ι(α)` via `N_{E/F}(α)`. -/
theorem character_GL2Linear_of_isConj_gl2NonSplitTorusHom {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {α : Eˣ}
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2Linear F ε).character g = (ε (Units.map (Algebra.norm F) α) : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2Linear_gl2NonSplitTorusHom_eq]

/-- When `ε : Fˣ →* ℂˣ` is extended to `ε' : Eˣ →* ℂˣ` along `Fˣ ↪ Eˣ`, `(ε ∘ det)` on any
conjugate of `ι(α)` equals `ε'(α ^ (|F| + 1))`. -/
theorem character_GL2Linear_of_isConj_gl2NonSplitTorusHom_pow [Fintype F] {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {ε : Fˣ →* ℂˣ} {ε' : Eˣ →* ℂˣ}
    (hε' : ε'.comp (Units.map (algebraMap F E : F →* E)) = ε) {g : GL (Fin 2) F} {α : Eˣ}
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2Linear F ε).character g = (ε' (α ^ (Fintype.card F + 1)) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Linear_gl2NonSplitTorusHom, ← hε',
    MonoidHom.comp_apply, unitsMap_algebraMap_normUnits_eq_pow]

end LinearValues

/-! ### Character values of principal series representations -/

section PrincipalSeriesValues
variable {F : Type} [Field F] [Fintype F]

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` at `a • I`: `(|F| + 1) χ₁(a) χ₂(a)`. -/
theorem character_GL2PrincipalSeries_scalar_eq (χ₁ χ₂ : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      ((Fintype.card F : ℂ) + 1) * (χ₁ a : ℂ) * (χ₂ a : ℂ) := by
  rw [TauCeti.character_GL2PrincipalSeries_scalar]; ring

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` on any element conjugate to `a • I`. -/
theorem character_GL2PrincipalSeries_of_isConj_scalar (χ₁ χ₂ : Fˣ →* ℂˣ) {g : GL (Fin 2) F}
    {a : Fˣ} (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character g =
      ((Fintype.card F : ℂ) + 1) * (χ₁ a : ℂ) * (χ₂ a : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2PrincipalSeries_scalar_eq]

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` at `diag(a, b)` (`a ≠ b`): `χ₁(a) χ₂(b) + χ₁(b) χ₂(a)`. -/
theorem character_GL2PrincipalSeries_diagGL_eq (χ₁ χ₂ : Fˣ →* ℂˣ) {a b : Fˣ} (hab : a ≠ b) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character (TauCeti.diagGL ![a, b]) =
      (χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ) :=
  TauCeti.character_GL2PrincipalSeries_diagGL χ₁ χ₂ hab

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` on any element conjugate to `diag(a, b)` (`a ≠ b`). -/
theorem character_GL2PrincipalSeries_of_isConj_diagGL (χ₁ χ₂ : Fˣ →* ℂˣ) {g : GL (Fin 2) F}
    {a b : Fˣ} (hab : a ≠ b) (hg : IsConj g (TauCeti.diagGL ![a, b])) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character g =
      (χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2PrincipalSeries_diagGL χ₁ χ₂ hab]

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` at `jordanGL a 1`: `χ₁(a) χ₂(a)`. -/
theorem character_GL2PrincipalSeries_jordanGL_one_eq (χ₁ χ₂ : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character (TauCeti.jordanGL a (1 : F)) =
      (χ₁ a : ℂ) * (χ₂ a : ℂ) :=
  TauCeti.character_GL2PrincipalSeries_jordanGL χ₁ χ₂ a one_ne_zero

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` on any element conjugate to `jordanGL a 1`. -/
theorem character_GL2PrincipalSeries_of_isConj_jordanGL_one (χ₁ χ₂ : Fˣ →* ℂˣ)
    {g : GL (Fin 2) F} {a : Fˣ} (hg : IsConj g (TauCeti.jordanGL a (1 : F))) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character g = (χ₁ a : ℂ) * (χ₂ a : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2PrincipalSeries_jordanGL_one_eq]

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` vanishes at an elliptic element `ι(α)` (`α ∉ F`). -/
theorem character_GL2PrincipalSeries_gl2NonSplitTorusHom_eq {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (χ₁ χ₂ : Fˣ →* ℂˣ) {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character (TauCeti.GL2NonSplitTorusHom F E α) = 0 :=
  TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom χ₁ χ₂ hα

/-- Character of `Ind_B^G(χ₁ ⊗ χ₂)` vanishes on any conjugate of `ι(α)` (`α ∉ F`). -/
theorem character_GL2PrincipalSeries_of_isConj_gl2NonSplitTorusHom {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (χ₁ χ₂ : Fˣ →* ℂˣ) {g : GL (Fin 2) F}
    {α : Eˣ} (hα : (α : E) ∉ Set.range (algebraMap F E))
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2PrincipalSeries F χ₁ χ₂).character g = 0 := by
  rw [character_eq_of_isConj _ hg,
    TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom χ₁ χ₂ hα]

end PrincipalSeriesValues

/-! ### Character values of the Steinberg representation and Steinberg twists -/

section SteinbergValues
variable {F : Type} [Field F] [Fintype F]

/-- Character of the Steinberg representation at `a • I` equals `|F|`. -/
theorem character_GL2Steinberg_scalar_eq (a : Fˣ) :
    (TauCeti.GL2Steinberg F).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      (Fintype.card F : ℂ) := TauCeti.character_GL2Steinberg_scalar a

/-- Character of the Steinberg representation on any element conjugate to `a • I`. -/
theorem character_GL2Steinberg_of_isConj_scalar {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2Steinberg F).character g = (Fintype.card F : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Steinberg_scalar]

/-- Character of the Steinberg representation at `diag(a, b)` (`a ≠ b`) equals `1`. -/
theorem character_GL2Steinberg_diagGL_eq {a b : Fˣ} (hab : a ≠ b) :
    (TauCeti.GL2Steinberg F).character (TauCeti.diagGL ![a, b]) = 1 :=
  TauCeti.character_GL2Steinberg_diagGL hab

/-- Character of the Steinberg representation on any conjugate of `diag(a, b)` (`a ≠ b`). -/
theorem character_GL2Steinberg_of_isConj_diagGL {g : GL (Fin 2) F} {a b : Fˣ} (hab : a ≠ b)
    (hg : IsConj g (TauCeti.diagGL ![a, b])) : (TauCeti.GL2Steinberg F).character g = 1 := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Steinberg_diagGL hab]

/-- Character of the Steinberg representation vanishes at `jordanGL a 1`. -/
theorem character_GL2Steinberg_jordanGL_one_eq (a : Fˣ) :
    (TauCeti.GL2Steinberg F).character (TauCeti.jordanGL a (1 : F)) = 0 :=
  TauCeti.character_GL2Steinberg_jordanGL a one_ne_zero

/-- Character of the Steinberg representation vanishes on any conjugate of `jordanGL a 1`. -/
theorem character_GL2Steinberg_of_isConj_jordanGL_one {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (TauCeti.jordanGL a (1 : F))) : (TauCeti.GL2Steinberg F).character g = 0 := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Steinberg_jordanGL a one_ne_zero]

/-- Character of the Steinberg representation at `ι(α)` (`α ∉ F`) equals `-1`. -/
theorem character_GL2Steinberg_gl2NonSplitTorusHom_eq {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {α : Eˣ} (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    (TauCeti.GL2Steinberg F).character (TauCeti.GL2NonSplitTorusHom F E α) = -1 :=
  TauCeti.character_GL2Steinberg_gl2NonSplitTorusHom hα

/-- Character of the Steinberg representation on any conjugate of `ι(α)` (`α ∉ F`) equals `-1`. -/
theorem character_GL2Steinberg_of_isConj_gl2NonSplitTorusHom {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {g : GL (Fin 2) F} {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E))
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2Steinberg F).character g = -1 := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2Steinberg_gl2NonSplitTorusHom hα]

/-- Character of `(ε ∘ det) ⊗ St` at `a • I`: `|F| * ε(a ^ 2)`. -/
theorem character_GL2SteinbergTwist_scalar_eq (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2SteinbergTwist F ε).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      (Fintype.card F : ℂ) * (ε (a ^ 2) : ℂ) := TauCeti.character_GL2SteinbergTwist_scalar ε a

/-- Character of `(ε ∘ det) ⊗ St` on any element conjugate to `a • I`. -/
theorem character_GL2SteinbergTwist_of_isConj_scalar (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2SteinbergTwist F ε).character g = (Fintype.card F : ℂ) * (ε (a ^ 2) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2SteinbergTwist_scalar]

/-- Character of `(ε ∘ det) ⊗ St` at `diag(a, b)` (`a ≠ b`): `ε(a * b)`. -/
theorem character_GL2SteinbergTwist_diagGL_eq (ε : Fˣ →* ℂˣ) {a b : Fˣ} (hab : a ≠ b) :
    (TauCeti.GL2SteinbergTwist F ε).character (TauCeti.diagGL ![a, b]) = (ε (a * b) : ℂ) :=
  TauCeti.character_GL2SteinbergTwist_diagGL ε hab

/-- Character of `(ε ∘ det) ⊗ St` on any conjugate of `diag(a, b)` (`a ≠ b`). -/
theorem character_GL2SteinbergTwist_of_isConj_diagGL (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F}
    {a b : Fˣ} (hab : a ≠ b) (hg : IsConj g (TauCeti.diagGL ![a, b])) :
    (TauCeti.GL2SteinbergTwist F ε).character g = (ε (a * b) : ℂ) := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2SteinbergTwist_diagGL ε hab]

/-- Character of `(ε ∘ det) ⊗ St` vanishes at `jordanGL a 1`. -/
theorem character_GL2SteinbergTwist_jordanGL_one_eq (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    (TauCeti.GL2SteinbergTwist F ε).character (TauCeti.jordanGL a (1 : F)) = 0 :=
  TauCeti.character_GL2SteinbergTwist_jordanGL ε a one_ne_zero

/-- Character of `(ε ∘ det) ⊗ St` vanishes on any conjugate of `jordanGL a 1`. -/
theorem character_GL2SteinbergTwist_of_isConj_jordanGL_one (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F}
    {a : Fˣ} (hg : IsConj g (TauCeti.jordanGL a (1 : F))) :
    (TauCeti.GL2SteinbergTwist F ε).character g = 0 := by
  rw [character_eq_of_isConj _ hg, TauCeti.character_GL2SteinbergTwist_jordanGL ε a one_ne_zero]

/-- Character of `(ε ∘ det) ⊗ St` at `ι(α)` (`α ∉ F`): `-ε(N_{E/F}(α))`. -/
theorem character_GL2SteinbergTwist_gl2NonSplitTorusHom_eq {E : Type*} [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] (ε : Fˣ →* ℂˣ) {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    (TauCeti.GL2SteinbergTwist F ε).character (TauCeti.GL2NonSplitTorusHom F E α) =
      -(ε (Units.map (Algebra.norm F) α) : ℂ) := by
  rw [unitsMap_norm_eq_normUnits, TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom ε hα]

/-- Character of `(ε ∘ det) ⊗ St` on any conjugate of `ι(α)` (`α ∉ F`): `-ε(N_{E/F}(α))`. -/
theorem character_GL2SteinbergTwist_of_isConj_gl2NonSplitTorusHom {E : Type*} [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] (ε : Fˣ →* ℂˣ) {g : GL (Fin 2) F} {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E))
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2SteinbergTwist F ε).character g = -(ε (Units.map (Algebra.norm F) α) : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2SteinbergTwist_gl2NonSplitTorusHom_eq ε hα]

end SteinbergValues

/-! ### Character values of cuspidal virtual characters and cuspidal representations -/

section CuspidalValues
variable {F : Type} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- Value of the cuspidal virtual character on any conjugate of `a • I`: `(|F| - 1) θ(a)`. -/
theorem GL2CuspidalVirtualCharacter_of_isConj_scalar (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ)
    {g : GL (Fin 2) F} {a : Fˣ} (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2CuspidalVirtualCharacter F E θ ψ).1 g =
      ((Fintype.card F : ℂ) - 1) * (θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [TauCeti.ClassFunction.eq_of_isConj _ hg, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar]

/-- Value of the cuspidal virtual character vanishes on any conjugate of `diag(a, b)` (`a ≠ b`). -/
theorem GL2CuspidalVirtualCharacter_of_isConj_diagGL (θ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ)
    {g : GL (Fin 2) F} {a b : Fˣ} (hab : a ≠ b) (hg : IsConj g (TauCeti.diagGL ![a, b])) :
    (TauCeti.GL2CuspidalVirtualCharacter F E θ ψ).1 g = 0 := by
  rw [TauCeti.ClassFunction.eq_of_isConj _ hg]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL θ ψ (by simpa using hab)

/-- Value of the cuspidal virtual character on any conjugate of `jordanGL a 1` (`ψ ≠ 1`). -/
theorem GL2CuspidalVirtualCharacter_of_isConj_jordanGL_one (θ : Eˣ →* ℂˣ) {ψ : AddChar F ℂ}
    (hψ : ψ ≠ 1) {g : GL (Fin 2) F} {a : Fˣ} (hg : IsConj g (TauCeti.jordanGL a (1 : F))) :
    (TauCeti.GL2CuspidalVirtualCharacter F E θ ψ).1 g =
      -(θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [TauCeti.ClassFunction.eq_of_isConj _ hg,
    TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL θ hψ a one_ne_zero]

/-- Value of the cuspidal virtual character on any conjugate of `ι(α)` (`α ∉ F`). -/
theorem GL2CuspidalVirtualCharacter_of_isConj_gl2NonSplitTorusHom (θ : Eˣ →* ℂˣ)
    (ψ : AddChar F ℂ) {g : GL (Fin 2) F} {α : Eˣ} (hα : (α : E) ∉ Set.range (algebraMap F E))
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2CuspidalVirtualCharacter F E θ ψ).1 g =
      -(θ α : ℂ) - (θ (α ^ Fintype.card F) : ℂ) := by
  rw [TauCeti.ClassFunction.eq_of_isConj _ hg,
    TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom θ ψ hα]; ring

/-- Character of the cuspidal representation `π_θ` at `a • I`: `(|F| - 1) θ(a)`. -/
theorem character_GL2Cuspidal_scalar (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (a : Fˣ) :
    (TauCeti.GL2Cuspidal θ hθ).character (Matrix.GeneralLinearGroup.scalar (Fin 2) a) =
      ((Fintype.card F : ℂ) - 1) * (θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [TauCeti.character_GL2Cuspidal, TauCeti.GL2CuspidalVirtualCharacter_apply_scalar]

/-- Character of `π_θ` on any element conjugate to `a • I`: `(|F| - 1) θ(a)`. -/
theorem character_GL2Cuspidal_of_isConj_scalar (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) :
    (TauCeti.GL2Cuspidal θ hθ).character g =
      ((Fintype.card F : ℂ) - 1) * (θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2Cuspidal_scalar]

/-- Character of `π_θ` vanishes at `diag(a, b)` (`a ≠ b`). -/
theorem character_GL2Cuspidal_diagGL (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {a b : Fˣ} (hab : a ≠ b) :
    (TauCeti.GL2Cuspidal θ hθ).character (TauCeti.diagGL ![a, b]) = 0 := by
  rw [TauCeti.character_GL2Cuspidal]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_diagGL θ _ (by simpa using hab)

/-- Character of `π_θ` vanishes on any conjugate of `diag(a, b)` (`a ≠ b`). -/
theorem character_GL2Cuspidal_of_isConj_diagGL (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {g : GL (Fin 2) F} {a b : Fˣ} (hab : a ≠ b)
    (hg : IsConj g (TauCeti.diagGL ![a, b])) : (TauCeti.GL2Cuspidal θ hθ).character g = 0 := by
  rw [character_eq_of_isConj _ hg, character_GL2Cuspidal_diagGL θ hθ hab]

/-- Character of `π_θ` at `jordanGL a 1`: `-θ(a)`. -/
theorem character_GL2Cuspidal_jordanGL_one (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) (a : Fˣ) :
    (TauCeti.GL2Cuspidal θ hθ).character (TauCeti.jordanGL a (1 : F)) =
      -(θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [TauCeti.character_GL2Cuspidal]
  exact TauCeti.GL2CuspidalVirtualCharacter_apply_jordanGL θ
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F).ne_one a one_ne_zero

/-- Character of `π_θ` on any conjugate of `jordanGL a 1`: `-θ(a)`. -/
theorem character_GL2Cuspidal_of_isConj_jordanGL_one (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {g : GL (Fin 2) F} {a : Fˣ}
    (hg : IsConj g (TauCeti.jordanGL a (1 : F))) :
    (TauCeti.GL2Cuspidal θ hθ).character g =
      -(θ (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2Cuspidal_jordanGL_one]

/-- Character of `π_θ` at `ι(α)` (`α ∉ F`): `-θ(α) - θ(α ^ |F|)`. -/
theorem character_GL2Cuspidal_gl2NonSplitTorusHom (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E)) :
    (TauCeti.GL2Cuspidal θ hθ).character (TauCeti.GL2NonSplitTorusHom F E α) =
      -(θ α : ℂ) - (θ (α ^ Fintype.card F) : ℂ) := by
  rw [TauCeti.character_GL2Cuspidal,
    TauCeti.GL2CuspidalVirtualCharacter_apply_gl2NonSplitTorusHom θ _ hα]; ring

/-- Character of `π_θ` on any conjugate of `ι(α)` (`α ∉ F`): `-θ(α) - θ(α ^ |F|)`. -/
theorem character_GL2Cuspidal_of_isConj_gl2NonSplitTorusHom (θ : Eˣ →* ℂˣ)
    (hθ : θ.comp (powMonoidHom (Fintype.card F)) ≠ θ) {g : GL (Fin 2) F} {α : Eˣ}
    (hα : (α : E) ∉ Set.range (algebraMap F E))
    (hg : IsConj g (TauCeti.GL2NonSplitTorusHom F E α)) :
    (TauCeti.GL2Cuspidal θ hθ).character g = -(θ α : ℂ) - (θ (α ^ Fintype.card F) : ℂ) := by
  rw [character_eq_of_isConj _ hg, character_GL2Cuspidal_gl2NonSplitTorusHom θ hθ hα]

end CuspidalValues

/-! ### Direct evaluation of all sixteen blocks of `gl2BlockTable` -/

section BlockTableValues
variable {F : Type} [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-- `(linear, scalar)` entry of `gl2BlockTable`: `ε(a ^ 2)`. -/
@[simp] theorem gl2BlockTable_linear_scalar (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    gl2BlockTable F E (.linear ε) (.scalar a) = (ε (a ^ 2) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_scalar, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_linear, TauCeti.character_GL2Linear_scalar]

/-- `(linear, splitSemisimple)` entry of `gl2BlockTable`: `ε(a * b)`. -/
@[simp] theorem gl2BlockTable_linear_splitSemisimple_mk (ε : Fˣ →* ℂˣ) (a b : Fˣ)
    (hs : ¬ s(a, b).IsDiag) :
    gl2BlockTable F E (.linear ε) (.splitSemisimple s(a, b) hs) = (ε (a * b) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_splitSemisimple_mk,
    TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_linear,
    TauCeti.character_GL2Linear_diagGL]

/-- `(linear, elliptic)` entry of `gl2BlockTable`: `ε(N_{E/F}(α))`. -/
@[simp] theorem gl2BlockTable_linear_elliptic_mk (ε : Fˣ →* ℂˣ)
    (α : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}) :
    gl2BlockTable F E (.linear ε) (.elliptic ⟦α⟧) =
      (ε (TauCeti.Algebra.normUnits F α.1) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_elliptic_mk,
    TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_linear,
    TauCeti.character_GL2Linear_gl2NonSplitTorusHom]

/-- `(linear, jordan)` entry of `gl2BlockTable`: `ε(a ^ 2)`. -/
@[simp] theorem gl2BlockTable_linear_jordan (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    gl2BlockTable F E (.linear ε) (.jordan a) = (ε (a ^ 2) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_jordan, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_linear, TauCeti.character_GL2Linear_jordanGL]

/-- `(principalSeries, scalar)` entry of `gl2BlockTable`: `(|F| + 1) χ₁(a) χ₂(a)`. -/
@[simp] theorem gl2BlockTable_principalSeries_mk_scalar (χ₁ χ₂ : Fˣ →* ℂˣ)
    (hχ : ¬ s(χ₁, χ₂).IsDiag) (a : Fˣ) :
    gl2BlockTable F E (.principalSeries s(χ₁, χ₂) hχ) (.scalar a) =
      ((Fintype.card F : ℂ) + 1) * (χ₁ a : ℂ) * (χ₂ a : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_scalar, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk,
    character_GL2PrincipalSeries_scalar_eq]

/-- `(principalSeries, splitSemisimple)` entry of `gl2BlockTable`: `χ₁(a) χ₂(b) + χ₁(b) χ₂(a)`. -/
@[simp] theorem gl2BlockTable_principalSeries_mk_splitSemisimple_mk (χ₁ χ₂ : Fˣ →* ℂˣ)
    (hχ : ¬ s(χ₁, χ₂).IsDiag) (a b : Fˣ) (hs : ¬ s(a, b).IsDiag) :
    gl2BlockTable F E (.principalSeries s(χ₁, χ₂) hχ) (.splitSemisimple s(a, b) hs) =
      (χ₁ a : ℂ) * (χ₂ b : ℂ) + (χ₁ b : ℂ) * (χ₂ a : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_splitSemisimple_mk,
    TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk,
    TauCeti.character_GL2PrincipalSeries_diagGL χ₁ χ₂ (Sym2.mk_isDiag_iff.not.mp hs)]

/-- `(principalSeries, elliptic)` block of `gl2BlockTable` vanishes identically. -/
@[simp] theorem gl2BlockTable_principalSeries_elliptic (s : Sym2 (Fˣ →* ℂˣ)) (hs : ¬ s.IsDiag)
    (o : Quotient (gl2EllipticSetoid F E)) :
    gl2BlockTable F E (.principalSeries s hs) (.elliptic o) = 0 := by
  induction s using Sym2.ind with | _ χ₁ χ₂ =>
    induction o using Quotient.ind with | _ α =>
      rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_elliptic_mk,
        TauCeti.GL2CharacterTable_apply,
        TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk,
        TauCeti.character_GL2PrincipalSeries_gl2NonSplitTorusHom χ₁ χ₂ α.2]

/-- `(principalSeries, jordan)` entry of `gl2BlockTable`: `χ₁(a) χ₂(a)`. -/
@[simp] theorem gl2BlockTable_principalSeries_mk_jordan (χ₁ χ₂ : Fˣ →* ℂˣ)
    (hχ : ¬ s(χ₁, χ₂).IsDiag) (a : Fˣ) :
    gl2BlockTable F E (.principalSeries s(χ₁, χ₂) hχ) (.jordan a) = (χ₁ a : ℂ) * (χ₂ a : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_jordan, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_principalSeries_mk,
    character_GL2PrincipalSeries_jordanGL_one_eq]

/-- `(steinbergTwist, scalar)` entry of `gl2BlockTable`: `|F| * ε(a ^ 2)`. -/
@[simp] theorem gl2BlockTable_steinbergTwist_scalar (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    gl2BlockTable F E (.steinbergTwist ε) (.scalar a) =
      (Fintype.card F : ℂ) * (ε (a ^ 2) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_scalar, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist,
    TauCeti.character_GL2SteinbergTwist_scalar]

/-- `(steinbergTwist, splitSemisimple)` entry of `gl2BlockTable`: `ε(a * b)`. -/
@[simp] theorem gl2BlockTable_steinbergTwist_splitSemisimple_mk (ε : Fˣ →* ℂˣ) (a b : Fˣ)
    (hs : ¬ s(a, b).IsDiag) :
    gl2BlockTable F E (.steinbergTwist ε) (.splitSemisimple s(a, b) hs) = (ε (a * b) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_splitSemisimple_mk,
    TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist,
    TauCeti.character_GL2SteinbergTwist_diagGL ε (Sym2.mk_isDiag_iff.not.mp hs)]

/-- `(steinbergTwist, elliptic)` entry of `gl2BlockTable`: `-ε(N_{E/F}(α))`. -/
@[simp] theorem gl2BlockTable_steinbergTwist_elliptic_mk (ε : Fˣ →* ℂˣ)
    (α : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}) :
    gl2BlockTable F E (.steinbergTwist ε) (.elliptic ⟦α⟧) =
      -(ε (TauCeti.Algebra.normUnits F α.1) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_elliptic_mk,
    TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist,
    TauCeti.character_GL2SteinbergTwist_gl2NonSplitTorusHom ε α.2]

/-- `(steinbergTwist, jordan)` block of `gl2BlockTable` vanishes identically. -/
@[simp] theorem gl2BlockTable_steinbergTwist_jordan (ε : Fˣ →* ℂˣ) (a : Fˣ) :
    gl2BlockTable F E (.steinbergTwist ε) (.jordan a) = 0 := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_jordan, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_steinbergTwist,
    TauCeti.character_GL2SteinbergTwist_jordanGL ε a one_ne_zero]

/-- `(cuspidal, scalar)` entry of `gl2BlockTable`: `(|F| - 1) θ(a)`. -/
@[simp] theorem gl2BlockTable_cuspidal_mk_scalar
    (θ : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ}) (a : Fˣ) :
    gl2BlockTable F E (.cuspidal ⟦θ⟧) (.scalar a) =
      ((Fintype.card F : ℂ) - 1) * (θ.1 (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_scalar, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, character_GL2Cuspidal_scalar]

/-- `(cuspidal, splitSemisimple)` block of `gl2BlockTable` vanishes identically. -/
@[simp] theorem gl2BlockTable_cuspidal_splitSemisimple
    (o : Quotient (TauCeti.gl2CuspidalSetoid F E)) (s : Sym2 Fˣ) (hs : ¬ s.IsDiag) :
    gl2BlockTable F E (.cuspidal o) (.splitSemisimple s hs) = 0 := by
  induction o using Quotient.ind with | _ θ =>
    induction s using Sym2.ind with | _ a b =>
      rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_splitSemisimple_mk,
        TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk,
        character_GL2Cuspidal_diagGL θ.1 θ.2 (Sym2.mk_isDiag_iff.not.mp hs)]

/-- `(cuspidal, elliptic)` entry of `gl2BlockTable`: `-θ(α) - θ(α ^ |F|)`. -/
@[simp] theorem gl2BlockTable_cuspidal_mk_elliptic_mk
    (θ : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ})
    (α : {x : Eˣ // (x : E) ∉ Set.range (algebraMap F E)}) :
    gl2BlockTable F E (.cuspidal ⟦θ⟧) (.elliptic ⟦α⟧) =
      -(θ.1 α.1 : ℂ) - (θ.1 (α.1 ^ Fintype.card F) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_elliptic_mk,
    TauCeti.GL2CharacterTable_apply, TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk,
    character_GL2Cuspidal_gl2NonSplitTorusHom θ.1 θ.2 α.2]

/-- `(cuspidal, jordan)` entry of `gl2BlockTable`: `-θ(a)`. -/
@[simp] theorem gl2BlockTable_cuspidal_mk_jordan
    (θ : {θ : Eˣ →* ℂˣ // θ.comp (powMonoidHom (Fintype.card F)) ≠ θ}) (a : Fˣ) :
    gl2BlockTable F E (.cuspidal ⟦θ⟧) (.jordan a) =
      -(θ.1 (Units.map (algebraMap F E : F →* E) a) : ℂ) := by
  rw [gl2BlockTable_apply, GL2ConjClassParam.toConjClass_jordan, TauCeti.GL2CharacterTable_apply,
    TauCeti.GL2CharacterParam.coe_classFunction_cuspidal_mk, character_GL2Cuspidal_jordanGL_one]

end BlockTableValues

end Papers.arxiv_2606_28085
