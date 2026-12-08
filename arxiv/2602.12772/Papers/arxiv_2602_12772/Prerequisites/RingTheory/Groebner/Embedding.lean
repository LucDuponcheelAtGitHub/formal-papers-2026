/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi,
   "Formalizing Gröbner Basis Theory in Lean", arXiv:2602.12772,
   https://arxiv.org/abs/2602.12772. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.FunLike.Embedding
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.LiminfLimsup
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite

/-!
# Monomial Order Embeddings, Variable Extensions, and Filter Limits of Reduced Gröbner Bases

Let `m' : MonomialOrder σ'` and `m : MonomialOrder σ` be monomial orders on arbitrary variable
index types `σ'` and `σ`. A *monomial order embedding* `MonomialOrder.Embedding m' m` is an
injection `e : σ' ↪ σ` whose induced exponent-vector pushforward `Finsupp.mapDomain e` preserves
and reflects monomial comparisons, generalizing to arbitrary (possibly infinite) variable index
types.

Any injective variable relabeling `f : σ' → σ` pulls back `m : MonomialOrder σ` to a monomial
order `MonomialOrder.ofInjective m hf : MonomialOrder σ'`, equipped with a canonical embedding
`MonomialOrder.Embedding.ofInjective m hf`. Under any monomial order embedding, leading degrees,
leading coefficients, leading terms, S-polynomials, polynomial remainders, Gröbner bases, and
reduced Gröbner bases are invariant under `MvPolynomial.rename e`.

As applications over arbitrary index types, finitely generated ideals admit finite Gröbner bases
over Noetherian coefficient rings (and over fields), and the reduced Gröbner basis of an ideal
over an arbitrary variable type equals the filter `Filter.liminf` of the reduced Gröbner bases
of its contractions to variable subrings along any nonempty filter whose images cover all
variables (in particular, recovering the Iima–Yoshino `ℕ` countable-variable limit theorem). All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `MonomialOrder.Embedding`, `MonomialOrder.Embedding.id`, `MonomialOrder.Embedding.comp`:
  monomial order embeddings between arbitrary variable index types.
- `MonomialOrder.ofInjective`, `MonomialOrder.Embedding.ofInjective`,
  `MonomialOrder.Embedding.lex`: pullback monomial orders along injections and lexicographic order
  embeddings along strictly monotone maps.
- `MonomialOrder.natOrder`, `MonomialOrder.infiniteIdempotentBasis`,
  `MonomialOrder.infiniteIdempotentBasisPrefix`: concrete non-Noetherian infinite-variable witness
  in `MvPolynomial ℕ ℚ`.

## Main results

- `MonomialOrder.Embedding.mapDomain_le_iff`, `MonomialOrder.Embedding.mapDomain_lt_iff`,
  `MonomialOrder.Embedding.degree_rename`, `MonomialOrder.Embedding.withBotDegree_rename`,
  `MonomialOrder.Embedding.leadingCoeff_rename`, `MonomialOrder.Embedding.leadingTerm_rename`,
  `MonomialOrder.Embedding.monic_rename_iff`, `MonomialOrder.Embedding.sPolynomial_rename`:
  exponent comparison reflection and leading-data invariance under variable renaming.
- `MonomialOrder.Embedding.isRemainder_killCompl_of_isRemainder_rename`,
  `MonomialOrder.Embedding.isRemainder_iff_isRemainder_rename`,
  `MonomialOrder.Embedding.isGroebnerBasis_iff_isGroebnerBasis_rename`,
  `MonomialOrder.Embedding.isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename`:
  invariance of remainders, Gröbner bases, and reduced Gröbner bases under variable embeddings.
- `MonomialOrder.exists_finset_isGroebnerBasis_of_finite`,
  `MonomialOrder.exists_finset_isGroebnerBasis_of_fg`,
  `MonomialOrder.fg_iff_exists_finset_isGroebnerBasis`,
  `MonomialOrder.exists_finset_monic_isGroebnerBasis_of_fg`,
  `MonomialOrder.exists_isGroebnerBasis_finite_of_finite`: finite Gröbner bases for finitely
  generated ideals in polynomial rings over arbitrary index types.
- `MonomialOrder.IsReducedGroebnerBasis.liminf_eq`,
  `MonomialOrder.IsReducedGroebnerBasis.liminf_of_isGroebnerBasis`,
  `MonomialOrder.IsReducedGroebnerBasis.liminf`,
  `MonomialOrder.IsReducedGroebnerBasis.iUnion_iInter_nat`,
  `MonomialOrder.IsReducedGroebnerBasis.iUnion_iInter_Iic_nat`: filter-limit and countable `ℕ`
  limit characterizations of reduced Gröbner bases.
- `MonomialOrder.isReducedGroebnerBasis_infiniteIdempotentBasis`,
  `MonomialOrder.not_fg_ideal_span_infiniteIdempotentBasis`,
  `MonomialOrder.isReducedGroebnerBasis_infiniteIdempotentBasisPrefix`,
  `MonomialOrder.liminf_infiniteIdempotentBasis_eq`: non-Noetherian infinite-variable witness
  properties.

## References

- [T. Becker and V. Weispfenning, *Gröbner Bases*][Becker-Weispfenning1993] (1993),
  Springer New York, doi:10.1007/978-1-4612-0913-3, ISBN 978-1-4612-6944-1.
- [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][coxlittleoshea1997]
  (1997), 2nd ed., Springer, doi:10.1007/978-1-4757-2693-0, ISBN 978-0-387-94680-1.

## Tags

monomial order, Gröbner basis, variable embedding, filter limit
-/

public section

namespace MonomialOrder

open Finsupp MvPolynomial Filter
open scoped MonomialOrder

/-! ### 1. Monomial order embeddings and pullback orders -/

/-- A *monomial order embedding* from `m' : MonomialOrder σ'` into `m : MonomialOrder σ` is an
injective variable map `σ' ↪ σ` whose exponent-vector pushforward `Finsupp.mapDomain` is
monotone with respect to `m'` and `m`. -/
structure Embedding {σ' σ : Type*} (m' : MonomialOrder σ') (m : MonomialOrder σ)
    extends σ' ↪ σ where
  /-- The exponent-vector pushforward `m'.toSyn.symm ↦ Finsupp.mapDomain toFun ↦ m.toSyn` is
  monotone. -/
  monotone' : Monotone (m.toSyn ∘ Finsupp.mapDomain toFun ∘ m'.toSyn.symm)

namespace Embedding

section Core

variable {σ'' σ' σ : Type*} {m'' : MonomialOrder σ''} {m' : MonomialOrder σ'}
  {m : MonomialOrder σ}

instance : FunLike (Embedding m' m) σ' σ where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

instance : EmbeddingLike (Embedding m' m) σ' σ where
  injective' e := e.inj'

/-- Coercion to `σ' → σ` agrees with the underlying `toFun` field. -/
theorem toFun_eq_coe (e : Embedding m' m) : e.toFun = e := rfl

/-- Coercing the underlying `Function.Embedding` agrees with coercing the `Embedding`. -/
@[simp]
theorem coe_toEmbedding (e : Embedding m' m) : (e.toEmbedding : σ' → σ) = e := rfl

/-- Two monomial order embeddings are equal if they agree pointwise on all variables. -/
@[ext]
theorem ext {e₁ e₂ : Embedding m' m} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The underlying variable injection of a monomial order embedding is injective. -/
theorem coe_injective (e : Embedding m' m) : Function.Injective e :=
  EmbeddingLike.injective e

/-- The identity embedding on a monomial order. -/
@[expose]
def id (m : MonomialOrder σ) : Embedding m m where
  toEmbedding := Function.Embedding.refl σ
  monotone' _ _ hab := by simpa [Function.comp_def] using hab

/-- The identity embedding acts as the identity on variables. -/
@[simp]
theorem id_apply (m : MonomialOrder σ) (x : σ) : id m x = x := rfl

/-- Composition of monomial order embeddings. -/
@[expose]
def comp (e₂ : Embedding m' m) (e₁ : Embedding m'' m') : Embedding m'' m where
  toEmbedding := e₁.toEmbedding.trans e₂.toEmbedding
  monotone' a b hab := by
    have h1 := e₁.monotone' hab
    change m'.toSyn ((m''.toSyn.symm a).mapDomain e₁) ≤
      m'.toSyn ((m''.toSyn.symm b).mapDomain e₁) at h1
    have h2 := e₂.monotone' h1
    change m.toSyn ((m'.toSyn.symm (m'.toSyn ((m''.toSyn.symm a).mapDomain e₁))).mapDomain e₂) ≤
      m.toSyn ((m'.toSyn.symm (m'.toSyn ((m''.toSyn.symm b).mapDomain e₁))).mapDomain e₂) at h2
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at h2
    exact h2

/-- Application of a composite monomial order embedding. -/
@[simp]
theorem comp_apply (e₂ : Embedding m' m) (e₁ : Embedding m'' m') (x : σ'') :
    e₂.comp e₁ x = e₂ (e₁ x) := rfl

/-- The exponent-vector pushforward induced by a monomial order embedding is monotone. -/
theorem monotone (e : Embedding m' m) :
    Monotone (m.toSyn ∘ Finsupp.mapDomain e ∘ m'.toSyn.symm) :=
  e.monotone'

/-- The exponent-vector pushforward induced by a monomial order embedding is strictly monotone. -/
theorem strictMono (e : Embedding m' m) :
    StrictMono (m.toSyn ∘ Finsupp.mapDomain e ∘ m'.toSyn.symm) :=
  e.monotone.strictMono_of_injective <|
    m.toSyn.injective.comp <| (Finsupp.mapDomain_injective e.coe_injective).comp
      m'.toSyn.symm.injective

/-- Pushing exponents along a monomial order embedding preserves and reflects weak comparisons. -/
@[simp]
theorem mapDomain_le_iff (e : Embedding m' m) {a b : σ' →₀ ℕ} :
    a.mapDomain e ≼[m] b.mapDomain e ↔ a ≼[m'] b := by
  simpa [Function.comp_def] using
    e.strictMono.le_iff_le (a := m'.toSyn a) (b := m'.toSyn b)

/-- Pushing exponents along a monomial order embedding preserves and reflects strict comparisons. -/
@[simp]
theorem mapDomain_lt_iff (e : Embedding m' m) {a b : σ' →₀ ℕ} :
    a.mapDomain e ≺[m] b.mapDomain e ↔ a ≺[m'] b := by
  simpa [Function.comp_def] using
    e.strictMono.lt_iff_lt (a := m'.toSyn a) (b := m'.toSyn b)

/-- Quantified form of weak comparison preservation and reflection along a monomial order
embedding. -/
theorem forall_mapDomain_le_iff (e : Embedding m' m) :
    ∀ a b : σ' →₀ ℕ, a ≼[m'] b ↔ a.mapDomain e ≼[m] b.mapDomain e :=
  fun _ _ ↦ (e.mapDomain_le_iff).symm

end Core

section LeadingData

variable {σ' σ R : Type*} {m' : MonomialOrder σ'} {m : MonomialOrder σ}

section CommSemiring

variable [CommSemiring R] (e : Embedding m' m)

/-- Renaming variables along a monomial order embedding pushes forward the leading exponent. -/
@[simp]
theorem degree_rename (p : MvPolynomial σ' R) :
    m.degree (rename e p) = (m'.degree p).mapDomain e :=
  MonomialOrder.degree_rename e.forall_mapDomain_le_iff p

/-- Renaming variables along a monomial order embedding pushes forward `withBotDegree`. -/
@[simp]
theorem withBotDegree_rename (p : MvPolynomial σ' R) :
    m.withBotDegree (rename e p) = (m'.withBotDegree p).map (Finsupp.mapDomain e) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp' : rename e p ≠ 0 := (rename_eq_zero_iff_of_injective p e.coe_injective).not.2 hp
  rw [(m.withBotDegree_eq_coe_degree_iff _).2 hp',
    (m'.withBotDegree_eq_coe_degree_iff _).2 hp, WithBot.map_coe, e.degree_rename]

/-- Renaming variables along a monomial order embedding reflects `withBotDegree` comparisons. -/
theorem toWithBotSyn_withBotDegree_rename_le_iff (p q : MvPolynomial σ' R) :
    m.toWithBotSyn (m.withBotDegree (rename e p)) ≤
        m.toWithBotSyn (m.withBotDegree (rename e q)) ↔
      m'.toWithBotSyn (m'.withBotDegree p) ≤ m'.toWithBotSyn (m'.withBotDegree q) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp [hp]
  have hp' : rename e p ≠ 0 := (rename_eq_zero_iff_of_injective p e.coe_injective).not.2 hp
  have hq' : rename e q ≠ 0 := (rename_eq_zero_iff_of_injective q e.coe_injective).not.2 hq
  simp [(m.withBotDegree_eq_coe_degree_iff _).2 hp', (m.withBotDegree_eq_coe_degree_iff _).2 hq',
    (m'.withBotDegree_eq_coe_degree_iff _).2 hp, (m'.withBotDegree_eq_coe_degree_iff _).2 hq,
    toWithBotSyn_apply_coe, e.degree_rename]

/-- Renaming variables along a monomial order embedding preserves the leading coefficient. -/
@[simp]
theorem leadingCoeff_rename (p : MvPolynomial σ' R) :
    m.leadingCoeff (rename e p) = m'.leadingCoeff p :=
  MonomialOrder.leadingCoeff_rename e.forall_mapDomain_le_iff p

/-- Renaming variables along a monomial order embedding preserves the leading term. -/
@[simp]
theorem leadingTerm_rename (p : MvPolynomial σ' R) :
    m.leadingTerm (rename e p) = rename e (m'.leadingTerm p) :=
  MonomialOrder.leadingTerm_rename e.forall_mapDomain_le_iff p

/-- Renaming variables along a monomial order embedding preserves and reflects monicity. -/
@[simp]
theorem monic_rename_iff (p : MvPolynomial σ' R) :
    m.Monic (rename e p) ↔ m'.Monic p := by
  simp [Monic, e.leadingCoeff_rename]

end CommSemiring

section CommRing

variable [CommRing R] (e : Embedding m' m)

private theorem mapDomain_sup_of_injective {α β : Type*} {f : α → β} (hf : f.Injective)
    (a b : α →₀ ℕ) : (a ⊔ b).mapDomain f = a.mapDomain f ⊔ b.mapDomain f := by
  classical
  ext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    simp [Finsupp.mapDomain_apply_of_injective hf]
  · simp [Finsupp.mapDomain_of_notMem_range _ _ hj]

/-- Renaming variables along a monomial order embedding commutes with S-polynomials. -/
@[simp]
theorem sPolynomial_rename (f g : MvPolynomial σ' R) :
    m.sPolynomial (rename e f) (rename e g) = rename e (m'.sPolynomial f g) := by
  rw [sPolynomial_def, sPolynomial_def, map_sub, map_mul, map_mul, rename_monomial, rename_monomial,
    e.degree_rename, e.degree_rename, e.leadingCoeff_rename, e.leadingCoeff_rename,
    ← mapDomain_sup_of_injective e.coe_injective, Finsupp.mapDomain_tsub e.coe_injective,
    Finsupp.mapDomain_tsub e.coe_injective]

end CommRing

end LeadingData

end Embedding

/-! ### 2. Pullback monomial orders and lexicographic embeddings -/

section Pullback

variable {σ σ' : Type*}

/-- The pullback monomial order on `σ' →₀ ℕ` induced by an injection `f : σ' → σ` and a monomial
order `m` on `σ →₀ ℕ`. -/
@[expose]
noncomputable def ofInjective (m : MonomialOrder σ) {f : σ' → σ} (hf : f.Injective) :
    MonomialOrder σ' where
  syn := (AddMonoidHom.mrange (Finsupp.mapDomain.addMonoidHom f)).map m.toSyn.toAddMonoidHom
  addCommMonoidSyn := inferInstance
  linearOrderSyn := inferInstance
  isOrderedAddMonoid_syn :=
    { add_le_add_left := fun a b h c ↦ Subtype.coe_le_coe.2 <|
        add_le_add_left (α := m.syn) (Subtype.coe_le_coe.1 h) c.1 }
  toSyn :=
    { toFun := fun a ↦ ⟨m.toSyn (a.mapDomain f), ⟨a.mapDomain f, ⟨a, rfl⟩, rfl⟩⟩
      invFun := fun x ↦ (m.toSyn.symm x.1).comapDomain f hf.injOn
      left_inv := fun a ↦ by
        change (m.toSyn.symm (m.toSyn (a.mapDomain f))).comapDomain f hf.injOn = a
        rw [AddEquiv.symm_apply_apply, Finsupp.comapDomain_mapDomain f hf a]
      right_inv := fun x ↦ by
        obtain ⟨y, ⟨a, ha⟩, hy⟩ := x.2
        have hx : x.1 = m.toSyn (a.mapDomain f) :=
          hy.symm.trans (congrArg m.toSyn ha.symm)
        apply Subtype.ext
        change m.toSyn (((m.toSyn.symm x.1).comapDomain f hf.injOn).mapDomain f) = x.1
        rw [hx, AddEquiv.symm_apply_apply, Finsupp.comapDomain_mapDomain f hf a]
      map_add' := fun a b ↦ Subtype.ext (by simp [Finsupp.mapDomain_add]; rfl) }
  toSyn_monotone := fun _ _ hab ↦ m.toSyn_monotone (Finsupp.mapDomain_mono hab)
  wellFoundedLT_syn := InvImage.wf Subtype.val m.wellFoundedLT_syn

/-- Weak comparison in `m.ofInjective hf` coincides with comparison of `Finsupp.mapDomain f` in
`m`. -/
@[simp]
theorem ofInjective_le_iff (m : MonomialOrder σ) {f : σ' → σ} (hf : f.Injective)
    {a b : σ' →₀ ℕ} : a ≼[m.ofInjective hf] b ↔ a.mapDomain f ≼[m] b.mapDomain f :=
  Iff.rfl

/-- Strict comparison in `m.ofInjective hf` coincides with strict comparison of
`Finsupp.mapDomain f` in `m`. -/
@[simp]
theorem ofInjective_lt_iff (m : MonomialOrder σ) {f : σ' → σ} (hf : f.Injective)
    {a b : σ' →₀ ℕ} : a ≺[m.ofInjective hf] b ↔ a.mapDomain f ≺[m] b.mapDomain f :=
  Iff.rfl

/-- The canonical monomial order embedding from the pullback order `m.ofInjective hf` into `m`. -/
@[expose]
noncomputable def Embedding.ofInjective (m : MonomialOrder σ) {f : σ' → σ} (hf : f.Injective) :
    Embedding (m.ofInjective hf) m where
  toEmbedding := ⟨f, hf⟩
  monotone' a b hab := by
    have ha : m.toSyn (((m.ofInjective hf).toSyn.symm a).mapDomain f) = a.1 :=
      congrArg Subtype.val ((m.ofInjective hf).toSyn.apply_symm_apply a)
    have hb : m.toSyn (((m.ofInjective hf).toSyn.symm b).mapDomain f) = b.1 :=
      congrArg Subtype.val ((m.ofInjective hf).toSyn.apply_symm_apply b)
    change m.toSyn (((m.ofInjective hf).toSyn.symm a).mapDomain f) ≤
      m.toSyn (((m.ofInjective hf).toSyn.symm b).mapDomain f)
    rw [ha, hb]
    exact Subtype.coe_le_coe.1 hab

/-- Application of the canonical pullback monomial order embedding agrees with `f`. -/
@[simp]
theorem Embedding.ofInjective_apply (m : MonomialOrder σ) {f : σ' → σ} (hf : f.Injective)
    (x : σ') : Embedding.ofInjective m hf x = f x := rfl

/-- A strictly monotone map between well-founded linear orders induces a monomial order embedding
between their lexicographic orders `MonomialOrder.lex`. -/
@[expose]
noncomputable def Embedding.lex [LinearOrder σ'] [WellFoundedGT σ'] [LinearOrder σ]
    [WellFoundedGT σ] {f : σ' → σ} (hf : StrictMono f) :
    Embedding (_root_.MonomialOrder.lex : MonomialOrder σ')
      (_root_.MonomialOrder.lex : MonomialOrder σ) where
  toEmbedding := ⟨f, hf.injective⟩
  monotone' a b hab := by
    let x : σ' →₀ ℕ := (_root_.MonomialOrder.lex : MonomialOrder σ').toSyn.symm a
    let y : σ' →₀ ℕ := (_root_.MonomialOrder.lex : MonomialOrder σ').toSyn.symm b
    have hxy : x ≼[_root_.MonomialOrder.lex] y := by
      simpa [x, y] using hab
    change x.mapDomain f ≼[_root_.MonomialOrder.lex] y.mapDomain f
    rw [_root_.MonomialOrder.lex_le_iff, Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff hf,
      ← _root_.MonomialOrder.lex_le_iff]
    exact hxy

/-- Application of the lexicographic monomial order embedding agrees with `f`. -/
@[simp]
theorem Embedding.lex_apply [LinearOrder σ'] [WellFoundedGT σ'] [LinearOrder σ] [WellFoundedGT σ]
    {f : σ' → σ} (hf : StrictMono f) (x : σ') : Embedding.lex hf x = f x := rfl

end Pullback

/-! ### 3. Invariance of remainders, Gröbner bases, and reduced Gröbner bases -/

namespace Embedding

section Invariance

variable {σ' σ R : Type*} [CommSemiring R] {m' : MonomialOrder σ'} {m : MonomialOrder σ}
  (e : Embedding m' m)

/-- If `r` is a remainder of `p.rename e` on division by `rename e '' B` in the ambient ring,
then `r.killCompl e.coe_injective` is a remainder of `p` on division by `B`. -/
theorem isRemainder_killCompl_of_isRemainder_rename {p : MvPolynomial σ' R}
    {B : Set (MvPolynomial σ' R)} {r : MvPolynomial σ R}
    (h : m.IsRemainder (p.rename e) (rename e '' B) r) :
    m'.IsRemainder p B (r.killCompl e.coe_injective) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [rename_zero, isRemainder_zero_left_iff] at h
    simp [h]
  obtain ⟨g, hprg, hdeg⟩ := h.exists_linearCombination
  let emb : B → (rename e '' B) := fun b ↦ ⟨rename e b.1, Set.mem_image_of_mem _ b.2⟩
  have hemb : Function.Injective emb := fun b₁ b₂ h₁₂ ↦
    Subtype.ext (rename_injective _ e.coe_injective (congrArg Subtype.val h₁₂))
  let g' : B →₀ MvPolynomial σ' R :=
    (g.comapDomain emb hemb.injOn).mapRange (killCompl e.coe_injective) (map_zero _)
  refine isRemainder_iff.2 ⟨⟨g', ?_, ?_⟩, ?_⟩
  · have hlin := congrArg (killCompl e.coe_injective) hprg
    rw [killCompl_rename_app, map_add, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      at hlin
    rw [Finsupp.linearCombination_apply, Finsupp.sum, hlin]
    congr 1
    have hsupp : g'.support ⊆ g.support.preimage emb hemb.injOn := by
      intro b hb
      rw [Finset.mem_preimage, Finsupp.mem_support_iff]
      simp only [g', Finsupp.mem_support_iff, Finsupp.mapRange_apply, Finsupp.comapDomain_apply]
        at hb
      intro h0
      exact hb (by simp [h0])
    symm
    rw [Finset.sum_subset hsupp fun b _ hbn ↦ by
      simp [Finsupp.notMem_support_iff.1 hbn]]
    refine Finset.sum_bij (fun b _ ↦ emb b) (fun b hb ↦ Finset.mem_preimage.1 hb)
      (fun _ _ _ _ h ↦ hemb h) (fun b' hb' ↦ ?_) (fun b _ ↦ ?_)
    · obtain ⟨_, ⟨b, hbB, rfl⟩⟩ := b'
      exact ⟨⟨b, hbB⟩, Finset.mem_preimage.2 hb', rfl⟩
    · simp only [g', Finsupp.mapRange_apply, Finsupp.comapDomain_apply, smul_eq_mul, map_mul,
        emb, killCompl_rename_app]
  · intro b'
    by_cases hb'0 : (b' : MvPolynomial σ' R) = 0
    · simp [hb'0]
    by_cases hg'0 : g' b' = 0
    · simp [hg'0]
    have hm : (m'.degree (g' b')).mapDomain e ∈ (g (emb b')).support := by
      simpa [g', support_killCompl] using m'.degree_mem_support hg'0
    have hg0 : g (emb b') ≠ 0 := support_nonempty.1 ⟨_, hm⟩
    have hb_ren : (emb b' : MvPolynomial σ R) ≠ 0 :=
      (rename_eq_zero_iff_of_injective b'.1 e.coe_injective).not.2 hb'0
    have hp_ren : p.rename e ≠ 0 :=
      (rename_eq_zero_iff_of_injective p e.coe_injective).not.2 hp0
    have hdeg_ren :=
      (toWithBotSyn_withBotDegree_add_le_iff hb_ren hg0 hp_ren).1 (hdeg (emb b'))
    rw [toWithBotSyn_withBotDegree_add_le_iff hb'0 hg'0 hp0, ← map_add,
      ← e.mapDomain_le_iff, Finsupp.mapDomain_add, map_add, ← e.degree_rename b'.1,
      ← e.degree_rename p]
    refine le_trans ?_ hdeg_ren
    gcongr
    exact m.le_degree hm
  · intro c hc b hbB hb0 hle
    rw [support_killCompl, Finset.mem_preimage] at hc
    have hle' : m.degree (rename e b) ≤ c.mapDomain e := by
      simpa [e.degree_rename] using Finsupp.mapDomain_mono (f := e) hle
    exact h.not_degree_le hc ⟨b, hbB, rfl⟩
      ((rename_eq_zero_iff_of_injective b e.coe_injective).not.2 hb0) hle'

/-- Under a monomial order embedding, `r` is a remainder of `p` on division by `B` if and only
if `r.rename e` is a remainder of `p.rename e` on division by `rename e '' B`. -/
theorem isRemainder_iff_isRemainder_rename (p : MvPolynomial σ' R)
    (B : Set (MvPolynomial σ' R)) (r : MvPolynomial σ' R) :
    m'.IsRemainder p B r ↔ m.IsRemainder (p.rename e) (rename e '' B) (r.rename e) := by
  classical
  constructor
  · intro h
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [isRemainder_zero_left_iff] at h
      simp [h]
    obtain ⟨g, hprg, hdeg⟩ := h.exists_linearCombination
    let emb : B → (rename e '' B) := fun b ↦ ⟨rename e b.1, Set.mem_image_of_mem _ b.2⟩
    let g' : (rename e '' B) →₀ MvPolynomial σ R :=
      (g.mapRange (rename e) (map_zero _)).mapDomain emb
    refine isRemainder_iff.2 ⟨⟨g', ?_, ?_⟩, ?_⟩
    · rw [hprg, map_add, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
        Finsupp.sum, map_sum]
      simp [emb, smul_eq_mul, map_mul]
    · rintro ⟨_, ⟨b, hbB, rfl⟩⟩
      dsimp only
      have hemb : Function.Injective emb := fun b₁ b₂ h₁₂ ↦
        Subtype.ext (rename_injective _ e.coe_injective (congrArg Subtype.val h₁₂))
      have hgb : g' ⟨rename e b, ⟨b, hbB, rfl⟩⟩ = rename e (g ⟨b, hbB⟩) := by
        simpa [g', emb] using Finsupp.mapDomain_apply_of_injective hemb
          (g.mapRange (rename e) (map_zero _)) ⟨b, hbB⟩
      rw [hgb]
      by_cases hb0 : b = 0
      · simp [hb0]
      by_cases hg0 : g ⟨b, hbB⟩ = 0
      · simp [hg0]
      have hp_ren : rename e p ≠ 0 :=
        (rename_eq_zero_iff_of_injective p e.coe_injective).not.2 hp0
      have hb_ren : rename e b ≠ 0 :=
        (rename_eq_zero_iff_of_injective b e.coe_injective).not.2 hb0
      have hg_ren : rename e (g ⟨b, hbB⟩) ≠ 0 :=
        (rename_eq_zero_iff_of_injective _ e.coe_injective).not.2 hg0
      rw [toWithBotSyn_withBotDegree_add_le_iff hb_ren hg_ren hp_ren, e.degree_rename,
        e.degree_rename, e.degree_rename, ← map_add, ← Finsupp.mapDomain_add,
        e.mapDomain_le_iff, map_add]
      exact (toWithBotSyn_withBotDegree_add_le_iff hb0 hg0 hp0).1 (hdeg ⟨b, hbB⟩)
    · rintro c hc _ ⟨b, hbB, rfl⟩ hb0 hle
      rw [support_rename_of_injective e.coe_injective, Finset.mem_image] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      have hle' : m'.degree b ≤ c' := fun i ↦ by
        have hi := hle (e i)
        simpa [e.degree_rename, Finsupp.mapDomain_apply_of_injective e.coe_injective] using hi
      exact h.not_degree_le hc' hbB (fun h0 ↦ hb0 (by simp [h0])) hle'
  · intro h
    simpa [killCompl_rename_app] using e.isRemainder_killCompl_of_isRemainder_rename h

private theorem sliceFun_inj {σ' σ : Type*} {f : σ' → σ} (hf : f.Injective) (β₀ : σ →₀ ℕ) :
    Function.Injective (fun u : σ' →₀ ℕ ↦ β₀ + u.mapDomain f) :=
  (add_right_injective β₀).comp (Finsupp.mapDomain_injective hf)

private noncomputable def sliceAddHom (e : Embedding m' m) (β₀ : σ →₀ ℕ) :
    MvPolynomial σ R →+ MvPolynomial σ' R :=
  AddMonoidAlgebra.comapDomainAddMonoidHom (fun u ↦ β₀ + u.mapDomain e)
    (sliceFun_inj e.coe_injective β₀)

private theorem coeff_sliceAddHom {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) (β₀ : σ →₀ ℕ) (q : MvPolynomial σ R) (u : σ' →₀ ℕ) :
    (sliceAddHom e β₀ q).coeff u = q.coeff (β₀ + u.mapDomain e) := by
  classical
  change (AddMonoidAlgebra.comapDomain (fun u ↦ β₀ + u.mapDomain e)
    (sliceFun_inj e.coe_injective β₀) q).coeff u = _
  rw [AddMonoidAlgebra.coeff_comapDomain]
  exact Finsupp.comapDomain_apply _ _ _ _

private theorem sliceAddHom_zero_rename {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) (f : MvPolynomial σ' R) :
    sliceAddHom e 0 (rename e f) = f := by
  classical
  ext u
  rw [coeff_sliceAddHom, zero_add, coeff_rename_mapDomain _ e.coe_injective]

private theorem sliceAddHom_rename_of_ne_zero {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) {β₀ : σ →₀ ℕ} (hβ₀ : ∀ i, β₀ (e i) = 0) (hne : β₀ ≠ 0)
    (f : MvPolynomial σ' R) :
    sliceAddHom e β₀ (rename e f) = 0 := by
  classical
  ext u
  rw [coeff_sliceAddHom, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply coeff_rename_eq_zero
  intro v hv
  exfalso
  apply hne
  ext j
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact hβ₀ i
  · have hvj := congrArg (fun d : σ →₀ ℕ ↦ d j) hv
    simp only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hj, add_zero] at hvj
    exact hvj.symm

private theorem sliceAddHom_monomial_mul_of_le {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) {β₀ : σ →₀ ℕ} (hβ₀ : ∀ i, β₀ (e i) = 0) {β : σ →₀ ℕ}
    (hle : ∀ j ∉ Set.range e, β j ≤ β₀ j) (c : R) (x : MvPolynomial σ R) :
    sliceAddHom e β₀ (monomial β c * x) =
      monomial (β.comapDomain e e.coe_injective.injOn) c * sliceAddHom e (β₀ - β) x := by
  classical
  let β₁ := β.comapDomain e e.coe_injective.injOn
  ext u
  rw [coeff_sliceAddHom, coeff_monomial_mul', coeff_monomial_mul']
  have hle_iff : β ≤ β₀ + u.mapDomain e ↔ β₁ ≤ u := by
    constructor
    · intro h i
      have hi := h (e i)
      simpa [β₁, Finsupp.comapDomain_apply, hβ₀ i,
        Finsupp.mapDomain_apply_of_injective e.coe_injective] using hi
    · intro hu j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        have hui : β₁ i ≤ u i := hu i
        simpa [β₁, Finsupp.comapDomain_apply, hβ₀ i,
          Finsupp.mapDomain_apply_of_injective e.coe_injective] using hui
      · simpa [Finsupp.mapDomain_of_notMem_range _ _ hj] using hle j hj
  split_ifs with h1 h2 h2
  · rw [coeff_sliceAddHom]
    congr 2
    ext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [Finsupp.comapDomain_apply, hβ₀ i,
        Finsupp.mapDomain_apply_of_injective e.coe_injective]
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hj]
  · exfalso; exact h2 (hle_iff.1 h1)
  · exfalso; exact h1 (hle_iff.2 h2)
  · rfl

private theorem sliceAddHom_monomial_mul_of_not_le {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) {β₀ β : σ →₀ ℕ} (hnle : ¬ ∀ j ∉ Set.range e, β j ≤ β₀ j) (c : R)
    (x : MvPolynomial σ R) :
    sliceAddHom e β₀ (monomial β c * x) = 0 := by
  classical
  ext u
  rw [coeff_sliceAddHom, coeff_monomial_mul', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    ite_eq_right]
  intro hle
  exfalso
  apply hnle
  intro j hj
  have h := hle j
  simpa [Finsupp.mapDomain_of_notMem_range _ _ hj] using h

private theorem sliceAddHom_mem_of_mem_map {m' : MonomialOrder σ'} {m : MonomialOrder σ}
    (e : Embedding m' m) {I : Ideal (MvPolynomial σ' R)} {q : MvPolynomial σ R}
    (hq : q ∈ I.map (rename (e : σ' → σ))) {β₀ : σ →₀ ℕ} (hβ₀ : ∀ i, β₀ (e i) = 0) :
    sliceAddHom e β₀ q ∈ I := by
  classical
  have hspan : q ∈ Ideal.span (rename (e : σ' → σ) '' (I : Set (MvPolynomial σ' R))) := by
    simpa [← Ideal.map_span] using hq
  clear hq
  induction hspan using Submodule.span_induction generalizing β₀ with
  | mem x hx =>
    obtain ⟨f, hfI, rfl⟩ := hx
    by_cases h0 : β₀ = 0
    · simpa [h0, sliceAddHom_zero_rename] using hfI
    · rw [sliceAddHom_rename_of_ne_zero e hβ₀ h0]
      exact I.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact I.add_mem (hx hβ₀) (hy hβ₀)
  | smul a x _ hx =>
    rw [smul_eq_mul, a.as_sum, Finset.sum_mul, map_sum]
    refine I.sum_mem fun β _ ↦ ?_
    by_cases hle : ∀ j ∉ Set.range e, β j ≤ β₀ j
    · rw [sliceAddHom_monomial_mul_of_le e hβ₀ hle]
      refine I.mul_mem_left _ (hx fun i ↦ ?_)
      simp [hβ₀ i]
    · rw [sliceAddHom_monomial_mul_of_not_le e hle]
      exact I.zero_mem

/-- Under a monomial order embedding, `G` is a Gröbner basis of `I` if and only if
`rename e '' G` is a Gröbner basis of the extended ideal `I.map (rename e)`. -/
theorem isGroebnerBasis_iff_isGroebnerBasis_rename (G : Set (MvPolynomial σ' R))
    (I : Ideal (MvPolynomial σ' R)) :
    m'.IsGroebnerBasis G I ↔
      m.IsGroebnerBasis (rename e '' G) (I.map (rename (e : σ' → σ))) := by
  classical
  constructor
  · intro h
    have hGI_map : rename e '' G ⊆ (I.map (rename (e : σ' → σ)) : Set _) := by
      rintro _ ⟨g, hg, rfl⟩
      exact Ideal.mem_map_of_mem _ (h.subset hg)
    refine IsGroebnerBasis.mk hGI_map (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hGI_map)))
    rw [Ideal.span_le, Set.image_subset_iff]
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    let d₁ : σ' →₀ ℕ := (m.degree q).comapDomain e e.coe_injective.injOn
    let β₀ : σ →₀ ℕ := m.degree q - d₁.mapDomain e
    have hβ₀ : ∀ i, β₀ (e i) = 0 := fun i ↦ by
      simp [β₀, d₁, Finsupp.mapDomain_apply_of_injective e.coe_injective,
        Finsupp.comapDomain_apply]
    have hd_split : d₁.mapDomain e + β₀ = m.degree q := by
      ext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        simp [β₀, d₁, Finsupp.mapDomain_apply_of_injective e.coe_injective,
          Finsupp.comapDomain_apply]
      · simp [β₀, Finsupp.mapDomain_of_notMem_range _ _ hj]
    let p : MvPolynomial σ' R := sliceAddHom e β₀ q
    have hpI : p ∈ I := sliceAddHom_mem_of_mem_map e hq hβ₀
    have hp_deg : m'.degree p = d₁ := by
      refine m'.toSyn.injective (le_antisymm (m'.degree_le_iff.2 fun u hu ↦ ?_) (m'.le_degree ?_))
      · rw [MvPolynomial.mem_support_iff, coeff_sliceAddHom] at hu
        have hle := m.le_degree (MvPolynomial.mem_support_iff.2 hu)
        rw [← hd_split, add_comm (d₁.mapDomain e) β₀] at hle
        change m.toSyn (β₀ + u.mapDomain e) ≤ m.toSyn (β₀ + d₁.mapDomain e) at hle
        rw [map_add, map_add, add_le_add_iff_left] at hle
        exact e.mapDomain_le_iff.1 hle
      · rw [MvPolynomial.mem_support_iff, coeff_sliceAddHom, add_comm, hd_split]
        exact m.coeff_degree_ne_zero_iff.2 hq0
    have hp_lc : m'.leadingCoeff p = m.leadingCoeff q := by
      rw [leadingCoeff, hp_deg, coeff_sliceAddHom, add_comm, hd_split, leadingCoeff]
    have hlt_eq : m.leadingTerm q = monomial β₀ 1 * rename e (m'.leadingTerm p) := by
      rw [leadingTerm, leadingTerm, rename_monomial, monomial_mul_monomial, one_mul, hp_deg,
        hp_lc, add_comm, hd_split]
    have hp_lt : m'.leadingTerm p ∈ Ideal.span (m'.leadingTerm '' G) :=
      h.span_leadingTerm_image ▸ Ideal.subset_span ⟨p, hpI, rfl⟩
    have hren_lt : rename e (m'.leadingTerm p) ∈ Ideal.span (m.leadingTerm '' (rename e '' G)) := by
      have hmem : rename e (m'.leadingTerm p) ∈
          (Ideal.span (m'.leadingTerm '' G)).map (rename (e : σ' → σ)) :=
        Ideal.mem_map_of_mem _ hp_lt
      rw [Ideal.map_span, Set.image_image] at hmem
      have himg : (fun x ↦ rename e (m'.leadingTerm x)) '' G =
          m.leadingTerm '' (rename e '' G) := by
        ext y
        simp only [Set.mem_image, exists_exists_and_eq_and, e.leadingTerm_rename]
      simpa [himg] using hmem
    rw [Set.mem_preimage, SetLike.mem_coe, hlt_eq]
    exact Ideal.mul_mem_left _ _ hren_lt
  · intro h
    have hkill_map :
        (I.map (rename (e : σ' → σ))).map (killCompl (R := R) e.coe_injective) = I := by
      rw [Ideal.map_mapₐ, killCompl_comp_rename, Ideal.map_idₐ]
    have hGI : G ⊆ I := by
      intro g hg
      have hmem := Ideal.mem_map_of_mem (killCompl (R := R) e.coe_injective)
        (h.subset ⟨g, hg, rfl⟩)
      rw [hkill_map] at hmem
      simpa [killCompl_rename_app] using hmem
    refine IsGroebnerBasis.mk hGI (le_antisymm ?_ (Ideal.span_mono (Set.image_mono hGI)))
    rw [Ideal.span_le, Set.image_subset_iff]
    intro p hpI
    have hlt_mem : m.leadingTerm (rename e p) ∈ Ideal.span (m.leadingTerm '' (rename e '' G)) :=
      h.span_leadingTerm_image ▸ Ideal.subset_span ⟨rename e p, Ideal.mem_map_of_mem _ hpI, rfl⟩
    have hkill_lt := Ideal.mem_map_of_mem (killCompl (R := R) e.coe_injective) hlt_mem
    rw [Ideal.map_span] at hkill_lt
    have himg : (killCompl (R := R) e.coe_injective) ''
        (m.leadingTerm '' (rename e '' G)) = m'.leadingTerm '' G := by
      ext y
      simp only [Set.mem_image, exists_exists_and_eq_and, e.leadingTerm_rename,
        killCompl_rename_app]
    rw [himg] at hkill_lt
    simpa [e.leadingTerm_rename, killCompl_rename_app] using hkill_lt

/-- Under a monomial order embedding, `G` is a reduced monic Gröbner basis of `I` if and only if
`rename e '' G` is a reduced monic Gröbner basis of `I.map (rename e)`. -/
theorem isReducedGroebnerBasis_iff_isReducedGroebnerBasis_rename
    (G : Set (MvPolynomial σ' R)) (I : Ideal (MvPolynomial σ' R)) :
    m'.IsReducedGroebnerBasis G I ↔
      m.IsReducedGroebnerBasis (rename e '' G) (I.map (rename (e : σ' → σ))) := by
  classical
  constructor
  · intro h
    refine ⟨(e.isGroebnerBasis_iff_isGroebnerBasis_rename G I).1 h.isGroebnerBasis,
      ?_, ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact (rename_eq_zero_iff_of_injective g e.coe_injective).not.2 (h.ne_zero g hg)
    · rintro _ ⟨g, hg, rfl⟩
      exact (e.monic_rename_iff g).2 (h.monic g hg)
    · rintro _ ⟨g, hg, rfl⟩ c hc _ ⟨g', hg', rfl⟩ hne hle
      rw [support_rename_of_injective e.coe_injective, Finset.mem_image] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      have hne' : g' ≠ g := fun h0 ↦ hne (congrArg (rename e) h0)
      have hle' : m'.degree g' ≤ c' := fun i ↦ by
        simpa [e.degree_rename, Finsupp.mapDomain_apply_of_injective e.coe_injective]
          using hle (e i)
      exact h.not_degree_le g hg c' hc' g' hg' hne' hle'
  · intro h
    refine ⟨(e.isGroebnerBasis_iff_isGroebnerBasis_rename G I).2 h.isGroebnerBasis,
      ?_, ?_, ?_⟩
    · intro g hg h0
      exact h.ne_zero (rename e g) ⟨g, hg, rfl⟩ (by simp [h0])
    · intro g hg
      exact (e.monic_rename_iff g).1 (h.monic (rename e g) ⟨g, hg, rfl⟩)
    · intro g hg c hc g' hg' hne hle
      have hc' : c.mapDomain e ∈ (rename e g).support := by
        rw [support_rename_of_injective e.coe_injective]
        exact Finset.mem_image_of_mem _ hc
      have hne' : rename e g' ≠ rename e g := fun h0 ↦
        hne (rename_injective _ e.coe_injective h0)
      have hle' : m.degree (rename e g') ≤ c.mapDomain e := by
        rw [e.degree_rename]
        exact Finsupp.mapDomain_mono (f := e) hle
      exact h.not_degree_le (rename e g) ⟨g, hg, rfl⟩ _ hc' (rename e g') ⟨g', hg', rfl⟩
        hne' hle'

end Invariance

end Embedding

/-! ### 4. Finite Gröbner bases for finitely generated ideals over arbitrary variable types -/

section FiniteBasis

variable {σ R : Type*} (m : MonomialOrder σ)

private theorem exists_finset_embedding_of_finite [CommSemiring R] {B : Set (MvPolynomial σ R)}
    (hB : B.Finite) :
    ∃ (s : Finset σ) (B₀ : Finset (MvPolynomial s R)),
      rename (Subtype.val : s → σ) '' (B₀ : Set _) = B := by
  classical
  let s : Finset σ := hB.toFinset.biUnion MvPolynomial.vars
  have hvars (b : hB.toFinset) : (b.1.vars : Set σ) ⊆ Set.range (Subtype.val : s → σ) := by
    intro v hv
    rw [Subtype.range_coe_subtype]
    exact Finset.mem_biUnion.2 ⟨b.1, b.2, hv⟩
  let pre : hB.toFinset → MvPolynomial s R := fun b ↦
    (exists_rename_eq_of_vars_subset_range b.1 Subtype.val Subtype.val_injective (hvars b)).choose
  have hpre (b : hB.toFinset) : rename (Subtype.val : s → σ) (pre b) = b.1 :=
    (exists_rename_eq_of_vars_subset_range b.1 Subtype.val
      Subtype.val_injective (hvars b)).choose_spec
  refine ⟨s, Finset.univ.image pre, ?_⟩
  ext x
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
    Set.mem_range, exists_exists_eq_and, hpre]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact hB.mem_toFinset.1 hx
  · intro hx
    exact ⟨⟨x, hB.mem_toFinset.2 hx⟩, rfl⟩

section Noetherian

variable [CommRing R] [IsNoetherianRing R]

/-- Every ideal spanned by a finite set of polynomials over a Noetherian commutative ring admits
a finite Gröbner basis, for any variable index type `σ` and monomial order `m`. -/
theorem exists_finset_isGroebnerBasis_of_finite {B : Set (MvPolynomial σ R)} (hB : B.Finite) :
    ∃ G : Finset (MvPolynomial σ R), m.IsGroebnerBasis G (Ideal.span B) := by
  classical
  obtain ⟨s, B₀, hB₀⟩ := exists_finset_embedding_of_finite hB
  let hsub : Function.Injective (Subtype.val : s → σ) := Subtype.val_injective
  let m' : MonomialOrder s := m.ofInjective hsub
  let e : Embedding m' m := Embedding.ofInjective m hsub
  obtain ⟨G₀, hG₀⟩ := m'.exists_finset_isGroebnerBasis (Ideal.span (B₀ : Set (MvPolynomial s R)))
  refine ⟨G₀.image (rename e), ?_⟩
  rw [Finset.coe_image]
  have hspan : Ideal.span B =
      (Ideal.span (B₀ : Set (MvPolynomial s R))).map (rename (e : s → σ)) := by
    rw [Ideal.map_span, ← hB₀]
    rfl
  rw [hspan]
  exact (e.isGroebnerBasis_iff_isGroebnerBasis_rename (G₀ : Set (MvPolynomial s R))
    (Ideal.span (B₀ : Set (MvPolynomial s R)))).1 hG₀

/-- Every finitely generated ideal of a multivariate polynomial ring over a Noetherian commutative
ring admits a finite Gröbner basis, for any variable index type `σ`. -/
theorem exists_finset_isGroebnerBasis_of_fg {I : Ideal (MvPolynomial σ R)} (hI : I.FG) :
    ∃ G : Finset (MvPolynomial σ R), m.IsGroebnerBasis G I := by
  obtain ⟨B, hB⟩ := hI
  rw [← hB]
  exact m.exists_finset_isGroebnerBasis_of_finite B.finite_toSet

/-- In a multivariate polynomial ring over a Noetherian commutative ring (over an arbitrary
variable type `σ`), an ideal is finitely generated if and only if it admits a finite Gröbner
basis. -/
theorem fg_iff_exists_finset_isGroebnerBasis (I : Ideal (MvPolynomial σ R)) :
    I.FG ↔ ∃ G : Finset (MvPolynomial σ R), m.IsGroebnerBasis G I := by
  refine ⟨m.exists_finset_isGroebnerBasis_of_fg, ?_⟩
  rintro ⟨G, hG⟩
  exact ⟨G, hG.ideal_eq_span.symm⟩

/-- Set-valued version: over a Noetherian commutative ring, any ideal generated by a finite set
admits a finite Gröbner basis. -/
theorem exists_isGroebnerBasis_finite_of_finite {B : Set (MvPolynomial σ R)} (hB : B.Finite) :
    ∃ G : Set (MvPolynomial σ R), m.IsGroebnerBasis G (Ideal.span B) ∧ G.Finite :=
  let ⟨G, hG⟩ := m.exists_finset_isGroebnerBasis_of_finite hB
  ⟨G, hG, G.finite_toSet⟩

end Noetherian

section Field

variable {k : Type*} [Field k]

/-- Over a field, every finitely generated ideal in a polynomial ring over an arbitrary variable
type admits a finite monic Gröbner basis. -/
theorem exists_finset_monic_isGroebnerBasis_of_fg {I : Ideal (MvPolynomial σ k)} (hI : I.FG) :
    ∃ G : Finset (MvPolynomial σ k), (∀ g ∈ G, m.Monic g) ∧ m.IsGroebnerBasis G I := by
  classical
  obtain ⟨B, hB⟩ := hI
  obtain ⟨s, B₀, hB₀⟩ := exists_finset_embedding_of_finite B.finite_toSet
  let hsub : Function.Injective (Subtype.val : s → σ) := Subtype.val_injective
  let m' : MonomialOrder s := m.ofInjective hsub
  let e : Embedding m' m := Embedding.ofInjective m hsub
  obtain ⟨G₀, hG₀m, hG₀⟩ :=
    m'.exists_finset_monic_isGroebnerBasis (Ideal.span (B₀ : Set (MvPolynomial s k)))
  refine ⟨G₀.image (rename e), ?_, ?_⟩
  · intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact (e.monic_rename_iff g₀).2 (hG₀m g₀ hg₀)
  · rw [Finset.coe_image, ← hB]
    have hspan : Ideal.span (B : Set (MvPolynomial σ k)) =
        (Ideal.span (B₀ : Set (MvPolynomial s k))).map (rename (e : s → σ)) := by
      rw [Ideal.map_span, ← hB₀]
      rfl
    rw [hspan]
    exact (e.isGroebnerBasis_iff_isGroebnerBasis_rename (G₀ : Set (MvPolynomial s k))
      (Ideal.span (B₀ : Set (MvPolynomial s k)))).1 hG₀

end Field

end FiniteBasis

/-! ### 5. Filter limits and countable limit of reduced Gröbner bases -/

section FilterLimit

private theorem eventually_exists_rename_eq {σ α R : Type*} [CommSemiring R]
    {m : MonomialOrder σ} {σ' : α → Type*} {m' : (a : α) → MonomialOrder (σ' a)}
    {f : Filter α} (e : (a : α) → Embedding (m' a) m)
    (hlim : (Set.univ : Set σ) = f.liminf (fun a ↦ Set.range (e a)))
    (p : MvPolynomial σ R) :
    ∀ᶠ a in f, ∃ p' : MvPolynomial (σ' a) R, rename (e a) p' = p := by
  classical
  have hev : ∀ i ∈ p.vars, ∀ᶠ a in f, i ∈ Set.range (e a) := fun i _ ↦ by
    have hi : i ∈ f.liminf (fun a ↦ Set.range (e a)) := hlim ▸ Set.mem_univ i
    exact Filter.mem_liminf_iff_eventually_mem.1 hi
  refine ((Filter.eventually_all_finset p.vars).2 hev).mono fun a ha ↦ ?_
  exact exists_rename_eq_of_vars_subset_range p (e a) (e a).coe_injective ha

private theorem mem_of_rename_eq_of_isReducedGroebnerBasis {σ σ' R : Type*} [CommRing R]
    {m : MonomialOrder σ} {m' : MonomialOrder σ'} (e : Embedding m' m)
    {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}
    {G' : Set (MvPolynomial σ' R)} (hG : m.IsReducedGroebnerBasis G I)
    (hG' : m'.IsReducedGroebnerBasis G' (I.comap (rename (e : σ' → σ))))
    {g : MvPolynomial σ R} {g₀ : MvPolynomial σ' R}
    (hg : g ∈ G) (hg₀ : rename e g₀ = g) : g₀ ∈ G' := by
  classical
  have hg_ne0 : g ≠ 0 := hG.ne_zero g hg
  have hg₀_ne0 : g₀ ≠ 0 := fun h0 ↦ hg_ne0 (by rw [← hg₀, h0, map_zero])
  have hg₀I : g₀ ∈ I.comap (rename (e : σ' → σ)) := by
    simpa [Ideal.mem_comap, hg₀] using hG.isGroebnerBasis.subset hg
  obtain ⟨h₀, hh₀G', hh₀0, hh₀g₀⟩ :=
    hG'.isGroebnerBasis.exists_degree_le_degree hg₀I hg₀_ne0
  have hh₀I : rename e h₀ ∈ I := hG'.isGroebnerBasis.subset hh₀G'
  have hh₀_ne0 : rename e h₀ ≠ 0 :=
    (rename_eq_zero_iff_of_injective h₀ e.coe_injective).not.2 hh₀0
  obtain ⟨b, hbG, -, hbh₀⟩ := hG.isGroebnerBasis.exists_degree_le_degree hh₀I hh₀_ne0
  have hbg : m.degree b ≤ m.degree g := by
    refine hbh₀.trans ?_
    rw [← hg₀, e.degree_rename, e.degree_rename]
    exact Finsupp.mapDomain_mono (f := e) hh₀g₀
  have hbg_eq : b = g := hG.eq_of_degree_le hg hbG hbg
  rw [hbg_eq] at hbh₀
  have hdeg_ren_eq : m.degree (rename e h₀) = m.degree g := le_antisymm
    (by
      rw [← hg₀, e.degree_rename, e.degree_rename]
      exact Finsupp.mapDomain_mono (f := e) hh₀g₀)
    hbh₀
  have hdeg_eq : m'.degree h₀ = m'.degree g₀ := Finsupp.mapDomain_injective e.coe_injective <| by
    rw [← e.degree_rename, ← e.degree_rename, hg₀, hdeg_ren_eq]
  have hg₀_monic : m'.Monic g₀ := (e.monic_rename_iff g₀).1 (hg₀.symm ▸ hG.monic g hg)
  have hh₀_monic : m'.Monic h₀ := hG'.monic h₀ hh₀G'
  have hdiff_I : g₀ - h₀ ∈ I.comap (rename (e : σ' → σ)) :=
    (I.comap _).sub_mem hg₀I (hG'.isGroebnerBasis.subset hh₀G')
  have hdiff_std : g₀ - h₀ ∈ restrictSupport R
      (m'.standardMonomials (I.comap (rename (e : σ' → σ)))) := by
    rw [mem_restrictSupport_iff]
    intro c hc
    rw [mem_standardMonomials_iff]
    intro p hpI hp0 hpc
    have hc_ne_deg : c ≠ m'.degree g₀ := by
      intro hceq
      have hcoeff : (g₀ - h₀).coeff (m'.degree g₀) = 0 := by
        rw [coeff_sub, hg₀_monic.coeff_degree, hdeg_eq.symm, hh₀_monic.coeff_degree, sub_self]
      exact (MvPolynomial.mem_support_iff.1 (hceq ▸ hc)) hcoeff
    rcases Finset.mem_union.1 (support_sub σ' g₀ h₀ hc) with hcg | hch
    · have hc_ren : c.mapDomain e ∈ g.support := by
        rw [← hg₀, support_rename_of_injective e.coe_injective]
        exact Finset.mem_image_of_mem _ hcg
      have hp_ren_I : rename e p ∈ I := hpI
      have hp_ren_ne0 : rename e p ≠ 0 :=
        (rename_eq_zero_iff_of_injective p e.coe_injective).not.2 hp0
      obtain ⟨b', hb'G, -, hbp⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp_ren_I hp_ren_ne0
      have hb'c : m.degree b' ≤ c.mapDomain e := by
        refine hbp.trans ?_
        rw [e.degree_rename]
        exact Finsupp.mapDomain_mono (f := e) hpc
      by_cases hb'g : b' = g
      · have heq_ren : c.mapDomain e = m.degree g := m.toSyn.injective <|
          le_antisymm (m.le_degree hc_ren) (hb'g ▸ m.toSyn_monotone hb'c)
        exact hc_ne_deg <| Finsupp.mapDomain_injective e.coe_injective <| by
          rwa [← e.degree_rename, hg₀]
      · exact hG.not_degree_le g hg _ hc_ren b' hb'G hb'g hb'c
    · obtain ⟨b', hb'G', -, hbp⟩ := hG'.isGroebnerBasis.exists_degree_le_degree hpI hp0
      have hbc : m'.degree b' ≤ c := hbp.trans hpc
      by_cases hbh : b' = h₀
      · have heq_deg : c = m'.degree h₀ := m'.toSyn.injective <|
          le_antisymm (m'.le_degree hch) (hbh ▸ m'.toSyn_monotone hbc)
        exact hc_ne_deg (heq_deg.trans hdeg_eq)
      · exact hG'.not_degree_le h₀ hh₀G' c hch b' hb'G' hbh hbc
  have hdiff0 : g₀ - h₀ = 0 := Submodule.disjoint_def.1
    (disjoint_restrictSupport_standardMonomials m' (I.comap (rename (e : σ' → σ)))) _
    hdiff_std hdiff_I
  rw [sub_eq_zero.1 hdiff0]
  exact hh₀G'

/-- The reduced monic Gröbner basis of an ideal `I` in a polynomial ring over an arbitrary variable
type `σ` equals the filter `Filter.liminf` of the reduced monic Gröbner bases of its contractions
along any nonempty filter of monomial order embeddings whose images cover `σ` in the limit. -/
theorem IsReducedGroebnerBasis.liminf_eq {σ α R : Type*} [CommRing R] {m : MonomialOrder σ}
    {σ' : α → Type*} {m' : (a : α) → MonomialOrder (σ' a)} {f : Filter α} [f.NeBot]
    (e : (a : α) → Embedding (m' a) m)
    (hlim : (Set.univ : Set σ) = f.liminf (fun a ↦ Set.range (e a)))
    {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}
    (hG : m.IsReducedGroebnerBasis G I) {G' : (a : α) → Set (MvPolynomial (σ' a) R)}
    (hG' : ∀ a, (m' a).IsReducedGroebnerBasis (G' a) (I.comap (rename (e a)))) :
    f.liminf (fun a ↦ rename (e a) '' G' a) = G := by
  ext x
  rw [Filter.mem_liminf_iff_eventually_mem]
  constructor
  · intro hx
    obtain ⟨a₀, x₀, hx₀, rfl⟩ := hx.exists
    have hxI : rename (e a₀) x₀ ∈ I := (hG' a₀).isGroebnerBasis.subset hx₀
    have hx0 : rename (e a₀) x₀ ≠ 0 :=
      (rename_eq_zero_iff_of_injective x₀ (e a₀).coe_injective).not.2 ((hG' a₀).ne_zero x₀ hx₀)
    obtain ⟨g, hg, -, hgx⟩ := hG.isGroebnerBasis.exists_degree_le_degree hxI hx0
    have hev_g := eventually_exists_rename_eq e hlim g
    obtain ⟨a, ⟨x', hx'G', hx'_eq⟩, ⟨g₀, hg₀_eq⟩⟩ := (hx.and hev_g).exists
    have hg₀G' : g₀ ∈ G' a :=
      mem_of_rename_eq_of_isReducedGroebnerBasis (e a) hG (hG' a) hg hg₀_eq
    have hdeg_le : (m' a).degree g₀ ≤ (m' a).degree x' := fun i ↦ by
      have hi := hgx (e a i)
      rw [← hg₀_eq, ← hx'_eq, (e a).degree_rename, (e a).degree_rename] at hi
      simpa [Finsupp.mapDomain_apply_of_injective (e a).coe_injective] using hi
    have heq' : g₀ = x' := (hG' a).eq_of_degree_le hx'G' hg₀G' hdeg_le
    rwa [← hx'_eq, ← heq', hg₀_eq]
  · intro hg
    refine (eventually_exists_rename_eq e hlim x).mono fun a ⟨g₀, hg₀⟩ ↦ ?_
    exact ⟨g₀, mem_of_rename_eq_of_isReducedGroebnerBasis (e a) hG (hG' a) hg hg₀, hg₀⟩

/-- If `I` admits a Gröbner basis whose nonzero elements have unit leading coefficients, then
the filter `Filter.liminf` of the reduced monic Gröbner bases of its contractions along any
nonempty variable-covering filter of embeddings is the reduced monic Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.liminf_of_isGroebnerBasis {σ α R : Type*} [CommRing R]
    {m : MonomialOrder σ} {σ' : α → Type*} {m' : (a : α) → MonomialOrder (σ' a)}
    {f : Filter α} [f.NeBot] (e : (a : α) → Embedding (m' a) m)
    (hlim : (Set.univ : Set σ) = f.liminf (fun a ↦ Set.range (e a)))
    {I : Ideal (MvPolynomial σ R)} {B : Set (MvPolynomial σ R)}
    (hB : m.IsGroebnerBasis B I) (hBu : ∀ b ∈ B, b ≠ 0 → IsUnit (m.leadingCoeff b))
    {G' : (a : α) → Set (MvPolynomial (σ' a) R)}
    (hG' : ∀ a, (m' a).IsReducedGroebnerBasis (G' a) (I.comap (rename (e a)))) :
    m.IsReducedGroebnerBasis (f.liminf (fun a ↦ rename (e a) '' G' a)) I := by
  obtain ⟨G, hG⟩ := hB.exists_isReducedGroebnerBasis hBu
  rwa [hG.liminf_eq e hlim hG']

/-- Over a field, the filter `Filter.liminf` of the reduced monic Gröbner bases of contractions of
`I` along any nonempty filter of monomial order embeddings covering all variables is the reduced
monic Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.liminf {σ α k : Type*} [Field k] {m : MonomialOrder σ}
    {σ' : α → Type*} {m' : (a : α) → MonomialOrder (σ' a)} {f : Filter α} [f.NeBot]
    (e : (a : α) → Embedding (m' a) m)
    (hlim : (Set.univ : Set σ) = f.liminf (fun a ↦ Set.range (e a)))
    {I : Ideal (MvPolynomial σ k)} {G' : (a : α) → Set (MvPolynomial (σ' a) k)}
    (hG' : ∀ a, (m' a).IsReducedGroebnerBasis (G' a) (I.comap (rename (e a)))) :
    m.IsReducedGroebnerBasis (f.liminf (fun a ↦ rename (e a) '' G' a)) I :=
  IsReducedGroebnerBasis.liminf_of_isGroebnerBasis e hlim (isGroebnerBasis_self I)
    (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h) hG'

private theorem cofinite_liminf_nat_eq {β : Type*} (S : ℕ → Set β) :
    Filter.cofinite.liminf S = ⋃ n : ℕ, ⋂ i ≥ n, S i := by
  ext x
  simp [Filter.mem_liminf_iff_eventually_mem, Nat.cofinite_eq_atTop, Filter.eventually_atTop]

/-- Countable `Filter.cofinite` limit of reduced monic Gröbner bases: for any sequence of monomial
order embeddings `e n : Embedding (m' n) m` covering `σ` in the limit, the eventual union
`⋃ n, ⋂ i ≥ n, rename (e i) '' G' i` is the reduced monic Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.iUnion_iInter_nat {σ k : Type*} [Field k] {m : MonomialOrder σ}
    {σ' : ℕ → Type*} {m' : (n : ℕ) → MonomialOrder (σ' n)} (e : (n : ℕ) → Embedding (m' n) m)
    (hlim : (Set.univ : Set σ) = Filter.cofinite.liminf (fun n ↦ Set.range (e n)))
    {I : Ideal (MvPolynomial σ k)} {G' : (n : ℕ) → Set (MvPolynomial (σ' n) k)}
    (hG' : ∀ n, (m' n).IsReducedGroebnerBasis (G' n) (I.comap (rename (e n)))) :
    m.IsReducedGroebnerBasis (⋃ n : ℕ, ⋂ i ≥ n, rename (e i) '' G' i) I := by
  rw [← cofinite_liminf_nat_eq]
  exact IsReducedGroebnerBasis.liminf e hlim hG'

/-- **Iima–Yoshino countable-variable limit theorem**: for any ideal `I` in a polynomial ring
indexed by `ℕ` over a field `k`, if `G' n` is the reduced monic Gröbner basis of the contraction
of `I` to the initial finite-variable subring on `Set.Iic n`, then
`⋃ n, ⋂ i ≥ n, rename Subtype.val '' G' i` is the reduced monic Gröbner basis of `I`. -/
theorem IsReducedGroebnerBasis.iUnion_iInter_Iic_nat {k : Type*} [Field k] (m : MonomialOrder ℕ)
    {I : Ideal (MvPolynomial ℕ k)} {G' : (n : ℕ) → Set (MvPolynomial (Set.Iic n) k)}
    (hG' : ∀ n,
      (m.ofInjective (Subtype.val_injective (p := (· ∈ Set.Iic n)))).IsReducedGroebnerBasis
        (G' n) (I.comap (rename (Subtype.val : Set.Iic n → ℕ)))) :
    m.IsReducedGroebnerBasis
      (⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) '' G' i) I := by
  let e := fun n : ℕ ↦ Embedding.ofInjective m (Subtype.val_injective (p := (· ∈ Set.Iic n)))
  have hlim : (Set.univ : Set ℕ) = Filter.cofinite.liminf (fun n ↦ Set.range (e n)) := by
    ext x
    simp only [Set.mem_univ, Filter.mem_liminf_iff_eventually_mem, Nat.cofinite_eq_atTop,
      Filter.eventually_atTop, true_iff]
    exact ⟨x, fun n hn ↦ ⟨⟨x, hn⟩, rfl⟩⟩
  have he : ∀ n, (e n : Set.Iic n → ℕ) = Subtype.val := fun _ ↦ rfl
  simpa only [he] using IsReducedGroebnerBasis.iUnion_iInter_nat e hlim hG'

end FilterLimit

/-! ### 6. Non-Noetherian infinite-variable separation and limit witness -/

section Witness

/-- A concrete monomial order on `ℕ`, obtained by pulling back the lexicographic order on `ℕᵒᵈ`
so that `X 0 > X 1 > X 2 > ⋯` is well-ordered. -/
@[expose]
noncomputable def natOrder : MonomialOrder ℕ :=
  (lex : MonomialOrder ℕᵒᵈ).ofInjective OrderDual.toDual.injective

/-- The infinite family `{X n ^ 2 - X n : n ∈ ℕ}` in `MvPolynomial ℕ ℚ`, generating a non-finitely
generated ideal whose reduced Gröbner basis under any monomial order on `ℕ` is infinite and
coincides with the limit inferior of its finite-variable truncations. -/
@[expose]
noncomputable def infiniteIdempotentBasis : Set (MvPolynomial ℕ ℚ) :=
  Set.range (fun n : ℕ ↦ X n ^ 2 - X n)

/-- Finite-variable truncation of `infiniteIdempotentBasis` to the initial block `Set.Iic n`. -/
@[expose]
noncomputable def infiniteIdempotentBasisPrefix (n : ℕ) : Set (MvPolynomial (Set.Iic n) ℚ) :=
  Set.range (fun i : Set.Iic n ↦ X i ^ 2 - X i)

private theorem degree_X_lt_degree_X_sq {σ : Type*} (m : MonomialOrder σ) (s : σ) :
    m.degree (X s : MvPolynomial σ ℚ) ≺[m] m.degree (X s ^ 2 : MvPolynomial σ ℚ) := by
  have hpos : (0 : m.syn) < m.toSyn (Finsupp.single s 1) :=
    bot_lt_iff_ne_bot.2 (by simp [m.bot_eq_zero, m.toSyn_eq_zero_iff])
  rw [m.degree_pow, m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one,
    show Finsupp.single s 2 = Finsupp.single s 1 + Finsupp.single s 1 by
      simp [← Finsupp.single_add]]
  rw [map_add]
  simpa using (add_lt_add_iff_right (m.toSyn (Finsupp.single s 1))).2 hpos

private theorem degree_X_sq_sub_X {σ : Type*} (m : MonomialOrder σ) (s : σ) :
    m.degree (X s ^ 2 - X s : MvPolynomial σ ℚ) = Finsupp.single s 2 := by
  rw [sub_eq_add_neg, m.degree_add_of_lt (by simpa using degree_X_lt_degree_X_sq m s),
    m.degree_pow, m.degree_X, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem monic_X_sq_sub_X {σ : Type*} (m : MonomialOrder σ) (s : σ) :
    m.Monic (X s ^ 2 - X s : MvPolynomial σ ℚ) := by
  have hmon : m.Monic (X s ^ 2 : MvPolynomial σ ℚ) := m.monic_X.pow
  rw [sub_eq_add_neg]
  exact hmon.add_of_lt (by simpa using degree_X_lt_degree_X_sq m s)

private theorem isReducedGroebnerBasis_range_X_sq_sub_X {σ : Type*} (m : MonomialOrder σ) :
    m.IsReducedGroebnerBasis (Set.range (fun s : σ ↦ X s ^ 2 - X s : σ → MvPolynomial σ ℚ))
      (Ideal.span (Set.range (fun s : σ ↦ X s ^ 2 - X s))) := by
  classical
  have hgb : m.IsGroebnerBasis (Set.range (fun s : σ ↦ X s ^ 2 - X s : σ → MvPolynomial σ ℚ))
      (Ideal.span (Set.range (fun s : σ ↦ X s ^ 2 - X s))) := by
    refine isGroebnerBasis_span_of_pairwise_disjoint_support (fun _ _ h ↦ m.isUnit_leadingCoeff.2 h)
      ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j :=
      fun h ↦ hij (congrArg (fun s : σ ↦ (X s ^ 2 - X s : MvPolynomial σ ℚ)) h)
    rw [degree_X_sq_sub_X m i, degree_X_sq_sub_X m j]
    simp [hij']
  refine ⟨hgb, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (monic_X_sq_sub_X m i).ne_zero
  · rintro _ ⟨i, rfl⟩; exact monic_X_sq_sub_X m i
  · rintro _ ⟨i, rfl⟩ c hc _ ⟨j, rfl⟩ hne' hle
    have hij : i ≠ j :=
      fun h ↦ hne' (congrArg (fun s : σ ↦ (X s ^ 2 - X s : MvPolynomial σ ℚ)) h.symm)
    rw [degree_X_sq_sub_X m j] at hle
    have hcj : 2 ≤ c j := by simpa using hle j
    rcases Finset.mem_union.1 (support_sub σ (X i ^ 2 : MvPolynomial σ ℚ) (X i) hc) with h | h
    · have h2 : c = Finsupp.single i 2 := by
        rw [X_pow_eq_monomial] at h
        exact Finset.mem_singleton.1 (support_monomial_subset h)
      subst h2; simp [hij] at hcj
    · have h1 : c = Finsupp.single i 1 := by
        rw [X] at h
        exact Finset.mem_singleton.1 (support_monomial_subset h)
      subst h1; simp [hij] at hcj

/-- `infiniteIdempotentBasis` is the reduced monic Gröbner basis of the ideal it generates in
`MvPolynomial ℕ ℚ` under every monomial order `m` on `ℕ`. -/
theorem isReducedGroebnerBasis_infiniteIdempotentBasis (m : MonomialOrder ℕ) :
    m.IsReducedGroebnerBasis infiniteIdempotentBasis (Ideal.span infiniteIdempotentBasis) :=
  isReducedGroebnerBasis_range_X_sq_sub_X m

/-- The ideal spanned by `infiniteIdempotentBasis` is not finitely generated, illustrating the
non-Noetherian nature of `MvPolynomial ℕ ℚ`. -/
theorem not_fg_ideal_span_infiniteIdempotentBasis :
    ¬ (Ideal.span infiniteIdempotentBasis).FG := by
  intro hfg
  obtain ⟨G, hG⟩ := natOrder.exists_finset_isGroebnerBasis_of_fg hfg
  choose b hb _ hdeg using fun n : ℕ ↦
    (isReducedGroebnerBasis_infiniteIdempotentBasis natOrder).exists_degree_eq hG ⟨n, rfl⟩
  have hinj : Function.Injective (fun n : ℕ ↦ (⟨b n, hb n⟩ : G)) := by
    intro i j hij
    have hbij : b i = b j := congrArg Subtype.val hij
    have hd : natOrder.degree (b i) = natOrder.degree (b j) := congrArg natOrder.degree hbij
    rw [hdeg i, hdeg j, degree_X_sq_sub_X natOrder, degree_X_sq_sub_X natOrder] at hd
    exact (Finsupp.single_left_inj (by norm_num)).1 hd
  have hfin : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- On each finite prefix `Set.Iic n`, `infiniteIdempotentBasisPrefix n` is the reduced monic
Gröbner basis of the contraction of `Ideal.span infiniteIdempotentBasis`. -/
theorem isReducedGroebnerBasis_infiniteIdempotentBasisPrefix (m : MonomialOrder ℕ) (n : ℕ) :
    (m.ofInjective (Subtype.val_injective (p := (· ∈ Set.Iic n)))).IsReducedGroebnerBasis
      (infiniteIdempotentBasisPrefix n)
      ((Ideal.span infiniteIdempotentBasis).comap (rename (Subtype.val : Set.Iic n → ℕ))) := by
  have hcomap : (Ideal.span infiniteIdempotentBasis).comap (rename (Subtype.val : Set.Iic n → ℕ)) =
      Ideal.span (infiniteIdempotentBasisPrefix n) := by
    refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · intro p hp
      have hmap :
          (Ideal.span infiniteIdempotentBasis).map
              (killCompl (R := ℚ) (Subtype.val_injective (p := (· ∈ Set.Iic n)))).toRingHom ≤
            Ideal.span (infiniteIdempotentBasisPrefix n) := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        by_cases hk : k ≤ n
        · have hk_eq : (killCompl (R := ℚ) (Subtype.val_injective (p := (· ∈ Set.Iic n))))
              (X k ^ 2 - X k) =
              (X (⟨k, hk⟩ : Set.Iic n) ^ 2 - X (⟨k, hk⟩ : Set.Iic n) :
                MvPolynomial (Set.Iic n) ℚ) := by
            have hx : (X k : MvPolynomial ℕ ℚ) = rename Subtype.val (X (⟨k, hk⟩ : Set.Iic n)) :=
              by simp
            rw [hx, ← map_pow, ← map_sub, killCompl_rename_app]
          rw [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hk_eq]
          exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
        · have hk0 : (killCompl (R := ℚ) (Subtype.val_injective (p := (· ∈ Set.Iic n))))
              (X k) = 0 := by
            classical
            rw [killCompl, aeval_X, dite_eq_right]
            rintro ⟨⟨j, hj⟩, rfl⟩
            exact False.elim (hk hj)
          simp [hk0]
      have hp' := hmap (Ideal.mem_map_of_mem _ hp)
      simpa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl_rename_app] using hp'
    · rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_pow, rename_X]
      exact Ideal.subset_span ⟨i.1, rfl⟩
  rw [hcomap]
  exact isReducedGroebnerBasis_range_X_sq_sub_X
    (m.ofInjective (Subtype.val_injective (p := (· ∈ Set.Iic n))))

/-- The countable `Filter.cofinite` limit of the finite-prefix reduced Gröbner bases
`infiniteIdempotentBasisPrefix n` recovers `infiniteIdempotentBasis`. -/
theorem liminf_infiniteIdempotentBasis_eq :
    (⋃ n : ℕ, ⋂ i ≥ n, rename (Subtype.val : Set.Iic i → ℕ) ''
      infiniteIdempotentBasisPrefix i) = infiniteIdempotentBasis := by
  have hlim := IsReducedGroebnerBasis.iUnion_iInter_Iic_nat natOrder
    (isReducedGroebnerBasis_infiniteIdempotentBasisPrefix natOrder)
  exact hlim.eq (isReducedGroebnerBasis_infiniteIdempotentBasis natOrder)

end Witness

end MonomialOrder
