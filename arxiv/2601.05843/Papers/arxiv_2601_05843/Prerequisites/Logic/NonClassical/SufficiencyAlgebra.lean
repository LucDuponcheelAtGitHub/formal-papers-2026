/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivo Düntsch, Ewa Orłowska, "Discrete
   dualities for some algebras from rough sets", arXiv:2601.05843 (v1),
   https://arxiv.org/abs/2601.05843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Sufficiency Algebras, Diversity Algebras, and Discrete Duality

This module develops Humberstone's sufficiency algebras over Boolean algebras, De Morgan and
Boolean complement duality between sufficiency operators and possibility/necessity operators,
relational sufficiency operators and full complex sufficiency algebras on Kripke frames, canonical
ultrafilter sufficiency frames and discrete duality, co-transitivity and diversity relations,
diversity algebras, and nontrivial separation witnesses. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `SufficiencyAlgebra`: Boolean algebras equipped with an antitone sufficiency operator sending
  `⊥` to `⊤` and joins to meets (`suff ⊥ = ⊤` and `suff (a ⊔ b) = suff a ⊓ suff b`).
* `SufficiencyHomClass`, `SufficiencyHom`, `SufficiencyEquiv`: bundled sufficiency algebra
  homomorphisms and isomorphisms.
* `SufficiencyAlgebra.suffStar`, `SufficiencyAlgebra.toModalAlgebra`,
  `ModalAlgebra.toSufficiencyAlgebra`: Boolean complement duality between sufficiency operators
  and normal possibility/necessity operators.
* `KripkeFrame.suffRel`, `KripkeFrame.SuffComplexAlgebra`,
  `KripkeFrame.SuffComplexAlgebra.ofSet`: relational sufficiency operators and full complex
  sufficiency algebras on Kripke frames.
* `SufficiencyAlgebra.ultrafilterSuffRel`, `SufficiencyAlgebra.stoneSufficiencyHom`,
  `KripkeFrame.SuffComplexAlgebra.principalPrimeFilter`: canonical ultrafilter sufficiency frames,
  Stone sufficiency homomorphism, and principal ultrafilter embeddings.
* `IsCotransitive`, `IsDiversityRel`, `DiversityAlgebra`: co-transitive relations, diversity
  relations (complements of equivalence relations), and diversity algebras.

## Main results

* `SufficiencyAlgebra.suff_antitone`, `SufficiencyAlgebra.suff_le_suff`: antitonicity of
  sufficiency operators.
* `SufficiencyAlgebra.isSufficiencyOp_iff_possibility`,
  `SufficiencyAlgebra.isSufficiencyOp_iff_necessity`,
  `SufficiencyAlgebra.toSufficiencyAlgebra_toModalAlgebra`,
  `ModalAlgebra.toModalAlgebra_toSufficiencyAlgebra`, `KripkeFrame.suffRel_empty`,
  `KripkeFrame.suffRel_union`, `KripkeFrame.suffRel_eq_boxRel_compl`: term-equivalence and
  De Morgan duality between sufficiency algebras and normal modal algebras.
* `KripkeFrame.SuffComplexAlgebra.instSufficiencyAlgebra`,
  `SufficiencyAlgebra.suff_mem_iff_forall_ultrafilterSuffRel`,
  `SufficiencyAlgebra.stoneSufficiencyHom_injective`,
  `KripkeFrame.principalPrimeFilter_ultrafilterSuffRel_iff`: discrete Stone representation and
  Kripke frame embedding for sufficiency algebras.
* `isCotransitive_iff_isTrans_compl`, `isDiversityRel_iff_equivalence_compl`,
  `KripkeFrame.irrefl_iff_forall_suffRel_subset_compl`,
  `KripkeFrame.symm_iff_forall_subset_suffRel_suffRel`,
  `KripkeFrame.isCotransitive_iff_forall_suffRel_subset_suffRel_compl`: Kripke correspondence for
  irreflexivity, symmetry, and co-transitivity.
* `KripkeFrame.SuffComplexAlgebra.instDiversityAlgebra`,
  `DiversityAlgebra.isDiversityRel_ultrafilterSuffRel`,
  `DiversityAlgebra.stoneSufficiencyHom_injective`,
  `KripkeFrame.principalPrimeFilter_diversity_embedding`: canonical ultrafilter persistence and
  discrete duality for diversity algebras and diversity frames.
* `KripkeFrame.isDiversityRel_ne_fin2`, `DiversityAlgebra.instDiversityAlgebraFin2`,
  `DiversityAlgebra.exists_nontrivial`, `SufficiencyAlgebra.exists_nontrivial`: nontrivial finite
  diversity and sufficiency algebra witnesses on `Fin 2`.

## References

* I. L. Humberstone, *Inaccessible worlds*, Notre Dame Journal of Formal Logic 24 (1983), 346–352,
  `doi:10.1305/ndjfl/1093870378`.
* Y. C. Kim, *Modal, Necessity, Sufficiency and Co-Sufficiency Operators*, Korean Journal of
  Mathematics 20 (2012), 293–305, `doi:10.11568/kjm.2012.20.3.293`.
* B. Jónsson and A. Tarski, *Boolean Algebras with Operators. Part I*, American Journal of
  Mathematics 73 (1951), 891–939, `doi:10.2307/2372123`.

## Tags

sufficiency algebra, diversity algebra, inaccessible worlds, modal algebra, discrete duality,
Kripke frame
-/

public section

/-! ### Sufficiency algebras and antitone calculus -/

/-- A sufficiency algebra is a Boolean algebra equipped with a unary sufficiency operator
`suff : B → B` sending the bottom element to top and binary joins to binary meets
(`suff ⊥ = ⊤` and `suff (a ⊔ b) = suff a ⊓ suff b`). -/
class SufficiencyAlgebra (B : Type*) extends BooleanAlgebra B where
  /-- The unary sufficiency operator $\mathsf{S} : B \to B$. -/
  suff : B → B
  /-- Sufficiency sends the bottom element to top: $\mathsf{S}\bot = \top$. -/
  suff_bot : suff ⊥ = ⊤
  /-- Sufficiency turns binary joins into binary meets:
  $\mathsf{S}(a \sqcup b) = \mathsf{S} a \sqcap \mathsf{S} b$. -/
  suff_sup (a b : B) : suff (a ⊔ b) = suff a ⊓ suff b

/-- Two `SufficiencyAlgebra` instances on `B` coincide if their underlying Boolean algebras and
sufficiency operators agree. -/
@[ext] theorem SufficiencyAlgebra.ext {B : Type*} {s₁ s₂ : SufficiencyAlgebra B}
    (h_bool : s₁.toBooleanAlgebra = s₂.toBooleanAlgebra)
    (h_suff : ∀ a : B, s₁.suff a = s₂.suff a) : s₁ = s₂ := by
  cases s₁
  cases s₂
  cases h_bool
  have hf : _ = _ := funext h_suff
  cases hf
  rfl

namespace SufficiencyAlgebra

section Basic

variable {B : Type*} [SufficiencyAlgebra B]

attribute [simp, grind =] suff_bot suff_sup

/-- Sufficiency $\mathsf{S} : B \to B$ is antitone on any sufficiency algebra. -/
theorem suff_antitone : Antitone (suff : B → B) := by
  intro a b hab
  have h : suff b = suff a ⊓ suff b := by rw [← suff_sup, sup_eq_right.mpr hab]
  exact inf_eq_right.mp h.symm

/-- Congruence antitonicity lemma for `SufficiencyAlgebra.suff`. -/
@[gcongr]
lemma suff_le_suff {a b : B} (h : a ≤ b) : suff b ≤ suff a := suff_antitone h

/-- Sufficiency maps binary meets above the join of sufficiency values:
`suff a ⊔ suff b ≤ suff (a ⊓ b)`. -/
lemma le_suff_inf (a b : B) : suff a ⊔ suff b ≤ suff (a ⊓ b) :=
  sup_le (suff_antitone inf_le_left) (suff_antitone inf_le_right)

/-- Sufficiency of `⊤ᶜ` equals `⊤`. -/
lemma suff_compl_top : suff (⊤ : B)ᶜ = ⊤ := by rw [compl_top, suff_bot]

/-- Sufficiency of `a ⊓ aᶜ` equals `⊤`. -/
lemma suff_inf_compl_eq_top (a : B) : suff (a ⊓ aᶜ) = ⊤ := by rw [inf_compl_eq_bot, suff_bot]

end Basic

end SufficiencyAlgebra

/-! ### Bundled sufficiency homomorphisms and isomorphisms -/

section Morphisms

/-- `SufficiencyHomClass F α β` asserts that `F` is a type of bounded lattice (hence Boolean
algebra) homomorphisms commuting with `SufficiencyAlgebra.suff`. -/
class SufficiencyHomClass (F α β : Type*) [SufficiencyAlgebra α] [SufficiencyAlgebra β]
    [FunLike F α β] : Prop extends BoundedLatticeHomClass F α β where
  /-- A sufficiency algebra homomorphism commutes with $\mathsf{S}$. -/
  map_suff (f : F) (a : α) : f (SufficiencyAlgebra.suff a) = SufficiencyAlgebra.suff (f a)

export SufficiencyHomClass (map_suff)

attribute [simp, grind =] map_suff

/-- Bundled sufficiency algebra homomorphisms from `α` to `β`, i.e., bounded lattice (Boolean)
homomorphisms commuting with `SufficiencyAlgebra.suff`. -/
structure SufficiencyHom (α β : Type*) [SufficiencyAlgebra α] [SufficiencyAlgebra β]
    extends BoundedLatticeHom α β where
  /-- A sufficiency homomorphism preserves `SufficiencyAlgebra.suff`. -/
  map_suff' : ∀ a : α, toFun (SufficiencyAlgebra.suff a) = SufficiencyAlgebra.suff (toFun a)

namespace SufficiencyHom

variable {α β γ δ : Type*} [SufficiencyAlgebra α] [SufficiencyAlgebra β]
  [SufficiencyAlgebra γ] [SufficiencyAlgebra δ]

/-- `DFunLike` instance for bundled sufficiency homomorphisms. -/
instance instFunLike : FunLike (SufficiencyHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `SufficiencyHomClass` instance for bundled sufficiency homomorphisms. -/
instance instSufficiencyHomClass : SufficiencyHomClass (SufficiencyHom α β) α β where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_suff f := f.map_suff'

/-- The underlying function `f.toFun` of a sufficiency homomorphism equals its coercion `⇑f`. -/
@[simp, grind =] lemma toFun_eq_coe (f : SufficiencyHom α β) : f.toFun = f := rfl

/-- Coercing the underlying bounded lattice homomorphism of `f` agrees with `⇑f`. -/
@[simp, grind =] lemma coe_toBoundedLatticeHom (f : SufficiencyHom α β) :
    ⇑f.toBoundedLatticeHom = f := rfl

/-- Coercion of `SufficiencyHom.mk f hf` equals `⇑f`. -/
@[simp, grind =] lemma coe_mk (f : BoundedLatticeHom α β) (hf) :
    ⇑(SufficiencyHom.mk f hf) = f := rfl

/-- Two sufficiency homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : SufficiencyHom α β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- A bundled sufficiency homomorphism preserves `SufficiencyAlgebra.suff`. -/
@[grind =] protected lemma map_suff (f : SufficiencyHom α β) (a : α) :
    f (SufficiencyAlgebra.suff a) = SufficiencyAlgebra.suff (f a) :=
  SufficiencyHomClass.map_suff f a

/-- A bundled sufficiency homomorphism preserves Boolean complements. -/
@[grind =] protected lemma map_compl (f : SufficiencyHom α β) (a : α) : f aᶜ = (f a)ᶜ :=
  _root_.map_compl f a

variable (α) in
/-- The identity sufficiency homomorphism on a sufficiency algebra `α`. -/
@[expose] protected def id : SufficiencyHom α α where
  toBoundedLatticeHom := BoundedLatticeHom.id α
  map_suff' _ := rfl

/-- Default `Inhabited` instance on endomorphisms `SufficiencyHom α α` via `SufficiencyHom.id α`. -/
instance instInhabited : Inhabited (SufficiencyHom α α) := ⟨SufficiencyHom.id α⟩

/-- Coercion of `SufficiencyHom.id α` is the identity function. -/
@[simp, grind =] lemma coe_id : ⇑(SufficiencyHom.id α) = _root_.id := rfl

/-- Evaluation of `SufficiencyHom.id α` returns its argument unchanged. -/
@[simp, grind =] lemma id_apply (a : α) : SufficiencyHom.id α a = a := rfl

/-- Composition of sufficiency homomorphisms. -/
@[expose] def comp (g : SufficiencyHom β γ) (f : SufficiencyHom α β) : SufficiencyHom α γ where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_suff' a := by simp

/-- Coercion of composed sufficiency homomorphisms is function composition. -/
@[simp, grind =] lemma coe_comp (g : SufficiencyHom β γ) (f : SufficiencyHom α β) :
    ⇑(g.comp f) = g ∘ f := rfl

/-- Pointwise evaluation of composed sufficiency homomorphisms. -/
@[simp, grind =] lemma comp_apply (g : SufficiencyHom β γ) (f : SufficiencyHom α β) (a : α) :
    g.comp f a = g (f a) := rfl

end SufficiencyHom

/-- Bundled sufficiency algebra isomorphisms from `α` to `β`, extending order isomorphisms `α ≃o β`
with preservation of `SufficiencyAlgebra.suff`. -/
structure SufficiencyEquiv (α β : Type*) [SufficiencyAlgebra α] [SufficiencyAlgebra β]
    extends α ≃o β where
  /-- A sufficiency isomorphism preserves `SufficiencyAlgebra.suff`. -/
  map_suff' : ∀ a : α, toFun (SufficiencyAlgebra.suff a) = SufficiencyAlgebra.suff (toFun a)

namespace SufficiencyEquiv

variable {α β γ : Type*} [SufficiencyAlgebra α] [SufficiencyAlgebra β] [SufficiencyAlgebra γ]

/-- Forgetting `map_suff'` from `SufficiencyEquiv α β` to `α ≃o β` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : SufficiencyEquiv α β → (α ≃o β))
  | ⟨_, _⟩, ⟨_, _⟩, h => by congr

/-- `DFunLike` instance for sufficiency isomorphisms. -/
instance instFunLike : FunLike (SufficiencyEquiv α β) α β where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for sufficiency isomorphisms. -/
instance instEquivLike : EquivLike (SufficiencyEquiv α β) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for sufficiency isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (SufficiencyEquiv α β) α β where
  map_le_map_iff e := e.map_rel_iff'

/-- `SufficiencyHomClass` instance for sufficiency isomorphisms. -/
instance instSufficiencyHomClass : SufficiencyHomClass (SufficiencyEquiv α β) α β where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_suff e := e.map_suff'

/-- Coercing the underlying order isomorphism of `e : SufficiencyEquiv α β` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toRelIso (e : SufficiencyEquiv α β) : ⇑e.toRelIso = e := rfl

/-- Coercion of `SufficiencyEquiv.mk e he` equals `⇑e`. -/
@[simp, grind =] lemma coe_mk (e : α ≃o β) (he) : ⇑(SufficiencyEquiv.mk e he) = e := rfl

/-- Two sufficiency isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : SufficiencyEquiv α β} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Reinterpret a sufficiency isomorphism as a bundled `SufficiencyHom`. -/
@[expose] def toSufficiencyHom (e : SufficiencyEquiv α β) : SufficiencyHom α β where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_suff' := map_suff e

/-- Coercion of `e.toSufficiencyHom` agrees with `⇑e`. -/
@[simp, grind =] lemma coe_toSufficiencyHom (e : SufficiencyEquiv α β) :
    ⇑e.toSufficiencyHom = e := rfl

/-- Pointwise evaluation of `e.toSufficiencyHom` agrees with `e`. -/
@[simp, grind =] lemma toSufficiencyHom_apply (e : SufficiencyEquiv α β) (a : α) :
    e.toSufficiencyHom a = e a := rfl

variable (α) in
/-- The identity sufficiency isomorphism on a sufficiency algebra `α`. -/
@[expose] protected def refl : SufficiencyEquiv α α where
  toRelIso := OrderIso.refl α
  map_suff' _ := rfl

/-- Coercion of `SufficiencyEquiv.refl α` is the identity function. -/
@[simp, grind =] lemma coe_refl : ⇑(SufficiencyEquiv.refl α) = _root_.id := rfl

/-- Evaluation of `SufficiencyEquiv.refl α` returns its argument unchanged. -/
@[simp, grind =] lemma refl_apply (a : α) : SufficiencyEquiv.refl α a = a := rfl

/-- Inverse of a sufficiency isomorphism. -/
@[expose] protected def symm (e : SufficiencyEquiv α β) : SufficiencyEquiv β α where
  toRelIso := e.toRelIso.symm
  map_suff' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (SufficiencyAlgebra.suff b)) =
      e.toFun (SufficiencyAlgebra.suff (e.invFun b))
    rw [e.map_suff', e.right_inv, e.right_inv]

/-- Left inverse law `e.symm (e a) = a` for a sufficiency isomorphism. -/
@[simp, grind =] lemma symm_apply_apply (e : SufficiencyEquiv α β) (a : α) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

/-- Right inverse law `e (e.symm b) = b` for a sufficiency isomorphism. -/
@[simp, grind =] lemma apply_symm_apply (e : SufficiencyEquiv α β) (b : β) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Composition of sufficiency isomorphisms. -/
@[expose] protected def trans (e₁ : SufficiencyEquiv α β) (e₂ : SufficiencyEquiv β γ) :
    SufficiencyEquiv α γ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_suff' a := by
    change e₂ (e₁ (SufficiencyAlgebra.suff a)) = SufficiencyAlgebra.suff (e₂ (e₁ a))
    rw [map_suff, map_suff]

/-- Coercion of composed sufficiency isomorphisms is function composition. -/
@[simp, grind =] lemma coe_trans (e₁ : SufficiencyEquiv α β) (e₂ : SufficiencyEquiv β γ) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Pointwise evaluation of composed sufficiency isomorphisms. -/
@[simp, grind =] lemma trans_apply (e₁ : SufficiencyEquiv α β) (e₂ : SufficiencyEquiv β γ) (a : α) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Any bijective sufficiency homomorphism upgrades to a sufficiency isomorphism. -/
@[expose] noncomputable def ofBijective (f : SufficiencyHom α β) (hf : Function.Bijective f) :
    SufficiencyEquiv α β where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_suff' := f.map_suff

/-- Coercion of `SufficiencyEquiv.ofBijective f hf` equals `⇑f`. -/
@[simp, grind =] lemma coe_ofBijective (f : SufficiencyHom α β) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

end SufficiencyEquiv

end Morphisms

/-! ### Duality between sufficiency and possibility/necessity operators -/

namespace SufficiencyAlgebra

section OperatorDuality

variable {B : Type*} [BooleanAlgebra B]

/-- Dual operator $\mathsf{S}^*(a) \coloneqq (\mathsf{S} a)^{\mathrm{c}}$ associating a
possibility-type operator to any unary operator `g : B → B` on a Boolean algebra. -/
@[expose] def suffStar (g : B → B) (a : B) : B := (g a)ᶜ

/-- Definitional unfolding of `SufficiencyAlgebra.suffStar`. -/
lemma suffStar_def (g : B → B) (a : B) : suffStar g a = (g a)ᶜ := rfl

/-- Pointwise evaluation of `SufficiencyAlgebra.suffStar`. -/
@[simp, grind =] lemma suffStar_apply (g : B → B) (a : B) : suffStar g a = (g a)ᶜ := rfl

/-- Applying `suffStar` twice recovers the original unary operator on a Boolean algebra. -/
@[simp, grind =] lemma suffStar_suffStar (g : B → B) : suffStar (suffStar g) = g := by
  ext a
  exact compl_compl (g a)

/-- An operator `g : B → B` on a Boolean algebra satisfies the sufficiency axioms iff `suffStar g`
satisfies the normal possibility axioms (`suffStar g ⊥ = ⊥` and preservation of binary joins). -/
theorem isSufficiencyOp_iff_possibility (g : B → B) :
    (g ⊥ = ⊤ ∧ ∀ a b, g (a ⊔ b) = g a ⊓ g b) ↔
      (suffStar g ⊥ = ⊥ ∧ ∀ a b, suffStar g (a ⊔ b) = suffStar g a ⊔ suffStar g b) := by
  refine ⟨fun ⟨hbot, hsup⟩ ↦ ⟨?_, fun a b ↦ ?_⟩, fun ⟨hbot, hsup⟩ ↦ ⟨?_, fun a b ↦ ?_⟩⟩
  · rw [suffStar_apply, hbot, compl_top]
  · rw [suffStar_apply, hsup, compl_inf, suffStar_apply, suffStar_apply]
  · have h : (g ⊥)ᶜ = ⊥ := hbot
    simpa using congrArg Compl.compl h
  · have h : (g (a ⊔ b))ᶜ = (g a)ᶜ ⊔ (g b)ᶜ := hsup a b
    simpa [compl_sup] using congrArg Compl.compl h

/-- An operator `g : B → B` on a Boolean algebra satisfies the sufficiency axioms iff
`fun a ↦ g aᶜ` satisfies the normal necessity axioms. -/
theorem isSufficiencyOp_iff_necessity (g : B → B) :
    (g ⊥ = ⊤ ∧ ∀ a b, g (a ⊔ b) = g a ⊓ g b) ↔
      ((fun a ↦ g aᶜ) ⊤ = ⊤ ∧ ∀ a b, g (a ⊓ b)ᶜ = g aᶜ ⊓ g bᶜ) := by
  refine ⟨fun ⟨hbot, hsup⟩ ↦ ⟨?_, fun a b ↦ ?_⟩, fun ⟨htop, hinf⟩ ↦ ⟨?_, fun a b ↦ ?_⟩⟩
  · dsimp only
    rw [compl_top, hbot]
  · rw [compl_inf, hsup]
  · have h : g (⊤ : B)ᶜ = ⊤ := htop
    rwa [compl_top] at h
  · have h := hinf aᶜ bᶜ
    simp only [compl_compl, compl_inf] at h
    exact h

end OperatorDuality

/-- View any `SufficiencyAlgebra B` as a normal `ModalAlgebra B` via $\Box a \coloneqq
\mathsf{S} a^{\mathrm{c}}$ (so $\Diamond a = (\mathsf{S} a)^{\mathrm{c}}$). -/
@[expose, instance_reducible] def toModalAlgebra (B : Type*) [SufficiencyAlgebra B] :
    ModalAlgebra B where
  box a := suff aᶜ
  box_top := by simp
  box_inf a b := by simp [compl_inf]

/-- Unfolding `ModalAlgebra.box` on `SufficiencyAlgebra.toModalAlgebra B`. -/
@[simp, grind =] lemma toModalAlgebra_box {B : Type*} [SufficiencyAlgebra B] (a : B) :
    @ModalAlgebra.box B (toModalAlgebra B) a = suff aᶜ := rfl

/-- On `SufficiencyAlgebra.toModalAlgebra B`, dual possibility agrees with `(suff a)ᶜ`. -/
@[simp, grind =] theorem toModalAlgebra_diamond {B : Type*} [SufficiencyAlgebra B] (a : B) :
    @ModalAlgebra.diamond B (toModalAlgebra B) a = (suff a)ᶜ := by
  change (suff aᶜᶜ)ᶜ = (suff a)ᶜ
  rw [compl_compl]

end SufficiencyAlgebra

/-- View any normal `ModalAlgebra B` as a `SufficiencyAlgebra B` via $\mathsf{S} a \coloneqq
\Box a^{\mathrm{c}}$. -/
@[expose, instance_reducible] def ModalAlgebra.toSufficiencyAlgebra (B : Type*) [ModalAlgebra B] :
    SufficiencyAlgebra B where
  suff a := ModalAlgebra.box aᶜ
  suff_bot := by simp
  suff_sup a b := by simp [compl_sup]

/-- Unfolding `SufficiencyAlgebra.suff` on `ModalAlgebra.toSufficiencyAlgebra B`. -/
@[simp, grind =] lemma ModalAlgebra.toSufficiencyAlgebra_suff {B : Type*} [ModalAlgebra B]
    (a : B) : @SufficiencyAlgebra.suff B (toSufficiencyAlgebra B) a = box aᶜ := rfl

/-- Converting a `SufficiencyAlgebra` to a `ModalAlgebra` and back recovers the original
instance. -/
@[simp] theorem SufficiencyAlgebra.toSufficiencyAlgebra_toModalAlgebra (B : Type*)
    [s : SufficiencyAlgebra B] :
    @ModalAlgebra.toSufficiencyAlgebra B (toModalAlgebra B) = s := by
  ext a
  · rfl
  · change suff aᶜᶜ = suff a
    rw [compl_compl]

/-- Converting a `ModalAlgebra` to a `SufficiencyAlgebra` and back recovers the original
instance. -/
@[simp] theorem ModalAlgebra.toModalAlgebra_toSufficiencyAlgebra (B : Type*)
    [m : ModalAlgebra B] :
    @SufficiencyAlgebra.toModalAlgebra B (toSufficiencyAlgebra B) = m := by
  cases m with
  | mk box htop hinf =>
    dsimp only [SufficiencyAlgebra.toModalAlgebra, ModalAlgebra.toSufficiencyAlgebra]
    congr 1
    exact funext fun a ↦ by
      change box aᶜᶜ = box a
      rw [compl_compl]

/-! ### Relational sufficiency operator and full complex sufficiency algebra -/

namespace KripkeFrame

section SuffOperators

variable {W : Type*}

/-- Relational sufficiency operator $\mathsf{S}_R(Y) = \{x \in W \mid \forall y \in Y,\, R\,x\,y\}$
associated with a binary relation $R$ on $W$. -/
@[expose] def suffRel (R : W → W → Prop) (Y : Set W) : Set W := {x | ∀ y ∈ Y, R x y}

/-- Definitional unfolding of `KripkeFrame.suffRel`. -/
lemma suffRel_def (R : W → W → Prop) (Y : Set W) :
    suffRel R Y = {x | ∀ y ∈ Y, R x y} := rfl

/-- Membership characterization for `KripkeFrame.suffRel R Y`. -/
@[simp, grind =] lemma mem_suffRel_iff {R : W → W → Prop} {Y : Set W} {x : W} :
    x ∈ suffRel R Y ↔ ∀ y ∈ Y, R x y := Iff.rfl

/-- Relational sufficiency sends the empty set to `Set.univ`. -/
@[simp, grind =] lemma suffRel_empty (R : W → W → Prop) : suffRel R ∅ = Set.univ := by
  ext x; simp

/-- Relational sufficiency sends binary unions to binary intersections. -/
@[simp, grind =] lemma suffRel_union (R : W → W → Prop) (X Y : Set W) :
    suffRel R (X ∪ Y) = suffRel R X ∩ suffRel R Y := by
  ext x; simp [or_imp, forall_and]

/-- Relational sufficiency sends arbitrary indexed unions to indexed intersections. -/
@[simp, grind =] lemma suffRel_iUnion {ι : Sort*} (R : W → W → Prop) (f : ι → Set W) :
    suffRel R (⋃ i, f i) = ⋂ i, suffRel R (f i) := by
  ext x
  simp only [mem_suffRel_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i y hy ↦ h y i hy, fun h y i hy ↦ h i y hy⟩

/-- `KripkeFrame.suffRel R` is antitone with respect to set inclusion. -/
theorem suffRel_antitone {R : W → W → Prop} : Antitone (suffRel R) :=
  fun _ _ hXY _ hx y hy ↦ hx y (hXY hy)

/-- Congruence antitonicity lemma for `KripkeFrame.suffRel`. -/
@[gcongr] lemma suffRel_subset_suffRel {R : W → W → Prop} {X Y : Set W} (h : X ⊆ Y) :
    suffRel R Y ⊆ suffRel R X := suffRel_antitone h

/-- Relational sufficiency expressed via necessity of the complementary relation:
$\mathsf{S}_R(Y) = \Box_{\neg R}(Y^{\mathrm{c}})$. -/
theorem suffRel_eq_boxRel_compl (R : W → W → Prop) (Y : Set W) :
    suffRel R Y = boxRel (fun x y ↦ ¬ R x y) Yᶜ := by
  ext x
  simp only [mem_suffRel_iff, mem_boxRel_iff, Set.mem_compl_iff]
  exact ⟨fun h y hy hR ↦ hy (h y hR), fun h y hy ↦ Classical.not_not.mp fun hR ↦ h y hR hy⟩

/-- Complement of `suffRel R Y` expressed via possibility of the complementary relation:
$(\mathsf{S}_R(Y))^{\mathrm{c}} = \Diamond_{\neg R}(Y)$. -/
theorem compl_suffRel (R : W → W → Prop) (Y : Set W) :
    (suffRel R Y)ᶜ = diamondRel (fun x y ↦ ¬ R x y) Y := by
  rw [suffRel_eq_boxRel_compl, compl_boxRel, compl_compl]

end SuffOperators

/-! ### Full complex sufficiency algebra of a Kripke frame -/

/-- The full complex sufficiency algebra $(\mathcal{P}(W), \mathsf{S}_R)$ of a Kripke frame
$(W, R)$, defined as a type synonym of `Set W` carrying the Boolean algebra of subsets and
sufficiency operator `suffRel R`. -/
@[expose] def SuffComplexAlgebra {W : Type*} : (W → W → Prop) → Type _ := fun _ ↦ Set W

namespace SuffComplexAlgebra

variable {W : Type*}

/-- Canonical equivalence identifying `Set W` with `SuffComplexAlgebra R`. -/
@[expose] def ofSet {R : W → W → Prop} : Set W ≃ SuffComplexAlgebra R := Equiv.refl (Set W)

/-- Power-set `BooleanAlgebra` structure on `SuffComplexAlgebra R`. -/
instance instBooleanAlgebra (R : W → W → Prop) : BooleanAlgebra (SuffComplexAlgebra R) :=
  inferInstanceAs (BooleanAlgebra (Set W))

/-- World membership on `SuffComplexAlgebra R` inherited from `Set W`. -/
instance instMembership (R : W → W → Prop) : Membership W (SuffComplexAlgebra R) :=
  inferInstanceAs (Membership W (Set W))

/-- `SuffComplexAlgebra R` is nontrivial whenever the set of worlds `W` is nonempty. -/
instance instNontrivial [Nonempty W] (R : W → W → Prop) : Nontrivial (SuffComplexAlgebra R) :=
  inferInstanceAs (Nontrivial (Set W))

/-- Sufficiency algebra structure on `SuffComplexAlgebra R` with $\mathsf{S} = \mathsf{S}_R$. -/
instance instSufficiencyAlgebra (R : W → W → Prop) : SufficiencyAlgebra (SuffComplexAlgebra R) where
  suff Y := ofSet (suffRel R (ofSet.symm Y))
  suff_bot := suffRel_empty R
  suff_sup X Y := suffRel_union R X Y

section API

variable {R : W → W → Prop}

/-- Two elements of `SuffComplexAlgebra R` coincide iff they contain the same worlds. -/
@[ext] theorem ext {X Y : SuffComplexAlgebra R} (h : ∀ w, w ∈ X ↔ w ∈ Y) : X = Y := Set.ext h

/-- Membership in `ofSet X` coincides with membership in `X`. -/
@[simp, grind =] lemma mem_ofSet_iff {X : Set W} {w : W} : w ∈ ofSet (R := R) X ↔ w ∈ X := Iff.rfl

/-- Membership in `ofSet.symm X` coincides with membership in `X`. -/
@[simp, grind =] lemma mem_ofSet_symm_iff {X : SuffComplexAlgebra R} {w : W} :
    w ∈ ofSet.symm X ↔ w ∈ X := Iff.rfl

/-- Every world belongs to the top element of `SuffComplexAlgebra R`. -/
@[simp] lemma mem_top_iff {w : W} : w ∈ (⊤ : SuffComplexAlgebra R) ↔ True := Iff.rfl

/-- No world belongs to the bottom element of `SuffComplexAlgebra R`. -/
@[simp] lemma mem_bot_iff {w : W} : w ∈ (⊥ : SuffComplexAlgebra R) ↔ False := Iff.rfl

/-- Membership in a complement in `SuffComplexAlgebra R` is non-membership. -/
@[simp, grind =] lemma mem_compl_iff {X : SuffComplexAlgebra R} {w : W} : w ∈ Xᶜ ↔ w ∉ X := Iff.rfl

/-- Membership in a binary join in `SuffComplexAlgebra R` is disjunction of memberships. -/
@[simp, grind =] lemma mem_sup_iff {X Y : SuffComplexAlgebra R} {w : W} :
    w ∈ X ⊔ Y ↔ w ∈ X ∨ w ∈ Y := Iff.rfl

/-- Membership in a binary meet in `SuffComplexAlgebra R` is conjunction of memberships. -/
@[simp, grind =] lemma mem_inf_iff {X Y : SuffComplexAlgebra R} {w : W} :
    w ∈ X ⊓ Y ↔ w ∈ X ∧ w ∈ Y := Iff.rfl

/-- Membership in a Heyting implication in `SuffComplexAlgebra R` is material implication. -/
@[simp, grind =] lemma mem_himp_iff {X Y : SuffComplexAlgebra R} {w : W} :
    w ∈ X ⇨ Y ↔ (w ∈ X → w ∈ Y) := Set.mem_himp_iff

/-- Membership in a set difference in `SuffComplexAlgebra R`. -/
@[simp, grind =] lemma mem_sdiff_iff {X Y : SuffComplexAlgebra R} {w : W} :
    w ∈ X \ Y ↔ w ∈ X ∧ w ∉ Y := Iff.rfl

/-- Order characterization on `SuffComplexAlgebra R` as pointwise membership inclusion. -/
lemma le_iff_subset {X Y : SuffComplexAlgebra R} : X ≤ Y ↔ ∀ w, w ∈ X → w ∈ Y := Iff.rfl

/-- `ofSet` sends `Set.univ` to `⊤`. -/
@[simp, grind =] lemma ofSet_top : ofSet (R := R) Set.univ = ⊤ := rfl

/-- `ofSet` sends `∅` to `⊥`. -/
@[simp, grind =] lemma ofSet_bot : ofSet (R := R) ∅ = ⊥ := rfl

/-- `ofSet` commutes with complementation. -/
@[simp, grind =] lemma ofSet_compl (X : Set W) : ofSet (R := R) Xᶜ = (ofSet X)ᶜ := rfl

/-- `ofSet` maps set union to lattice join. -/
@[simp, grind =] lemma ofSet_union (X Y : Set W) :
    ofSet (R := R) (X ∪ Y) = ofSet X ⊔ ofSet Y := rfl

/-- `ofSet` maps set intersection to lattice meet. -/
@[simp, grind =] lemma ofSet_inter (X Y : Set W) :
    ofSet (R := R) (X ∩ Y) = ofSet X ⊓ ofSet Y := rfl

/-- `ofSet` preserves and reflects the inclusion order. -/
@[simp, grind =] lemma ofSet_le_ofSet {X Y : Set W} : ofSet (R := R) X ≤ ofSet Y ↔ X ⊆ Y := Iff.rfl

/-- `ofSet.symm` sends `⊤` to `Set.univ`. -/
@[simp] lemma ofSet_symm_top : ofSet.symm (⊤ : SuffComplexAlgebra R) = Set.univ := rfl

/-- `ofSet.symm` sends `⊥` to `∅`. -/
@[simp] lemma ofSet_symm_bot : ofSet.symm (⊥ : SuffComplexAlgebra R) = ∅ := rfl

/-- `ofSet.symm` commutes with complementation. -/
@[simp, grind =] lemma ofSet_symm_compl (X : SuffComplexAlgebra R) :
    ofSet.symm Xᶜ = (ofSet.symm X)ᶜ := rfl

/-- `ofSet.symm` maps lattice join to set union. -/
@[simp, grind =] lemma ofSet_symm_sup (X Y : SuffComplexAlgebra R) :
    ofSet.symm (X ⊔ Y) = ofSet.symm X ∪ ofSet.symm Y := rfl

/-- `ofSet.symm` maps lattice meet to set intersection. -/
@[simp, grind =] lemma ofSet_symm_inf (X Y : SuffComplexAlgebra R) :
    ofSet.symm (X ⊓ Y) = ofSet.symm X ∩ ofSet.symm Y := rfl

/-- `ofSet.symm` preserves and reflects the inclusion order. -/
@[simp, grind =] lemma ofSet_symm_le_ofSet_symm {X Y : SuffComplexAlgebra R} :
    ofSet.symm X ⊆ ofSet.symm Y ↔ X ≤ Y := Iff.rfl

/-- Sufficiency on `SuffComplexAlgebra R` acts on sets as `suffRel R`. -/
@[simp, grind =] lemma suff_ofSet (Y : Set W) :
    SufficiencyAlgebra.suff (ofSet (R := R) Y) = ofSet (suffRel R Y) := rfl

/-- Applying `ofSet.symm` to `SufficiencyAlgebra.suff Y` yields `suffRel R (ofSet.symm Y)`. -/
@[simp, grind =] lemma ofSet_symm_suff (Y : SuffComplexAlgebra R) :
    ofSet.symm (SufficiencyAlgebra.suff Y) = suffRel R (ofSet.symm Y) := rfl

/-- Membership characterization for `SufficiencyAlgebra.suff` in `SuffComplexAlgebra R`. -/
@[simp, grind =] lemma mem_suff_iff {Y : SuffComplexAlgebra R} {w : W} :
    w ∈ SufficiencyAlgebra.suff Y ↔ ∀ v ∈ Y, R w v := Iff.rfl

end API

end SuffComplexAlgebra

end KripkeFrame

/-! ### Canonical sufficiency frame and discrete duality -/

namespace SufficiencyAlgebra

section Representation

variable {B : Type*} [SufficiencyAlgebra B]

/-- Canonical sufficiency relation on `ModalAlgebra.PrimeFilter B`: `ultrafilterSuffRel F G` holds
iff there exists `a ∈ G.1` such that `suff a ∈ F.1`. -/
@[expose] def ultrafilterSuffRel (F G : ModalAlgebra.PrimeFilter B) : Prop :=
  ∃ a ∈ G.1, suff a ∈ F.1

/-- Definitional unfolding of `SufficiencyAlgebra.ultrafilterSuffRel`. -/
lemma ultrafilterSuffRel_def (F G : ModalAlgebra.PrimeFilter B) :
    ultrafilterSuffRel F G = ∃ a ∈ G.1, suff a ∈ F.1 := rfl

/-- Characterization of the canonical sufficiency relation `ultrafilterSuffRel F G`. -/
@[simp, grind =] lemma ultrafilterSuffRel_iff {F G : ModalAlgebra.PrimeFilter B} :
    ultrafilterSuffRel F G ↔ ∃ a ∈ G.1, suff a ∈ F.1 := Iff.rfl

/-- Fundamental ultrafilter characterization of `suff b ∈ F.1`: `suff b ∈ F.1` holds iff every
prime filter `G` containing `b` satisfies `ultrafilterSuffRel F G`. -/
theorem suff_mem_iff_forall_ultrafilterSuffRel {F : ModalAlgebra.PrimeFilter B} {b : B} :
    suff b ∈ F.1 ↔ ∀ G : ModalAlgebra.PrimeFilter B, b ∈ G.1 → ultrafilterSuffRel F G := by
  refine ⟨fun hb F' hbF' ↦ ⟨b, hbF', hb⟩, fun h ↦ ?_⟩
  by_contra hbF
  have hbox : @ModalAlgebra.box B (toModalAlgebra B) bᶜ ∉ F.1 := by
    change suff bᶜᶜ ∉ F.1
    rwa [compl_compl]
  obtain ⟨G, hFG, hbcG⟩ :=
    @ModalAlgebra.exists_ultrafilterRel_notMem_of_box_notMem B (toModalAlgebra B) F bᶜ hbox
  have hbG : b ∈ G.1 :=
    Classical.byContradiction fun hb ↦ hbcG (Order.PFilter.compl_mem_iff_notMem.mpr hb)
  obtain ⟨a, haG, hsaF⟩ := h G hbG
  have hacG : aᶜ ∈ G.1 := by
    refine hFG aᶜ ?_
    change suff aᶜᶜ ∈ F.1
    rwa [compl_compl]
  exact Order.PFilter.compl_mem_iff_notMem.mp hacG haG

variable (B) in
/-- The Stone sufficiency homomorphism $\eta_B : B \to \mathcal{P}(\mathrm{Ult}(B))$ sending
$b \mapsto \{F \in \mathrm{Ult}(B) \mid b \in F\}$ into the full complex sufficiency algebra of
`(ModalAlgebra.PrimeFilter B, ultrafilterSuffRel)`. -/
@[expose] def stoneSufficiencyHom :
    SufficiencyHom B (KripkeFrame.SuffComplexAlgebra (ultrafilterSuffRel (B := B))) where
  toFun b := KripkeFrame.SuffComplexAlgebra.ofSet {F : ModalAlgebra.PrimeFilter B | b ∈ F.1}
  map_sup' a b := by ext F; simp
  map_inf' a b := by ext F; simp
  map_top' := by ext F; simp
  map_bot' := by ext F; simp
  map_suff' b := by
    ext F
    exact suff_mem_iff_forall_ultrafilterSuffRel

/-- Explicit evaluation of `SufficiencyAlgebra.stoneSufficiencyHom`. -/
lemma stoneSufficiencyHom_apply (b : B) :
    stoneSufficiencyHom B b =
      KripkeFrame.SuffComplexAlgebra.ofSet {F : ModalAlgebra.PrimeFilter B | b ∈ F.1} := rfl

/-- Underlying set of prime filters for `stoneSufficiencyHom B b`. -/
@[simp, grind =] lemma ofSet_symm_stoneSufficiencyHom (b : B) :
    KripkeFrame.SuffComplexAlgebra.ofSet.symm (stoneSufficiencyHom B b) =
      {F : ModalAlgebra.PrimeFilter B | b ∈ F.1} := rfl

/-- Membership characterization for `SufficiencyAlgebra.stoneSufficiencyHom B b`. -/
@[simp, grind =] lemma mem_stoneSufficiencyHom_iff {b : B} {F : ModalAlgebra.PrimeFilter B} :
    F ∈ stoneSufficiencyHom B b ↔ b ∈ F.1 := Iff.rfl

/-- `SufficiencyAlgebra.stoneSufficiencyHom B` reflects and preserves the partial order. -/
@[simp, grind =] theorem stoneSufficiencyHom_le_iff {a b : B} :
    stoneSufficiencyHom B a ≤ stoneSufficiencyHom B b ↔ a ≤ b := by
  refine ⟨fun hab ↦ ?_, fun hab F haF ↦ F.1.mem_of_le hab haF⟩
  by_contra hnot
  obtain ⟨F₀, hF₀, haF, hbF⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hbF (@hab ⟨F₀, hF₀⟩ haF)

/-- Discrete Stone representation for sufficiency algebras: `stoneSufficiencyHom B` is injective
for every sufficiency algebra `B`. -/
theorem stoneSufficiencyHom_injective : Function.Injective (stoneSufficiencyHom B) :=
  fun _ _ h ↦ le_antisymm (stoneSufficiencyHom_le_iff.mp h.le) (stoneSufficiencyHom_le_iff.mp h.ge)

/-- `SufficiencyAlgebra.stoneSufficiencyHom B` maps `suff b` to
`KripkeFrame.suffRel ultrafilterSuffRel` of the Stone image of `b`. -/
theorem stoneSufficiencyHom_suff (b : B) :
    stoneSufficiencyHom B (suff b) =
      KripkeFrame.SuffComplexAlgebra.ofSet
        (KripkeFrame.suffRel ultrafilterSuffRel {F : ModalAlgebra.PrimeFilter B | b ∈ F.1}) := by
  rw [map_suff, stoneSufficiencyHom_apply, KripkeFrame.SuffComplexAlgebra.suff_ofSet]

end Representation

end SufficiencyAlgebra

namespace KripkeFrame

/-- The principal ultrafilter of a world `x : W` in `SuffComplexAlgebra R`. -/
@[expose] def SuffComplexAlgebra.principalPrimeFilter {W : Type*} {R : W → W → Prop} (x : W) :
    ModalAlgebra.PrimeFilter (SuffComplexAlgebra R) :=
  ⟨Order.PFilter.principal (SuffComplexAlgebra.ofSet (R := R) {x}),
    { compl_ideal :=
        { IsLowerSet := fun {Y Z} hZY hY hZ ↦
            hY (Order.PFilter.mem_principal.mpr ((Order.PFilter.mem_principal.mp hZ).trans hZY))
          Nonempty := ⟨⊥, fun h ↦ by
            have hx : x ∈ (⊥ : SuffComplexAlgebra R) :=
              Set.singleton_subset_iff.mp (Order.PFilter.mem_principal.mp h)
            exact hx⟩
          Directed := fun Y hY Z hZ ↦ ⟨Y ⊔ Z, fun hYZ ↦ by
            have hx : x ∈ Y ∨ x ∈ Z :=
              Set.singleton_subset_iff.mp (Order.PFilter.mem_principal.mp hYZ)
            exact hx.elim
              (fun hxY ↦ hY (Order.PFilter.mem_principal.mpr
                (Set.singleton_subset_iff.mpr hxY)))
              (fun hxZ ↦ hZ (Order.PFilter.mem_principal.mpr
                (Set.singleton_subset_iff.mpr hxZ))),
            le_sup_left, le_sup_right⟩ } }⟩

/-- Membership characterization for `SuffComplexAlgebra.principalPrimeFilter x`. -/
@[simp, grind =] lemma SuffComplexAlgebra.mem_principalPrimeFilter_iff {W : Type*}
    {R : W → W → Prop} {x : W} {Y : SuffComplexAlgebra R} :
    Y ∈ (principalPrimeFilter (R := R) x).1 ↔ x ∈ Y :=
  Order.PFilter.mem_principal.trans Set.singleton_subset_iff

/-- The assignment `x ↦ SuffComplexAlgebra.principalPrimeFilter x` is injective. -/
theorem SuffComplexAlgebra.principalPrimeFilter_injective {W : Type*} (R : W → W → Prop) :
    Function.Injective (principalPrimeFilter (R := R)) := by
  intro x y hxy
  have hy : ofSet (R := R) {y} ∈ (principalPrimeFilter (R := R) x).1 := by
    rw [hxy, mem_principalPrimeFilter_iff]
    rfl
  exact mem_principalPrimeFilter_iff.mp hy

/-- Frame embedding of `(W, R)` into `(PrimeFilter (SuffComplexAlgebra R), ultrafilterSuffRel)`:
two principal ultrafilters are `ultrafilterSuffRel`-related iff `R x y` holds. -/
theorem principalPrimeFilter_ultrafilterSuffRel_iff {W : Type*} {R : W → W → Prop} (x y : W) :
    SufficiencyAlgebra.ultrafilterSuffRel
        (SuffComplexAlgebra.principalPrimeFilter (R := R) x)
        (SuffComplexAlgebra.principalPrimeFilter (R := R) y) ↔ R x y := by
  refine ⟨fun ⟨Y, hyY, hxY⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · exact SuffComplexAlgebra.mem_principalPrimeFilter_iff.mp hxY y
      (SuffComplexAlgebra.mem_principalPrimeFilter_iff.mp hyY)
  · refine ⟨SuffComplexAlgebra.ofSet {y}, ?_, ?_⟩
    · exact SuffComplexAlgebra.mem_principalPrimeFilter_iff.mpr rfl
    · rw [SuffComplexAlgebra.mem_principalPrimeFilter_iff, SuffComplexAlgebra.suff_ofSet,
        SuffComplexAlgebra.mem_ofSet_iff, mem_suffRel_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      rwa [hz]

end KripkeFrame

/-! ### Co-transitivity, diversity relations, diversity algebras, and discrete duality -/

/-- A binary relation $R$ on $W$ is *co-transitive* if $R\,x\,y$ implies $R\,x\,z \lor R\,z\,y$
for every $z \in W$. -/
@[expose] def IsCotransitive {W : Type*} (R : W → W → Prop) : Prop :=
  ∀ x y z : W, R x y → R x z ∨ R z y

/-- Definitional unfolding of `IsCotransitive`. -/
lemma isCotransitive_def {W : Type*} (R : W → W → Prop) :
    IsCotransitive R = ∀ x y z : W, R x y → R x z ∨ R z y := rfl

/-- A relation $R$ is co-transitive iff its negation $\neg R$ is transitive. -/
theorem isCotransitive_iff_isTrans_compl {W : Type*} (R : W → W → Prop) :
    IsCotransitive R ↔ IsTrans W (fun x y ↦ ¬ R x y) := by
  refine ⟨fun h ↦ ⟨fun x y z hxy hyz hxz ↦ (h x z y hxz).elim hxy hyz⟩, fun h x y z hxy ↦ ?_⟩
  by_cases hxz : R x z
  · exact Or.inl hxz
  · by_cases hzy : R z y
    · exact Or.inr hzy
    · exact False.elim (h.trans x z y hxz hzy hxy)

/-- A *diversity relation* on $W$ is an irreflexive, symmetric, and co-transitive binary relation
(equivalently, the complement of an equivalence relation on $W$). -/
structure IsDiversityRel {W : Type*} (R : W → W → Prop) : Prop where
  /-- Diversity is irreflexive: $\neg R\,x\,x$. -/
  irrefl : ∀ x : W, ¬ R x x
  /-- Diversity is symmetric: $R\,x\,y \to R\,y\,x$. -/
  symm : ∀ ⦃x y : W⦄, R x y → R y x
  /-- Diversity is co-transitive: $R\,x\,y \to R\,x\,z \lor R\,z\,y$. -/
  cotrans : IsCotransitive R

/-- A binary relation $R$ on $W$ is a diversity relation iff its negation $\neg R$ is an
equivalence relation on $W$. -/
theorem isDiversityRel_iff_equivalence_compl {W : Type*} (R : W → W → Prop) :
    IsDiversityRel R ↔ Equivalence (fun x y ↦ ¬ R x y) := by
  refine ⟨fun h ↦ ⟨h.irrefl, fun hxy hyx ↦ hxy (h.symm hyx),
      fun hxy hyz ↦ ((isCotransitive_iff_isTrans_compl R).mp h.cotrans).trans _ _ _ hxy hyz⟩,
    fun heq ↦ ⟨heq.refl, fun _ _ hxy ↦ Classical.byContradiction fun hyx ↦ heq.symm hyx hxy,
      (isCotransitive_iff_isTrans_compl R).mpr ⟨fun _ _ _ hxy hyz ↦ heq.trans hxy hyz⟩⟩⟩

/-- The negation of any equivalence relation is a diversity relation. -/
theorem isDiversityRel_compl_equivalence {W : Type*} {E : W → W → Prop} (hE : Equivalence E) :
    IsDiversityRel (fun x y ↦ ¬ E x y) := by
  refine ⟨fun x h ↦ h (hE.refl x), fun _ _ hxy hyE ↦ hxy (hE.symm hyE), fun x y z hxy ↦ ?_⟩
  by_cases hxz : ¬ E x z
  · exact Or.inl hxz
  · by_cases hzy : ¬ E z y
    · exact Or.inr hzy
    · exact False.elim (hxy (hE.trans (Classical.not_not.mp hxz) (Classical.not_not.mp hzy)))

/-- A *diversity algebra* is a sufficiency algebra satisfying the three diversity axioms
$\mathsf{S} a \le a^{\mathrm{c}}$ (irreflexivity), $a \le \mathsf{S}\mathsf{S} a$ (symmetry),
and $\mathsf{S} a \le \mathsf{S}(\mathsf{S} a)^{\mathrm{c}}$ (co-transitivity). -/
class DiversityAlgebra (B : Type*) extends SufficiencyAlgebra B where
  /-- Algebraic irreflexivity axiom: $\mathsf{S} a \le a^{\mathrm{c}}$. -/
  suff_le_compl (a : B) : SufficiencyAlgebra.suff a ≤ aᶜ
  /-- Algebraic symmetry axiom: $a \le \mathsf{S}(\mathsf{S} a)$. -/
  le_suff_suff (a : B) : a ≤ SufficiencyAlgebra.suff (SufficiencyAlgebra.suff a)
  /-- Algebraic co-transitivity axiom: $\mathsf{S} a \le \mathsf{S}(\mathsf{S} a)^{\mathrm{c}}$. -/
  suff_le_suff_compl (a : B) :
    SufficiencyAlgebra.suff a ≤ SufficiencyAlgebra.suff (SufficiencyAlgebra.suff a)ᶜ

namespace KripkeFrame

section DiversityCorrespondence

variable {W : Type*} {R : W → W → Prop}

/-- A relation $R$ on $W$ is irreflexive iff $\mathsf{S}_R(Y) \subseteq Y^{\mathrm{c}}$ for all
$Y \subseteq W$. -/
theorem irrefl_iff_forall_suffRel_subset_compl :
    (∀ x : W, ¬ R x x) ↔ ∀ Y : Set W, suffRel R Y ⊆ Yᶜ := by
  refine ⟨fun hirr Y x hx hxY ↦ hirr x (hx x hxY), fun h x hxx ↦ ?_⟩
  exact h {x} (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; rwa [hy]) rfl

/-- A relation $R$ on $W$ is symmetric iff $Y \subseteq \mathsf{S}_R(\mathsf{S}_R(Y))$ for all
$Y \subseteq W$. -/
theorem symm_iff_forall_subset_suffRel_suffRel :
    (∀ x y : W, R x y → R y x) ↔ ∀ Y : Set W, Y ⊆ suffRel R (suffRel R Y) := by
  refine ⟨fun hsymm Y x hx z hz ↦ hsymm z x (hz x hx), fun h x y hxy ↦ ?_⟩
  refine h {y} rfl x ?_
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  rwa [hz]

/-- A relation $R$ on $W$ is co-transitive iff
$\mathsf{S}_R(Y) \subseteq \mathsf{S}_R((\mathsf{S}_R(Y))^{\mathrm{c}})$ for all
$Y \subseteq W$. -/
theorem isCotransitive_iff_forall_suffRel_subset_suffRel_compl :
    IsCotransitive R ↔ ∀ Y : Set W, suffRel R Y ⊆ suffRel R (suffRel R Y)ᶜ := by
  refine ⟨fun hco Y x hx z hz ↦ ?_, fun h x y z hxy ↦ ?_⟩
  · rw [Set.mem_compl_iff, mem_suffRel_iff] at hz
    push Not at hz
    obtain ⟨y, hyY, hzy⟩ := hz
    exact (hco x y z (hx y hyY)).resolve_right hzy
  · by_cases hzy : R z y
    · exact Or.inr hzy
    · refine Or.inl (h {y} (fun w hw ↦ by rw [Set.mem_singleton_iff] at hw; rwa [hw]) z ?_)
      rw [Set.mem_compl_iff, mem_suffRel_iff]
      intro hz
      exact hzy (hz y rfl)

/-- Full complex algebra `SuffComplexAlgebra R` of a diversity frame `(W, R)` is a
`DiversityAlgebra`. -/
@[expose, instance_reducible] def SuffComplexAlgebra.instDiversityAlgebra (R : W → W → Prop)
    (hR : IsDiversityRel R) : DiversityAlgebra (SuffComplexAlgebra R) where
  toSufficiencyAlgebra := SuffComplexAlgebra.instSufficiencyAlgebra R
  suff_le_compl Y := irrefl_iff_forall_suffRel_subset_compl.mp hR.irrefl Y
  le_suff_suff Y := symm_iff_forall_subset_suffRel_suffRel.mp (fun _ _ h ↦ hR.symm h) Y
  suff_le_suff_compl Y :=
    isCotransitive_iff_forall_suffRel_subset_suffRel_compl.mp hR.cotrans Y

end DiversityCorrespondence

end KripkeFrame

namespace DiversityAlgebra

/-- Canonical ultrafilter persistence for diversity algebras: for any `DiversityAlgebra B`,
`SufficiencyAlgebra.ultrafilterSuffRel` is a diversity relation on `ModalAlgebra.PrimeFilter B`. -/
theorem isDiversityRel_ultrafilterSuffRel (B : Type*) [DiversityAlgebra B] :
    IsDiversityRel (SufficiencyAlgebra.ultrafilterSuffRel (B := B)) where
  irrefl F hFF := by
    obtain ⟨a, haF, hsaF⟩ := hFF
    have hacF : aᶜ ∈ F.1 := F.1.mem_of_le (suff_le_compl a) hsaF
    exact Order.PFilter.compl_mem_iff_notMem.mp hacF haF
  symm {F G} hFG := by
    obtain ⟨a, haG, hsaF⟩ := hFG
    exact ⟨SufficiencyAlgebra.suff a, hsaF, G.1.mem_of_le (le_suff_suff a) haG⟩
  cotrans F G H hFG := by
    obtain ⟨a, haG, hsaF⟩ := hFG
    rcases Order.PFilter.mem_or_compl_mem H.1 (SufficiencyAlgebra.suff a) with hsaH | hsacH
    · exact Or.inr ⟨a, haG, hsaH⟩
    · exact Or.inl ⟨(SufficiencyAlgebra.suff a)ᶜ, hsacH,
        F.1.mem_of_le (suff_le_suff_compl a) hsaF⟩

/-- Discrete Stone representation for diversity algebras: `SufficiencyAlgebra.stoneSufficiencyHom B`
is an injective sufficiency homomorphism into the full complex diversity algebra of the canonical
diversity frame `(ModalAlgebra.PrimeFilter B, ultrafilterSuffRel)`. -/
theorem stoneSufficiencyHom_injective (B : Type*) [DiversityAlgebra B] :
    Function.Injective (SufficiencyAlgebra.stoneSufficiencyHom B) :=
  SufficiencyAlgebra.stoneSufficiencyHom_injective

end DiversityAlgebra

/-- Canonical embedding of a diversity frame `(W, R)` into the ultrafilter diversity frame of its
full complex diversity algebra. -/
theorem KripkeFrame.principalPrimeFilter_diversity_embedding {W : Type*} (R : W → W → Prop)
    (hR : IsDiversityRel R) :
    IsDiversityRel
        (SufficiencyAlgebra.ultrafilterSuffRel (B := SuffComplexAlgebra R)) ∧
      Function.Injective (SuffComplexAlgebra.principalPrimeFilter (R := R)) ∧
      ∀ x y : W,
        SufficiencyAlgebra.ultrafilterSuffRel
          (SuffComplexAlgebra.principalPrimeFilter (R := R) x)
          (SuffComplexAlgebra.principalPrimeFilter (R := R) y) ↔ R x y := by
  have hDiv : IsDiversityRel
      (@SufficiencyAlgebra.ultrafilterSuffRel (SuffComplexAlgebra R)
        (SuffComplexAlgebra.instDiversityAlgebra R hR).toSufficiencyAlgebra) :=
    @DiversityAlgebra.isDiversityRel_ultrafilterSuffRel (SuffComplexAlgebra R)
      (SuffComplexAlgebra.instDiversityAlgebra R hR)
  exact ⟨hDiv, SuffComplexAlgebra.principalPrimeFilter_injective R,
    principalPrimeFilter_ultrafilterSuffRel_iff⟩

/-! ### Nontrivial finite witness on `Fin 2` -/

/-- Inequality `(· ≠ ·)` on `Fin 2` is a diversity relation. -/
theorem KripkeFrame.isDiversityRel_ne_fin2 :
    IsDiversityRel ((· ≠ ·) : Fin 2 → Fin 2 → Prop) :=
  isDiversityRel_compl_equivalence eq_equivalence

/-- Full complex diversity algebra on `(Fin 2, (· ≠ ·))`. -/
@[expose, instance_reducible] def DiversityAlgebra.instDiversityAlgebraFin2 :
    DiversityAlgebra (KripkeFrame.SuffComplexAlgebra ((· ≠ ·) : Fin 2 → Fin 2 → Prop)) :=
  KripkeFrame.SuffComplexAlgebra.instDiversityAlgebra _ KripkeFrame.isDiversityRel_ne_fin2

/-- Nontrivial diversity algebra witness whose sufficiency operator is neither identity nor
constant top. -/
theorem DiversityAlgebra.exists_nontrivial :
    ∃ (B : Type) (_ : DiversityAlgebra B) (_ : Nontrivial B),
      ∃ a : B, SufficiencyAlgebra.suff a ≠ a ∧ SufficiencyAlgebra.suff a ≠ ⊤ := by
  let a : KripkeFrame.SuffComplexAlgebra ((· ≠ ·) : Fin 2 → Fin 2 → Prop) :=
    KripkeFrame.SuffComplexAlgebra.ofSet {⟨0, by decide⟩}
  refine ⟨KripkeFrame.SuffComplexAlgebra ((· ≠ ·) : Fin 2 → Fin 2 → Prop),
    DiversityAlgebra.instDiversityAlgebraFin2, inferInstance, a, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : (⟨0, by decide⟩ : Fin 2) ∈ SufficiencyAlgebra.suff a := by
      rw [h]
      rfl
    exact hmem ⟨0, by decide⟩ rfl rfl
  · have hmem : (⟨0, by decide⟩ : Fin 2) ∈ SufficiencyAlgebra.suff a := by
      rw [h]
      exact trivial
    exact hmem ⟨0, by decide⟩ rfl rfl

/-- Nontrivial sufficiency algebra witness whose sufficiency operator is neither identity nor
constant top. -/
theorem SufficiencyAlgebra.exists_nontrivial :
    ∃ (B : Type) (_ : SufficiencyAlgebra B) (_ : Nontrivial B),
      ∃ a : B, suff a ≠ a ∧ suff a ≠ ⊤ := by
  obtain ⟨B, hDiv, hNon, a, ha⟩ := DiversityAlgebra.exists_nontrivial
  exact ⟨B, hDiv.toSufficiencyAlgebra, hNon, a, ha⟩
