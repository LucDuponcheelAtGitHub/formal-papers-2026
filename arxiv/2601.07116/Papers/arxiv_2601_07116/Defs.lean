module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zidong Gao, Miaomiao Ren, Mengya Yue, "The
   Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of Semiring Varieties Has the Cardinality of
   the Continuum", arXiv:2601.07116, https://arxiv.org/abs/2601.07116. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.Algebra.Semiring.TwoElementIdempotent
public import PaperLib.ModelTheory.UniversalAlgebra.TermEquivalence
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Core Algebraic Structures, Words, and Variety Intervals for `arxiv-2601.07116`

Foundational definitions on canonical `PaperLib` and `Mathlib` carriers for formalizing
Zidong Gao, Miaomiao Ren, and Mengya Yue, *The Interval $[\mathsf{V}(S_7),\mathsf{V}(B_2^1)]$ of
Semiring Varieties Has the Cardinality of the Continuum* (`arXiv:2601.07116`, compiled source
`GRY.tex`):

- subvariety lattices `Subvariety L V` and variety intervals `VarietyInterval L W V` over any
  countable algebraic first-order language `L`, together with the `2 ^ ℵ₀` cardinality upper bound;
- the first-order language `semigroupLang` of semigroups and generated semigroup varieties
  `SemigroupVariety`;
- the three-element ai-semiring `S7` (`Table 1`) and six-element Brandt
  ai-semiring `B21` (`Figure 1`), with its matrix representation and embeddings
  `S7 ↪ B21`, `M2 ↪ B21`, and `M2 ↪ S7`;
- minimal words, isoterms, `u`-free words, constant-free zero identities `SatisfiesAiZero`,
  deletion substitutions `deleteVars`, Zimin words `ziminWord`, and the test words `wWord`
  (`\mathbf{w}_n`) and `wWord'` (`\mathbf{w}_n'`).

## Main declarations

- `Subvariety`, `VarietyInterval`, `Subvariety.card_le_continuum`,
  `VarietyInterval.card_le_continuum`.
- `SemigroupFunc`, `semigroupLang`, `semigroupVariety`, `Semigroup.SatisfiesWordEq`,
  `Semigroup.IsIsoterm`.
- `S7`, `B21`, `B21.toMatrix`, `s7EmbB21`, `m2EmbB21`, `m2EmbS7`.
- `IsMinimalWord`, `IsIsoterm`, `isMinimalWord_iff_isIsoterm`, `IsWordFree`,
  `PairwiseWordFree`, `SatisfiesAiZero`, `deleteVars`, `ziminWord`, `wWord`, `wWord'`.

## Source correspondence

- `GRY.tex` (`arXiv:2601.07116`): Section 1 (`sec:intro`,
  `tb24111401`, `fig1`) and Section 2 (Preliminaries), plus Section 3 definitions (`z_n`, `w_n`,
  `w_n'`, `w(L)`, `u_x`).
-/

public section

namespace Papers.arxiv_2601_07116

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)
open Cardinal

/-! ### Subvariety Lattices and Variety Intervals -/

section SubvarietyLatticeDefs

/-- A subvariety of a class `V` of bundled `L`-structures, represented as an equational variety
`carrier ⊆ V`. -/
@[ext]
structure Subvariety (L : Language.{0, 0}) (V : Set (Bundled.{w} L.Structure)) : Type (w + 1) where
  /-- Underlying class of bundled `L`-structures. -/
  carrier : Set (Bundled.{w} L.Structure)
  /-- `carrier` is an equational variety. -/
  isEquationalVariety : IsEquationalVariety carrier
  /-- Containment `carrier ⊆ V`. -/
  subset : carrier ⊆ V

theorem Subvariety.carrier_inj {L : Language.{0, 0}} {V : Set (Bundled.{w} L.Structure)} :
    Function.Injective (Subvariety.carrier (L := L) (V := V)) :=
  fun _ _ h ↦ Subvariety.ext h

/-- Partial order on `Subvariety L V` by class inclusion. -/
instance instPartialOrderSubvariety (L : Language.{0, 0})
    (V : Set (Bundled.{w} L.Structure)) :
    PartialOrder (Subvariety L V) where
  le U₁ U₂ := U₁.carrier ⊆ U₂.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Subvariety.ext (Set.Subset.antisymm h₁ h₂)

@[simp] theorem Subvariety.le_iff {L : Language.{0, 0}} {V : Set (Bundled.{w} L.Structure)}
    {U₁ U₂ : Subvariety L V} : U₁ ≤ U₂ ↔ U₁.carrier ⊆ U₂.carrier := Iff.rfl

/-- Join of two subvarieties inside an equational variety `V`, given by `classHSP (U₁ ∪ U₂)`. -/
@[expose] def Subvariety.join {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) (U₁ U₂ : Subvariety L V) : Subvariety L V where
  carrier := classHSP (U₁.carrier ∪ U₂.carrier)
  isEquationalVariety := isEquationalVariety_classHSP _
  subset := by
    have hcl := isEquationalVariety_iff_closed.mp hV
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.union_subset U₁.subset U₂.subset)

theorem Subvariety.join_def {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (U₁ U₂ : Subvariety L V) :
    (U₁.join hV U₂).carrier = classHSP (U₁.carrier ∪ U₂.carrier) := rfl

/-- Indexed supremum of subvarieties inside an equational variety `V`. -/
@[expose] def Subvariety.sSupFam {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {ι : Type*}
    (U : ι → Subvariety L V) : Subvariety L V where
  carrier := classHSP (⋃ i, (U i).carrier)
  isEquationalVariety := isEquationalVariety_classHSP _
  subset := by
    have hcl := isEquationalVariety_iff_closed.mp hV
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.iUnion_subset fun i ↦ (U i).subset)

theorem Subvariety.sSupFam_carrier {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {ι : Type*}
    (U : ι → Subvariety L V) :
    (Subvariety.sSupFam hV U).carrier = classHSP (⋃ i, (U i).carrier) := rfl

theorem Subvariety.le_sSupFam {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {ι : Type*}
    (U : ι → Subvariety L V) (i : ι) : U i ≤ Subvariety.sSupFam hV U :=
  (Set.subset_iUnion (fun j ↦ (U j).carrier) i).trans (subset_classHSP _)

theorem Subvariety.sSupFam_le {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {ι : Type*}
    {U : ι → Subvariety L V} {W : Subvariety L V} (hW : ∀ i, U i ≤ W) :
    Subvariety.sSupFam hV U ≤ W := by
  have hcl := isEquationalVariety_iff_closed.mp W.isEquationalVariety
  exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.iUnion_subset fun i ↦ hW i)

/-- Meet of two subvarieties inside `V`, given by set intersection `U₁ ∩ U₂`. -/
@[expose] def Subvariety.meet {L : Language.{0, 0}} {V : Set (Bundled.{w} L.Structure)}
    (U₁ U₂ : Subvariety L V) : Subvariety L V where
  carrier := U₁.carrier ∩ U₂.carrier
  isEquationalVariety := by
    refine ⟨finEquationalTheory U₁.carrier ∪ finEquationalTheory U₂.carrier, ?_⟩
    ext B
    simp only [Set.mem_inter_iff, mem_modelsFinEquations_iff, Set.mem_union, or_imp, forall_and]
    rw [← mem_modelsFinEquations_iff, ← mem_modelsFinEquations_iff,
      ← isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U₁.isEquationalVariety,
      ← isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U₂.isEquationalVariety]
  subset := Set.inter_subset_left.trans U₁.subset

@[simp] theorem Subvariety.meet_carrier {L : Language.{0, 0}} {V : Set (Bundled.{w} L.Structure)}
    (U₁ U₂ : Subvariety L V) : (U₁.meet U₂).carrier = U₁.carrier ∩ U₂.carrier := rfl

/-- Order isomorphism between `Subvariety L V` and `PaperLib`'s `FirstOrder.Language.Subvariety V`.
-/
@[expose] def Subvariety.orderIsoPaperLib (L : Language.{0, 0})
    (V : Set (Bundled.{w} L.Structure)) :
    Subvariety L V ≃o FirstOrder.Language.Subvariety V where
  toFun U := ⟨U.carrier, U.isEquationalVariety, U.subset⟩
  invFun U := ⟨U.1, U.2.1, U.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Complete lattice structure on `Subvariety L V` when `V` is an equational variety, with
binary join `Subvariety.join hV` and binary meet `Subvariety.meet`. -/
@[instance_reducible]
def Subvariety.completeLattice {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    CompleteLattice (Subvariety L V) :=
  let _ : InfSet (Subvariety L V) :=
    ⟨fun 𝒮 ↦
      ⟨V ∩ ⋂ U ∈ 𝒮, U.carrier,
        hV.inter (isEquationalVariety_iInter fun U ↦ isEquationalVariety_iInter fun _ ↦
          U.isEquationalVariety),
        Set.inter_subset_left⟩⟩
  { completeLatticeOfInf (Subvariety L V) fun 𝒮 ↦
      ⟨fun U hU _ hx ↦ (Set.mem_iInter₂.mp hx.2) U hU,
       fun W hW _ hx ↦ ⟨W.subset hx, Set.mem_iInter₂.mpr fun U hU ↦ hW hU hx⟩⟩ with
    top := ⟨V, hV, Set.Subset.rfl⟩
    le_top := fun U ↦ U.subset
    bot := ⟨modelsFinEquations Set.univ, isEquationalVariety_modelsFinEquations Set.univ, by
      obtain ⟨E, rfl⟩ := isEquationalVariety_iff.mp hV
      exact modelsFinEquations_anti (Set.subset_univ E)⟩
    bot_le := fun U ↦ by
      obtain ⟨E, hE⟩ := isEquationalVariety_iff.mp U.isEquationalVariety
      change modelsFinEquations Set.univ ⊆ U.carrier
      rw [hE]
      exact modelsFinEquations_anti (Set.subset_univ E)
    sup := Subvariety.join hV
    le_sup_left := fun _ _ ↦ Set.subset_union_left.trans (subset_classHSP _)
    le_sup_right := fun _ _ ↦ Set.subset_union_right.trans (subset_classHSP _)
    sup_le := fun _ _ W h₁ h₂ ↦ by
      have hcl := isEquationalVariety_iff_closed.mp W.isEquationalVariety
      exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.union_subset h₁ h₂)
    inf := Subvariety.meet
    inf_le_left := fun _ _ ↦ Set.inter_subset_left
    inf_le_right := fun _ _ ↦ Set.inter_subset_right
    le_inf := fun _ _ _ ↦ Set.subset_inter }

/-- Upper bound `#(Subvariety L V) ≤ 𝔠` whenever `L` has countably many function symbols. -/
theorem Subvariety.card_le_continuum (L : Language.{0, 0})
    (hF : Countable (Σ l : ℕ, L.Functions l)) (V : Set (Bundled.{w} L.Structure)) :
    #(Subvariety L V) ≤ 𝔠 := by
  have : Countable (Σ l : ℕ, L.Functions l) := hF
  have hinj : Function.Injective (fun U : Subvariety L V ↦ finEquationalTheory U.carrier) := by
    intro U₁ U₂ h
    have h' : finEquationalTheory U₁.carrier = finEquationalTheory U₂.carrier := h
    ext B
    have h1 := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
      U₁.isEquationalVariety
    have h2 := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp
      U₂.isEquationalVariety
    change B ∈ U₁.carrier ↔ B ∈ U₂.carrier
    rw [h1, h2, h']
  have hle : #(Subvariety L V) ≤ Cardinal.lift.{w + 1, 0} #(Set L.FinEquation) := by
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinj
  have hset : #(Set L.FinEquation) ≤ 𝔠 := by
    calc #(Set L.FinEquation) = (2 : Cardinal.{0}) ^ #L.FinEquation := Cardinal.mk_set
      _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
      _ = 𝔠 := rfl
  exact hle.trans (by simpa [Cardinal.lift_continuum] using Cardinal.lift_le.{w + 1, 0}.mpr hset)

/-- The interval `[W, V]` of equational varieties satisfying `W ⊆ U ⊆ V`. -/
@[expose]
def VarietyInterval (L : Language.{0, 0}) (W V : Set (Bundled.{w} L.Structure)) : Type (w + 1) :=
  {U : Set (Bundled.{w} L.Structure) // IsEquationalVariety U ∧ W ⊆ U ∧ U ⊆ V}

theorem VarietyInterval.card_le_continuum (L : Language.{0, 0})
    (hF : Countable (Σ l : ℕ, L.Functions l)) (W V : Set (Bundled.{w} L.Structure)) :
    #(VarietyInterval L W V) ≤ 𝔠 := by
  have hinj : Function.Injective (fun U : VarietyInterval L W V ↦
      (⟨U.1, U.2.1, U.2.2.2⟩ : Subvariety L V)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg Subvariety.carrier h)
  exact (Cardinal.mk_le_of_injective hinj).trans (Subvariety.card_le_continuum L hF V)

end SubvarietyLatticeDefs

/-! ### First-Order Language of Semigroups and Semigroup Varieties -/

section SemigroupLanguage

/-- Function symbols for the first-order language of semigroups (a single binary multiplication). -/
inductive SemigroupFunc : ℕ → Type
  /-- Binary multiplication symbol `*`. -/
  | mul : SemigroupFunc 2
  deriving DecidableEq

/-- First-order algebraic language of semigroups in signature `(· * ·)`. -/
@[expose] def semigroupLang : Language.{0, 0} :=
  { Functions := SemigroupFunc, Relations := fun _ ↦ Empty }

theorem semigroupLang_def :
    semigroupLang = { Functions := SemigroupFunc, Relations := fun _ ↦ Empty } := rfl

instance instIsAlgebraicSemigroupLang : semigroupLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instCountableSemigroupFunc : Countable (Σ l : ℕ, semigroupLang.Functions l) := by
  have hinj : Function.Injective (fun p : Σ l : ℕ, semigroupLang.Functions l ↦ p.1) := by
    rintro ⟨_, f₁⟩ ⟨_, f₂⟩ rfl
    cases f₁; cases f₂; rfl
  exact hinj.countable

/-- Abbreviation for the binary multiplication symbol in `semigroupLang`. -/
abbrev semigroupMulFunc : semigroupLang.Functions 2 := SemigroupFunc.mul

/-- Compatibility linking a carrier's `[Mul S]` with a `semigroupLang.Structure S`. -/
class CompatibleSemigroup (S : Type*) [Mul S] [semigroupLang.Structure S] : Prop where
  /-- Interpretation of `semigroupMulFunc` agrees with `*`. -/
  funMap_mul (x : Fin 2 → S) : Structure.funMap semigroupMulFunc x = x 0 * x 1

/-- Canonical `semigroupLang.Structure` on any `[Mul S]` (scoped inside the paper namespace). -/
@[expose, instance_reducible]
def toSemigroupStructure (S : Type*) [Mul S] : semigroupLang.Structure S where
  funMap | .mul, x => x 0 * x 1
  RelMap r _ := r.elim

attribute [scoped instance 100] toSemigroupStructure

/-- Canonical compatibility of `toSemigroupStructure`. -/
instance (priority := 100) instCompatibleToSemigroupStructure (S : Type*) [Mul S] :
    @CompatibleSemigroup S _ (toSemigroupStructure S) :=
  ⟨fun _ ↦ rfl⟩

/-- Binary multiplication term constructor in `semigroupLang`. -/
@[expose] def semigroupMulTerm {α : Type*} (t₁ t₂ : semigroupLang.Term α) :
    semigroupLang.Term α :=
  Term.func semigroupMulFunc ![t₁, t₂]

theorem semigroupMulTerm_def {α : Type*} (t₁ t₂ : semigroupLang.Term α) :
    semigroupMulTerm t₁ t₂ = Term.func semigroupMulFunc ![t₁, t₂] := rfl

@[simp] theorem realize_semigroupMulTerm {S α : Type*} [Mul S] [semigroupLang.Structure S]
    [CompatibleSemigroup S] (t₁ t₂ : semigroupLang.Term α) (v : α → S) :
    (semigroupMulTerm t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  simp [semigroupMulTerm_def, CompatibleSemigroup.funMap_mul]

/-- Bundled `semigroupLang`-structure of a semigroup `S`. -/
@[expose] def bundledSemigroup (S : Type u) [Semigroup S] : Bundled.{u} semigroupLang.Structure :=
  ⟨S, toSemigroupStructure S⟩

theorem bundledSemigroup_def (S : Type u) [Semigroup S] :
    bundledSemigroup S = ⟨S, toSemigroupStructure S⟩ := rfl

/-- Semigroup variety `V_s(S) := HSP({(S, ·)})` generated by the multiplicative semigroup reduct
of `S`. -/
@[expose] def semigroupVariety (S : Type u) [Semigroup S] :
    Set (Bundled.{u} semigroupLang.Structure) :=
  classHSP.{0, 0, u} {bundledSemigroup S}

theorem semigroupVariety_def (S : Type u) [Semigroup S] :
    semigroupVariety S = classHSP.{0, 0, u} {bundledSemigroup S} := rfl

theorem isEquationalVariety_semigroupVariety (S : Type u) [Semigroup S] :
    IsEquationalVariety (semigroupVariety S) :=
  isEquationalVariety_classHSP _

/-- Left-associated `semigroupLang`-term corresponding to a nonempty word `w : FreeSemigroup α`. -/
@[expose] def semigroupWordTerm {α : Type*} (w : FreeSemigroup α) : semigroupLang.Term α :=
  w.tail.foldl (fun acc a ↦ semigroupMulTerm acc (.var a)) (.var w.head)

theorem semigroupWordTerm_def {α : Type*} (w : FreeSemigroup α) :
    semigroupWordTerm w =
      w.tail.foldl (fun acc a ↦ semigroupMulTerm acc (.var a)) (.var w.head) :=
  rfl

private lemma realize_foldl_semigroupMulTerm {S α : Type*} [Semigroup S]
    [semigroupLang.Structure S] [CompatibleSemigroup S] (v : α → S)
    (t : semigroupLang.Term α) (l : List α) :
    (l.foldl (fun acc a ↦ semigroupMulTerm acc (.var a)) t).realize v =
      l.foldl (fun acc a ↦ acc * v a) (t.realize v) := by
  induction l generalizing t with
  | nil => rfl
  | cons _ _ ih => simp [List.foldl_cons, ih]

@[simp] theorem realize_semigroupWordTerm {S α : Type*} [Semigroup S]
    [semigroupLang.Structure S] [CompatibleSemigroup S] (w : FreeSemigroup α) (v : α → S) :
    (semigroupWordTerm w).realize v = FreeSemigroup.lift v w :=
  (realize_foldl_semigroupMulTerm v (.var w.head) w.tail).trans
    (FreeSemigroup.lift_mk_eq_foldl (f := v) (x := w.head) (xs := w.tail)).symm

/-- Build a `semigroupLang`-homomorphism from a semigroup homomorphism. -/
def mkSemigroupHom {S : Type u} {T : Type v} [Semigroup S] [Semigroup T] (f : S →ₙ* T) :
    S →[semigroupLang] T where
  toFun := f
  map_fun' := fun {_} g xs ↦ by cases g; exact f.map_mul (xs 0) (xs 1)
  map_rel' := fun {_} r _ ↦ Empty.elim r

/-- Build a `semigroupLang`-embedding from an injective semigroup homomorphism. -/
def mkSemigroupEmbedding {S : Type u} {T : Type v} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (hf : Function.Injective f) : S ↪[semigroupLang] T where
  toFun := f
  inj' := hf
  map_fun' := fun {_} g xs ↦ by cases g; exact f.map_mul (xs 0) (xs 1)
  map_rel' := fun {_} r _ ↦ Empty.elim r

/-- A word `w` is a semigroup isoterm for `[Semigroup S]` if `S` satisfies no nontrivial
semigroup identity `w ≈ q` for any word `q`. -/
@[expose] def SemigroupIsIsoterm (S : Type*) [Semigroup S] {α : Type*}
    (w : FreeSemigroup α) : Prop :=
  ∀ q : FreeSemigroup α,
    SatisfiesEquation S (semigroupWordTerm w) (semigroupWordTerm q) → q = w

theorem semigroupIsIsoterm_def (S : Type*) [Semigroup S] {α : Type*} (w : FreeSemigroup α) :
    SemigroupIsIsoterm S w =
      (∀ q : FreeSemigroup α,
        SatisfiesEquation S (semigroupWordTerm w) (semigroupWordTerm q) → q = w) :=
  rfl

end SemigroupLanguage

/-! ### The Semirings `S_7` and `B_2^1` -/

section ConcreteSemirings

/-- Three-element additively idempotent semiring `S_7` (`Table 1`). -/
inductive S7 : Type
  /-- Additive and multiplicative absorbing element `0`. -/
  | zero : S7
  /-- Nilpotent middle element `a` (`a * a = 0`). -/
  | a : S7
  /-- Multiplicative identity element `1`. -/
  | one : S7
  deriving DecidableEq

namespace S7

instance instFintype : Fintype S7 :=
  ⟨{.zero, .a, .one}, fun x ↦ by cases x <;> simp⟩

instance instNonempty : Nonempty S7 := ⟨.zero⟩

instance instNontrivial : Nontrivial S7 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_eq : Fintype.card S7 = 3 := rfl

/-- Canonical `AddIdempSemiring` instance on `S7` matching Table 1 of `GRY.tex`. -/
instance instAddIdempSemiring : AddIdempSemiring S7 where
  add
    | .a, .a => .a
    | .one, .one => .one
    | _, _ => .zero
  mul
    | .one, x => x
    | x, .one => x
    | _, _ => .zero
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Multiplication in `S7` is commutative. -/
theorem mul_comm (x y : S7) : x * y = y * x := by
  cases x <;> cases y <;> rfl

@[simp] theorem zero_add (x : S7) : S7.zero + x = .zero := by cases x <;> rfl
@[simp] theorem add_zero (x : S7) : x + S7.zero = .zero := by cases x <;> rfl
@[simp] theorem zero_mul (x : S7) : S7.zero * x = .zero := by cases x <;> rfl
@[simp] theorem mul_zero (x : S7) : x * S7.zero = .zero := by cases x <;> rfl
@[simp] theorem one_mul (x : S7) : S7.one * x = x := by cases x <;> rfl
@[simp] theorem mul_one (x : S7) : x * S7.one = x := by cases x <;> rfl
@[simp] theorem a_mul_a : S7.a * S7.a = .zero := rfl

end S7

/-- Six-element Brandt ai-semiring `B_2^1` (`Figure 1`). -/
inductive B21 : Type
  /-- Additive top and multiplicative zero `0`. -/
  | zero : B21
  /-- Multiplicative identity `1` (bottom for `{1, ab, ba}`). -/
  | one : B21
  /-- Matrix unit `E_{12}` (`a`). -/
  | a : B21
  /-- Matrix unit `E_{21}` (`b`). -/
  | b : B21
  /-- Idempotent matrix unit `E_{11}` (`ab`). -/
  | ab : B21
  /-- Idempotent matrix unit `E_{22}` (`ba`). -/
  | ba : B21
  deriving DecidableEq

namespace B21

instance instFintype : Fintype B21 :=
  ⟨{.zero, .one, .a, .b, .ab, .ba}, fun x ↦ by cases x <;> simp⟩

instance instNonempty : Nonempty B21 := ⟨.zero⟩

instance instNontrivial : Nontrivial B21 := ⟨.zero, .one, by decide⟩

@[simp] theorem card_eq : Fintype.card B21 = 6 := rfl

/-- Canonical `AddIdempSemiring` instance on `B21` matching Figure 1 and 2×2 matrix
multiplication. -/
instance instAddIdempSemiring : AddIdempSemiring B21 where
  add
    | .one, .one => .one
    | .one, .ab => .ab
    | .ab, .one => .ab
    | .one, .ba => .ba
    | .ba, .one => .ba
    | .a, .a => .a
    | .b, .b => .b
    | .ab, .ab => .ab
    | .ba, .ba => .ba
    | _, _ => .zero
  mul
    | .zero, _ => .zero
    | _, .zero => .zero
    | .one, y => y
    | x, .one => x
    | .a, .b => .ab
    | .a, .ba => .a
    | .b, .a => .ba
    | .b, .ab => .b
    | .ab, .a => .a
    | .ab, .ab => .ab
    | .ba, .b => .b
    | .ba, .ba => .ba
    | _, _ => .zero
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Explicit `2 × 2` matrix representation of `B21` over `ℕ`. -/
def toMatrix : B21 → Matrix (Fin 2) (Fin 2) ℕ
  | .zero => Matrix.of fun _ _ ↦ 0
  | .one => Matrix.of fun i j ↦ if i = j then 1 else 0
  | .a => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  | .b => Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  | .ab => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  | .ba => Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro x y h
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem toMatrix_mul (x y : B21) : toMatrix (x * y) = toMatrix x * toMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases x <;> cases y <;>
    simp [toMatrix, Matrix.mul_apply]

@[simp] theorem zero_add (x : B21) : B21.zero + x = .zero := by cases x <;> rfl
@[simp] theorem add_zero (x : B21) : x + B21.zero = .zero := by cases x <;> rfl
@[simp] theorem zero_mul (x : B21) : B21.zero * x = .zero := by cases x <;> rfl
@[simp] theorem mul_zero (x : B21) : x * B21.zero = .zero := by cases x <;> rfl
@[simp] theorem one_mul (x : B21) : B21.one * x = x := by cases x <;> rfl
@[simp] theorem mul_one (x : B21) : x * B21.one = x := by cases x <;> rfl
@[simp] theorem one_add_ab : B21.one + B21.ab = B21.ab := rfl
@[simp] theorem one_add_ba : B21.one + B21.ba = B21.ba := rfl

end B21

/-- Canonical `addIdempSemiring`-embedding `S7 ↪ B21` sending `0 ↦ 0`, `a ↦ a`, `1 ↦ 1`. -/
@[expose] def s7EmbB21 : S7 ↪[addIdempSemiring] B21 where
  toFun
    | .zero => .zero
    | .a => .a
    | .one => .one
  inj' x y h := by cases x <;> cases y <;> first | rfl | cases h
  map_fun' := fun {_} f xs ↦ by
    cases f <;> simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
      AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases xs 0 <;> cases xs 1 <;> rfl
  map_rel' := fun {_} r _ ↦ r.elim

@[simp] theorem s7EmbB21_apply_zero : s7EmbB21 S7.zero = B21.zero := rfl
@[simp] theorem s7EmbB21_apply_a : s7EmbB21 S7.a = B21.a := rfl
@[simp] theorem s7EmbB21_apply_one : s7EmbB21 S7.one = B21.one := rfl

/-- Canonical `addIdempSemiring`-embedding `M2 ↪ S7` (`M2.zero ↦ S7.one`, `M2.one ↦ S7.zero`). -/
@[expose] def m2EmbS7 : AddIdempSemiring.M2 ↪[addIdempSemiring] S7 where
  toFun
    | .zero => .one
    | .one => .zero
  inj' x y h := by cases x <;> cases y <;> first | rfl | cases h
  map_fun' := fun {_} f xs ↦ by
    cases f <;> simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
      AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases xs 0 <;> cases xs 1 <;> rfl
  map_rel' := fun {_} r _ ↦ r.elim

/-- Canonical `addIdempSemiring`-embedding `M2 ↪ B21` (`M2.zero ↦ B21.one`, `M2.one ↦ B21.zero`). -/
@[expose] def m2EmbB21 : AddIdempSemiring.M2 ↪[addIdempSemiring] B21 :=
  s7EmbB21.comp m2EmbS7

@[simp] theorem m2EmbS7_apply_zero : m2EmbS7 AddIdempSemiring.M2.zero = S7.one := rfl
@[simp] theorem m2EmbS7_apply_one : m2EmbS7 AddIdempSemiring.M2.one = S7.zero := rfl
@[simp] theorem m2EmbB21_apply_zero : m2EmbB21 AddIdempSemiring.M2.zero = B21.one := rfl
@[simp] theorem m2EmbB21_apply_one : m2EmbB21 AddIdempSemiring.M2.one = B21.zero := rfl

end ConcreteSemirings

/-! ### Minimal Words, Isoterms, `u`-Free Words, Deletions, and `w_n` -/

section WordRelations

/-- A word `w : FreeSemigroup α` is *minimal* for an ai-semiring `S` if `u ≼_S w` implies `u = w`
for every word `u : FreeSemigroup α`. -/
@[expose] def IsMinimalWord (S : Type*) [AddIdempSemiring S] {α : Type*}
    (w : FreeSemigroup α) : Prop :=
  ∀ u : FreeSemigroup α,
    SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm → u = w

theorem isMinimalWord_def (S : Type*) [AddIdempSemiring S] {α : Type*} (w : FreeSemigroup α) :
    IsMinimalWord S w =
      (∀ u : FreeSemigroup α,
        SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm w.toTerm) w.toTerm → u = w) :=
  rfl

/-- A word `w : FreeSemigroup α` is an *isoterm* for an ai-semiring `S` if `S` satisfies no
nontrivial ai-semiring identity `w ≈ t`, i.e., `S ⊨ w ≈ t` forces `t.wordSupport = {w}`. -/
@[expose] def IsIsoterm (S : Type*) [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) : Prop :=
  ∀ t : addIdempSemiring.Term α, SatisfiesEquation S w.toTerm t → t.wordSupport = {w}

theorem isIsoterm_def (S : Type*) [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) :
    IsIsoterm S w =
      (∀ t : addIdempSemiring.Term α, SatisfiesEquation S w.toTerm t → t.wordSupport = {w}) :=
  rfl

/-- A word `w` is minimal for an ai-semiring `S` if and only if `w` is an isoterm for `S`. -/
theorem isMinimalWord_iff_isIsoterm (S : Type*) [AddIdempSemiring S] {α : Type*} [DecidableEq α]
    (w : FreeSemigroup α) : IsMinimalWord S w ↔ IsIsoterm S w := by
  refine ⟨fun hmin t hsat ↦ ?_, fun hiso u hle ↦ ?_⟩
  · have hsub := (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb _ _).mp
      hsat.symm
    ext u
    simp only [Finset.mem_singleton]
    exact ⟨fun hu ↦ hmin u (hsub.1 u hu), fun hu ↦ by
      rcases t.wordSupport_nonempty with ⟨q, hq⟩
      rwa [hu, ← hmin q (hsub.1 q hq)]⟩
  · have hws := hiso (AddIdempSemiring.addTerm u.toTerm w.toTerm) hle.symm
    have hmem : u ∈ (AddIdempSemiring.addTerm u.toTerm w.toTerm).wordSupport := by simp
    simpa [hws] using hmem

/-- A word `v` *contains a value of* `u` if `FreeSemigroup.lift φ u` is a contiguous subword of
`v` for some substitution `φ : α → FreeSemigroup α`; otherwise `v` is `u`-free (`IsWordFree`). -/
def ContainsValueOf {α : Type*} (u v : FreeSemigroup α) : Prop :=
  ∃ φ : α → FreeSemigroup α, (FreeSemigroup.lift φ u).IsSubword v

/-- A word `v` is `u`-free if `v` contains no value of `u`. -/
def IsWordFree {α : Type*} (u v : FreeSemigroup α) : Prop :=
  ¬ ContainsValueOf u v

theorem isWordFree_iff {α : Type*} {u v : FreeSemigroup α} :
    IsWordFree u v ↔ ∀ φ : α → FreeSemigroup α, ¬ (FreeSemigroup.lift φ u).IsSubword v := by
  simp [IsWordFree, ContainsValueOf]

/-- A family of words `{w_i}_{i ∈ I}` is *pairwise free* if `w_i` is `w_j`-free for all `i ≠ j`. -/
@[expose] def PairwiseWordFree {ι α : Type*} (w : ι → FreeSemigroup α) : Prop :=
  ∀ i j : ι, i ≠ j → IsWordFree (w j) (w i)

/-- Constant-free abbreviation `u ≈ 0` (`ux ≈ u`, `xu ≈ u`, `u + x ≈ u` for fresh `x = none`) in
an ai-semiring `S`, matching `FirstOrder.Language.aiZeroFinEquations`. -/
@[expose] def SatisfiesAiZero (S : Type*) [AddIdempSemiring S] {α : Type*}
    (u : FreeSemigroup α) : Prop :=
  SatisfiesEquation S (AddIdempSemiring.mulTerm (u.map Option.some).toTerm (.var none))
      (u.map Option.some).toTerm ∧
    SatisfiesEquation S (AddIdempSemiring.mulTerm (.var none) (u.map Option.some).toTerm)
      (u.map Option.some).toTerm ∧
    SatisfiesEquation S (AddIdempSemiring.addTerm (u.map Option.some).toTerm (.var none))
      (u.map Option.some).toTerm

private lemma realize_map_toTerm {S α β : Type*} [AddIdempSemiring S] (u : FreeSemigroup α)
    (f : α → β) (v : β → S) :
    (u.map f).toTerm.realize v = u.toTerm.realize (v ∘ f) := by
  rw [FreeSemigroup.realize_toTerm, FreeSemigroup.realize_toTerm]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext
      (f := (FreeSemigroup.lift v).comp (FreeSemigroup.map f))
      (g := FreeSemigroup.lift (v ∘ f))
      (funext fun a ↦ by simp [FreeSemigroup.map_of])) u

theorem satisfiesAiZero_iff_forall {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    (u : FreeSemigroup α) :
    SatisfiesAiZero S u ↔
      ∀ (f : α → α ⊕ Unit) (x : α ⊕ Unit), x ∉ f '' (u.vars : Set α) →
        SatisfiesEquation S (AddIdempSemiring.mulTerm (u.map f).toTerm (.var x))
            (u.map f).toTerm ∧
          SatisfiesEquation S (AddIdempSemiring.mulTerm (.var x) (u.map f).toTerm)
            (u.map f).toTerm ∧
          SatisfiesEquation S (AddIdempSemiring.addTerm (u.map f).toTerm (.var x))
            (u.map f).toTerm := by
  constructor
  · rintro ⟨hR, hL, hA⟩ f x _
    let σ : Option α → α ⊕ Unit := fun o ↦ o.elim x f
    have hmap (v : α ⊕ Unit → S) :
        (u.map f).toTerm.realize v =
          ((u.map Option.some).toTerm.relabel σ).realize v := by
      rw [Term.realize_relabel, realize_map_toTerm, realize_map_toTerm]
      rfl
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa [hmap, Term.realize_relabel, σ] using hR.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hL.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hA.relabel σ v
  · intro h
    obtain ⟨hR, hL, hA⟩ := h Sum.inl (Sum.inr ()) (by simp)
    let σ : α ⊕ Unit → Option α := Sum.elim Option.some (fun _ ↦ none)
    have hmap (v : Option α → S) :
        (u.map Option.some).toTerm.realize v =
          ((u.map Sum.inl).toTerm.relabel σ).realize v := by
      rw [Term.realize_relabel, realize_map_toTerm, realize_map_toTerm]
      rfl
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa [hmap, Term.realize_relabel, σ] using hR.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hL.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hA.relabel σ v

/-- Bridge between `SatisfiesAiZero S u` and `FirstOrder.Language.aiZeroFinEquations u.toTerm`. -/
theorem satisfiesAiZero_fin_iff_aiZeroFinEquations {S : Type*} [AddIdempSemiring S] {n : ℕ}
    (u : FreeSemigroup (Fin n)) :
    SatisfiesAiZero S u ↔
      ∀ e ∈ aiZeroFinEquations u.toTerm, SatisfiesEquation S e.2.1 e.2.2 := by
  let g : Option (Fin n) → Fin (n + 1) := fun o ↦ o.elim (Fin.last n) Fin.castSucc
  let gInv : Fin (n + 1) → Option (Fin n) := Fin.lastCases none Option.some
  have hto (v : Fin (n + 1) → S) :
      (u.toTerm.relabel Fin.castSucc).realize v = (u.map Option.some).toTerm.realize (v ∘ g) := by
    rw [Term.realize_relabel, realize_map_toTerm]
    rfl
  have hfrom (v : Option (Fin n) → S) :
      (u.map Option.some).toTerm.realize v =
        (u.toTerm.relabel Fin.castSucc).realize (v ∘ gInv) := by
    rw [Term.realize_relabel, realize_map_toTerm]
    simp [gInv, Function.comp_def]
  simp only [SatisfiesAiZero, aiZeroFinEquations_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨hR, hL, hA⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa [hto, g] using hR (v ∘ g)
    · simpa [hto, g] using hL (v ∘ g)
    · simpa [hto, g] using hA (v ∘ g)
  · rintro ⟨hR, hL, hA⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa [hfrom, gInv] using hR (v ∘ gInv)
    · simpa [hfrom, gInv] using hL (v ∘ gInv)
    · simpa [hfrom, gInv] using hA (v ∘ gInv)

theorem satisfiesAiZero_iff_of_notMem_vars {S α : Type*} [AddIdempSemiring S] [DecidableEq α]
    {u : FreeSemigroup α} {x : α} (hx : x ∉ u.vars) :
    SatisfiesAiZero S u ↔
      SatisfiesEquation S (AddIdempSemiring.mulTerm u.toTerm (.var x)) u.toTerm ∧
        SatisfiesEquation S (AddIdempSemiring.mulTerm (.var x) u.toTerm) u.toTerm ∧
        SatisfiesEquation S (AddIdempSemiring.addTerm u.toTerm (.var x)) u.toTerm := by
  constructor
  · rintro ⟨hR, hL, hA⟩
    let σ : Option α → α := fun o ↦ o.elim x id
    have hmap (v : α → S) :
        u.toTerm.realize v = ((u.map Option.some).toTerm.relabel σ).realize v := by
      rw [Term.realize_relabel, realize_map_toTerm]
      rfl
    exact ⟨fun v ↦ by simpa [hmap, Term.realize_relabel, σ] using hR.relabel σ v,
      fun v ↦ by simpa [hmap, Term.realize_relabel, σ] using hL.relabel σ v,
      fun v ↦ by simpa [hmap, Term.realize_relabel, σ] using hA.relabel σ v⟩
  · rintro ⟨hR, hL, hA⟩
    let σ : α → Option α := fun a ↦ if a = x then none else Option.some a
    have hmap (v : Option α → S) :
        (u.map Option.some).toTerm.realize v = (u.toTerm.relabel σ).realize v := by
      rw [Term.realize_relabel, realize_map_toTerm, FreeSemigroup.realize_toTerm,
        FreeSemigroup.realize_toTerm]
      have hlist : u.toList.map (v ∘ Option.some) = u.toList.map (v ∘ σ) := by
        refine List.map_congr_left fun a ha ↦ ?_
        have hne : a ≠ x := fun h ↦ hx (h ▸ FreeSemigroup.mem_vars.mpr ha)
        simp [σ, hne]
      have hfold (f g : α → S) (l : List α) (hl : l ≠ [])
          (hfg : l.map f = l.map g) :
          FreeSemigroup.lift f (FreeSemigroup.ofList l hl) =
            FreeSemigroup.lift g (FreeSemigroup.ofList l hl) := by
        induction l with
        | nil => exact (hl rfl).elim
        | cons a t ih =>
          cases t with
          | nil =>
            change FreeSemigroup.lift f (FreeSemigroup.of a) =
              FreeSemigroup.lift g (FreeSemigroup.of a)
            simpa using (List.cons.inj hfg).1
          | cons b s =>
            have hcons : f a = g a ∧ (b :: s).map f = (b :: s).map g := List.cons.inj hfg
            have hmul : FreeSemigroup.ofList (a :: b :: s) hl =
                FreeSemigroup.of a * FreeSemigroup.ofList (b :: s) (List.cons_ne_nil b s) :=
              FreeSemigroup.toList_injective (by simp)
            rw [hmul, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hcons.1,
              ih (List.cons_ne_nil b s) hcons.2]
      have heq := hfold (v ∘ Option.some) (v ∘ σ) u.toList u.toList_ne_nil hlist
      simpa using heq
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · simpa [hmap, Term.realize_relabel, σ] using hR.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hL.relabel σ v
    · simpa [hmap, Term.realize_relabel, σ] using hA.relabel σ v

/-- Deletion monoid substitution `w(L)`: deletes all variables not in `L : Set α`, yielding a word
in `FreeMonoid α`. -/
noncomputable def deleteVars {α : Type*} (L : Set α) (w : FreeSemigroup α) : FreeMonoid α := by
  classical
  exact FreeSemigroup.lift (fun a ↦ if a ∈ L then FreeMonoid.of a else 1) w

theorem deleteVars_def {α : Type*} (L : Set α) (w : FreeSemigroup α) :
    deleteVars L w =
      FreeSemigroup.lift (fun a ↦ @ite _ (a ∈ L) (Classical.propDecidable _)
        (FreeMonoid.of a) 1) w := by
  classical rfl

@[simp] theorem deleteVars_of {α : Type*} (L : Set α) (a : α) :
    deleteVars L (FreeSemigroup.of a) =
      @ite _ (a ∈ L) (Classical.propDecidable _) (FreeMonoid.of a) 1 := by
  classical simp [deleteVars]

@[simp] theorem deleteVars_mul {α : Type*} (L : Set α) (u v : FreeSemigroup α) :
    deleteVars L (u * v) = deleteVars L u * deleteVars L v := by
  classical simp [deleteVars]

/-- Variable encoding for `x_i` (`2 * i`). -/
@[expose] def xVar (i : ℕ) : ℕ := 2 * i

/-- Variable encoding for `y_i` (`2 * i + 1`). -/
@[expose] def yVar (i : ℕ) : ℕ := 2 * i + 1

@[simp] theorem xVar_inj (i j : ℕ) : xVar i = xVar j ↔ i = j := by simp [xVar]
@[simp] theorem yVar_inj (i j : ℕ) : yVar i = yVar j ↔ i = j := by simp [yVar]
@[simp] theorem xVar_ne_yVar (i j : ℕ) : xVar i ≠ yVar j := by simp [xVar, yVar]; omega
@[simp] theorem yVar_ne_xVar (i j : ℕ) : yVar i ≠ xVar j := by simp [xVar, yVar]; omega

/-- Recursive auxiliary constructor for Zimin words `z_{k+1}`. -/
@[expose] def ziminWordAux : ℕ → FreeSemigroup ℕ
  | 0 => FreeSemigroup.of (xVar 1)
  | n + 1 => ziminWordAux n * FreeSemigroup.of (xVar (n + 2)) * ziminWordAux n

/-- Zimin words `z_n` (`n : ℕ+`): `z_1 = x_1` and `z_{n+1} = z_n x_{n+1} z_n`. -/
@[expose] def ziminWord (n : ℕ+) : FreeSemigroup ℕ :=
  ziminWordAux (n.1 - 1)

/-- Middle subblock `[y_i, x_{i+2}, y_i]` of `w_n`. -/
@[expose] def midBlockList (i : ℕ) : List ℕ :=
  [yVar i, xVar (i + 2), yVar i]

/-- Concatenated middle subblocks `∏_{i=1}^k y_i x_{i+2} y_i`. -/
@[expose] def midBlocksList : ℕ → List ℕ
  | 0 => []
  | k + 1 => midBlocksList k ++ midBlockList (k + 1)

/-- Explicit letter list of the test word `w_n` (`n : ℕ+`). -/
@[expose] def wWordList (n : ℕ+) : List ℕ :=
  [yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1 ++
    [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)]

theorem wWordList_ne_nil (n : ℕ+) : wWordList n ≠ [] := by
  simp [wWordList]

/-- Explicit letter list of the swapped test word `w_n'` (`n : ℕ+`). -/
@[expose] def wWordList' (n : ℕ+) : List ℕ :=
  [yVar 0, xVar 2, xVar 1, yVar 0] ++ midBlocksList n.1 ++
    [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)]

theorem wWordList'_ne_nil (n : ℕ+) : wWordList' n ≠ [] := by
  simp [wWordList']

/-- The sequence of words `w_n` (`n : ℕ+`) from Section 3 of `GRY.tex`:
`y_0 x_1 x_2 y_0 (∏_{i=1}^n y_i x_{i+2} y_i) y_{n+1} x_{n+3} x_{n+4} y_{n+1}`. -/
def wWord (n : ℕ+) : FreeSemigroup ℕ :=
  FreeSemigroup.ofList (wWordList n) (wWordList_ne_nil n)

/-- The swapped copy `w_n'` (`n : ℕ+`) obtained from `w_n` by exchanging `x_1` and `x_2`. -/
def wWord' (n : ℕ+) : FreeSemigroup ℕ :=
  FreeSemigroup.ofList (wWordList' n) (wWordList'_ne_nil n)

@[simp] theorem toList_wWord (n : ℕ+) : (wWord n).toList = wWordList n :=
  FreeSemigroup.toList_ofList _ _

@[simp] theorem toList_wWord' (n : ℕ+) : (wWord' n).toList = wWordList' n :=
  FreeSemigroup.toList_ofList _ _

@[simp] theorem ziminWord_one : ziminWord 1 = FreeSemigroup.of (xVar 1) := rfl

@[simp] theorem midBlocksList_zero : midBlocksList 0 = [] := rfl

@[simp] theorem midBlocksList_succ (k : ℕ) :
    midBlocksList (k + 1) = midBlocksList k ++ midBlockList (k + 1) := rfl

theorem midBlockList_def (i : ℕ) : midBlockList i = [yVar i, xVar (i + 2), yVar i] := rfl

theorem wWordList_def (n : ℕ+) :
    wWordList n = [yVar 0, xVar 1, xVar 2, yVar 0] ++ midBlocksList n.1 ++
      [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] := rfl

theorem wWordList'_def (n : ℕ+) :
    wWordList' n = [yVar 0, xVar 2, xVar 1, yVar 0] ++ midBlocksList n.1 ++
      [yVar (n.1 + 1), xVar (n.1 + 3), xVar (n.1 + 4), yVar (n.1 + 1)] := rfl

end WordRelations

end Papers.arxiv_2601_07116
