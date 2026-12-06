module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs

import Mathlib.Data.Fin.VecNotation

/-!
# Congruence-Orderable Subtractive Varieties (`arXiv:2607.18852v1`, Sections 2 & 4)

Formalization of the general universal-algebraic results from Sections 2 and 4 of Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2607.18852».lemma_1_orderable_si`,
  `Papers.«arxiv-2607.18852».lemma_1_fregean_si`: monolith and unique-coatom characterizations
  of subdirectly irreducible algebras in orderable and Fregean varieties.
- `Papers.«arxiv-2607.18852».heytingMapM`, `Papers.«arxiv-2607.18852».heytingMapM_injective`,
  `Papers.«arxiv-2607.18852».heytingAlgebra_upperSet_cmPoset`: injective embedding of a
  congruence-orderable algebra into the Heyting algebra of upsets of $\mathbf{Cm}(\mathbf{A})$.
- `Papers.«arxiv-2607.18852».thm_1_orderable_subtr_principal`,
  `Papers.«arxiv-2607.18852».isFregean_of_isCongruenceOrderable_of_isSubtractive`: principal
  congruences in congruence-orderable subtractive varieties and Fregeanity.
- `Papers.«arxiv-2607.18852».subtrMalcevTerm`, `Papers.«arxiv-2607.18852».thm_subtr_order_CP`,
  `Papers.«arxiv-2607.18852».commutator_principal_one_self`,
  `Papers.«arxiv-2607.18852».commutator_self_eq`, `Papers.«arxiv-2607.18852».thm_subtr_order_CD`:
  congruence permutability (via an explicit Mal'cev term when $s(x, 1) = x$) and congruence
  distributivity (when $s(x, 1) = 1$).
- `Papers.«arxiv-2607.18852».hilbertStructureOfTerm`,
  `Papers.«arxiv-2607.18852».thm_oprema_tfae`: three-way equivalence characterizing when a binary
  term induces a Hilbert-algebra reduct with identical congruences.
- `Papers.«arxiv-2607.18852».lem_unique_hilbert_term`: uniqueness of the Hilbert implication term.
- `Papers.«arxiv-2607.18852».cor_agliano`: Aglianò's characterization of congruence-orderable,
  subtractive varieties with EDPC.

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`): Section 2 (`lem:1-orderable-si`, `lem:1-fregean-si`, `thm:Heyting-from-cm`)
and Section 4 (`thm:1-orderable-subtr`, `thm:subtr-order-CD-CP`, `thm:oprema`, `lem:unique`,
`cor:agliano`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language

namespace Papers.arxiv_2607_18852

/-! ### Section 2: Orderability, Fregeanity, and Heyting Embedding from `Cm` -/

section Preliminaries

/-- **Monolith Characterization of Orderable Varieties** (`lem:1-orderable-si`): an equational
variety `V` is congruence orderable with respect to `one` iff in every subdirectly irreducible
`M ∈ V` with monolith `μ`, `[1]_μ = {1, op}` for a unique `op ≠ 1` and all other `μ`-classes are
singletons. -/
theorem lemma_1_orderable_si {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) :
    IsCongruenceOrderable L one V ↔
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ μ : L.Congruence M, μ.IsMonolith →
        (∃! op : M, op ≠ oneVal one M ∧
          ∀ x : M, μ (oneVal one M) x ↔ x = oneVal one M ∨ x = op) ∧
        ∀ a : M, ¬ μ (oneVal one M) a → ∀ x : M, μ a x ↔ x = a := by
  rw [isCongruenceOrderable_variety_iff_monolith_card one hV]
  exact ⟨fun h M hM hSI μ hμ ↦
      ⟨(h M hM hSI μ hμ).1, fun a ha x ↦
        ⟨fun hax ↦ ((h M hM hSI μ hμ).2 a ha x hax).symm, fun hx ↦ hx ▸ μ.refl a⟩⟩,
    fun h M hM hSI μ hμ ↦
      ⟨(h M hM hSI μ hμ).1, fun a ha b hab ↦ (((h M hM hSI μ hμ).2 a ha b).mp hab).symm⟩⟩

/-- **Subdirectly Irreducibles in Fregean Varieties** (`lem:1-fregean-si`): in a Fregean variety
(or class) `V`, `M ∈ V` is subdirectly irreducible iff `M` has an opremum (unique coatom in the
congruence ordering). -/
theorem lemma_1_fregean_si {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hF : IsFregean L one V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) :
    IsSubdirectlyIrreducible L M ↔ ∃ op : M, IsOpremum one M op :=
  (hF.isSubdirectlyIrreducible_iff_exists_isOpremum hM).trans
    (exists_congr fun op ↦ (isOpremum_iff one M op).symm)

/-- Uniqueness of the opremum in any congruence-orderable `L`-structure. -/
theorem IsOpremum.unique {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] (hOrd : IsCongruenceOrderableOn L one M) {op₁ op₂ : M}
    (h₁ : IsOpremum one M op₁) (h₂ : IsOpremum one M op₂) : op₁ = op₂ := by
  rw [isOpremum_iff] at h₁ h₂
  let _ : PartialOrder M := congPartialOrder hOrd
  exact le_antisymm (h₂.2 op₁ h₁.1) (h₁.2 op₂ h₂.1)

private lemma isOpremum_of_isMonolith {L : Language.{u, v}} {one : L.Term Empty} {M : Type w}
    [L.Structure M] {μ : L.Congruence M} (hμ : μ.IsMonolith) {op : M}
    (hop_ne : op ≠ oneVal one M) (hop_rel : μ (oneVal one M) op) :
    IsOpremum one M op := by
  refine (isOpremum_iff one M op).mpr ⟨hop_ne, fun x hx_ne ↦ ?_⟩
  rw [congLe_iff_rel]
  refine hμ.le_of_ne_bot (fun hbot ↦ hx_ne ?_) hop_rel
  exact (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal (oneVal one M) x)).symm

/-- Canonical map `M : A → Up(Cm(A))` sending `a` to `{μ ∈ Cm(A) | (1, a) ∈ μ}`
(`thm:Heyting-from-cm`). -/
def heytingMapM {L : Language.{u, v}} (one : L.Term Empty) (M : Type w) [L.Structure M]
    (a : M) : OrderDual (UpperSet (CmPoset L M)) :=
  heytingEmbeddingFromCm one M a

theorem heytingMapM_def {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] (a : M) :
    heytingMapM one M a =
      OrderDual.toDual ⟨{μ : CmPoset L M | μ.1 (oneVal one M) a}, fun _ _ hle ha ↦ hle ha⟩ :=
  heytingEmbeddingFromCm_def one M a

@[simp, grind =] theorem mem_heytingMapM_iff {L : Language.{u, v}} {one : L.Term Empty}
    {M : Type w} [L.Structure M] {a : M} {μ : CmPoset L M} :
    μ ∈ (OrderDual.ofDual (heytingMapM one M a) : UpperSet (CmPoset L M)) ↔
      μ.1 (oneVal one M) a :=
  mem_ofDual_heytingEmbeddingFromCm

@[simp] theorem heytingMapM_oneVal {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] : heytingMapM one M (oneVal one M) = ⊤ :=
  heytingEmbeddingFromCm_oneVal one M

theorem heytingMapM_le_iff {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] (a b : M) :
    heytingMapM one M a ≤ heytingMapM one M b ↔ congLe L one a b :=
  heytingEmbeddingFromCm_le_iff one M a b

/-- Injectivity of `heytingMapM` on any congruence-orderable structure (`thm:Heyting-from-cm`). -/
theorem heytingMapM_injective {L : Language.{u, v}} (one : L.Term Empty) {M : Type w}
    [L.Structure M] (hOrd : IsCongruenceOrderableOn L one M) :
    Function.Injective (heytingMapM one M) :=
  hOrd.injective_heytingEmbeddingFromCm

/-- Heyting implication in `OrderDual (UpperSet P)` equals `(lowerClosure (U \ W))ᶜ`. -/
theorem upperSet_ofDual_himp_coe {P : Type*} [PartialOrder P] (U W : OrderDual (UpperSet P)) :
    ((OrderDual.ofDual (U ⇨ W) : UpperSet P) : Set P) =
      (lowerClosure (((OrderDual.ofDual U : UpperSet P) : Set P) \
        (OrderDual.ofDual W : UpperSet P)) : Set P)ᶜ := by
  ext μ
  simp only [SetLike.mem_coe, Set.mem_compl_iff, mem_lowerClosure, Set.mem_sdiff, not_exists,
    not_and, and_imp]
  rw [UpperSet.mem_ofDual_himp_iff]
  exact ⟨fun h ν hνU hνW hμν ↦ hνW (h hμν hνU),
    fun h ν hμν hνU ↦ by_contra fun hνW ↦ h ν hνU hνW hμν⟩

/-- **Heyting Algebra on Upsets of `Cm(A)`** (`thm:Heyting-from-cm`): for congruence-orderable
`M`, `heytingMapM one M` is injective into `OrderDual (UpperSet (CmPoset L M))`, whose Heyting
operations are union, intersection, `∅`, `Set.univ`, and `U ⇨ W = ↓(U \ W)ᶜ`. -/
theorem heytingAlgebra_upperSet_cmPoset {L : Language.{u, v}} (one : L.Term Empty) (M : Type w)
    [L.Structure M] (hOrd : IsCongruenceOrderableOn L one M) :
    Function.Injective (heytingMapM one M) ∧
      (∀ U W : OrderDual (UpperSet (CmPoset L M)),
        ((OrderDual.ofDual (U ⊔ W) : UpperSet (CmPoset L M)) : Set (CmPoset L M)) =
          ((OrderDual.ofDual U : UpperSet (CmPoset L M)) : Set (CmPoset L M)) ∪
            ((OrderDual.ofDual W : UpperSet (CmPoset L M)) : Set (CmPoset L M))) ∧
      (∀ U W : OrderDual (UpperSet (CmPoset L M)),
        ((OrderDual.ofDual (U ⊓ W) : UpperSet (CmPoset L M)) : Set (CmPoset L M)) =
          ((OrderDual.ofDual U : UpperSet (CmPoset L M)) : Set (CmPoset L M)) ∩
            ((OrderDual.ofDual W : UpperSet (CmPoset L M)) : Set (CmPoset L M))) ∧
      ((OrderDual.ofDual (⊥ : OrderDual (UpperSet (CmPoset L M))) :
        UpperSet (CmPoset L M)) : Set (CmPoset L M)) = ∅ ∧
      ((OrderDual.ofDual (⊤ : OrderDual (UpperSet (CmPoset L M))) :
        UpperSet (CmPoset L M)) : Set (CmPoset L M)) = Set.univ ∧
      (∀ U W : OrderDual (UpperSet (CmPoset L M)),
        ((OrderDual.ofDual (U ⇨ W) : UpperSet (CmPoset L M)) : Set (CmPoset L M)) =
          (lowerClosure (((OrderDual.ofDual U : UpperSet (CmPoset L M)) :
            Set (CmPoset L M)) \ (OrderDual.ofDual W : UpperSet (CmPoset L M))) :
              Set (CmPoset L M))ᶜ) :=
  ⟨heytingMapM_injective one hOrd,
    fun U W ↦ UpperSet.coe_inf (OrderDual.ofDual U) (OrderDual.ofDual W),
    fun U W ↦ UpperSet.coe_sup (OrderDual.ofDual U) (OrderDual.ofDual W),
    UpperSet.coe_top, UpperSet.coe_bot, upperSet_ofDual_himp_coe⟩

end Preliminaries

/-! ### Section 4: Congruence Orderable Subtractive Varieties -/

section SubtractiveOrderable

/-- **Principal Congruences in Orderable Subtractive Varieties** (`thm:1-orderable-subtr`,
part 1): in an orderable variety with subtractive term `s`,
`θ(a, b) = θ(1, s(a, b)) ⊔ θ(1, s(b, a))`. -/
theorem thm_1_orderable_subtr_principal {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hs : IsPointedSubtractiveTerm L one s V)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (a b : M) :
    Congruence.principal (L := L) a b =
      Congruence.principal (L := L) (oneVal one M) (s.realize ![a, b]) ⊔
        Congruence.principal (L := L) (oneVal one M) (s.realize ![b, a]) := by
  let θ₁ := Congruence.principal (L := L) (oneVal one M) (s.realize ![a, b])
  let θ₂ := Congruence.principal (L := L) (oneVal one M) (s.realize ![b, a])
  let θ := θ₁ ⊔ θ₂
  refine le_antisymm (Congruence.principal_le_iff.mpr ?_) (sup_le ?_ ?_)
  · rw [← θ.quotMk_eq_iff]
    have hQ : Bundled.of (c := L.Structure) θ.Quotient ∈ V := hV.quotient_mem hM θ
    have hsQ : IsPointedSubtractiveTermOn L one s θ.Quotient := (hs M hM).quotient θ
    have h1ab : s.realize ![θ.quotMk a, θ.quotMk b] = oneVal one θ.Quotient := by
      rw [HomClass.realize_term_fin2, ← HomClass.map_oneVal θ.quotMk one,
        Congruence.quotMk_eq_iff]
      exact θ.symm ((le_sup_left : θ₁ ≤ θ) (Congruence.self_principal _ _))
    have h1ba : s.realize ![θ.quotMk b, θ.quotMk a] = oneVal one θ.Quotient := by
      rw [HomClass.realize_term_fin2, ← HomClass.map_oneVal θ.quotMk one,
        Congruence.quotMk_eq_iff]
      exact θ.symm ((le_sup_right : θ₂ ≤ θ) (Congruence.self_principal _ _))
    let _ : PartialOrder θ.Quotient := congPartialOrder (hOrd _ hQ)
    exact le_antisymm (hsQ.congLe_of_eq_one h1ab) (hsQ.congLe_of_eq_one h1ba)
  · rw [Congruence.principal_le_iff]
    let α := Congruence.principal (L := L) a b
    have h := α.realize_term_equiv s (v₁ := ![a, b]) (v₂ := ![b, b]) fun i ↦ by
      fin_cases i; exacts [Congruence.self_principal a b, α.refl b]
    rw [(hs M hM).diag b] at h; exact α.symm h
  · rw [Congruence.principal_le_iff]
    let α := Congruence.principal (L := L) a b
    have h := α.realize_term_equiv s (v₁ := ![b, a]) (v₂ := ![a, a]) fun i ↦ by
      fin_cases i; exacts [α.symm (Congruence.self_principal a b), α.refl a]
    rw [(hs M hM).diag a] at h; exact α.symm h

/-- Every congruence-orderable subtractive variety is congruence $1$-regular
(`thm:1-orderable-subtr`). -/
theorem isOneRegular_of_isCongruenceOrderable_of_isSubtractive {L : Language.{u, v}}
    (one : L.Term Empty) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hsub : IsPointedSubtractive L one V) :
    IsOneRegular L one V := by
  obtain ⟨s, hs⟩ := hsub
  intro M hM
  rw [isOneRegularOn_iff_le]
  intro θ₁ θ₂ h1 a b hab
  have hdiag (u v : M) (huv : θ₁ u v) : θ₂ (oneVal one M) (s.realize ![u, v]) := by
    apply h1
    have h := θ₁.realize_term_equiv s (v₁ := ![u, v]) (v₂ := ![v, v]) fun i ↦ by
      fin_cases i; exacts [huv, θ₁.refl v]
    rw [(hs M hM).diag v] at h; exact θ₁.symm h
  have hle : Congruence.principal (L := L) a b ≤ θ₂ := by
    rw [thm_1_orderable_subtr_principal one s hV hOrd hs hM a b]
    exact sup_le (Congruence.principal_le_iff.mpr (hdiag a b hab))
      (Congruence.principal_le_iff.mpr (hdiag b a (θ₁.symm hab)))
  exact hle (Congruence.self_principal a b)

/-- Every congruence-orderable subtractive variety is Fregean (`thm:1-orderable-subtr`). -/
theorem isFregean_of_isCongruenceOrderable_of_isSubtractive {L : Language.{u, v}}
    (one : L.Term Empty) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hsub : IsPointedSubtractive L one V) :
    IsFregean L one V :=
  fun M hM ↦
    ⟨isOneRegular_of_isCongruenceOrderable_of_isSubtractive one hV hOrd hsub M hM, hOrd M hM⟩

/-- Explicit Mal'cev term constructed from a binary term `s` satisfying `s(x, x) = 1` and
`s(1, x) = s(x, 1) = x` (`thm:subtr-order-CD-CP`, part 1). -/
@[expose] def subtrMalcevTerm {L : Language.{u, v}} (s : L.Term (Fin 2)) : L.Term (Fin 3) :=
  let sxy := s.subst ![Term.var 0, Term.var 1]
  s.subst ![s.subst ![s.subst ![sxy, Term.var 1], Term.var 0], s.subst ![sxy, Term.var 2]]

theorem subtrMalcevTerm_def {L : Language.{u, v}} (s : L.Term (Fin 2)) :
    subtrMalcevTerm s =
      let sxy := s.subst ![Term.var 0, Term.var 1]
      s.subst ![s.subst ![s.subst ![sxy, Term.var 1], Term.var 0],
        s.subst ![sxy, Term.var 2]] := rfl

@[simp] theorem subtrMalcevTerm_realize {L : Language.{u, v}} (s : L.Term (Fin 2))
    {M : Type w} [L.Structure M] (a b c : M) :
    (subtrMalcevTerm s).realize ![a, b, c] =
      s.realize ![s.realize ![s.realize ![s.realize ![a, b], b], a],
        s.realize ![s.realize ![a, b], c]] := by
  have hr (t₁ t₂ : L.Term (Fin 3)) (v : Fin 3 → M) :
      (s.subst ![t₁, t₂]).realize v = s.realize ![t₁.realize v, t₂.realize v] := by
    rw [Term.realize_subst]
    exact congrArg s.realize (funext fun i ↦ by fin_cases i <;> rfl)
  rw [subtrMalcevTerm_def]
  simp only [hr, Term.realize_var]
  rfl

private lemma eq_of_subtr_eq_one {L : Language.{u, v}} {one : L.Term Empty}
    {s : L.Term (Fin 2)} {M : Type w} [L.Structure M] (hOrd : IsCongruenceOrderableOn L one M)
    (hs : IsPointedSubtractiveTermOn L one s M) (hs1 : ∀ x : M, s.realize ![x, oneVal one M] = x)
    {a b : M} (hab : s.realize ![a, b] = oneVal one M) : a = b := by
  let _ : PartialOrder M := congPartialOrder hOrd
  refine le_antisymm (hs.congLe_of_eq_one hab) ?_
  change congLe L one b a
  rw [congLe_iff_rel]
  let θ := Congruence.principal (L := L) (oneVal one M) b
  have h := θ.realize_term_equiv s (v₁ := ![a, b]) (v₂ := ![a, oneVal one M]) fun i ↦ by
    fin_cases i; exacts [θ.refl a, θ.symm (Congruence.self_principal (oneVal one M) b)]
  rwa [hab, hs1 a] at h

/-- When `V` is orderable and `s` is subtractive with `V ⊨ s(x, 1) = x`, `subtrMalcevTerm s`
is a Mal'cev term on every `M ∈ V` (`thm:subtr-order-CD-CP`, part 1). -/
theorem isMalcevTermOn_subtrMalcevTerm {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hs1 : ∀ M ∈ V, ∀ x : M, s.realize ![x, oneVal one M] = x)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) :
    IsMalcevTermOnPointed L M (subtrMalcevTerm s) := by
  refine ⟨fun x z ↦ ?_, fun x z ↦ ?_⟩
  · simp only [subtrMalcevTerm_realize, (hs M hM).diag x, (hs M hM).one_left x,
      (hs M hM).one_left z]
  · simp only [subtrMalcevTerm_realize]
    set u := s.realize ![s.realize ![x, z], z]
    set w := s.realize ![s.realize ![u, x], u]
    let θ₁ := Congruence.principal (L := L) (oneVal one M) x
    have hxu : congLe L one x u := by
      rw [congLe_iff_rel]
      have hu := θ₁.realize_term_equiv s (v₁ := ![s.realize ![x, z], z])
        (v₂ := ![s.realize ![oneVal one M, z], z]) fun i ↦ by
        fin_cases i
        · refine θ₁.realize_term_equiv s (v₁ := ![x, z]) (v₂ := ![oneVal one M, z]) fun j ↦ ?_
          fin_cases j; exacts [θ₁.symm (Congruence.self_principal _ _), θ₁.refl z]
        · exact θ₁.refl z
      rw [(hs M hM).one_left z, (hs M hM).diag z] at hu; exact θ₁.symm hu
    have hxw : congLe L one x w := by
      rw [congLe_iff_rel]
      have hx1 : θ₁ x (oneVal one M) := θ₁.symm (Congruence.self_principal _ _)
      have hu1 : θ₁ u (oneVal one M) := θ₁.symm (congLe_iff_rel.mp hxu)
      have hw := θ₁.realize_term_equiv s (v₁ := ![s.realize ![u, x], u])
        (v₂ := ![s.realize ![oneVal one M, oneVal one M], oneVal one M]) fun i ↦ by
        fin_cases i
        · refine θ₁.realize_term_equiv s (v₁ := ![u, x])
            (v₂ := ![oneVal one M, oneVal one M]) fun j ↦ ?_
          fin_cases j; exacts [hu1, hx1]
        · exact hu1
      rw [(hs M hM).diag _, (hs M hM).diag _] at hw; exact θ₁.symm hw
    let θw := Congruence.principal (L := L) (oneVal one M) w
    let q := θw.quotMk
    have hQ : Bundled.of (c := L.Structure) θw.Quotient ∈ V := hV.quotient_mem hM θw
    have hw_q : q w = oneVal one θw.Quotient := by
      rw [← HomClass.map_oneVal q one, Congruence.quotMk_eq_iff]
      exact θw.symm (Congruence.self_principal _ _)
    have hsu_q : s.realize ![q u, q x] = q u := by
      apply eq_of_subtr_eq_one (hOrd _ hQ) ((hs M hM).quotient θw) (hs1 _ hQ)
      rw [HomClass.realize_term_fin2 q, HomClass.realize_term_fin2 q]; exact hw_q
    have hqx_le_qu : congLe L one (q x) (q u) := HomClass.map_congLe q one hxu
    have hqu_le_qx : congLe L one (q u) (q x) := by
      rw [congLe_iff_rel]
      let θu := Congruence.principal (L := L) (oneVal one θw.Quotient) (q u)
      have h := θu.realize_term_equiv s (v₁ := ![oneVal one θw.Quotient, q x])
        (v₂ := ![q u, q x]) fun i ↦ by
        fin_cases i; exacts [Congruence.self_principal _ _, θu.refl (q x)]
      rw [((hs M hM).quotient θw).one_left (q x), hsu_q] at h
      exact θu.trans (Congruence.self_principal _ _) (θu.symm h)
    have hqux : q u = q x :=
      let _ : PartialOrder θw.Quotient := congPartialOrder (hOrd _ hQ)
      le_antisymm hqu_le_qx hqx_le_qu
    have hqx1 : q x = oneVal one θw.Quotient := by
      calc q x = s.realize ![oneVal one θw.Quotient, q x] :=
            (((hs M hM).quotient θw).one_left (q x)).symm
        _ = s.realize ![s.realize ![q x, q x], q x] := by
            rw [((hs M hM).quotient θw).diag (q x)]
        _ = s.realize ![s.realize ![q u, q x], q u] := by rw [hqux]
        _ = q w := by rw [HomClass.realize_term_fin2 q, HomClass.realize_term_fin2 q]
        _ = oneVal one θw.Quotient := hw_q
    have hwx : congLe L one w x := by
      rw [congLe_iff_rel]
      exact Congruence.quotMk_eq_iff.mp ((HomClass.map_oneVal q one).trans hqx1.symm)
    let _ : PartialOrder M := congPartialOrder (hOrd M hM)
    exact le_antisymm hwx hxw

/-- **Congruence Permutability from `s(x, 1) = x`** (`thm:subtr-order-CD-CP`, part 1):
an orderable variety with a subtractive term `s` satisfying `s(x, 1) = x` is congruence
permutable. -/
theorem thm_subtr_order_CP {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hs1 : ∀ M ∈ V, ∀ x : M, s.realize ![x, oneVal one M] = x) :
    IsCongrPermutableClass V :=
  fun _ hM ↦ (isMalcevTermOn_subtrMalcevTerm one s hV hOrd hs hs1 hM).isCongrPermutable

private lemma isPolyOp_term_fin2 {L : Language.{u, v}} (s : L.Term (Fin 2)) (M : Type w)
    [L.Structure M] :
    IsPolyOp L (fun a (u : Fin 1 → M) ↦ s.realize ![a, u 0]) := by
  induction s with
  | var i =>
    fin_cases i
    · simpa using (IsPolyOp.fst : IsPolyOp L (fun (a : M) (_ : Fin 1 → M) ↦ a))
    · simpa using (IsPolyOp.proj (0 : Fin 1) : IsPolyOp L (fun (_ : M) (u : Fin 1 → M) ↦ u 0))
  | func f ts ih =>
    simpa only [Term.realize_func] using IsPolyOp.funMap f ih

/-- **Idempotence of Principal Commutators** (`thm:subtr-order-CD-CP`, part 2 claim): when
`V ⊨ s(x, 1) = 1`, `[θ(1, a), θ(1, a)] = θ(1, a)` for every `M ∈ V` and `a : M`. -/
theorem commutator_principal_one_self {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {V : Set (Bundled.{w} L.Structure)}
    (hs : IsPointedSubtractiveTerm L one s V)
    (hs1 : ∀ M ∈ V, ∀ x : M, s.realize ![x, oneVal one M] = oneVal one M)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (a : M) :
    let θ := Congruence.principal (L := L) (oneVal one M) a
    θ.commutator θ = θ := by
  intro θ
  refine le_antisymm (Congruence.commutator_le_left θ θ) (Congruence.principal_le_iff.mpr ?_)
  have hcm := Congruence.centralizesMod_commutator θ θ
  rw [centralizesMod_iff] at hcm
  have hptc := hcm 1 (fun x u ↦ s.realize ![x, u 0]) (isPolyOp_term_fin2 s M)
  rw [polyTermCondition_iff] at hptc
  have hrel : (θ.commutator θ) (s.realize ![a, oneVal one M]) (s.realize ![a, a]) := by
    rw [hs1 M hM a, (hs M hM).diag a]; exact (θ.commutator θ).refl _
  have hcon := hptc (θ.symm (Congruence.self_principal (oneVal one M) a))
    (u := ![oneVal one M]) (v := ![a])
    (fun i ↦ by fin_cases i; exact Congruence.self_principal _ _) hrel
  simpa only [Matrix.cons_val_zero, (hs M hM).diag _, (hs M hM).one_left a] using hcon

/-- **Global Commutator Idempotence** (`thm:subtr-order-CD-CP`, part 2): when `V` is orderable
and `V ⊨ s(x, 1) = 1`, `[α, α] = α` for every `M ∈ V` and `α : L.Congruence M`. -/
theorem commutator_self_eq {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hs1 : ∀ M ∈ V, ∀ x : M, s.realize ![x, oneVal one M] = oneVal one M)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (α : L.Congruence M) :
    α.commutator α = α := by
  refine le_antisymm (Congruence.commutator_le_left α α) ?_
  have hreg : IsOneRegularOn L one M :=
    isOneRegular_of_isCongruenceOrderable_of_isSubtractive one hV hOrd ⟨s, hs⟩ M hM
  rw [isOneRegularOn_iff_eq_biSup_principal] at hreg
  conv_lhs => rw [hreg α]
  refine iSup₂_le fun a ha ↦ ?_
  rw [← commutator_principal_one_self one s hs hs1 hM a]
  exact Congruence.commutator_mono (Congruence.principal_le_iff.mpr ha)
    (Congruence.principal_le_iff.mpr ha)

/-- **Congruence Distributivity from `s(x, 1) = 1`** (`thm:subtr-order-CD-CP`, part 2):
an orderable variety with a subtractive term `s` satisfying `s(x, 1) = 1` is congruence
distributive. -/
theorem thm_subtr_order_CD {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hs1 : ∀ M ∈ V, ∀ x : M, s.realize ![x, oneVal one M] = oneVal one M) :
    IsCongruenceDistributiveClass V := by
  intro M hM
  rw [isCongruenceDistributive_iff, isDistribLattice_iff_inf_sup_left]
  intro α β γ
  refine le_antisymm ?_
    (sup_le (inf_le_inf_left α le_sup_left) (inf_le_inf_left α le_sup_right))
  have hreg : IsOneRegularOn L one M :=
    isOneRegular_of_isCongruenceOrderable_of_isSubtractive one hV hOrd ⟨s, hs⟩ M hM
  rw [isOneRegularOn_iff_le] at hreg
  refine hreg _ _ fun x ⟨hαx, hsup⟩ ↦ ?_
  rw [sup_comm] at hsup
  obtain ⟨w, hβw, hγwx⟩ := ((hs M hM).sup_one_rel_iff γ β x).mp hsup
  let v := s.realize ![s.realize ![w, x], x]
  have hαv : α (oneVal one M) v := by
    have h := α.realize_term_equiv s (v₁ := ![s.realize ![w, x], x])
      (v₂ := ![s.realize ![w, oneVal one M], oneVal one M]) fun i ↦ by
      fin_cases i
      · refine α.realize_term_equiv s (v₁ := ![w, x]) (v₂ := ![w, oneVal one M]) fun j ↦ ?_
        fin_cases j; exacts [α.refl w, α.symm hαx]
      · exact α.symm hαx
    rw [hs1 M hM w, (hs M hM).diag _] at h; exact α.symm h
  have hβv : β (oneVal one M) v := by
    have h := β.realize_term_equiv s (v₁ := ![s.realize ![w, x], x])
      (v₂ := ![s.realize ![oneVal one M, x], x]) fun i ↦ by
      fin_cases i
      · refine β.realize_term_equiv s (v₁ := ![w, x]) (v₂ := ![oneVal one M, x]) fun j ↦ ?_
        fin_cases j; exacts [β.symm hβw, β.refl x]
      · exact β.refl x
    rw [(hs M hM).one_left x, (hs M hM).diag x] at h; exact β.symm h
  have hγvx : γ v x := by
    have h := γ.realize_term_equiv s (v₁ := ![s.realize ![w, x], x])
      (v₂ := ![s.realize ![x, x], x]) fun i ↦ by
      fin_cases i
      · refine γ.realize_term_equiv s (v₁ := ![w, x]) (v₂ := ![x, x]) fun j ↦ ?_
        fin_cases j; exacts [hγwx, γ.refl x]
      · exact γ.refl x
    rwa [(hs M hM).diag x, (hs M hM).one_left x] at h
  exact ((α ⊓ β) ⊔ (α ⊓ γ)).trans
    ((le_sup_left : α ⊓ β ≤ (α ⊓ β) ⊔ (α ⊓ γ)) ⟨hαv, hβv⟩)
    ((le_sup_right : α ⊓ γ ≤ (α ⊓ β) ⊔ (α ⊓ γ)) ⟨α.trans (α.symm hαv) hαx, hγvx⟩)

/-- The `{→, 1}`-structure `(M; s, 1)` induced by a closed constant term `one` and a binary
term `s` on `M`. -/
@[expose, instance_reducible]
def hilbertStructureOfTerm {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    (M : Type w) [L.Structure M] : hilbertLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 0, .one => oneVal one M
    | 2, .imp => s.realize x
  RelMap {_} r := Empty.elim r

@[simp] theorem hilbertStructureOfTerm_funMap_one {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) (M : Type w) [L.Structure M] (x : Fin 0 → M) :
    @Structure.funMap hilbertLanguage M (hilbertStructureOfTerm one s M) 0 HilbertOp.one x =
      oneVal one M := rfl

@[simp] theorem hilbertStructureOfTerm_funMap_imp {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) (M : Type w) [L.Structure M] (x : Fin 2 → M) :
    @Structure.funMap hilbertLanguage M (hilbertStructureOfTerm one s M) 2 HilbertOp.imp x =
      s.realize x := rfl

@[simp] theorem hilbertStructureOfTerm_oneVal {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) (M : Type w) [L.Structure M] :
    @oneVal hilbertLanguage hilbertOneTerm M (hilbertStructureOfTerm one s M) = oneVal one M := by
  let _ := hilbertStructureOfTerm one s M
  rw [oneVal_def, hilbertOneTerm_def]
  exact Term.realize_constants.trans rfl

private def congr_hilbertStructureOfTerm_of_congr {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {M : Type w} [L.Structure M] (c : L.Congruence M) :
    @Congruence hilbertLanguage M (hilbertStructureOfTerm one s M) :=
  let _ := hilbertStructureOfTerm one s M
  { toSetoid := c.toSetoid
    fun_equiv' := fun {_} f {_ _} h ↦ by
      cases f
      · exact c.refl (oneVal one M)
      · exact c.realize_term_equiv s h }

private lemma hilbertCongruence_rel_iff_imp_one {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {M : Type w} [L.Structure M]
    (hH : let _ := hilbertStructureOfTerm one s M; IsHilbertStructure M)
    (φ : @Congruence hilbertLanguage M (hilbertStructureOfTerm one s M)) (x y : M) :
    φ x y ↔ φ (oneVal one M) (s.realize ![x, y]) ∧ φ (oneVal one M) (s.realize ![y, x]) := by
  let _ := hilbertStructureOfTerm one s M
  have hS := hH
  constructor
  · intro hxy
    refine ⟨?_, ?_⟩
    · have h := φ.fun_equiv (f := HilbertOp.imp) (x := ![x, y]) (y := ![y, y]) fun i ↦ by
        fin_cases i; exacts [hxy, φ.refl y]
      change φ (s.realize ![x, y]) (s.realize ![y, y]) at h
      rw [show s.realize ![y, y] = oneVal one M from hS.imp_self y] at h; exact φ.symm h
    · have h := φ.fun_equiv (f := HilbertOp.imp) (x := ![y, x]) (y := ![x, x]) fun i ↦ by
        fin_cases i; exacts [φ.symm hxy, φ.refl x]
      change φ (s.realize ![y, x]) (s.realize ![x, x]) at h
      rw [show s.realize ![x, x] = oneVal one M from hS.imp_self x] at h; exact φ.symm h
  · rintro ⟨hxy, hyx⟩
    let Q := φ.Quotient
    have hq2 (a b : M) :
        Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![φ.quotMk a, φ.quotMk b] =
          φ.quotMk (s.realize ![a, b]) := by
      have hv : (![φ.quotMk a, φ.quotMk b] : Fin 2 → Q) = fun i ↦ φ.quotMk (![a, b] i) :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hv]
      exact φ.funMap_quotMk (HilbertOp.imp : hilbertLanguage.Functions 2) ![a, b]
    have hq0 : Structure.funMap (L := hilbertLanguage) HilbertOp.one (default : Fin 0 → Q) =
        φ.quotMk (oneVal one M) := by
      have hv : (default : Fin 0 → Q) = fun i ↦ φ.quotMk ((default : Fin 0 → M) i) :=
        funext fun i ↦ i.elim0
      rw [hv]
      exact φ.funMap_quotMk (HilbertOp.one : hilbertLanguage.Functions 0) (default : Fin 0 → M)
    have hH_Q : IsHilbertStructure Q := by
      refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q₁ q₂ q₃ ↦ ?_, fun q₁ q₂ ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := φ.quotMk_surjective q
        rw [hq2, hq0]; exact congrArg φ.quotMk (hS.imp_self a)
      · obtain ⟨a, rfl⟩ := φ.quotMk_surjective q
        rw [hq0, hq2]; exact congrArg φ.quotMk (hS.one_imp a)
      · obtain ⟨a, rfl⟩ := φ.quotMk_surjective q₁
        obtain ⟨b, rfl⟩ := φ.quotMk_surjective q₂
        obtain ⟨c, rfl⟩ := φ.quotMk_surjective q₃
        simp only [hq2]; exact congrArg φ.quotMk (hS.imp_distrib a b c)
      · obtain ⟨a, rfl⟩ := φ.quotMk_surjective q₁
        obtain ⟨b, rfl⟩ := φ.quotMk_surjective q₂
        simp only [hq2]; exact congrArg φ.quotMk (hS.imp_comm_antisymm a b)
    let HQ : Order.HilbertAlgebra Q := hilbertAlgebraOfStructure Q
    have h1 : @HImp.himp Q HQ.toHImp (φ.quotMk x) (φ.quotMk y) = @Top.top Q HQ.toTop := by
      change Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![φ.quotMk x, φ.quotMk y] =
        Structure.funMap (L := hilbertLanguage) HilbertOp.one default
      rw [hq2, hq0, φ.quotMk_eq_iff]; exact φ.symm hxy
    have h2 : @HImp.himp Q HQ.toHImp (φ.quotMk y) (φ.quotMk x) = @Top.top Q HQ.toTop := by
      change Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![φ.quotMk y, φ.quotMk x] =
        Structure.funMap (L := hilbertLanguage) HilbertOp.one default
      rw [hq2, hq0, φ.quotMk_eq_iff]; exact φ.symm hyx
    exact φ.quotMk_eq_iff.mp (@Order.HilbertAlgebra.eq_of_himp_eq_top Q HQ _ _ h1 h2)

private def hilbertCongruenceOfFilter {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {M : Type w} [L.Structure M]
    (hH : let _ := hilbertStructureOfTerm one s M; IsHilbertStructure M)
    (F : @Order.HilbertFilter M
      (@hilbertAlgebraOfStructure M (hilbertStructureOfTerm one s M) hH)) :
    @Congruence hilbertLanguage M (hilbertStructureOfTerm one s M) :=
  let _ := hilbertStructureOfTerm one s M
  let _ : Order.HilbertAlgebra M := hilbertAlgebraOfStructure M
  let φ₀ : Order.HilbertCongruence M := F.toCongruence
  { toSetoid := φ₀.toSetoid
    fun_equiv' := fun {_} f {x y} h ↦ by
      cases f
      · exact φ₀.refl _
      · have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
        have hy : y = ![y 0, y 1] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hx, hy]
        exact φ₀.himp_equiv (h 0) (h 1) }

private lemma hilbertCongruence_principal_one_rel_iff {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {M : Type w} [L.Structure M]
    (hH : let _ := hilbertStructureOfTerm one s M; IsHilbertStructure M) (a b : M) :
    @Congruence.principal hilbertLanguage M (hilbertStructureOfTerm one s M) (oneVal one M) a
        (oneVal one M) b ↔
      s.realize ![a, b] = oneVal one M := by
  let _ := hilbertStructureOfTerm one s M
  have hS := hH
  let _ : Order.HilbertAlgebra M := hilbertAlgebraOfStructure M
  constructor
  · intro hrel
    let d := hilbertCongruenceOfFilter one s hS (Order.HilbertFilter.principal a)
    have hd_iff (u v : M) : d u v ↔ s.realize ![a, s.realize ![u, v]] = oneVal one M ∧
        s.realize ![a, s.realize ![v, u]] = oneVal one M :=
      (Order.HilbertFilter.toCongruence_rel (Order.HilbertFilter.principal a) u v).trans
        (and_congr Order.HilbertFilter.mem_principal Order.HilbertFilter.mem_principal)
    have htop : s.realize ![a, oneVal one M] = oneVal one M := Order.HilbertAlgebra.himp_top a
    have hd1a : d (oneVal one M) a := (hd_iff (oneVal one M) a).mpr
      ⟨by rw [show s.realize ![oneVal one M, a] = a from hS.one_imp a]; exact hS.imp_self a,
       by rw [htop, htop]⟩
    have hle : Congruence.principal (L := hilbertLanguage) (oneVal one M) a ≤ d :=
      Congruence.principal_le_iff.mpr hd1a
    have hb := ((hd_iff (oneVal one M) b).mp (hle hrel)).1
    rwa [show s.realize ![oneVal one M, b] = b from hS.one_imp b] at hb
  · intro hab
    let θ := Congruence.principal (L := hilbertLanguage) (oneVal one M) a
    have h := θ.fun_equiv (f := HilbertOp.imp) (x := ![oneVal one M, b]) (y := ![a, b]) fun i ↦ by
      fin_cases i; exacts [Congruence.self_principal (oneVal one M) a, θ.refl b]
    change θ (s.realize ![oneVal one M, b]) (s.realize ![a, b]) at h
    rw [show s.realize ![oneVal one M, b] = b from hS.one_imp b, hab] at h
    exact θ.symm h

private lemma oprema_c1_to_c2 {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V)
    (h1 : ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M) :
    IsPointedSubtractiveTerm L one s V ∧
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
        ∀ a b : M, s.realize ![a, b] = op → a = oneVal one M := by
  have hsub : IsPointedSubtractiveTerm L one s V := by
    refine fun M hM ↦ ⟨fun x ↦ (h1 M hM x x).mp le_rfl, fun x ↦ ?_⟩
    apply hOrd M hM
    refine le_antisymm ?_ ?_ <;> rw [Congruence.principal_le_iff]
    · let θ := Congruence.principal (L := L) (oneVal one M) x
      have h := θ.realize_term_equiv s (v₁ := ![oneVal one M, x])
        (v₂ := ![oneVal one M, oneVal one M]) fun i ↦ by
        fin_cases i; exacts [θ.refl _, θ.symm (Congruence.self_principal _ _)]
      rw [(h1 M hM (oneVal one M) (oneVal one M)).mp le_rfl] at h
      exact θ.symm h
    · let θ := Congruence.principal (L := L) (oneVal one M) (s.realize ![oneVal one M, x])
      have hQ : Bundled.of (c := L.Structure) θ.Quotient ∈ V := hV.quotient_mem hM θ
      have hsq : s.realize ![oneVal one θ.Quotient, θ.quotMk x] = oneVal one θ.Quotient := by
        rw [← HomClass.map_oneVal θ.quotMk one, HomClass.realize_term_fin2 θ.quotMk,
          Congruence.quotMk_eq_iff]
        exact θ.symm (Congruence.self_principal _ _)
      have hle := (h1 _ hQ (oneVal one θ.Quotient) (θ.quotMk x)).mpr hsq
      change Congruence.principal (L := L) (oneVal one θ.Quotient) (θ.quotMk x) ≤
        Congruence.principal (L := L) (oneVal one θ.Quotient) (oneVal one θ.Quotient) at hle
      rw [Congruence.principal_self, le_bot_iff] at hle
      have hx_eq : θ.quotMk x = oneVal one θ.Quotient :=
        (Congruence.bot_rel.mp (hle ▸ Congruence.self_principal _ _)).symm
      rw [← HomClass.map_oneVal θ.quotMk one, Congruence.quotMk_eq_iff] at hx_eq
      exact θ.symm hx_eq
  refine ⟨hsub, fun M hM _ op hop a b hsab ↦ by_contra fun ha ↦ ?_⟩
  rw [isOpremum_iff] at hop
  let θ := Congruence.principal (L := L) (oneVal one M) a
  have h1op : θ (oneVal one M) op := congLe_iff_rel.mp (hop.2 a ha)
  have h := θ.realize_term_equiv s (v₁ := ![a, b]) (v₂ := ![oneVal one M, b]) fun i ↦ by
    fin_cases i; exacts [θ.symm (Congruence.self_principal _ _), θ.refl b]
  rw [hsab, (hsub M hM).one_left b] at h
  have hsab1 : s.realize ![a, b] = oneVal one M :=
    (h1 M hM a b).mp (congLe_iff_rel.mpr (θ.trans h1op h))
  exact hop.1 (hsab.symm.trans hsab1)

private lemma exists_cm_mem_one_not_imp_of_not_rel {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (h2 : ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
      ∀ a b : M, s.realize ![a, b] = op → a = oneVal one M)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) {c₀ : L.Congruence M} {a b : M}
    (hnot : ¬ c₀ (oneVal one M) (s.realize ![a, b])) :
    ∃ ν : CmPoset L M,
      c₀ ≤ ν.1 ∧ ν.1 (oneVal one M) a ∧ ¬ ν.1 (oneVal one M) (s.realize ![a, b]) := by
  obtain ⟨ν, hν⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := c₀) hnot
  have hν_max := Congruence.maximal_not_rel_of_maximal_ge_not_rel hν
  have hν_cm : IsCompletelyMeetIrred ν :=
    Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν
  have hν_SI : IsSubdirectlyIrreducible L ν.Quotient :=
    Congruence.isSubdirectlyIrreducible_quotient_of_maximal_ge_not_rel hν
  let mon : L.Congruence ν.Quotient :=
    ν.correspondence ⟨ν ⊔ Congruence.principal (oneVal one M) (s.realize ![a, b]), le_sup_left⟩
  have hmon : mon.IsMonolith :=
    Congruence.isMonolith_correspondence_sup_principal_of_maximal_not_rel hν_max
  have hop_ne : ν.quotMk (s.realize ![a, b]) ≠ oneVal one ν.Quotient := by
    intro heq
    rw [← HomClass.map_oneVal ν.quotMk one, Congruence.quotMk_eq_iff] at heq
    exact hν.prop.2 (ν.symm heq)
  have hop_rel : mon (oneVal one ν.Quotient) (ν.quotMk (s.realize ![a, b])) := by
    rw [← HomClass.map_oneVal ν.quotMk one]
    exact (Congruence.quotCongruence_toQuotient le_sup_left _ _).mpr
      ((le_sup_right : Congruence.principal (oneVal one M) (s.realize ![a, b]) ≤ _)
        (Congruence.self_principal _ _))
  have hop := isOpremum_of_isMonolith hmon hop_ne hop_rel
  have ha_q : ν.quotMk a = oneVal one ν.Quotient :=
    h2 _ (hV.quotient_mem hM ν) hν_SI _ hop (ν.quotMk a) (ν.quotMk b)
      (HomClass.realize_term_fin2 ν.quotMk s a b)
  exact ⟨⟨ν, hν_cm⟩, hν.prop.1,
    ν.quotMk_eq_iff.mp ((HomClass.map_oneVal ν.quotMk one).trans ha_q.symm), hν.prop.2⟩

private lemma oprema_c2_to_c3 {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V)
    (h2 : IsPointedSubtractiveTerm L one s V ∧
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
        ∀ a b : M, s.realize ![a, b] = op → a = oneVal one M) :
    ∀ M ∈ V, let _ := hilbertStructureOfTerm one s M
      IsHilbertStructure M ∧
        ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
          (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α) := by
  intro M hM
  let _ := hilbertStructureOfTerm one s M
  have hM_sub : IsPointedSubtractiveTermOn L one s M := h2.1 M hM
  have hmap_imp (a b : M) :
      heytingMapM one M (s.realize ![a, b]) = heytingMapM one M a ⇨ heytingMapM one M b := by
    apply OrderDual.ofDual.injective
    apply UpperSet.ext
    ext μ
    simp only [SetLike.mem_coe, mem_heytingMapM_iff, UpperSet.mem_ofDual_himp_iff]
    refine ⟨fun hμ ν hμν hνa ↦ ?_, fun h ↦ by_contra fun hnot ↦ ?_⟩
    · have hcon := ν.1.realize_term_equiv s (v₁ := ![a, b]) (v₂ := ![oneVal one M, b]) fun i ↦ by
        fin_cases i; exacts [ν.1.symm hνa, ν.1.refl b]
      rw [hM_sub.one_left b] at hcon; exact ν.1.trans (hμν hμ) hcon
    · obtain ⟨ν, hμν, hνa, hνnot⟩ :=
        exists_cm_mem_one_not_imp_of_not_rel one s hV h2.2 hM hnot
      have hνb : ν.1 (oneVal one M) b := h hμν hνa
      have hcon := ν.1.realize_term_equiv s (v₁ := ![a, b])
        (v₂ := ![oneVal one M, oneVal one M]) fun i ↦ by
        fin_cases i; exacts [ν.1.symm hνa, ν.1.symm hνb]
      rw [hM_sub.diag (oneVal one M)] at hcon
      exact hνnot (ν.1.symm hcon)
  have hHilb : IsHilbertStructure M := by
    let H := Order.HilbertAlgebra.ofGeneralizedHeytingAlgebra
      (H := OrderDual (UpperSet (CmPoset L M)))
    have hinj := heytingMapM_injective one (hOrd M hM)
    refine ⟨fun x ↦ hinj ?_, fun x ↦ hinj ?_, fun x y z ↦ hinj ?_, fun x y ↦ hinj ?_⟩
    · simp only [hilbertStructureOfTerm_funMap_imp, hilbertStructureOfTerm_funMap_one,
        hmap_imp, heytingMapM_oneVal]
      exact H.himp_self (heytingMapM one M x)
    · simp only [hilbertStructureOfTerm_funMap_imp, hilbertStructureOfTerm_funMap_one,
        hmap_imp, heytingMapM_oneVal]
      exact H.top_himp (heytingMapM one M x)
    · simp only [hilbertStructureOfTerm_funMap_imp, hmap_imp]
      exact H.himp_distrib (heytingMapM one M x) (heytingMapM one M y) (heytingMapM one M z)
    · simp only [hilbertStructureOfTerm_funMap_imp, hmap_imp]
      exact H.himp_comm_antisymm (heytingMapM one M x) (heytingMapM one M y)
  refine ⟨hHilb, fun α ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨congr_hilbertStructureOfTerm_of_congr one s c, hc⟩, ?_⟩⟩
  rintro ⟨φ, rfl⟩
  let θL (a : M) : L.Congruence M := Congruence.principal (L := L) (oneVal one M) a
  let θH (a : M) : hilbertLanguage.Congruence M :=
    Congruence.principal (L := hilbertLanguage) (oneVal one M) a
  have hpri (a x y : M) : θL a x y ↔ θH a x y := by
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · have h1rel (u v : M) (huv : θL a u v) : θL a (oneVal one M) (s.realize ![u, v]) := by
        have h := (θL a).realize_term_equiv s (v₁ := ![u, v]) (v₂ := ![v, v]) fun i ↦ by
          fin_cases i; exacts [huv, (θL a).refl v]
        rw [hM_sub.diag v] at h; exact (θL a).symm h
      have h_imp (b : M) (h1b : θL a (oneVal one M) b) : θH a (oneVal one M) b := by
        rw [hilbertCongruence_principal_one_rel_iff one s hHilb a b]
        by_contra hsab
        have hbot_not : ¬ (⊥ : L.Congruence M) (oneVal one M) (s.realize ![a, b]) := by
          rw [Congruence.bot_rel]; exact Ne.symm hsab
        obtain ⟨ν, _, hνa, hνnot⟩ :=
          exists_cm_mem_one_not_imp_of_not_rel one s hV h2.2 hM hbot_not
        have hνb : ν.1 (oneVal one M) b := (Congruence.principal_le_iff.mpr hνa) h1b
        have hcon := ν.1.realize_term_equiv s (v₁ := ![a, b])
          (v₂ := ![oneVal one M, oneVal one M]) fun i ↦ by
          fin_cases i; exacts [ν.1.symm hνa, ν.1.symm hνb]
        rw [hM_sub.diag (oneVal one M)] at hcon
        exact hνnot (ν.1.symm hcon)
      exact (hilbertCongruence_rel_iff_imp_one one s hHilb (θH a) x y).mpr
        ⟨h_imp _ (h1rel x y hxy), h_imp _ (h1rel y x ((θL a).symm hxy))⟩
    · have hle : θH a ≤ congr_hilbertStructureOfTerm_of_congr one s (θL a) :=
        Congruence.principal_le_iff.mpr (Congruence.self_principal (L := L) (oneVal one M) a)
      exact hle hxy
  let c : L.Congruence M := ⨆ p : {a : M // φ (oneVal one M) a}, θL p.1
  let d : hilbertLanguage.Congruence M := ⨆ p : {a : M // φ (oneVal one M) a}, θH p.1
  have hd : d = φ := by
    refine le_antisymm (iSup_le fun p ↦ Congruence.principal_le_iff.mpr p.2) fun x y hxy ↦ ?_
    obtain ⟨h1xy, h1yx⟩ := (hilbertCongruence_rel_iff_imp_one one s hHilb φ x y).mp hxy
    refine (hilbertCongruence_rel_iff_imp_one one s hHilb d x y).mpr ⟨?_, ?_⟩
    · exact le_iSup (fun p : {a : M // φ (oneVal one M) a} ↦ θH p.1) ⟨s.realize ![x, y], h1xy⟩
        (Congruence.self_principal (L := hilbertLanguage) (oneVal one M) (s.realize ![x, y]))
    · exact le_iSup (fun p : {a : M // φ (oneVal one M) a} ↦ θH p.1) ⟨s.realize ![y, x], h1yx⟩
        (Congruence.self_principal (L := hilbertLanguage) (oneVal one M) (s.realize ![y, x]))
  refine ⟨c, Setoid.ext fun x y ↦ ?_⟩
  change c x y ↔ φ x y
  rw [← hd, Congruence.iSup_rel_iff_reflTransGen, Congruence.iSup_rel_iff_reflTransGen]
  simp only [hpri]

private lemma oprema_c3_to_c1 {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)}
    (h3 : ∀ M ∈ V, let _ := hilbertStructureOfTerm one s M
      IsHilbertStructure M ∧
        ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
          (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α)) :
    ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M := by
  intro M hM a b
  obtain ⟨hHilb, hcon⟩ := h3 M hM
  let _ := hilbertStructureOfTerm one s M
  let θL := Congruence.principal (L := L) (oneVal one M) a
  let θH := Congruence.principal (L := hilbertLanguage) (oneVal one M) a
  have hθ : θL.toSetoid = θH.toSetoid := by
    obtain ⟨c, hc⟩ := (hcon θH.toSetoid).mpr ⟨θH, rfl⟩
    have hce (x y : M) : c x y ↔ θH x y := by
      simpa only [Congruence.toSetoid_rel] using Setoid.ext_iff.mp hc x y
    have hL_le : θL ≤ c :=
      Congruence.principal_le_iff.mpr ((hce _ _).mpr (Congruence.self_principal _ _))
    have hH_le : θH ≤ congr_hilbertStructureOfTerm_of_congr one s θL :=
      Congruence.principal_le_iff.mpr (Congruence.self_principal _ _)
    exact Setoid.ext fun x y ↦ ⟨fun hxy ↦ (hce x y).mp (hL_le hxy), fun hxy ↦ hH_le hxy⟩
  have hrel : θL (oneVal one M) b ↔ θH (oneVal one M) b := by
    change θL.toSetoid.r (oneVal one M) b ↔ θH.toSetoid.r (oneVal one M) b; rw [hθ]
  rw [congLe_iff_rel, hrel]
  exact hilbertCongruence_principal_one_rel_iff one s hHilb a b

/-- **Oprema Characterization of Hilbert Terms** (`thm:oprema`): for an orderable variety `V`
and binary term `s`, the following are equivalent:
1. `a ≤ b ↔ s(a, b) = 1` in every `M ∈ V`;
2. `s` is subtractive for `V` and `s(a, b) = op → a = 1` in every SI `M ∈ V`;
3. `(M; s, 1)` is a Hilbert algebra with `Con(M; s, 1) = Con(M)` for every `M ∈ V`. -/
theorem thm_oprema_tfae {L : Language.{u, v}} (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) :
    List.TFAE
      [ ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M,
        IsPointedSubtractiveTerm L one s V ∧
          ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
            ∀ a b : M, s.realize ![a, b] = op → a = oneVal one M,
        ∀ M ∈ V, let _ := hilbertStructureOfTerm one s M
          IsHilbertStructure M ∧
            ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
              (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α) ] := by
  tfae_have 1 → 2 := oprema_c1_to_c2 one s hV hOrd
  tfae_have 2 → 3 := oprema_c2_to_c3 one s hV hOrd
  tfae_have 3 → 1 := oprema_c3_to_c1 one s
  tfae_finish

private lemma lem_unique_hilbert_term_absurd {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} {s r : L.Term (Fin 2)}
    (hs2 : IsPointedSubtractiveTerm L one s V ∧
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
        ∀ a b : M, s.realize ![a, b] = op → a = oneVal one M)
    (hr2 : IsPointedSubtractiveTerm L one r V ∧
      ∀ M ∈ V, IsSubdirectlyIrreducible L M → ∀ op : M, IsOpremum one M op →
        ∀ a b : M, r.realize ![a, b] = op → a = oneVal one M)
    {M : Bundled.{w} L.Structure} (hM : M ∈ V) (hSI : IsSubdirectlyIrreducible L M)
    {op : M} (hop : IsOpremum one M op) (a b : M)
    (hsab : s.realize ![a, b] = oneVal one M) (hrab : r.realize ![a, b] = op) : False := by
  have ha : a = oneVal one M := hr2.2 M hM hSI op hop a b hrab
  have hb : b = op := by
    have hr1b := (hr2.1 M hM).one_left b
    rw [ha, hr1b] at hrab; exact hrab
  have hs1op : s.realize ![oneVal one M, op] = oneVal one M := by rwa [ha, hb] at hsab
  rw [(hs2.1 M hM).one_left op] at hs1op
  exact ((isOpremum_iff one M op).mp hop).1 hs1op

/-- **Uniqueness of Hilbert Implication Term** (`lem:unique`): in an orderable variety `V`, any
two binary terms characterizing the congruence ordering are identical in `V`. -/
theorem lem_unique_hilbert_term {L : Language.{u, v}} (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hOrd : IsCongruenceOrderable L one V) {s r : L.Term (Fin 2)}
    (hs : ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M)
    (hr : ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ r.realize ![a, b] = oneVal one M) :
    ∀ M ∈ V, ∀ a b : M, s.realize ![a, b] = r.realize ![a, b] := by
  have hs2 := (thm_oprema_tfae one s hV hOrd).out 1 2 |>.mp hs
  have hr2 := (thm_oprema_tfae one r hV hOrd).out 1 2 |>.mp hr
  intro M hM a b
  by_contra hne
  obtain ⟨μ, hμ⟩ := Congruence.exists_maximal_not_rel (L := L) hne
  have hQ : Bundled.of (c := L.Structure) μ.Quotient ∈ V := hV.quotient_mem hM μ
  have hSI : IsSubdirectlyIrreducible L μ.Quotient :=
    Congruence.isSubdirectlyIrreducible_quotient_of_maximal_not_rel hμ
  let mon : L.Congruence μ.Quotient :=
    μ.correspondence ⟨μ ⊔ Congruence.principal (s.realize ![a, b]) (r.realize ![a, b]),
      le_sup_left⟩
  have hmon : mon.IsMonolith :=
    Congruence.isMonolith_correspondence_sup_principal_of_maximal_not_rel hμ
  obtain ⟨⟨op, ⟨hop_ne, hop_iff⟩, _⟩, hsing⟩ := (hOrd _ hQ).monolith_card hmon
  have hop : IsOpremum one μ.Quotient op := isOpremum_of_isMonolith hmon hop_ne
    ((hop_iff op).mpr (Or.inr rfl))
  let qa := μ.quotMk a; let qb := μ.quotMk b
  let qs := s.realize ![qa, qb]; let qr := r.realize ![qa, qb]
  have hqne : qs ≠ qr := fun heq ↦ hμ.prop (Congruence.quotMk_eq_iff.mp (by
    rwa [← HomClass.realize_term_fin2 μ.quotMk s, ← HomClass.realize_term_fin2 μ.quotMk r]))
  have hmon_sr : mon qs qr := by
    rw [show qs = μ.quotMk (s.realize ![a, b]) from HomClass.realize_term_fin2 μ.quotMk s a b,
      show qr = μ.quotMk (r.realize ![a, b]) from HomClass.realize_term_fin2 μ.quotMk r a b]
    exact (Congruence.quotCongruence_toQuotient le_sup_left _ _).mpr
      ((le_sup_right : Congruence.principal (s.realize ![a, b]) (r.realize ![a, b]) ≤ _)
        (Congruence.self_principal _ _))
  have h1qs : mon (oneVal one μ.Quotient) qs :=
    by_contra fun hnot ↦ hqne (hsing qs hnot qr hmon_sr)
  have h1qr : mon (oneVal one μ.Quotient) qr := mon.trans h1qs hmon_sr
  rcases (hop_iff qs).mp h1qs with hs1 | hsop <;>
    rcases (hop_iff qr).mp h1qr with hr1 | hrop
  · exact hqne (hs1.trans hr1.symm)
  · exact lem_unique_hilbert_term_absurd one hs2 hr2 hQ hSI hop qa qb hs1 hrop
  · exact lem_unique_hilbert_term_absurd one hr2 hs2 hQ hSI hop qa qb hr1 hsop
  · exact hqne (hsop.trans hrop.symm)

private lemma hilbertCongruence_principal_eq {L : Language.{u, v}} (one : L.Term Empty)
    (s : L.Term (Fin 2)) {M : Type w} [L.Structure M]
    (hH : let _ := hilbertStructureOfTerm one s M; IsHilbertStructure M) (a b c d : M) :
    @Congruence.principal hilbertLanguage M (hilbertStructureOfTerm one s M) a b c d ↔
      s.realize ![s.realize ![a, b], s.realize ![s.realize ![b, a], s.realize ![c, d]]] =
          oneVal one M ∧
        s.realize ![s.realize ![a, b], s.realize ![s.realize ![b, a], s.realize ![d, c]]] =
          oneVal one M := by
  let _ := hilbertStructureOfTerm one s M
  have hS := hH
  let H : Order.HilbertAlgebra M := hilbertAlgebraOfStructure M
  let F : Order.HilbertFilter M :=
    Order.HilbertFilter.principal (a ⇨ b) ⊔ Order.HilbertFilter.principal (b ⇨ a)
  have hF_iff (u : M) : u ∈ F ↔ (a ⇨ b) ⇨ ((b ⇨ a) ⇨ u) = ⊤ := by
    change u ∈ Order.HilbertFilter.principal (a ⇨ b) ⊔ Order.HilbertFilter.principal (b ⇨ a) ↔ _
    rw [Order.HilbertFilter.mem_sup_principal, Order.HilbertFilter.mem_principal]
  let φ := hilbertCongruenceOfFilter one s hS F
  have hφ_iff (u v : M) : φ u v ↔ u ⇨ v ∈ F ∧ v ⇨ u ∈ F :=
    Order.HilbertFilter.toCongruence_rel F u v
  have hpri_eq : Congruence.principal (L := hilbertLanguage) a b = φ := by
    refine le_antisymm (Congruence.principal_le_iff.mpr ((hφ_iff a b).mpr
      ⟨(le_sup_left : Order.HilbertFilter.principal (a ⇨ b) ≤ F)
          (Order.HilbertFilter.self_mem_principal _),
       (le_sup_right : Order.HilbertFilter.principal (b ⇨ a) ≤ F)
          (Order.HilbertFilter.self_mem_principal _)⟩)) fun x y hxy ↦ ?_
    let θ := Congruence.principal (L := hilbertLanguage) a b
    let G : Order.HilbertFilter M :=
      { carrier := {u : M | θ (oneVal one M) u}
        top_mem' := θ.refl _
        imp_mem' := fun {u v} hu huv ↦ by
          have hcon := θ.fun_equiv (f := HilbertOp.imp) (x := ![oneVal one M, v])
            (y := ![u, v]) fun i ↦ by fin_cases i; exacts [hu, θ.refl v]
          change θ (s.realize ![oneVal one M, v]) (s.realize ![u, v]) at hcon
          rw [show s.realize ![oneVal one M, v] = v from hS.one_imp v] at hcon
          exact θ.trans huv hcon.symm }
    have hdiag (u v : M) (huv : θ u v) : s.realize ![u, v] ∈ G := by
      have h := θ.fun_equiv (f := HilbertOp.imp) (x := ![u, v]) (y := ![v, v]) fun i ↦ by
        fin_cases i; exacts [huv, θ.refl v]
      change θ (s.realize ![u, v]) (s.realize ![v, v]) at h
      rw [show s.realize ![v, v] = oneVal one M from hS.imp_self v] at h
      exact θ.symm h
    have hFG : F ≤ G := sup_le
      (Order.HilbertFilter.principal_le_iff.mpr (hdiag a b (Congruence.self_principal a b)))
      (Order.HilbertFilter.principal_le_iff.mpr
        (hdiag b a (θ.symm (Congruence.self_principal a b))))
    obtain ⟨hxF, hyF⟩ := (hφ_iff x y).mp hxy
    exact (hilbertCongruence_rel_iff_imp_one one s hS θ x y).mpr ⟨hFG hxF, hFG hyF⟩
  rw [hpri_eq, hφ_iff c d, hF_iff (c ⇨ d), hF_iff (d ⇨ c)]
  rfl

/-- **Aglianò's Theorem** (`cor:agliano`): an equational variety `V` is congruence orderable,
subtractive, and has EDPC if and only if there is a unique binary term `s` such that `(M; s, 1)`
is a Hilbert algebra with `Con(M; s, 1) = Con(M)` for every `M ∈ V`. -/
theorem cor_agliano {L : Language.{u, v}} [L.IsAlgebraic] (one : L.Term Empty)
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    (IsCongruenceOrderable L one V ∧ IsPointedSubtractive L one V ∧ HasEDPC V) ↔
      (∃ s : L.Term (Fin 2),
        ∀ M ∈ V, let _ := hilbertStructureOfTerm one s M
          IsHilbertStructure M ∧
            ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
              (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α)) ∧
      (∀ s r : L.Term (Fin 2),
        (∀ M ∈ V, let _ := hilbertStructureOfTerm one s M
          IsHilbertStructure M ∧
            ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
              (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α)) →
        (∀ M ∈ V, let _ := hilbertStructureOfTerm one r M
          IsHilbertStructure M ∧
            ∀ α : Setoid M, (∃ c : L.Congruence M, c.toSetoid = α) ↔
              (∃ c : hilbertLanguage.Congruence M, c.toSetoid = α)) →
        ∀ M ∈ V, ∀ a b : M, s.realize ![a, b] = r.realize ![a, b]) := by
  constructor
  · rintro ⟨hOrd, ⟨s₀, hs₀⟩, hEDPC⟩
    let F := FreeAlgebra V (ULift.{max u w} (Fin 2))
    let FB : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) F
    have hF : FB ∈ V := by
      have hmem : FB ∈ classHSP V := freeAlgebra_mem_classHSP V (ULift.{max u w} (Fin 2))
      rwa [← isEquationalVariety_iff_eq_classHSP.mp hV] at hmem
    let instF : IsDuallyBrouwerian (L.CompactCongruence F) :=
      hV.isDuallyBrouwerian_of_hasEDPC hEDPC hF
    let x := FreeAlgebra.iot V (ULift.{max u w} (Fin 2)) (ULift.up 0)
    let y := FreeAlgebra.iot V (ULift.{max u w} (Fin 2)) (ULift.up 1)
    let δ := dualDiff (CompactCongruence.principal (L := L) (oneVal one F) y)
      (CompactCongruence.principal (L := L) (oneVal one F) x)
    have hsup_y : (Congruence.principal (L := L) (oneVal one F) x ⊔ (δ : L.Congruence F))
        (oneVal one F) y := by
      have hle : CompactCongruence.principal (L := L) (oneVal one F) y ≤
          CompactCongruence.principal (L := L) (oneVal one F) x ⊔ δ :=
        le_sup_dualDiff (CompactCongruence.principal (L := L) (oneVal one F) y)
          (CompactCongruence.principal (L := L) (oneVal one F) x)
      rw [← CompactCongruence.coe_le_coe, CompactCongruence.coe_sup,
        CompactCongruence.coe_principal] at hle
      exact hle (Congruence.self_principal (oneVal one F) y)
    obtain ⟨w, hδw, hxy_w⟩ :=
      ((hs₀ FB hF).sup_one_rel_iff (Congruence.principal (L := L) (oneVal one F) x)
        (δ : L.Congruence F) y).mp hsup_y
    have hδ_eq : δ = CompactCongruence.principal (L := L) (oneVal one F) w := by
      refine le_antisymm ?_ ?_
      · dsimp only [δ]
        rw [dualDiff_le_iff, ← CompactCongruence.coe_le_coe, CompactCongruence.coe_sup,
          CompactCongruence.coe_principal, CompactCongruence.coe_principal,
          CompactCongruence.coe_principal, Congruence.principal_le_iff]
        let θx := Congruence.principal (L := L) (oneVal one F) x
        let θw := Congruence.principal (L := L) (oneVal one F) w
        exact (θx ⊔ θw).trans ((le_sup_right : θw ≤ θx ⊔ θw) (Congruence.self_principal _ _))
          ((le_sup_left : θx ≤ θx ⊔ θw) hxy_w)
      · rw [← CompactCongruence.coe_le_coe, CompactCongruence.coe_principal]
        exact Congruence.principal_le_iff.mpr hδw
    obtain ⟨s_raw, hs_raw⟩ := FreeAlgebra.quotMk_surjective V (ULift.{max u w} (Fin 2)) w
    let s : L.Term (Fin 2) := s_raw.relabel ULift.down
    have hC1 : ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M := by
      intro M hM a b
      let instM : IsDuallyBrouwerian (L.CompactCongruence M) :=
        hV.isDuallyBrouwerian_of_hasEDPC hEDPC hM
      let φ : L.Hom F M := FreeAlgebra.liftOfMem (B := (M : Type (max u w))) hM
        (fun (u : ULift.{max u w} (Fin 2)) ↦ ![a, b] u.down)
      have hφx : φ x = a :=
        FreeAlgebra.liftOfMem_iot (B := (M : Type (max u w))) hM _ (ULift.up 0)
      have hφy : φ y = b :=
        FreeAlgebra.liftOfMem_iot (B := (M : Type (max u w))) hM _ (ULift.up 1)
      have hφw : φ w = s.realize ![a, b] := by
        rw [← hs_raw, FreeAlgebra.liftOfMem_quotMk]; simp only [s, Term.realize_relabel]; rfl
      have hmap : CompactCongruence.principal (L := L) (oneVal one M) (s.realize ![a, b]) =
          dualDiff (CompactCongruence.principal (L := L) (oneVal one M) b)
            (CompactCongruence.principal (L := L) (oneVal one M) a) := by
        calc CompactCongruence.principal (L := L) (oneVal one M) (s.realize ![a, b])
            = (CompactCongruence.principal (L := L) (oneVal one F) w).map φ := by
              rw [CompactCongruence.map_principal, HomClass.map_oneVal φ one, hφw]
          _ = (dualDiff (CompactCongruence.principal (L := L) (oneVal one F) y)
                (CompactCongruence.principal (L := L) (oneVal one F) x)).map φ := by
              rw [← hδ_eq]
          _ = dualDiff (CompactCongruence.principal (L := L) (φ (oneVal one F)) (φ y))
                (CompactCongruence.principal (L := L) (φ (oneVal one F)) (φ x)) :=
              @IsEquationalVariety.map_dualDiff_principal L V hV hEDPC FB M hF hM instF instM
                φ (oneVal one F) x (oneVal one F) y
          _ = dualDiff (CompactCongruence.principal (L := L) (oneVal one M) b)
                (CompactCongruence.principal (L := L) (oneVal one M) a) := by
              rw [HomClass.map_oneVal φ one, hφx, hφy]
      rw [congLe_iff, ← CompactCongruence.coe_principal, ← CompactCongruence.coe_principal,
        CompactCongruence.coe_le_coe, ← dualDiff_eq_bot_iff, ← hmap]
      constructor
      · intro hbot
        have h0 : Congruence.principal (L := L) (oneVal one M) (s.realize ![a, b]) = ⊥ := by
          rw [← CompactCongruence.coe_principal, hbot]; rfl
        exact (Congruence.bot_rel.mp (h0 ▸ Congruence.self_principal _ _)).symm
      · intro heq
        apply CompactCongruence.ext
        rw [CompactCongruence.coe_principal, heq, Congruence.principal_self]; rfl
    have hC3 := (thm_oprema_tfae one s hV hOrd).out 1 3 |>.mp hC1
    refine ⟨⟨s, hC3⟩, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
    exact lem_unique_hilbert_term one hV hOrd
      ((thm_oprema_tfae one s₁ hV hOrd).out 3 1 |>.mp hs₁)
      ((thm_oprema_tfae one s₂ hV hOrd).out 3 1 |>.mp hs₂)
  · rintro ⟨⟨s, hC3⟩, _⟩
    have hC1 : ∀ M ∈ V, ∀ a b : M, congLe L one a b ↔ s.realize ![a, b] = oneVal one M :=
      oprema_c3_to_c1 one s hC3
    have hOrd : IsCongruenceOrderable L one V := by
      intro M hM a b hpri
      obtain ⟨hHilb, _⟩ := hC3 M hM
      let _ := hilbertStructureOfTerm one s M
      let H : Order.HilbertAlgebra M := hilbertAlgebraOfStructure M
      exact H.eq_of_himp_eq_top ((hC1 M hM a b).mp (by rw [congLe_iff, hpri]))
        ((hC1 M hM b a).mp (by rw [congLe_iff, hpri]))
    have hsub : IsPointedSubtractive L one V := by
      refine ⟨s, fun M hM ↦ ?_⟩
      obtain ⟨hHilb, _⟩ := hC3 M hM
      let _ := hilbertStructureOfTerm one s M
      exact ⟨hHilb.imp_self, fun x ↦ hHilb.one_imp x⟩
    have hEDPC : HasEDPC V := by
      let v0 : L.Term (Fin 4) := Term.var 0
      let v1 : L.Term (Fin 4) := Term.var 1
      let v2 : L.Term (Fin 4) := Term.var 2
      let v3 : L.Term (Fin 4) := Term.var 3
      let p : Fin 2 → L.Term (Fin 4) := ![
        s.subst ![s.subst ![v0, v1], s.subst ![s.subst ![v1, v0], s.subst ![v2, v3]]],
        s.subst ![s.subst ![v0, v1], s.subst ![s.subst ![v1, v0], s.subst ![v3, v2]]] ]
      let q : Fin 2 → L.Term (Fin 4) := ![one.relabel Empty.elim, one.relabel Empty.elim]
      refine ⟨2, Nat.zero_lt_two, p, q, fun M hM a b c d ↦ ?_⟩
      obtain ⟨hHilb, hcon⟩ := hC3 M hM
      let _ := hilbertStructureOfTerm one s M
      let θL := Congruence.principal (L := L) a b
      let θH := Congruence.principal (L := hilbertLanguage) a b
      have hθ : θL.toSetoid = θH.toSetoid := by
        obtain ⟨c₀, hc₀⟩ := (hcon θH.toSetoid).mpr ⟨θH, rfl⟩
        have hce (x y : M) : c₀ x y ↔ θH x y := by
          simpa only [Congruence.toSetoid_rel] using Setoid.ext_iff.mp hc₀ x y
        have hL_le : θL ≤ c₀ :=
          Congruence.principal_le_iff.mpr ((hce _ _).mpr (Congruence.self_principal _ _))
        have hH_le : θH ≤ congr_hilbertStructureOfTerm_of_congr one s θL :=
          Congruence.principal_le_iff.mpr (Congruence.self_principal _ _)
        exact Setoid.ext fun x y ↦ ⟨fun hxy ↦ (hce x y).mp (hL_le hxy), fun hxy ↦ hH_le hxy⟩
      have hrel : θL c d ↔ θH c d := by
        change θL.toSetoid.r c d ↔ θH.toSetoid.r c d; rw [hθ]
      have hr_sub (t₁ t₂ : L.Term (Fin 4)) :
          (s.subst ![t₁, t₂]).realize ![a, b, c, d] =
            s.realize ![t₁.realize ![a, b, c, d], t₂.realize ![a, b, c, d]] := by
        rw [Term.realize_subst]
        exact congrArg s.realize (funext fun i ↦ by fin_cases i <;> rfl)
      have hq_val (i : Fin 2) : (q i).realize ![a, b, c, d] = oneVal one M := by
        fin_cases i <;>
        · change (one.relabel Empty.elim).realize ![a, b, c, d] = oneVal one M
          rw [Term.realize_relabel, oneVal_def]
          exact congrArg one.realize (funext fun e ↦ e.elim)
      rw [hrel, hilbertCongruence_principal_eq one s hHilb a b c d]
      constructor
      · intro ⟨h0, h1⟩ i
        fin_cases i
        · change (p 0).realize ![a, b, c, d] = (q 0).realize ![a, b, c, d]
          rw [hq_val 0]; dsimp only [p, v0, v1, v2, v3, Matrix.cons_val_zero]
          simp only [hr_sub, Term.realize_var]; exact h0
        · change (p 1).realize ![a, b, c, d] = (q 1).realize ![a, b, c, d]
          rw [hq_val 1]; dsimp only [p, v0, v1, v2, v3, Matrix.cons_val_one, Matrix.cons_val_zero]
          simp only [hr_sub, Term.realize_var]; exact h1
      · intro h
        have h0 := h 0; have h1 := h 1
        rw [hq_val 0] at h0; rw [hq_val 1] at h1
        dsimp only [p, v0, v1, v2, v3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        simp only [hr_sub, Term.realize_var] at h0 h1
        exact ⟨h0, h1⟩
    exact ⟨hOrd, hsub, hEDPC⟩

end SubtractiveOrderable

end Papers.arxiv_2607_18852
