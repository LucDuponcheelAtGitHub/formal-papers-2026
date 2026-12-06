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
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.LayerPoset

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Structural Completeness Criteria and Cintula–Metcalfe Quasi-Identities (`arXiv:2607.18852v1`)

Formalizes Section 8.3 (lines 2456–2507 and 2555–2674) of Kowalski and Słomczyńska,
*A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib` carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Section 8.3 in `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter)

/-! ### 1. Projectivity, `[Slo12]` Prop 2.2, and Structural Completeness -/

section ProjectivityAndSC

/-- `P` is projective in a class `V` of `L`-structures. -/
def IsProjectiveIn {L : Language.{0, 0}} (P : Type w) [L.Structure P]
    (V : Set (Bundled.{w} L.Structure)) : Prop :=
  Bundled.of (c := L.Structure) P ∈ V ∧
    ∀ (A B : Bundled.{w} L.Structure), A ∈ V → B ∈ V →
      ∀ (g : A →[L] B), Function.Surjective g →
        ∀ (f : P →[L] B), ∃ h : P →[L] A, g.comp h = f

theorem isProjectiveIn_iff {L : Language.{0, 0}} (P : Type w) [L.Structure P]
    (V : Set (Bundled.{w} L.Structure)) :
    IsProjectiveIn P V ↔ (Bundled.of (c := L.Structure) P ∈ V ∧
      ∀ (A B : Bundled.{w} L.Structure), A ∈ V → B ∈ V →
        ∀ (g : A →[L] B), Function.Surjective g →
          ∀ (f : P →[L] B), ∃ h : P →[L] A, g.comp h = f) := Iff.rfl

/-- Universe-clean membership of `FreeAlgebra V α` in an equational variety `V`. -/
theorem freeAlgebra_mem_of_variety' {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (α : Type w) :
    Bundled.of (c := L.Structure) (FreeAlgebra V α) ∈ V :=
  have hcl := isEquationalVariety_iff_closed.mp hV
  hcl.2.1 (mem_classS_of_embedding (hcl.2.2 (pi_mem_classP fun j ↦
    FreeAlgebra.separatingStruct_mem V α j)) (FreeAlgebra.residualEmbedding V α))

/-- Every free algebra `FreeAlgebra V α` is projective in the equational variety `V`. -/
theorem freeAlgebra_isProjectiveIn {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (α : Type w) :
    IsProjectiveIn (FreeAlgebra V α) V := by
  refine ⟨freeAlgebra_mem_of_variety' hV α, fun A _ hAV _ g hg f ↦ ?_⟩
  choose liftv hliftv using fun a : α ↦ hg (f (FreeAlgebra.iot V α a))
  refine ⟨FreeAlgebra.liftOfMem hAV liftv, FreeAlgebra.hom_ext fun a ↦ ?_⟩
  simp only [Hom.comp_apply, FreeAlgebra.liftOfMem_iot, hliftv]

/-- Projectivity is preserved under `L`-isomorphisms. -/
theorem IsProjectiveIn.of_equiv {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {P Q : Type w} [L.Structure P] [L.Structure Q] (hP : IsProjectiveIn P V) (e : P ≃[L] Q) :
    IsProjectiveIn Q V := by
  refine ⟨(isEquationalVariety_iff_closed.mp hV).2.1
      (mem_classS_of_embedding hP.1 e.symm.toEmbedding), fun A B hA hB g hg f ↦ ?_⟩
  obtain ⟨h, hh⟩ := hP.2 A B hA hB g hg (f.comp e.toHom)
  exact ⟨h.comp e.symm.toHom, Hom.ext fun q ↦ by simpa using DFunLike.congr_fun hh (e.symm q)⟩

/-- **`[Slo12]` Proposition 2.2**: for projective `A ∈ V`, `A / ψ` is projective in `V` iff
there is an endomorphism `τ : A →[L] A` with `ker τ = ψ` and `∀ a, ψ (τ a) a`. -/
theorem lem_Prop2_6 {L : Language.{0, 0}}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {A : Type w} [L.Structure A] (hA : IsProjectiveIn A V) (ψ : L.Congruence A) :
    IsProjectiveIn ψ.Quotient V ↔
      ∃ τ : A →[L] A, Congruence.ker τ = ψ ∧ ∀ a : A, ψ (τ a) a := by
  constructor
  · intro hQ
    obtain ⟨s, hs⟩ := hQ.2 (Bundled.of A) (Bundled.of ψ.Quotient) hA.1 hQ.1
      ψ.quotMk ψ.quotMk_surjective (Hom.id L ψ.Quotient)
    refine ⟨s.comp ψ.quotMk, Congruence.ext fun x y ↦ ?_,
      fun a ↦ ψ.quotMk_eq_iff.mp (DFunLike.congr_fun hs (ψ.quotMk a))⟩
    rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply]
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ by rw [ψ.quotMk_eq_iff.mpr hxy]⟩
    have hq (z : A) : ψ.quotMk (s (ψ.quotMk z)) = ψ.quotMk z := DFunLike.congr_fun hs (ψ.quotMk z)
    rw [← ψ.quotMk_eq_iff, ← hq x, ← hq y]; exact congrArg ψ.quotMk hxy
  · rintro ⟨τ, hker, hrel⟩
    refine ⟨hV.quotient_mem hA.1 ψ, fun B C hB hC g hg f ↦ ?_⟩
    obtain ⟨h₀, hh₀⟩ := hA.2 B C hB hC g hg (f.comp ψ.quotMk)
    have hle : ψ ≤ Congruence.ker (h₀.comp τ) := fun x y hxy ↦ by
      rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply,
        show τ x = τ y from (Congruence.ker_rel τ).mp (hker ▸ hxy)]
    refine ⟨ψ.lift (h₀.comp τ) hle, ψ.hom_ext (Hom.ext fun a ↦ ?_)⟩
    change g (ψ.lift (h₀.comp τ) hle (ψ.quotMk a)) = f (ψ.quotMk a)
    rw [ψ.lift_quotMk]
    exact (DFunLike.congr_fun hh₀ (τ a)).trans (congrArg f (ψ.quotMk_eq_iff.mpr (hrel a)))

/-- A class `V` is *structurally complete* if every quasi-identity holding in `F_V(ω)` holds in
all members of `V`. -/
def IsStructurallyComplete {L : Language.{0, 0}}
    (V : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ q : L.QuasiIdentity, q.Holds (FreeAlgebra V (ULift.{w} ℕ)) → ∀ A ∈ V, q.Holds A

theorem isStructurallyComplete_iff {L : Language.{0, 0}}
    (V : Set (Bundled.{w} L.Structure)) :
    IsStructurallyComplete V ↔
      ∀ q : L.QuasiIdentity, q.Holds (FreeAlgebra V (ULift.{w} ℕ)) → ∀ A ∈ V, q.Holds A :=
  Iff.rfl

private lemma surj_of_closure_range_subset {L : Language.{0, 0}}
    {A : Type w} [L.Structure A] {m : ℕ} {v : Fin m → A} {S : L.Substructure A}
    (hS : S = Substructure.closure L (Set.range v)) {M : Type w} [L.Structure M]
    (φ : M →[L] S) (hgen : ∀ i : Fin m, ⟨v i, hS ▸ Substructure.subset_closure ⟨i, rfl⟩⟩ ∈
      φ.range) : Function.Surjective φ := fun z ↦
  have hle : Substructure.closure L (Set.range v) ≤ φ.range.map S.subtype.toHom :=
    Substructure.closure_le.mpr fun _ ⟨i, hi⟩ ↦ let ⟨y, hy⟩ := hgen i
      ⟨⟨v i, hS ▸ Substructure.subset_closure ⟨i, rfl⟩⟩, ⟨y, hy⟩, hi⟩
  let ⟨_, ⟨y, hy⟩, hzx⟩ := hle (hS ▸ z.2)
  ⟨y, Subtype.ext ((congrArg Subtype.val hy).trans hzx)⟩

/-- If every nontrivial finitely generated quotient of a free algebra in `V` is projective, then
`V` is structurally complete. -/
theorem isStructurallyComplete_of_quotients_projective {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hproj : ∀ (n : ℕ) (ψ : L.Congruence (FreeAlgebra V (ULift.{w} (Fin n)))),
      ψ ≠ ⊤ → IsProjectiveIn ψ.Quotient V) :
    IsStructurallyComplete V := by
  classical
  intro q hq A hA v hv
  let S : L.Substructure A := Substructure.closure L (Set.range v)
  let vS : Fin q.arity → S := fun i ↦ ⟨v i, Substructure.subset_closure ⟨i, rfl⟩⟩
  have hpremS : ∀ p ∈ q.premises, p.1.realize vS = p.2.realize vS := fun p hp ↦
    S.subtype.injective <| by
      rw [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype]; exact hv p hp
  suffices hconcl : q.lhs.realize vS = q.rhs.realize vS by
    have h := congrArg S.subtype hconcl
    rwa [← HomClass.realize_term S.subtype, ← HomClass.realize_term S.subtype] at h
  by_cases hsub : Subsingleton S; · exact Subsingleton.elim _ _
  have hnt : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
  have hSV : Bundled.of (c := L.Structure) S ∈ V :=
    (isEquationalVariety_iff_closed.mp hV).2.1 (mem_classS_of_embedding hA S.subtype)
  let φ : FreeAlgebra V (ULift.{w} (Fin q.arity)) →[L] S :=
    FreeAlgebra.liftOfMem hSV (fun u ↦ vS u.down)
  have hφ_surj := surj_of_closure_range_subset (S := S) rfl φ fun i ↦
    ⟨FreeAlgebra.iot V _ (ULift.up i), FreeAlgebra.liftOfMem_iot _ _ _⟩
  let e : (Congruence.ker φ).Quotient ≃[L] S := Congruence.quotientKerEquivOfSurjective φ hφ_surj
  have hne : Congruence.ker φ ≠ ⊤ := (Congruence.nontrivial_quotient_iff _).mp <|
    let ⟨x, y, hxy⟩ := hnt; ⟨e.symm x, e.symm y, fun h ↦ hxy (e.symm.injective h)⟩
  have hSproj := (hproj q.arity (Congruence.ker φ) hne).of_equiv hV e
  let b₀ : S := Classical.arbitrary S
  let g : FreeAlgebra V (ULift.{w} ℕ) →[L] S := FreeAlgebra.liftOfMem hSV fun u ↦
    if hu : u.down < q.arity then vS ⟨u.down, hu⟩ else b₀
  have hg_surj := surj_of_closure_range_subset (S := S) rfl g fun i ↦
    ⟨FreeAlgebra.iot V _ (ULift.up i.1), by
      rw [FreeAlgebra.liftOfMem_iot]; split_ifs with h <;> [rfl; exact absurd i.isLt h]⟩
  obtain ⟨h, hh⟩ := hSproj.2 (Bundled.of _) (Bundled.of S)
    (freeAlgebra_mem_of_variety' hV (ULift.{w} ℕ)) hSV g hg_surj (Hom.id L S)
  have hh_inj : Function.Injective h := fun x y hxy ↦ by
    simpa only [Hom.comp_apply, Hom.id_apply] using
      (DFunLike.congr_fun hh x).symm.trans ((congrArg g hxy).trans (DFunLike.congr_fun hh y))
  exact (hq.of_injective h hh_inj) vS hpremS

/-- A variety `V` is *hereditarily structurally complete* if every equational subvariety of `V` is
structurally complete. -/
def IsHereditarilyStructurallyComplete {L : Language.{0, 0}}
    (V : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ W : Set (Bundled.{w} L.Structure), W ⊆ V → IsEquationalVariety W → IsStructurallyComplete W

theorem isHereditarilyStructurallyComplete_iff {L : Language.{0, 0}}
    (V : Set (Bundled.{w} L.Structure)) :
    IsHereditarilyStructurallyComplete V ↔
      ∀ W : Set (Bundled.{w} L.Structure),
        W ⊆ V → IsEquationalVariety W → IsStructurallyComplete W :=
  Iff.rfl

/-- If a locally finite equational variety `V` has all its finite subdirectly irreducible
algebras in a quasivariety `Q`, then every algebra in `V` models `Q`. -/
theorem models_quasivariety_of_forall_finite_si {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (hVlf : IsLocallyFiniteClass V)
    (Q : L.Quasivariety)
    (hSI : ∀ S : Bundled.{w} L.Structure, S ∈ V → Finite S →
      IsSubdirectlyIrreducible L S → Q.Models S) :
    ∀ A ∈ V, Q.Models A := by
  intro A hA q hq v hv
  let B : L.Substructure A := Substructure.closure L (Set.range v)
  have _ : Finite B := (hVlf A hA (Set.range v) (Set.finite_range v)).to_subtype
  have hBV : Bundled.of (c := L.Structure) B ∈ V :=
    (isEquationalVariety_iff_closed.mp hV).2.1 (mem_classS_of_embedding hA B.subtype)
  obtain ⟨ι, c, e, hCSI, _, _⟩ := exists_subdirect_representation L B
  have hqB : q.Holds B := (QuasiIdentity.Holds.pi fun i ↦ hSI (Bundled.of _)
    (hV.quotient_mem hBV (c i)) (Finite.of_surjective _ (c i).quotMk_surjective) (hCSI i) q hq
    ).of_embedding e
  let vB : Fin q.arity → B := fun i ↦ ⟨v i, Substructure.subset_closure ⟨i, rfl⟩⟩
  have h := congrArg B.subtype (hqB vB fun p hp ↦ B.subtype.injective <| by
    rw [← HomClass.realize_term B.subtype, ← HomClass.realize_term B.subtype]; exact hv p hp)
  rwa [← HomClass.realize_term B.subtype, ← HomClass.realize_term B.subtype] at h

/-- A locally finite equational variety `V` is structurally complete iff every finite subdirectly
irreducible member of `V` satisfies all quasi-identities of `F_V(ω)`. -/
theorem isStructurallyComplete_of_forall_finite_si {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (hVlf : IsLocallyFiniteClass V)
    (hSI : ∀ S : Bundled.{w} L.Structure, S ∈ V → Finite S →
      IsSubdirectlyIrreducible L S →
      ∀ q : L.QuasiIdentity, q.Holds (FreeAlgebra V (ULift.{w} ℕ)) → q.Holds S) :
    IsStructurallyComplete V := fun q hq A hA ↦
  models_quasivariety_of_forall_finite_si hV hVlf
    ⟨{q : L.QuasiIdentity | q.Holds (FreeAlgebra V (ULift.{w} ℕ))}⟩ hSI A hA q hq

end ProjectivityAndSC

/-! ### 2. Cintula–Metcalfe Quasi-Identities `W'_n` and Counterexamples `W_n` -/

section CintulaMetcalfe

/-- Negation term `¬ t := t → 0` in `hilbertZeroLanguage`. -/
@[expose] def negTerm {α : Type*} (t : hilbertZeroLanguage.Term α) :
    hilbertZeroLanguage.Term α := hilbertZeroImpTerm t hilbertZeroTerm

/-- Cintula–Metcalfe quasi-identity `W'_n` over `hilbertZeroLanguage` (TeX `eq:quasi-id`). -/
@[expose] def quasiIdWn : ℕ → hilbertZeroLanguage.QuasiIdentity
  | 0 => ⟨1, [(Term.var 0, hilbertZeroOneTerm)], Term.var 0, hilbertZeroOneTerm⟩
  | k + 1 =>
    let n := k + 1
    let premNeg := (foldrImpTerm hilbertZeroImpTerm
      ((List.finRange n).map fun i ↦ Term.var i.castSucc) hilbertZeroTerm, hilbertZeroOneTerm)
    let premDne := (List.finRange n).map fun i ↦
      (hilbertZeroImpTerm (hilbertZeroImpTerm (negTerm (negTerm (Term.var i.castSucc)))
        (Term.var i.castSucc)) (Term.var (Fin.last n)), hilbertZeroOneTerm)
    ⟨n + 1, premNeg :: premDne, Term.var (Fin.last n), hilbertZeroOneTerm⟩

private lemma realize_foldrImpTerm_hilbertZero {A : Type w} [HilbertAlgebra A] [Bot A]
    {α : Type*} (ts : List (hilbertZeroLanguage.Term α)) (r : hilbertZeroLanguage.Term α)
    (v : α → A) :
    @Term.realize hilbertZeroLanguage A (hilbertZeroStructure A) α v
        (foldrImpTerm hilbertZeroImpTerm ts r) =
      (ts.map fun t ↦ @Term.realize hilbertZeroLanguage A (hilbertZeroStructure A) α v t).foldr
        (· ⇨ ·) (@Term.realize hilbertZeroLanguage A (hilbertZeroStructure A) α v r) := by
  let _ := hilbertZeroStructure A
  induction ts with
  | nil => rw [foldrImpTerm_nil]; rfl
  | cons t ts ih =>
    rw [foldrImpTerm_cons, List.map_cons, List.foldr_cons, ← ih]
    exact realize_hilbertZeroImpTerm t (foldrImpTerm hilbertZeroImpTerm ts r) v

/-- `W'_0` holds trivially in every `hilbertZeroLanguage`-structure. -/
theorem quasiIdWn_zero_holds (M : Type w) [hilbertZeroLanguage.Structure M] :
    (quasiIdWn 0).Holds M := fun _ hv ↦
  hv (Term.var (0 : Fin 1), hilbertZeroOneTerm) List.mem_cons_self

/-- Characterization of `(quasiIdWn (k + 1)).Holds A` for Hilbert algebras with `0`. -/
theorem quasiIdWn_succ_holds_iff {A : Type w} [HilbertAlgebra A] [Bot A] (k : ℕ) :
    @QuasiIdentity.Holds hilbertZeroLanguage (quasiIdWn (k + 1)) A (hilbertZeroStructure A) ↔
      ∀ (x : Fin (k + 1) → A) (y : A),
        ((List.finRange (k + 1)).map x).foldr (· ⇨ ·) (⊥ : A) = ⊤ →
        (∀ i : Fin (k + 1), (((x i ⇨ ⊥) ⇨ ⊥) ⇨ x i) ⇨ y = ⊤) → y = ⊤ := by
  let _ := hilbertZeroStructure A; rw [QuasiIdentity.holds_iff]; constructor
  · intro h x y hneg hdne
    let v : Fin (k + 2) → A := Fin.snoc x y
    have hv : ∀ p ∈ (quasiIdWn (k + 1)).premises, p.1.realize v = p.2.realize v := fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [realize_foldrImpTerm_hilbertZero, List.map_map, realize_hilbertZeroTerm,
          realize_hilbertZeroOneTerm]
        simpa [v, Function.comp_def, Fin.snoc_castSucc] using hneg
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp'
        simpa [negTerm, v, Fin.snoc_castSucc, Fin.snoc_last] using hdne i
    simpa [quasiIdWn, v, Fin.snoc_last] using h v hv
  · intro h
    suffices ∀ (v : Fin (k + 2) → A),
        (∀ p ∈ (quasiIdWn (k + 1)).premises, p.1.realize v = p.2.realize v) →
        (quasiIdWn (k + 1)).lhs.realize v = (quasiIdWn (k + 1)).rhs.realize v by exact this
    intro v hv
    change Term.realize v (Term.var (Fin.last (k + 1))) = Term.realize v hilbertZeroOneTerm
    rw [Term.realize_var, realize_hilbertZeroOneTerm]
    refine h (fun i ↦ v i.castSucc) (v (Fin.last (k + 1))) ?_ fun i ↦ ?_
    · have h0 := hv _ List.mem_cons_self; dsimp only at h0
      rw [realize_foldrImpTerm_hilbertZero, List.map_map, realize_hilbertZeroTerm,
        realize_hilbertZeroOneTerm] at h0
      simpa [Function.comp_def] using h0
    · simpa [negTerm] using
        hv _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i)))

/-- Counterexample poset `W_n = {b_0, ..., b_{n-1}} ∪ {a_0, ..., a_{n-1}} ∪ {⊥}` in universe `w`. -/
@[ext] structure PosetWn (n : ℕ) : Type w where
  /-- Underlying `ULift (Option (Fin n ⊕ Fin n))` element. -/
  toOption : ULift.{w} (Option (Fin n ⊕ Fin n))
  deriving DecidableEq

namespace PosetWn
/-- Bottom element `⊥` of `PosetWn n`. -/
@[expose] def bot {n : ℕ} : PosetWn.{w} n := ⟨ULift.up none⟩
/-- Middle-layer element `a_i` of `PosetWn n`. -/
@[expose] def a {n : ℕ} (i : Fin n) : PosetWn.{w} n := ⟨ULift.up (some (Sum.inl i))⟩
/-- Maximal-layer element `b_j` of `PosetWn n`. -/
@[expose] def b {n : ℕ} (j : Fin n) : PosetWn.{w} n := ⟨ULift.up (some (Sum.inr j))⟩

/-- Partial order relation on `PosetWn n`. -/
@[expose] def leRel {n : ℕ} (x y : PosetWn.{w} n) : Prop :=
  match x.toOption.down, y.toOption.down with
  | none, none => True | none, some (Sum.inl _) => True
  | none, some (Sum.inr j) => ∃ i : Fin n, i ≠ j
  | some (Sum.inl i), some (Sum.inl i') => i = i'
  | some (Sum.inl i), some (Sum.inr j) => i ≠ j
  | some (Sum.inr j), some (Sum.inr j') => j = j'
  | _, _ => False

instance instPartialOrder (n : ℕ) : PartialOrder (PosetWn.{w} n) where
  le := leRel
  le_refl x := by rcases x with ⟨⟨_ | _ | _⟩⟩ <;> simp [leRel]
  le_trans x y z hxy hyz := by
    rcases x with ⟨⟨_ | i | j⟩⟩ <;> rcases y with ⟨⟨_ | i' | j'⟩⟩ <;>
      rcases z with ⟨⟨_ | i'' | j''⟩⟩ <;> simp only [leRel] at hxy hyz ⊢
    all_goals first | trivial | exact hxy.trans hyz | exact hxy ▸ hyz | exact hyz ▸ hxy |
      exact ⟨i', hyz⟩
  le_antisymm x y hxy hyx := by
    rcases x with ⟨⟨_ | i | j⟩⟩ <;> rcases y with ⟨⟨_ | i' | j'⟩⟩ <;>
      simp only [leRel] at hxy hyx <;> first | rfl | simp [hxy]

instance instFintype (n : ℕ) : Fintype (PosetWn.{w} n) :=
  Fintype.ofEquiv (Option (Fin n ⊕ Fin n))
    ⟨fun o ↦ ⟨ULift.up o⟩, fun x ↦ x.toOption.down, fun _ ↦ rfl, fun ⟨⟨_⟩⟩ ↦ rfl⟩

@[simp] theorem bot_le_a {n : ℕ} (i : Fin n) : (bot : PosetWn.{w} n) ≤ a i := trivial
@[simp] theorem a_le_a_iff {n : ℕ} (i i' : Fin n) : (a i : PosetWn.{w} n) ≤ a i' ↔ i = i' := Iff.rfl
@[simp] theorem a_le_b_iff {n : ℕ} (i j : Fin n) : (a i : PosetWn.{w} n) ≤ b j ↔ i ≠ j := Iff.rfl
@[simp] theorem b_le_b_iff {n : ℕ} (j j' : Fin n) : (b j : PosetWn.{w} n) ≤ b j' ↔ j = j' := Iff.rfl
@[simp] theorem not_a_le_bot {n : ℕ} (i : Fin n) : ¬ (a i : PosetWn.{w} n) ≤ bot := False.elim
@[simp] theorem not_b_le_bot {n : ℕ} (j : Fin n) : ¬ (b j : PosetWn.{w} n) ≤ bot := False.elim
@[simp] theorem not_b_le_a {n : ℕ} (j i : Fin n) : ¬ (b j : PosetWn.{w} n) ≤ a i := False.elim

private lemma ne_next_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ≠ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp at hv
  by_cases hi : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv; omega

theorem bot_le_b {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : (bot : PosetWn.{w} n) ≤ b j :=
  ⟨⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩, (ne_next_fin hn j).symm⟩

theorem isMax_b {n : ℕ} (j : Fin n) : IsMax (b j : PosetWn.{w} n) := fun y hy ↦ by
  rcases y with ⟨⟨_ | i | j'⟩⟩
  exacts [absurd hy (not_b_le_bot j), absurd hy (not_b_le_a j i), by obtain rfl : j = j' := hy; rfl]

theorem isMax_iff {n : ℕ} (hn : 2 ≤ n) (x : PosetWn.{w} n) :
    IsMax x ↔ ∃ j : Fin n, x = b j := by
  refine ⟨fun hmax ↦ ?_, by rintro ⟨j, rfl⟩; exact isMax_b j⟩
  rcases x with ⟨⟨_ | i | j⟩⟩
  · exact absurd (hmax (bot_le_a ⟨0, by omega⟩)) (not_a_le_bot _)
  · exact absurd (hmax ((a_le_b_iff i _).mpr (ne_next_fin hn i))) (not_b_le_a _ i)
  · exact ⟨j, rfl⟩

theorem eq_cases {n : ℕ} (x : PosetWn.{w} n) :
    x = bot ∨ (∃ i : Fin n, x = a i) ∨ ∃ j : Fin n, x = b j := by
  rcases x with ⟨⟨_ | i | j⟩⟩
  exacts [Or.inl rfl, Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)]
end PosetWn

/-- Canonical `hilbertZeroLanguage.Structure` on `AcAlg (PosetWn n)` using `acBot`. -/
@[expose, instance_reducible]
noncomputable def acAlgPosetWnStr (n : ℕ) :
    hilbertZeroLanguage.Structure (AcAlg (PosetWn.{w} n)) :=
  @hilbertZeroStructure (AcAlg (PosetWn.{w} n))
    AcAlg.instBrouwerianSemilattice.toHilbertAlgebra (acBot (PosetWn.{w} n))

private lemma mem_foldr_inf_posetWn_iff {n : ℕ} (L : List (AcAlg (PosetWn.{w} n))) (j : Fin n) :
    PosetWn.b j ∈ L.foldr (· ⊓ ·) ⊤ ↔ ∃ C ∈ L, PosetWn.b j ∈ C := by
  induction L with
  | nil =>
    refine ⟨fun h ↦ False.elim ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
    change PosetWn.b j ∈ ((⊤ : AcAlg (PosetWn.{w} n)) : Set _) at h; rwa [AcAlg.coe_top] at h
  | cons C Cs ih =>
    rw [List.foldr_cons, AcAlg.mem_inf_iff]
    refine ⟨fun ⟨hmem, _⟩ ↦ hmem.elim (fun hC ↦ ⟨C, List.mem_cons_self, hC⟩) fun hCs ↦
      let ⟨D, hD, hm⟩ := ih.mp hCs; ⟨D, List.mem_cons_of_mem _ hD, hm⟩,
      fun ⟨D, hD, hm⟩ ↦ ⟨(List.mem_cons.mp hD).elim (fun h ↦ Or.inl (h ▸ hm))
        fun hCs ↦ Or.inr (ih.mpr ⟨D, hCs, hm⟩), fun _ _ hy ↦ PosetWn.isMax_b j hy⟩⟩

private lemma foldr_himp_bot_eq_top_posetWn_iff {n : ℕ} (hn : 2 ≤ n)
    (L : List (AcAlg (PosetWn.{w} n))) :
    @List.foldr (AcAlg (PosetWn.{w} n)) (AcAlg (PosetWn.{w} n)) (· ⇨ ·)
        (acBot (PosetWn.{w} n)).bot L = ⊤ ↔ ∀ j : Fin n, ∃ C ∈ L, PosetWn.b j ∈ C := by
  let _ : Bot (AcAlg (PosetWn.{w} n)) := acBot (PosetWn.{w} n)
  have hfold : L.foldr (· ⇨ ·) (⊥ : AcAlg (PosetWn.{w} n)) = (L.foldr (· ⊓ ·) ⊤) ⇨ ⊥ := by
    induction L <;> simp [*, BrouwerianSemilattice.top_himp, BrouwerianSemilattice.inf_himp]
  rw [hfold]
  refine ⟨fun htop j ↦ by_contra fun hno ↦ ?_, fun hall ↦ SetLike.ext fun μ ↦ ?_⟩
  · have hnot : PosetWn.b j ∉ L.foldr (· ⊓ ·) ⊤ := by rwa [mem_foldr_inf_posetWn_iff]
    have hmem : PosetWn.b j ∈ (L.foldr (· ⊓ ·) ⊤) ⇨ (⊥ : AcAlg (PosetWn.{w} n)) := by
      rw [AcAlg.mem_himp_iff, mem_acBot_iff]
      exact ⟨PosetWn.isMax_b j, fun c hc hle ↦
        hnot (le_antisymm hle ((PosetWn.isMax_b j) hle) ▸ hc)⟩
    rw [htop] at hmem
    change PosetWn.b j ∈ ((⊤ : AcAlg (PosetWn.{w} n)) : Set _) at hmem
    rw [AcAlg.coe_top] at hmem; exact hmem
  · change μ ∈ (L.foldr (· ⊓ ·) ⊤) ⇨ (⊥ : AcAlg (PosetWn.{w} n)) ↔
      μ ∈ ((⊤ : AcAlg (PosetWn.{w} n)) : Set _)
    rw [AcAlg.coe_top, Set.mem_empty_iff_false, iff_false, AcAlg.mem_himp_iff, mem_acBot_iff]
    rintro ⟨hmax, hno⟩; obtain ⟨j, rfl⟩ := (PosetWn.isMax_iff hn μ).mp hmax
    exact hno (PosetWn.b j) ((mem_foldr_inf_posetWn_iff L j).mpr (hall j)) le_rfl

/-- **`W'_m` holds in `Ac(W_n)` iff `m < n` (for `n ≥ 2`)** (TeX L2498–2500). -/
theorem holds_quasiIdWn_acAlg_posetWn_iff {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    let _ := acAlgPosetWnStr.{w} n
    (quasiIdWn m).Holds (AcAlg (PosetWn.{w} n)) ↔ m < n := by
  classical
  dsimp only
  let _ : Bot (AcAlg (PosetWn.{w} n)) := acBot (PosetWn.{w} n)
  let _ : HilbertAlgebra (AcAlg (PosetWn.{w} n)) := BrouwerianSemilattice.toHilbertAlgebra
  rcases m with _ | k; · simp [quasiIdWn_zero_holds, show 0 < n by omega]
  change @QuasiIdentity.Holds hilbertZeroLanguage (quasiIdWn (k + 1)) (AcAlg (PosetWn.{w} n))
    (@hilbertZeroStructure _ AcAlg.instBrouwerianSemilattice.toHilbertAlgebra
      (acBot (PosetWn.{w} n))) ↔ k + 1 < n
  rw [quasiIdWn_succ_holds_iff]; constructor
  · intro h; by_contra hlt; push Not at hlt
    let idx : Fin (k + 1) → Fin n := fun i ↦ if hi : i.1 < n then ⟨i.1, hi⟩ else ⟨0, by omega⟩
    let x : Fin (k + 1) → AcAlg (PosetWn.{w} n) := fun i ↦
      ⟨⟨{PosetWn.a (idx i), PosetWn.b (idx i)}, fun u hu v hv hne hle ↦ by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        exacts [absurd rfl hne, absurd rfl ((PosetWn.a_le_b_iff _ _).mp hle),
          PosetWn.not_b_le_a _ _ hle, absurd rfl hne]⟩⟩
    have hx_mem (i : Fin (k + 1)) (z : PosetWn.{w} n) :
        z ∈ x i ↔ z = PosetWn.a (idx i) ∨ z = PosetWn.b (idx i) := Iff.rfl
    let y : AcAlg (PosetWn.{w} n) := AcAlg.singleton PosetWn.bot
    have hneg : ((List.finRange (k + 1)).map x).foldr (· ⇨ ·) ⊥ = ⊤ := by
      rw [foldr_himp_bot_eq_top_posetWn_iff hn]; intro j
      refine ⟨x ⟨j.1, by omega⟩, List.mem_map.mpr ⟨⟨j.1, by omega⟩, List.mem_finRange _, rfl⟩,
        (hx_mem _ _).mpr (Or.inr (by simp [idx, j.isLt]))⟩
    have hdne : ∀ i : Fin (k + 1), (((x i ⇨ ⊥) ⇨ ⊥) ⇨ x i) ⇨ y = ⊤ := fun i ↦ by
      have hdne_eq : ((x i ⇨ ⊥) ⇨ ⊥) ⇨ x i = AcAlg.singleton (PosetWn.a (idx i)) := by
        apply SetLike.ext; intro μ
        simp only [AcAlg.mem_himp_iff, mem_acBot_iff, AcAlg.mem_singleton_iff, hx_mem]
        constructor
        · rintro ⟨rfl | rfl, hnot⟩; · rfl
          exfalso; apply hnot (PosetWn.b (idx i)) _ le_rfl
          refine ⟨PosetWn.isMax_b _, fun c ⟨_, hcnot⟩ hbc ↦ ?_⟩
          obtain rfl : PosetWn.b (idx i) = c := le_antisymm hbc ((PosetWn.isMax_b _) hbc)
          exact hcnot (PosetWn.b (idx i)) (Or.inr rfl) le_rfl
        · rintro rfl
          refine ⟨Or.inl rfl, fun c ⟨hcmax, hcnot⟩ hac ↦ ?_⟩
          obtain ⟨j, rfl⟩ := (PosetWn.isMax_iff hn c).mp hcmax
          by_cases hj : j = idx i
          · exact ((PosetWn.a_le_b_iff (idx i) j).mp hac) hj.symm
          · refine hcnot (PosetWn.b j) ⟨PosetWn.isMax_b j, fun d hd hbd ↦ ?_⟩ le_rfl
            rcases hd with rfl | rfl
            exacts [PosetWn.not_b_le_a j (idx i) hbd, hj ((PosetWn.b_le_b_iff j (idx i)).mp hbd)]
      rw [hdne_eq]
      change AcAlg.singleton (PosetWn.a (idx i)) ⇨ AcAlg.singleton PosetWn.bot = ⊤
      rw [AcAlg.himp_singleton_singleton, ite_eq_left_iff]
      exact fun hno ↦ absurd (PosetWn.bot_le_a (idx i)) hno
    have hbot : PosetWn.bot ∈ (y : Set (PosetWn.{w} n)) := AcAlg.mem_singleton_iff.mpr rfl
    rw [h x y hneg hdne, AcAlg.coe_top] at hbot; exact hbot
  · intro hkm x y hneg hdne
    rw [foldr_himp_bot_eq_top_posetWn_iff hn] at hneg
    have hmem_ex : ∀ j : Fin n, ∃ i : Fin (k + 1), PosetWn.b j ∈ x i := fun j ↦ by
      obtain ⟨C, hC, hCj⟩ := hneg j; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hC; exact ⟨i, hCj⟩
    choose g hg using hmem_ex
    obtain ⟨j₁, j₂, hjne, hj_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hkm)
    let i₀ := g j₁
    have hj₁ : PosetWn.b j₁ ∈ x i₀ := hg j₁
    have hj₂ : PosetWn.b j₂ ∈ x i₀ := by dsimp only [i₀]; rw [hj_eq]; exact hg j₂
    have htop : ((x i₀ ⇨ ⊥) ⇨ ⊥) ⇨ x i₀ = ⊤ := by
      apply SetLike.ext; intro μ
      change μ ∈ ((x i₀ ⇨ ⊥) ⇨ ⊥) ⇨ x i₀ ↔ μ ∈ ((⊤ : AcAlg (PosetWn.{w} n)) : Set _)
      rw [AcAlg.coe_top, Set.mem_empty_iff_false, iff_false, AcAlg.mem_himp_iff]
      rintro ⟨hμ, hnot⟩
      have hnb (j : Fin n) (hj : PosetWn.b j ∈ x i₀) : PosetWn.b j ∈ (x i₀ ⇨ ⊥) ⇨ ⊥ := by
        rw [AcAlg.mem_himp_iff, mem_acBot_iff]
        refine ⟨PosetWn.isMax_b j, fun c hc hbc ↦ ?_⟩
        exact (AcAlg.mem_himp_iff.mp (le_antisymm hbc ((PosetWn.isMax_b j) hbc) ▸ hc)).2
          (PosetWn.b j) hj le_rfl
      rcases PosetWn.eq_cases μ with rfl | ⟨r, rfl⟩ | ⟨j, rfl⟩
      · exact hnot _ (hnb j₁ hj₁) (PosetWn.bot_le_b hn j₁)
      · by_cases hr : r = j₁
        exacts [hnot _ (hnb j₂ hj₂) ((PosetWn.a_le_b_iff r j₂).mpr (hr ▸ hjne)),
          hnot _ (hnb j₁ hj₁) ((PosetWn.a_le_b_iff r j₁).mpr hr)]
      · exact hnot _ (hnb j hμ) le_rfl
    have hy := hdne i₀; rwa [htop, BrouwerianSemilattice.top_himp] at hy

private lemma neg_neg_himp_of_neg_neg_eq {A : Type w} [HilbertAlgebra A] [Bot A]
    (a b : A) (hb : (b ⇨ ⊥) ⇨ ⊥ = b) : ((a ⇨ b) ⇨ ⊥) ⇨ ⊥ = a ⇨ b := by
  have h3 (x : A) : (((x ⇨ ⊥) ⇨ ⊥) ⇨ ⊥) = x ⇨ ⊥ := HilbertAlgebra.eq_of_himp_eq_top
    ((HilbertAlgebra.hilbertLe_iff _ _).mp (HilbertAlgebra.himp_anti_left
      ((HilbertAlgebra.hilbertLe_iff _ _).mpr (by rw [HilbertAlgebra.himp_left_comm,
        HilbertAlgebra.himp_self])) ⊥)) (by rw [HilbertAlgebra.himp_left_comm,
          HilbertAlgebra.himp_self])
  refine HilbertAlgebra.eq_of_himp_eq_top ?_
    (by rw [HilbertAlgebra.himp_left_comm, HilbertAlgebra.himp_self])
  rw [← hb, HilbertAlgebra.himp_left_comm (((a ⇨ ((b ⇨ ⊥) ⇨ ⊥)) ⇨ ⊥) ⇨ ⊥) a _,
    HilbertAlgebra.himp_left_comm (((a ⇨ ((b ⇨ ⊥) ⇨ ⊥)) ⇨ ⊥) ⇨ ⊥) (b ⇨ ⊥) ⊥, h3,
    HilbertAlgebra.himp_left_comm (b ⇨ ⊥) _ ⊥, HilbertAlgebra.himp_left_comm a _ _,
    HilbertAlgebra.himp_self]

private lemma realize_const_top_zero_imp_dne {A : Type w} [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) {α : Type*} (t : hilbertZeroLanguage.Term α) (v : α → A) :
    @Term.realize hilbertZeroLanguage TwoHo.{w} (hilbertZeroStructure TwoHo.{w}) α
        (fun _ ↦ (⊤ : TwoHo.{w})) t = (TwoHi.zero : TwoHo.{w}) →
      ((@Term.realize hilbertZeroLanguage A (hilbertZeroStructure A) α v t ⇨ ⊥) ⇨ ⊥) =
        @Term.realize hilbertZeroLanguage A (hilbertZeroStructure A) α v t := by
  let _ := hilbertZeroStructure A; let _ := hilbertZeroStructure TwoHo.{w}
  induction t with
  | var _ => intro h; exact absurd h TwoHi.zero_ne_one.symm
  | @func n f ts ih =>
    cases f with
    | one => intro h; exact absurd h TwoHi.zero_ne_one.symm
    | zero => intro _; change ((⊥ ⇨ (⊥ : A)) ⇨ (⊥ : A)) = ⊥; rw [hzero ⊥, HilbertAlgebra.top_himp]
    | imp =>
      intro h
      change @Term.realize hilbertZeroLanguage TwoHo.{w} (hilbertZeroStructure TwoHo.{w}) α
        (fun _ ↦ ⊤) (ts 0) ⇨ @Term.realize hilbertZeroLanguage TwoHo.{w}
        (hilbertZeroStructure TwoHo.{w}) α (fun _ ↦ ⊤) (ts 1) = (TwoHi.zero : TwoHo.{w}) at h
      have h1 : @Term.realize hilbertZeroLanguage TwoHo.{w} (hilbertZeroStructure TwoHo.{w}) α
          (fun _ ↦ (⊤ : TwoHo.{w})) (ts 1) = (TwoHi.zero : TwoHo.{w}) := by
        rcases TwoHi.eq_zero_or_one (@Term.realize hilbertZeroLanguage TwoHo.{w}
            (hilbertZeroStructure TwoHo.{w}) α (fun _ ↦ (⊤ : TwoHo.{w})) (ts 1)) with h0 | h1
        · exact h0
        · rw [h1, ← TwoHi.top_eq_one, HilbertAlgebra.himp_top] at h
          exact absurd h TwoHi.zero_ne_one.symm
      exact neg_neg_himp_of_neg_neg_eq _ _ (ih 1 h1)

private lemma quasiIdWn_freeHo_step {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {sA : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = sA)
    (hZ : @IsHilbertZeroStructure A sA)
    (h : @Hom hilbertZeroLanguage A TwoHo.{w} sA (hilbertZeroStructure TwoHo.{w}))
    {α : Type w} (iot : α → A) (ht : ∀ x : A, ∃ t : hilbertZeroLanguage.Term α,
      @Term.realize hilbertZeroLanguage A sA α iot t = x)
    (hiot : ∀ u : α, h (iot u) = (⊤ : TwoHo.{w})) (k : ℕ) :
    @QuasiIdentity.Holds hilbertZeroLanguage (quasiIdWn (k + 1)) A sA := by
  subst heq; let _ := hilbertZeroStructure A; let _ := hilbertZeroStructure TwoHo.{w}
  rw [quasiIdWn_succ_holds_iff]; intro x y hneg hdne
  have h1 : h ⊤ = (⊤ : TwoHo.{w}) := h.map_fun HilbertZeroOp.one default
  have h0 : h ⊥ = (TwoHi.zero : TwoHo.{w}) := h.map_fun HilbertZeroOp.zero default
  have himp (u v : A) : h (u ⇨ v) = h u ⇨ h v := by
    have hm := h.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![u, v]
    have ha : (⇑h ∘ ![u, v]) = ![h u, h v] := funext fun j ↦ by fin_cases j <;> rfl
    change h (u ⇨ v) = Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      (⇑h ∘ ![u, v]) at hm; rwa [ha] at hm
  have hx_zero : ∃ i : Fin (k + 1), h (x i) = (TwoHi.zero : TwoHo.{w}) := by
    by_contra hall; push Not at hall
    have hmap : ∀ L : List A, (∀ z ∈ L, h z = ⊤) →
        h (L.foldr (· ⇨ ·) ⊥) = (TwoHi.zero : TwoHo.{w}) := fun L hL ↦ by
      induction L with
      | nil => exact h0
      | cons z zs ih =>
        rw [List.foldr_cons, himp, hL z List.mem_cons_self, ih fun w hw ↦ hL w
          (List.mem_cons_of_mem _ hw), HilbertAlgebra.top_himp]
    have hbot := hmap ((List.finRange (k + 1)).map x) fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      exact (TwoHi.eq_zero_or_one (h (x i))).resolve_left (hall i)
    rw [hneg, h1] at hbot; exact TwoHi.zero_ne_one hbot.symm
  obtain ⟨i₀, hi₀⟩ := hx_zero; obtain ⟨t, ht_eq⟩ := ht (x i₀)
  have ht_two : t.realize (fun _ ↦ (⊤ : TwoHo.{w})) = (TwoHi.zero : TwoHo.{w}) := by
    have hh := congrArg h ht_eq; rw [← HomClass.realize_term h] at hh
    rw [show (⇑h ∘ iot) = fun _ ↦ (⊤ : TwoHo.{w}) from funext hiot] at hh; exact hh.trans hi₀
  have hy := hdne i₀
  rw [← ht_eq, realize_const_top_zero_imp_dne hZ.zero_imp t iot ht_two,
    HilbertAlgebra.himp_self, HilbertAlgebra.top_himp] at hy
  exact hy

/-- **`lem:1-holds-on-free`**: every Cintula–Metcalfe quasi-identity `W'_m` holds in the free
algebra `FreeAlgebra V α` of any subvariety `V ⊆ varHo`. -/
theorem quasiIdWn_holds_freeHo {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) (α : Type w) (m : ℕ) :
    (quasiIdWn m).Holds (FreeAlgebra V α) := by
  rcases m with _ | k; · exact quasiIdWn_zero_holds _
  by_cases hnt : ∃ A ∈ V, Nontrivial A
  · have hZ := mem_varHo_iff.mp (hVsub (freeAlgebra_mem_of_variety' hV α))
    obtain ⟨instA, instB, heq⟩ :=
      exists_hilbertZeroStr (FreeAlgebra.instStructureFreeAlgebra V α) hZ
    exact quasiIdWn_freeHo_step heq hZ
      (FreeAlgebra.liftOfMem (nontrivial_var_contains_two_ho hV hVsub hnt) (fun _ ↦ ⊤))
      (FreeAlgebra.iot V α) (fun x ↦ let ⟨t, ht⟩ := FreeAlgebra.quotMk_surjective V α x
        ⟨t, by rwa [FreeAlgebra.realize_iot]⟩) (fun u ↦ FreeAlgebra.liftOfMem_iot _ _ u) k
  · have _ (j : FreeAlgebra.SeparatingIdx V α) :
        Subsingleton (FreeAlgebra.separatingStruct V α j) :=
      not_nontrivial_iff_subsingleton.mp fun hnj ↦
        hnt ⟨_, FreeAlgebra.separatingStruct_mem V α j, hnj⟩
    have _ : Subsingleton (FreeAlgebra V α) :=
      (FreeAlgebra.residualEmbedding V α).injective.subsingleton
    exact QuasiIdentity.Holds.of_subsingleton _ _

/-- **Corollary (TeX L2503–2506)**: if `V ⊆ varHo` contains `Ac(W_n)` for some `n ≥ 2`, then
`V` is not structurally complete. -/
theorem not_isStructurallyComplete_of_acAlg_posetWn_mem
    {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) {n : ℕ} (hn : 2 ≤ n)
    (hmem : let _ := acAlgPosetWnStr.{w} n
      Bundled.of (c := hilbertZeroLanguage.Structure) (AcAlg (PosetWn.{w} n)) ∈ V) :
    ¬ IsStructurallyComplete V := fun hSC ↦
  let _ := acAlgPosetWnStr.{w} n
  (lt_irrefl n) ((holds_quasiIdWn_acAlg_posetWn_iff hn n).mp
    (hSC (quasiIdWn n) (quasiIdWn_holds_freeHo hV hVsub (ULift.{w} ℕ) n)
      (Bundled.of (AcAlg (PosetWn.{w} n))) hmem))

end CintulaMetcalfe

/-! ### 3. `[Slo12]` Lemma 5.1, `lem:criteria`, `varBo` Projectivity, `cor:SC`, `thm:translation` -/

section CriteriaAndApplications

/-- Canonical constant-`1` endomorphism `t ↦ t(1, ..., 1)` on `FreeAlgebra V (ULift (Fin n))`. -/
noncomputable def constOneEndo {L : Language.{0, 0}} [L.IsAlgebraic] (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (n : ℕ) :
    FreeAlgebra V (ULift.{w} (Fin n)) →[L] FreeAlgebra V (ULift.{w} (Fin n)) :=
  FreeAlgebra.liftOfMem (freeAlgebra_mem_of_variety hV n)
    (fun _ ↦ oneVal one (FreeAlgebra V (ULift.{w} (Fin n))))

@[simp] theorem constOneEndo_iot {L : Language.{0, 0}} [L.IsAlgebraic] (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (n : ℕ)
    (u : ULift.{w} (Fin n)) :
    constOneEndo one hV n (FreeAlgebra.iot V _ u) =
      oneVal one (FreeAlgebra V (ULift.{w} (Fin n))) :=
  FreeAlgebra.liftOfMem_iot _ _ u

private lemma natCard_quotient_lt_of_ne_bot {L : Language.{0, 0}} {C : Type w} [L.Structure C]
    [Finite C] {ν : L.Congruence C} (hν : ν ≠ ⊥) : Nat.card ν.Quotient < Nat.card C := by
  classical
  let _ := Fintype.ofFinite C
  let _ : Finite ν.Quotient := Finite.of_surjective ν.quotMk ν.quotMk_surjective
  let _ := Fintype.ofFinite ν.Quotient
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hninj : ¬ Function.Injective ν.quotMk := fun hinj ↦ hν <| Congruence.ext fun x y ↦
    ⟨fun h ↦ hinj (ν.quotMk_eq_iff.mpr h), fun h ↦ h ▸ ν.refl _⟩
  let g : ν.Quotient → C := Function.surjInv ν.quotMk_surjective
  have hnsurj : ¬ Function.Surjective g := fun hs ↦ hninj fun x y hxy ↦ by
    obtain ⟨q₁, rfl⟩ := hs x; obtain ⟨q₂, rfl⟩ := hs y
    rw [Function.surjInv_eq ν.quotMk_surjective, Function.surjInv_eq ν.quotMk_surjective] at hxy
    rw [hxy]
  obtain ⟨c, hc⟩ := not_forall.mp hnsurj
  exact Fintype.card_lt_of_injective_of_notMem g (Function.injective_surjInv ν.quotMk_surjective) hc

private lemma eq_one_or_op_of_not_two_lt_card {L : Language.{0, 0}} (one : L.Term Empty)
    {D : Type w} [L.Structure D] (hcard : ¬ (2 : Cardinal.{w}) < Cardinal.mk D)
    {op : D} (hop : IsOpremum one D op) (x : D) : x = oneVal one D ∨ x = op := by
  by_contra hno; push Not at hno
  have hop_ne : op ≠ oneVal one D := ((isOpremum_iff one D op).mp hop).1
  let f : ULift.{w} (Fin 3) → D := fun i ↦ ![oneVal one D, op, x] i.down
  have hf : Function.Injective f := fun ⟨i⟩ ⟨j⟩ hij ↦ congrArg ULift.up <| by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact absurd hij hop_ne.symm | exact absurd hij hno.1.symm |
      exact absurd hij hop_ne | exact absurd hij hno.2.symm | exact absurd hij hno.1 |
      exact absurd hij hno.2
  exact hcard (lt_of_lt_of_le (by norm_num)
    (by simpa using Cardinal.mk_le_of_injective hf : (3 : Cardinal.{w}) ≤ Cardinal.mk D))

private lemma slo12_atomic_lift {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (one : L.Term Empty) (s : L.Term (Fin 2)) (hF : IsFregean L one V)
    (hs : IsPointedSubtractiveTerm L one s V)
    (hsub : ∀ (D : Bundled.{w} L.Structure), D ∈ V → IsSubdirectlyIrreducible L D →
      (2 : Cardinal.{w}) < Cardinal.mk D → ∀ op : D, IsOpremum one D op →
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → D),
        (∀ i, xs i ≠ op) → Structure.funMap f xs ≠ op)
    {n : ℕ} {a : FreeAlgebra V (ULift.{w} (Fin n))}
    (ha1 : constOneEndo one hV n a = oneVal one _)
    {C : Type w} [L.Structure C] (hCV : Bundled.of (c := L.Structure) C ∈ V)
    {ν : L.Congruence C} (hν_atom : IsAtom ν)
    (ψ : FreeAlgebra V (ULift.{w} (Fin n)) →[L] ν.Quotient) (hψa : ψ a = oneVal one ν.Quotient) :
    ∃ φ' : FreeAlgebra V (ULift.{w} (Fin n)) →[L] C,
      ν.quotMk.comp φ' = ψ ∧ φ' a = oneVal one C := by
  classical
  choose a_pre ha_pre using fun i : Fin n ↦
    ν.quotMk_surjective (ψ (FreeAlgebra.iot V _ (ULift.up i)))
  let φ : FreeAlgebra V (ULift.{w} (Fin n)) →[L] C :=
    FreeAlgebra.liftOfMem hCV (fun u ↦ a_pre u.down)
  have hφ_comp : ν.quotMk.comp φ = ψ := FreeAlgebra.hom_ext fun u ↦ by
    simp [φ, FreeAlgebra.liftOfMem_iot, ha_pre]
  by_cases hφa : φ a = oneVal one C; · exact ⟨φ, hφ_comp, hφa⟩
  have hν_rel : ν (oneVal one C) (φ a) := by
    rw [← ν.quotMk_eq_iff, HomClass.map_oneVal ν.quotMk one]
    exact ((DFunLike.congr_fun hφ_comp a).trans hψa).symm
  have hpri : Congruence.principal (L := L) (oneVal one C) (φ a) = ν :=
    (hν_atom.le_iff.mp (Congruence.principal_le_iff.mpr hν_rel)).resolve_left fun hbot ↦
      hφa (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal _ _)).symm
  have hnot_all : ¬ ∀ μ : CmPoset L C, ν ≤ μ.1 := fun hall ↦ hν_atom.1 <| le_bot_iff.mp <| by
    rw [← Congruence.sInf_isCompletelyMeetIrred_eq_bot (L := L) (M := C)]
    exact le_sInf fun μ hμ ↦ hall ⟨μ, hμ⟩
  push Not at hnot_all; obtain ⟨μ, hμ_not⟩ := hnot_all
  let _ : IsModularLattice (L.Congruence C) := isCongruenceModular_iff.mp
    ((hF _ hCV).isOneRegularOn.isCongruenceModular_of_isPointedSubtractive (hs _ hCV))
  have hcov_eq : cmCover μ.1 = μ.1 ⊔ ν := by
    have hlt : μ.1 < μ.1 ⊔ ν := lt_of_le_of_ne le_sup_left fun h ↦
      hμ_not (le_sup_right.trans_eq h.symm)
    have hle := cmCover_le_of_lt hlt
    have hinf : cmCover μ.1 ⊓ ν = ν := (hν_atom.le_iff.mp inf_le_right).resolve_left fun hbot ↦ by
      have hmod : cmCover μ.1 = μ.1 ⊔ (ν ⊓ cmCover μ.1) :=
        (inf_of_le_right hle).symm.trans (sup_inf_assoc_of_le ν (lt_cmCover μ).le)
      rw [inf_comm, hbot, sup_bot_eq] at hmod; exact (lt_cmCover μ).ne' hmod
    exact le_antisymm hle (sup_le (lt_cmCover μ).le (hinf ▸ inf_le_left))
  let D := μ.1.Quotient
  have hDV : Bundled.of (c := L.Structure) D ∈ V := hV.quotient_mem hCV μ.1
  have hSI : IsSubdirectlyIrreducible L D :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μ.2
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si one hF hDV).mp hSI
  have hqt0 : μ.1.quotMk (φ a) = op :=
    (mem_cmMapSSet_iff_quotMk_eq_opremum one hV hF hCV μ hop (φ a)).mp <| by
      rw [mem_cmMapSSet_iff, show oneVal one (Bundled.of (c := L.Structure) C) = oneVal one C
        from rfl, hpri, hcov_eq]
  let a' : Fin n → C := fun i ↦
    if μ.1.quotMk (a_pre i) = op then s.realize ![φ a, a_pre i] else a_pre i
  let φ' : FreeAlgebra V (ULift.{w} (Fin n)) →[L] C :=
    FreeAlgebra.liftOfMem hCV (fun u ↦ a' u.down)
  have hν_a' (i : Fin n) : ν (a_pre i) (a' i) := by
    dsimp only [a']; split_ifs
    · have h1 := ν.realize_term_equiv s (v₁ := ![oneVal one C, a_pre i])
        (v₂ := ![φ a, a_pre i]) fun j ↦ by fin_cases j; exacts [hν_rel, ν.refl _]
      have h0 : s.realize ![oneVal one C, a_pre i] = a_pre i :=
        (hs (Bundled.of C) hCV).one_left (a_pre i)
      rwa [h0] at h1
    · exact ν.refl _
  have hφ'_comp : ν.quotMk.comp φ' = ψ := FreeAlgebra.hom_ext fun u ↦ by
    rw [Hom.comp_apply, FreeAlgebra.liftOfMem_iot]
    exact (ν.quotMk_eq_iff.mpr (ν.symm (hν_a' u.down))).trans (ha_pre u.down)
  have hμ_a' (i : Fin n) : μ.1.quotMk (a' i) ≠ op := by
    dsimp only [a']; split_ifs with hi
    · rw [← HomClass.realize_term_fin2 μ.1.quotMk, hqt0, hi, (hs _ hDV).diag op]
      exact (((isOpremum_iff one D op).mp hop).1).symm
    · exact hi
  have hμ_ne_op : μ.1.quotMk (φ' a) ≠ op := by
    by_cases hcard : (2 : Cardinal.{w}) < Cardinal.mk D
    · let S_D : L.Substructure D :=
        ⟨{x : D | x ≠ op}, fun {_} f xs hxs ↦ hsub (Bundled.of D) hDV hSI hcard op hop f xs hxs⟩
      have hinc : Substructure.closure L (Set.range (FreeAlgebra.iot V (ULift.{w} (Fin n)))) ≤
          S_D.comap (μ.1.quotMk.comp φ') := Substructure.closure_le.mpr <| by
        rintro _ ⟨⟨i⟩, rfl⟩; change μ.1.quotMk (φ' (FreeAlgebra.iot V _ (ULift.up i))) ≠ op
        rw [FreeAlgebra.liftOfMem_iot]; exact hμ_a' i
      exact hinc (FreeAlgebra.closure_range_iot V (ULift.{w} (Fin n)) ▸ Substructure.mem_top a)
    · have hall1 (i : Fin n) : μ.1.quotMk (a' i) = oneVal one D :=
        (eq_one_or_op_of_not_two_lt_card one hcard hop _).resolve_right (hμ_a' i)
      let cD : FreeAlgebra V (ULift.{w} (Fin n)) →[L] D :=
        FreeAlgebra.liftOfMem hDV (fun _ ↦ oneVal one D)
      have heq_comp : μ.1.quotMk.comp φ' = cD.comp (constOneEndo one hV n) :=
        FreeAlgebra.hom_ext fun u ↦ by
          simp only [Hom.comp_apply, FreeAlgebra.liftOfMem_iot, φ', cD, constOneEndo_iot]
          rw [HomClass.map_oneVal, hall1 u.down]
      have h := DFunLike.congr_fun heq_comp a
      rw [Hom.comp_apply, Hom.comp_apply, ha1, HomClass.map_oneVal cD one] at h
      rw [h]; exact (((isOpremum_iff one D op).mp hop).1).symm
  refine ⟨φ', hφ'_comp, by_contra fun hne1 ↦ hμ_ne_op <|
    (mem_cmMapSSet_iff_quotMk_eq_opremum one hV hF hCV μ hop (φ' a)).mp ?_⟩
  have hν_rel' : ν (oneVal one C) (φ' a) := by
    rw [← ν.quotMk_eq_iff, HomClass.map_oneVal ν.quotMk one]
    exact ((DFunLike.congr_fun hφ'_comp a).trans hψa).symm
  have hpri' : Congruence.principal (L := L) (oneVal one C) (φ' a) = ν :=
    (hν_atom.le_iff.mp (Congruence.principal_le_iff.mpr hν_rel')).resolve_left fun hbot ↦
      hne1 (Congruence.bot_rel.mp (hbot ▸ Congruence.self_principal _ _)).symm
  rw [mem_cmMapSSet_iff, show oneVal one (Bundled.of (c := L.Structure) C) = oneVal one C from rfl,
    hpri', hcov_eq]

private lemma slo12_finite_lift {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (one : L.Term Empty) (s : L.Term (Fin 2)) (hF : IsFregean L one V)
    (hs : IsPointedSubtractiveTerm L one s V)
    (hsub : ∀ (D : Bundled.{w} L.Structure), D ∈ V → IsSubdirectlyIrreducible L D →
      (2 : Cardinal.{w}) < Cardinal.mk D → ∀ op : D, IsOpremum one D op →
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → D),
        (∀ i, xs i ≠ op) → Structure.funMap f xs ≠ op)
    {n : ℕ} {a : FreeAlgebra V (ULift.{w} (Fin n))} (ha1 : constOneEndo one hV n a = oneVal one _) :
    ∀ (k : ℕ) {C B : Type w} [L.Structure C] [L.Structure B],
      Bundled.of (c := L.Structure) C ∈ V → Bundled.of (c := L.Structure) B ∈ V →
      Finite C → Nat.card C ≤ k → ∀ (g : C →[L] B), Function.Surjective g →
        ∀ (φ : FreeAlgebra V (ULift.{w} (Fin n)) →[L] C), g (φ a) = oneVal one B →
          ∃ φ' : FreeAlgebra V (ULift.{w} (Fin n)) →[L] C,
            g.comp φ' = g.comp φ ∧ φ' a = oneVal one C := by
  classical
  intro k; induction k with
  | zero =>
    intro C _ _ _ _ _ hfin hcard _ _ φ _
    have h0 := Nat.eq_zero_of_le_zero hcard; have hpos := @Nat.card_pos C ⟨φ a⟩ hfin; omega
  | succ k ih =>
    intro C B _ _ hCV hBV hCfin hcard g hg φ hga
    by_cases hker : Congruence.ker g = ⊥
    · exact ⟨φ, rfl, ((Congruence.ker_eq_bot_iff g).mp hker)
        (hga.trans (HomClass.map_oneVal g one).symm)⟩
    · let _ : Finite (L.Congruence C) := congruence_finite_of_finite L C
      let S_con : Set (L.Congruence C) := {c | ⊥ < c ∧ c ≤ Congruence.ker g}
      obtain ⟨ν, hνmin⟩ := S_con.toFinite.toFinset.exists_minimal
        ⟨Congruence.ker g, (Set.Finite.mem_toFinset _).mpr ⟨bot_lt_iff_ne_bot.mpr hker, le_rfl⟩⟩
      obtain ⟨hν_pos, hν_le⟩ := (Set.Finite.mem_toFinset _).mp hνmin.prop
      have hν_atom : IsAtom ν := ⟨hν_pos.ne', fun c hc ↦ by_contra fun hc_ne ↦ hc.not_ge
        (hνmin.le_of_le ((Set.Finite.mem_toFinset _).mpr ⟨bot_lt_iff_ne_bot.mpr hc_ne,
          hc.le.trans hν_le⟩) hc.le)⟩
      obtain ⟨ψ, hψ_comp, hψa⟩ := ih (hV.quotient_mem hCV ν) hBV
        (Finite.of_surjective ν.quotMk ν.quotMk_surjective)
        (Nat.lt_succ_iff.mp ((natCard_quotient_lt_of_ne_bot hν_atom.1).trans_le hcard))
        (ν.lift g hν_le) ((Congruence.surjective_lift_iff hν_le).mpr hg) (ν.quotMk.comp φ)
        (by simpa using hga)
      obtain ⟨φ', hφ'_comp, hφ'a⟩ := slo12_atomic_lift hV one s hF hs hsub ha1 hCV hν_atom ψ hψa
      have h1 : g = (ν.lift g hν_le).comp ν.quotMk := (ν.lift_comp_quotMk g hν_le).symm
      refine ⟨φ', ?_, hφ'a⟩
      rw [h1, Hom.comp_assoc, hφ'_comp, hψ_comp, ← Hom.comp_assoc, ← h1]

/-- **`[Slo12]` Lemma 5.1**: in a Fregean, subtractive variety `V` of finite signature where
`D \ {op}` is a subuniverse of every SI `D ∈ V` with `|D| > 2`, every principal quotient
`F_V(n) / θ(1, a)` with `a(1̄) = 1` is projective in `V`. -/
theorem slo12_lemma_5_1 {L : Language.{0, 0}} [L.IsAlgebraic] [Finite (Σ m, L.Functions m)]
    (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hF : IsFregean L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hsub : ∀ (D : Bundled.{w} L.Structure), D ∈ V → IsSubdirectlyIrreducible L D →
      (2 : Cardinal.{w}) < Cardinal.mk D → ∀ op : D, IsOpremum one D op →
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → D),
        (∀ i, xs i ≠ op) → Structure.funMap f xs ≠ op)
    {n : ℕ} (a : FreeAlgebra V (ULift.{w} (Fin n)))
    (ha1 : constOneEndo one hV n a = oneVal one _) :
    IsProjectiveIn (Congruence.principal (L := L) (oneVal one _) a).Quotient V := by
  let F := FreeAlgebra V (ULift.{w} (Fin n))
  let θ := Congruence.principal (L := L) (oneVal one F) a
  refine ⟨hV.quotient_mem (freeAlgebra_mem_of_variety hV n) θ, fun A B hAV hBV g hg f ↦ ?_⟩
  let f₀ : F →[L] B := f.comp θ.quotMk
  have hf₀a : f₀ a = oneVal one B := by
    rw [← HomClass.map_oneVal f₀ one]
    exact congrArg f (θ.quotMk_eq_iff.mpr (Congruence.self_principal _ _)).symm
  choose c₀ hc₀ using fun i : Fin n ↦ hg (f₀ (FreeAlgebra.iot V _ (ULift.up i)))
  let C₀ : L.Substructure A := Substructure.closure L (Set.range c₀)
  have hC₀fin : Finite C₀ := ((isLocallyFiniteClass_of_isFregean_subuniverse one hV hF hsub)
    A hAV (Set.range c₀) (Set.finite_range c₀)).to_subtype
  have hC₀V : Bundled.of (c := L.Structure) C₀ ∈ V :=
    (isEquationalVariety_iff_closed.mp hV).2.1 (mem_classS_of_embedding hAV C₀.subtype)
  let B₀ : L.Substructure B := C₀.map g
  have hB₀V : Bundled.of (c := L.Structure) B₀ ∈ V :=
    (isEquationalVariety_iff_closed.mp hV).2.1 (mem_classS_of_embedding hBV B₀.subtype)
  let g₀ : C₀ →[L] B₀ := (g.domRestrict C₀).codRestrict B₀ fun x ↦ ⟨x.1, x.2, rfl⟩
  let φ₀ : F →[L] C₀ :=
    FreeAlgebra.liftOfMem hC₀V (fun u ↦ ⟨c₀ u.down, Substructure.subset_closure ⟨u.down, rfl⟩⟩)
  have hB₀_comp : B₀.subtype.toHom.comp (g₀.comp φ₀) = f₀ := FreeAlgebra.hom_ext fun u ↦ by
    simp only [Hom.comp_apply, FreeAlgebra.liftOfMem_iot, φ₀, g₀]; exact hc₀ u.down
  have hga : g₀ (φ₀ a) = oneVal one B₀ := B₀.subtype.injective <| by
    simpa [HomClass.map_oneVal] using (DFunLike.congr_fun hB₀_comp a).trans hf₀a
  obtain ⟨φ', hφ'_comp, hφ'a⟩ := slo12_finite_lift hV one s hF hs hsub ha1 (Nat.card C₀)
    hC₀V hB₀V hC₀fin le_rfl g₀ (fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩) φ₀ hga
  let h₀ : F →[L] A := C₀.subtype.toHom.comp φ'
  have hle : θ ≤ Congruence.ker h₀ := Congruence.principal_le_iff.mpr <| by
    rw [Congruence.ker_rel, HomClass.map_oneVal]
    change oneVal one A = C₀.subtype (φ' a); rw [hφ'a, HomClass.map_oneVal]
  refine ⟨θ.lift h₀ hle, θ.hom_ext (Hom.ext fun x ↦ ?_)⟩
  change g (θ.lift h₀ hle (θ.quotMk x)) = f (θ.quotMk x); rw [θ.lift_quotMk]
  change (B₀.subtype.toHom.comp (g₀.comp φ')) x = f₀ x; rw [hφ'_comp, hB₀_comp]

/-- **Lemma `lem:criteria`** (TeX L2578–2616): under the hypotheses of `[Slo12]` Lemma 5.1,
`F_V(n) / ψ` is projective whenever every `t ∈ 1 / ψ` satisfies `t(1̄) = 1`. -/
theorem lem_criteria {L : Language.{0, 0}} [L.IsAlgebraic] [Finite (Σ m, L.Functions m)]
    (one : L.Term Empty) (s : L.Term (Fin 2))
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (hF : IsFregean L one V) (hs : IsPointedSubtractiveTerm L one s V)
    (hsub : ∀ (D : Bundled.{w} L.Structure), D ∈ V → IsSubdirectlyIrreducible L D →
      (2 : Cardinal.{w}) < Cardinal.mk D → ∀ op : D, IsOpremum one D op →
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → D),
        (∀ i, xs i ≠ op) → Structure.funMap f xs ≠ op)
    {n : ℕ} (ψ : L.Congruence (FreeAlgebra V (ULift.{w} (Fin n))))
    (hψ : ∀ a : FreeAlgebra V (ULift.{w} (Fin n)),
      ψ (oneVal one _) a → constOneEndo one hV n a = oneVal one _) :
    IsProjectiveIn ψ.Quotient V := by
  classical
  let F := FreeAlgebra V (ULift.{w} (Fin n))
  have hFV := freeAlgebra_mem_of_variety hV n
  have hFfin : Finite F := (isLocallyFiniteClass_of_isFregean_subuniverse one hV hF hsub
    ).finite_of_isFinitelyGenerated hFV
    ⟨Set.range (FreeAlgebra.iot V _), Set.finite_range _, FreeAlgebra.closure_range_iot V _⟩
  let _ := Fintype.ofFinite F
  let S_ψ : Finset F := Finset.univ.filter (fun u : F ↦ ψ (oneVal one F) u)
  have hψ_eq : ψ = S_ψ.sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u) := by
    refine le_antisymm ?_ (Finset.sup_le fun _ hu ↦
      Congruence.principal_le_iff.mpr (Finset.mem_filter.mp hu).2)
    rw [(isOneRegularOn_iff_eq_biSup_principal.mp (hF (Bundled.of F) hFV).isOneRegularOn) ψ]
    exact iSup₂_le fun u hu ↦ Finset.le_sup
      (f := fun x ↦ Congruence.principal (L := L) (oneVal one F) x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  have hsub_ind : ∀ S : Finset F,
      S.sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u) ≤ ψ →
      ∃ τ : F →[L] F,
        Congruence.ker τ = S.sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u) ∧
          ∀ a : F, (S.sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u)) (τ a) a := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _; exact ⟨Hom.id L F,
        by simp [(Congruence.ker_eq_bot_iff (Hom.id L F)).mpr Function.injective_id],
        fun a ↦ (⊥ : L.Congruence F).refl a⟩
    | @insert t S₀ _ ih =>
      intro hle
      let φ := S₀.sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u)
      have hφ_le : φ ≤ ψ := (Finset.sup_mono (Finset.subset_insert t S₀)).trans hle
      obtain ⟨τ, hkerτ, hrelτ⟩ := ih hφ_le
      have hτt_rel : ψ (oneVal one F) (τ t) := ψ.trans (hle (Finset.le_sup (f := fun u ↦
        Congruence.principal (L := L) (oneVal one F) u) (Finset.mem_insert_self t S₀)
        (Congruence.self_principal _ _))) (ψ.symm (hφ_le (hrelτ t)))
      obtain ⟨γ, hkerγ, hrelγ⟩ := (lem_Prop2_6 hV (freeAlgebra_isProjectiveIn hV _) _).mp
        (slo12_lemma_5_1 one s hV hF hs hsub (τ t) (hψ (τ t) hτt_rel))
      let ψ' := (insert t S₀).sup (fun u ↦ Congruence.principal (L := L) (oneVal one F) u)
      have hφ_ψ' : φ ≤ ψ' := Finset.sup_mono (Finset.subset_insert t S₀)
      have hθ_le : Congruence.principal (L := L) (oneVal one F) (τ t) ≤ ψ' :=
        Congruence.principal_le_iff.mpr <| ψ'.trans (Finset.le_sup (f := fun u ↦
          Congruence.principal (L := L) (oneVal one F) u) (Finset.mem_insert_self t S₀)
          (Congruence.self_principal _ _)) (ψ'.symm (hφ_ψ' (hrelτ t)))
      refine ⟨γ.comp τ, Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
        fun a ↦ ψ'.trans (hθ_le (hrelγ (τ a))) (hφ_ψ' (hrelτ a))⟩
      · rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply] at hxy
        exact ψ'.trans (ψ'.symm (ψ'.trans (hθ_le (hrelγ (τ x))) (hφ_ψ' (hrelτ x))))
          (hxy ▸ ψ'.trans (hθ_le (hrelγ (τ y))) (hφ_ψ' (hrelτ y)))
      · have hle_ker : ψ' ≤ Congruence.ker (γ.comp τ) := by
          dsimp only [ψ']; rw [Finset.sup_insert]
          refine sup_le (Congruence.principal_le_iff.mpr ?_) fun u v huv ↦ ?_
          · rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply, HomClass.map_oneVal τ one,
              ← Congruence.ker_rel γ, hkerγ]; exact Congruence.self_principal _ _
          · rw [Congruence.ker_rel, Hom.comp_apply, Hom.comp_apply,
              show τ u = τ v from (Congruence.ker_rel τ).mp (hkerτ ▸ huv)]
        exact hle_ker hxy
  obtain ⟨τ, hker, hrel⟩ := hsub_ind S_ψ (le_of_eq hψ_eq.symm)
  exact (lem_Prop2_6 hV (freeAlgebra_isProjectiveIn hV _) ψ).mpr
    ⟨τ, hψ_eq ▸ hker, fun a ↦ hψ_eq ▸ hrel a⟩

private lemma varBo_endo_aux {B : Type w} (instB : BrouwerianSemilattice B) (instBot : Bot B)
    [Finite B] {s₁ : brouwerianZeroLanguage.Structure B}
    (heq : @brouwerianZeroStructure B instB instBot = s₁)
    (hzero : @IsBrouwerianZeroStructure B s₁) (ψ : @Congruence brouwerianZeroLanguage B s₁)
    (hbot : ¬ ψ (@oneVal brouwerianZeroLanguage brouwerianZeroOneTerm B s₁)
      (@oneVal brouwerianZeroLanguage brouwerianZeroTerm B s₁)) :
    ∃ τ : @Hom brouwerianZeroLanguage B B s₁ s₁,
      @Congruence.ker brouwerianZeroLanguage B B s₁ s₁ τ = ψ ∧ ∀ a : B, ψ (τ a) a := by
  subst heq
  classical
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianZeroStructure B
  have hbot' : ¬ ψ ⊤ ⊥ := by
    rwa [oneVal_def, realize_brouwerianZeroOneTerm, oneVal_def, realize_brouwerianZeroTerm] at hbot
  let e := brouwerianZeroFilterOrderIsoCongruence B
  let F₀ : HilbertFilter B := e.symm ψ
  have hF₀_iff (x : B) : x ∈ F₀ ↔ ψ ⊤ x := by
    have h1 := brouwerianZeroFilterOrderIsoCongruence_rel B F₀ ⊤ x
    rw [e.apply_symm_apply, BrouwerianSemilattice.toHilbertAlgebra_himp,
      BrouwerianSemilattice.toHilbertAlgebra_top, BrouwerianSemilattice.top_himp,
      BrouwerianSemilattice.himp_top] at h1
    exact ⟨fun hx ↦ h1.mpr ⟨hx, F₀.top_mem⟩, fun hψ ↦ (h1.mp hψ).1⟩
  let _ : Finite (HilbertFilter B) := Finite.of_injective (fun K : HilbertFilter B ↦ (K : Set B))
    SetLike.coe_injective
  let S_fil : Set (HilbertFilter B) := {K | F₀ ≤ K ∧ (⊥ : B) ∉ K}
  obtain ⟨M, hMmax⟩ := S_fil.toFinite.toFinset.exists_maximal
    ⟨F₀, (Set.Finite.mem_toFinset _).mpr ⟨le_rfl, fun h ↦ hbot' ((hF₀_iff ⊥).mp h)⟩⟩
  obtain ⟨hF₀M, hMbot⟩ := (Set.Finite.mem_toFinset _).mp hMmax.prop
  have hmono {K : HilbertFilter B} {x y : B} (hxy : x ≤ y) (hx : x ∈ K) : y ∈ K :=
    K.mem_of_hilbertLe ((BrouwerianSemilattice.toHilbertAlgebra_hilbertLe_iff _ _).mpr hxy) hx
  have himp0 {x y : B} : x ⇨ ⊥ ≤ x ⇨ y :=
    (BrouwerianSemilattice.toHilbertAlgebra_hilbertLe_iff _ _).mp (HilbertAlgebra.himp_mono_right x
      ((BrouwerianSemilattice.toHilbertAlgebra_hilbertLe_iff _ _).mpr
        ((BrouwerianSemilattice.himp_eq_top_iff _ _).mp (hzero.zero_imp y))))
  have hM_neg (a : B) (ha : a ∉ M) : a ⇨ ⊥ ∈ M := by
    rw [← HilbertFilter.mem_sup_principal M a ⊥]; by_contra hnot
    have hlt : M < M ⊔ HilbertFilter.principal a := lt_of_le_of_ne le_sup_left fun h ↦
      ha (((le_sup_right : HilbertFilter.principal a ≤ M ⊔ HilbertFilter.principal a).trans_eq
        h.symm) (HilbertFilter.self_mem_principal a))
    exact hlt.not_ge (hMmax.le_of_ge ((Set.Finite.mem_toFinset _).mpr
      ⟨hF₀M.trans le_sup_left, hnot⟩) hlt.le)
  have hM_inf (a b : B) : a ⊓ b ∈ M ↔ a ∈ M ∧ b ∈ M :=
    ⟨fun hab ↦ ⟨hmono inf_le_left hab, hmono inf_le_right hab⟩,
      fun ⟨ha, hb⟩ ↦ HilbertFilter.inf_mem M ha hb⟩
  have hM_himp (a b : B) : a ⇨ b ∈ M ↔ (a ∈ M → b ∈ M) :=
    ⟨fun hab ha ↦ M.imp_mem ha hab, fun h ↦ by
      by_cases ha : a ∈ M
      exacts [hmono (BrouwerianSemilattice.le_himp a b) (h ha), hmono himp0 (hM_neg a ha)]⟩
  let s_fin : Finset B := (F₀ : Set B).toFinite.toFinset
  let d : B := s_fin.inf id
  have hd_mem : d ∈ F₀ := by
    have hinf : ∀ t : Finset B, (∀ x ∈ t, x ∈ F₀) → t.inf id ∈ F₀ := fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty => rw [Finset.inf_empty]; exact F₀.top_mem
      | insert x t' _ ih =>
        rw [Finset.inf_insert]; exact HilbertFilter.inf_mem F₀ (ht x (Finset.mem_insert_self _ _))
          (ih fun y hy ↦ ht y (Finset.mem_insert_of_mem hy))
    exact hinf s_fin fun x hx ↦ (Set.Finite.mem_toFinset _).mp hx
  have hd_iff (x : B) : x ∈ F₀ ↔ d ≤ x :=
    ⟨fun hx ↦ Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr hx),
     fun hdx ↦ hmono hdx hd_mem⟩
  have hψ_iff (x y : B) : ψ x y ↔ d ⊓ x = d ⊓ y := by
    rw [← e.apply_symm_apply ψ, brouwerianZeroFilterOrderIsoCongruence_rel]
    change x ⇨ y ∈ F₀ ∧ y ⇨ x ∈ F₀ ↔ d ⊓ x = d ⊓ y
    rw [hd_iff, hd_iff, BrouwerianSemilattice.le_himp_iff, BrouwerianSemilattice.le_himp_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (le_inf inf_le_left h1) (le_inf inf_le_left h2),
      fun heq ↦ ⟨heq ▸ inf_le_right, heq.symm ▸ inf_le_right⟩⟩
  let eNeg : B := (d ⇨ ⊥) ⇨ ⊥
  have hd_le_e : d ≤ eNeg := by
    rw [BrouwerianSemilattice.le_himp_iff, BrouwerianSemilattice.inf_himp_eq_inf]
    exact inf_le_right
  have he_inf_d0 : eNeg ⊓ (d ⇨ ⊥) = ⊥ := le_antisymm
    (BrouwerianSemilattice.himp_inf_le (d ⇨ ⊥) ⊥)
    ((BrouwerianSemilattice.himp_eq_top_iff _ _).mp (hzero.zero_imp _))
  have hhimp_e (a : B) : (d ⇨ a) ⇨ eNeg = eNeg := le_antisymm (by
    rw [BrouwerianSemilattice.le_himp_iff, ← inf_idem (d ⇨ ⊥), ← inf_assoc]
    exact le_trans (inf_le_inf_right _ ((inf_le_inf_left _ himp0).trans
      (BrouwerianSemilattice.himp_inf_le _ _))) he_inf_d0.le) (BrouwerianSemilattice.le_himp _ _)
  have hcomp_himp (a b : B) : (eNeg ⊓ (d ⇨ a)) ⇨ (d ⇨ b) = d ⇨ (a ⇨ b) := by
    refine le_antisymm (le_trans (b := (d ⊓ (d ⇨ a)) ⇨ (d ⇨ b)) ?_ (le_of_eq ?_)) ?_
    · rw [BrouwerianSemilattice.le_himp_iff]
      exact (inf_le_inf_left _ (inf_le_inf_right _ hd_le_e)).trans
        (BrouwerianSemilattice.himp_inf_le _ _)
    · rw [BrouwerianSemilattice.inf_himp_eq_inf, BrouwerianSemilattice.inf_himp,
        HilbertAlgebra.himp_left_comm a d b, ← BrouwerianSemilattice.inf_himp, inf_idem]
    · rw [BrouwerianSemilattice.le_himp_iff, BrouwerianSemilattice.le_himp_iff]
      calc (d ⇨ (a ⇨ b)) ⊓ (eNeg ⊓ (d ⇨ a)) ⊓ d
          ≤ (d ⇨ (a ⇨ b)) ⊓ (d ⇨ a) ⊓ d := inf_le_inf_right d (inf_le_inf_left _ inf_le_right)
        _ = (d ⊓ (d ⇨ (a ⇨ b))) ⊓ (d ⇨ a) := by ac_rfl
        _ = (d ⊓ (a ⇨ b)) ⊓ (d ⇨ a) := by rw [BrouwerianSemilattice.inf_himp_eq_inf]
        _ = (d ⊓ (d ⇨ a)) ⊓ (a ⇨ b) := by ac_rfl
        _ = (d ⊓ a) ⊓ (a ⇨ b) := by rw [BrouwerianSemilattice.inf_himp_eq_inf]
        _ ≤ (a ⇨ b) ⊓ a := by rw [inf_comm]; exact inf_le_inf_left _ inf_le_right
        _ ≤ b := BrouwerianSemilattice.himp_inf_le a b
  let f : B → B := fun a ↦ if a ∈ M then d ⇨ a else eNeg ⊓ (d ⇨ a)
  have hf_pos {a : B} (ha : a ∈ M) : f a = d ⇨ a := ite_eq_left_iff.mpr fun h ↦ absurd ha h
  have hf_neg {a : B} (ha : a ∉ M) : f a = eNeg ⊓ (d ⇨ a) :=
    ite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hf_top : f ⊤ = ⊤ := by rw [hf_pos M.top_mem, BrouwerianSemilattice.himp_top]
  have hf_bot : f ⊥ = ⊥ := by rw [hf_neg hMbot, he_inf_d0]
  have hf_inf (a b : B) : f (a ⊓ b) = f a ⊓ f b := by
    by_cases ha : a ∈ M <;> by_cases hb : b ∈ M
    · rw [hf_pos ((hM_inf a b).mpr ⟨ha, hb⟩), hf_pos ha, hf_pos hb,
        BrouwerianSemilattice.himp_inf_distrib]
    · rw [hf_neg fun h ↦ hb ((hM_inf a b).mp h).2, hf_pos ha, hf_neg hb,
        BrouwerianSemilattice.himp_inf_distrib]; ac_rfl
    · rw [hf_neg fun h ↦ ha ((hM_inf a b).mp h).1, hf_neg ha, hf_pos hb,
        BrouwerianSemilattice.himp_inf_distrib]; ac_rfl
    · rw [hf_neg fun h ↦ ha ((hM_inf a b).mp h).1, hf_neg ha, hf_neg hb,
        BrouwerianSemilattice.himp_inf_distrib,
        show (eNeg ⊓ (d ⇨ a)) ⊓ (eNeg ⊓ (d ⇨ b)) = (eNeg ⊓ eNeg) ⊓ ((d ⇨ a) ⊓ (d ⇨ b)) by ac_rfl,
        inf_idem]
  have hf_himp (a b : B) : f (a ⇨ b) = f a ⇨ f b := by
    by_cases ha : a ∈ M <;> by_cases hb : b ∈ M
    · rw [hf_pos ((hM_himp a b).mpr fun _ ↦ hb), hf_pos ha, hf_pos hb,
        BrouwerianSemilattice.himp_distrib]
    · rw [hf_neg fun h ↦ hb ((hM_himp a b).mp h ha), hf_pos ha, hf_neg hb,
        BrouwerianSemilattice.himp_inf_distrib, hhimp_e, BrouwerianSemilattice.himp_distrib]
    · rw [hf_pos ((hM_himp a b).mpr fun h ↦ absurd h ha), hf_neg ha, hf_pos hb, hcomp_himp]
    · rw [hf_pos ((hM_himp a b).mpr fun h ↦ absurd h ha), hf_neg ha, hf_neg hb,
        BrouwerianSemilattice.himp_inf_distrib,
        (BrouwerianSemilattice.himp_eq_top_iff _ _).mpr inf_le_left, top_inf_eq, hcomp_himp]
  let τ : B →[brouwerianZeroLanguage] B := ⟨f, fun {_} fn xs ↦ by
    cases fn; exacts [hf_top, hf_bot, hf_inf (xs 0) (xs 1), hf_himp (xs 0) (xs 1)],
    fun r _ ↦ isEmptyElim r⟩
  have hd_inf_f (a : B) : d ⊓ f a = d ⊓ a := by
    by_cases ha : a ∈ M
    · rw [hf_pos ha, BrouwerianSemilattice.inf_himp_eq_inf]
    · rw [hf_neg ha, ← inf_assoc, inf_eq_left.mpr hd_le_e, BrouwerianSemilattice.inf_himp_eq_inf]
  refine ⟨τ, Congruence.ext fun x y ↦ ⟨fun hxy ↦ (hψ_iff x y).mpr
    ((hd_inf_f x).symm.trans ((congrArg (d ⊓ ·) hxy).trans (hd_inf_f y))), fun hxy ↦ ?_⟩,
    fun a ↦ (hψ_iff (τ a) a).mpr (hd_inf_f a)⟩
  have ⟨h1, h2⟩ :=
    (e.apply_symm_apply ψ ▸ brouwerianZeroFilterOrderIsoCongruence_rel B F₀ x y).mp hxy
  have hmem_iff : x ∈ M ↔ y ∈ M := ⟨fun hx ↦ (hM_himp x y).mp (hF₀M h1) hx,
    fun hy ↦ (hM_himp y x).mp (hF₀M h2) hy⟩
  have hsub (z : B) : d ⇨ (d ⊓ z) = d ⇨ z := by
    rw [BrouwerianSemilattice.himp_inf_distrib, BrouwerianSemilattice.himp_self, top_inf_eq]
  have hhimp_eq : d ⇨ x = d ⇨ y := by rw [← hsub x, (hψ_iff x y).mp hxy, hsub y]
  change f x = f y; dsimp only [f]; simp only [hmem_iff, hhimp_eq]

/-- Every quotient `F_W(n) / ψ` with `0 ∉ 1 / ψ` is projective in any subvariety `W ⊆ varBo`
(`TeX` L2631–2634, `[Slo12]` Thm 4.7 & Prop 4.11). -/
theorem varBo_quotient_isProjectiveIn {W : Set (Bundled.{w} brouwerianZeroLanguage.Structure)}
    (hW : IsEquationalVariety W) (hWsub : W ⊆ varBo.{w}) {n : ℕ}
    (ψ : brouwerianZeroLanguage.Congruence (FreeAlgebra W (ULift.{w} (Fin n))))
    (hbot : ¬ ψ (oneVal brouwerianZeroOneTerm _) (oneVal brouwerianZeroTerm _)) :
    IsProjectiveIn ψ.Quotient W := by
  have hFW := hWsub (freeAlgebra_mem_of_variety hW n)
  have _ : Finite (FreeAlgebra W (ULift.{w} (Fin n))) :=
    isLocallyFiniteClass_varBo.finite_of_isFinitelyGenerated hFW
      ⟨Set.range (FreeAlgebra.iot W _), Set.finite_range _, FreeAlgebra.closure_range_iot W _⟩
  have hB := mem_varBo_iff.mp hFW
  obtain ⟨instB, instBot, heq⟩ :=
    exists_brouwerianZeroStr (FreeAlgebra.instStructureFreeAlgebra W _) hB
  exact (lem_Prop2_6 hW (freeAlgebra_isProjectiveIn hW _) ψ).mpr
    (varBo_endo_aux instB instBot heq hB ψ hbot)

private lemma constOneEndo_eq_all {L : Language.{0, 0}} [L.IsAlgebraic] (one : L.Term Empty)
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (n : ℕ)
    (hclosed : ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → FreeAlgebra V (ULift.{w} (Fin n))),
      (∀ i, xs i = oneVal one _) → Structure.funMap f xs = oneVal one _)
    (a : FreeAlgebra V (ULift.{w} (Fin n))) : constOneEndo one hV n a = oneVal one _ := by
  let S : L.Substructure (FreeAlgebra V (ULift.{w} (Fin n))) :=
    ⟨{x | constOneEndo one hV n x = oneVal one _}, fun {_} f xs hxs ↦ by
      change constOneEndo one hV n (Structure.funMap f xs) = oneVal one _
      rw [(constOneEndo one hV n).map_fun]; exact hclosed f _ hxs⟩
  have hS : S = ⊤ := eq_top_iff.mpr <| (FreeAlgebra.closure_range_iot V _).symm.trans_le <|
    Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ constOneEndo_iot one hV n u
  exact (hS ▸ Substructure.mem_top a : a ∈ S)

private lemma funMap_const_oneVal_hi {A : Type w} (inst : HilbertAlgebra A)
    {s : hilbertLanguage.Structure A} (heq : @hilbertStructure A inst = s)
    {m : ℕ} (f : hilbertLanguage.Functions m) (xs : Fin m → A)
    (hxs : ∀ i, xs i = @oneVal hilbertLanguage hilbertOneTerm A s) :
    @Structure.funMap hilbertLanguage A s m f xs = @oneVal hilbertLanguage hilbertOneTerm A s := by
  subst heq; let _ := hilbertStructure A
  have h1 : @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ := by
    rw [oneVal_def, realize_hilbertOneTerm]
  rw [h1] at hxs ⊢; cases f; · rfl
  · change xs 0 ⇨ xs 1 = ⊤; rw [hxs 0, hxs 1, HilbertAlgebra.himp_self]

/-- `varHi` is hereditarily structurally complete. -/
theorem isHereditarilyStructurallyComplete_varHi :
    IsHereditarilyStructurallyComplete varHi.{w} := fun W hWsub hW ↦ by
  let _ : Finite (Σ m, hilbertLanguage.Functions m) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨2, .imp⟩] (by rintro ⟨_, _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  refine isStructurallyComplete_of_quotients_projective hW fun n ψ _ ↦ ?_
  have hF : IsFregean hilbertLanguage hilbertOneTerm W := fun M hM ↦ isFregean_varHi M (hWsub hM)
  have hs : IsPointedSubtractiveTerm hilbertLanguage hilbertOneTerm
      (hilbertImpTerm (.var 0) (.var 1)) W := fun ⟨M, s⟩ hM ↦ by
    obtain ⟨inst, rfl⟩ := exists_hilbertStr s (mem_varHi_iff.mp (hWsub hM))
    let _ := hilbertStructure M; rw [isPointedSubtractiveTermOn_iff]
    exact ⟨fun _ ↦ by simp [HilbertAlgebra.himp_self, oneVal_def],
      fun _ ↦ by simp [HilbertAlgebra.top_himp, oneVal_def]⟩
  refine lem_criteria hilbertOneTerm (hilbertImpTerm (.var 0) (.var 1)) hW hF hs
    (fun D hDW hSI _ op hop _ f xs hxs ↦ by
      obtain ⟨op', _, S, hop', _, _, hS, _, _, _⟩ :=
        exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl (hWsub hDW) hSI
      obtain rfl : op' = op := IsOpremum.unique (hF D hDW).isCongruenceOrderableOn hop' hop
      exact (Set.ext_iff.mp hS _).mp (S.fun_mem f xs fun i ↦ (Set.ext_iff.mp hS _).mpr (hxs i)))
    ψ fun a _ ↦ constOneEndo_eq_all hilbertOneTerm hW n (fun f xs hxs ↦ by
      obtain ⟨instF, heq⟩ := exists_hilbertStr (FreeAlgebra.instStructureFreeAlgebra W _)
        (mem_varHi_iff.mp (hWsub (freeAlgebra_mem_of_variety hW n)))
      exact funMap_const_oneVal_hi instF heq f xs hxs) a

private lemma funMap_const_oneVal_br {B : Type w} (inst : BrouwerianSemilattice B)
    {s : brouwerianLanguage.Structure B} (heq : @brouwerianStructure B inst = s)
    {m : ℕ} (f : brouwerianLanguage.Functions m) (xs : Fin m → B)
    (hxs : ∀ i, xs i = @oneVal brouwerianLanguage brouwerianOneTerm B s) :
    @Structure.funMap brouwerianLanguage B s m f xs =
      @oneVal brouwerianLanguage brouwerianOneTerm B s := by
  subst heq; let _ := brouwerianStructure B
  have h1 : @oneVal brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) = ⊤ := by
    rw [oneVal_def, realize_brouwerianOneTerm]
  rw [h1] at hxs ⊢; cases f; · rfl
  · change xs 0 ⊓ xs 1 = ⊤; rw [hxs 0, hxs 1, top_inf_eq]
  · change xs 0 ⇨ xs 1 = ⊤; rw [hxs 0, hxs 1, BrouwerianSemilattice.himp_self]

/-- `varBr` is hereditarily structurally complete. -/
theorem isHereditarilyStructurallyComplete_varBr :
    IsHereditarilyStructurallyComplete varBr.{w} := fun W hWsub hW ↦ by
  let _ : Finite (Σ m, brouwerianLanguage.Functions m) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨2, .inf⟩, ⟨2, .imp⟩]
    (by rintro ⟨_, _ | _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  refine isStructurallyComplete_of_quotients_projective hW fun n ψ _ ↦ ?_
  have hF : IsFregean brouwerianLanguage brouwerianOneTerm W :=
    fun M hM ↦ isFregean_varBr M (hWsub hM)
  have hs : IsPointedSubtractiveTerm brouwerianLanguage brouwerianOneTerm
      (brouwerianImpTerm (.var 0) (.var 1)) W := fun ⟨M, s⟩ hM ↦ by
    obtain ⟨inst, rfl⟩ := exists_brouwerianStr s (mem_varBr_iff.mp (hWsub hM))
    let _ := brouwerianStructure M; rw [isPointedSubtractiveTermOn_iff]
    exact ⟨fun _ ↦ by simp [BrouwerianSemilattice.himp_self, oneVal_def],
      fun _ ↦ by simp [BrouwerianSemilattice.top_himp, oneVal_def]⟩
  refine lem_criteria brouwerianOneTerm (brouwerianImpTerm (.var 0) (.var 1)) hW hF hs
    (fun D hDW hSI _ op hop _ f xs hxs ↦ by
      obtain ⟨op', _, S, hop', _, _, hS, _, _, _⟩ :=
        exists_masting_equiv_of_si_brouwerian isEquationalVariety_varBr Set.Subset.rfl
          (hWsub hDW) hSI
      obtain rfl : op' = op := IsOpremum.unique (hF D hDW).isCongruenceOrderableOn hop' hop
      exact (Set.ext_iff.mp hS _).mp (S.fun_mem f xs fun i ↦ (Set.ext_iff.mp hS _).mpr (hxs i)))
    ψ fun a _ ↦ constOneEndo_eq_all brouwerianOneTerm hW n (fun f xs hxs ↦ by
      obtain ⟨instF, heq⟩ := exists_brouwerianStr (FreeAlgebra.instStructureFreeAlgebra W _)
        (mem_varBr_iff.mp (hWsub (freeAlgebra_mem_of_variety hW n)))
      exact funMap_const_oneVal_br instF heq f xs hxs) a

private lemma congr_eq_top_of_one_bot_varBo {B : Type w} (instB : BrouwerianSemilattice B)
    (instBot : Bot B) {s : brouwerianZeroLanguage.Structure B}
    (heq : @brouwerianZeroStructure B instB instBot = s)
    (hz : @IsBrouwerianZeroStructure B s) (ψ : @Congruence brouwerianZeroLanguage B s)
    (h10 : ψ (@oneVal brouwerianZeroLanguage brouwerianZeroOneTerm B s)
      (@oneVal brouwerianZeroLanguage brouwerianZeroTerm B s)) : ψ = ⊤ := by
  subst heq; let _ := brouwerianZeroStructure B
  rw [oneVal_def, realize_brouwerianZeroOneTerm, oneVal_def, realize_brouwerianZeroTerm] at h10
  refine eq_top_iff.mpr fun x y _ ↦ ?_
  have hx (z : B) : ψ z ⊤ := by
    have h := ψ.fun_equiv (f := BrouwerianZeroOp.imp) (x := ![⊤, z]) (y := ![⊥, z]) fun i ↦ by
      fin_cases i; exacts [h10, ψ.refl z]
    change ψ (⊤ ⇨ z) (⊥ ⇨ z) at h
    rwa [BrouwerianSemilattice.top_himp, show (⊥ : B) ⇨ z = ⊤ from hz.zero_imp z] at h
  exact ψ.trans (hx x) (ψ.symm (hx y))

/-- `varBo` is hereditarily structurally complete. -/
theorem isHereditarilyStructurallyComplete_varBo :
    IsHereditarilyStructurallyComplete varBo.{w} := fun W hWsub hW ↦
  isStructurallyComplete_of_quotients_projective hW fun n ψ hψ ↦
    varBo_quotient_isProjectiveIn hW hWsub ψ fun h10 ↦ by
      have hB := mem_varBo_iff.mp (hWsub (freeAlgebra_mem_of_variety hW n))
      obtain ⟨instB, instBot, heq⟩ :=
        exists_brouwerianZeroStr (FreeAlgebra.instStructureFreeAlgebra W _) hB
      exact hψ (congr_eq_top_of_one_bot_varBo instB instBot heq hB ψ h10)

/-- **Corollary `cor:SC`**: `varHi`, `varBr`, and `varBo` are hereditarily structurally complete. -/
theorem cor_SC :
    IsHereditarilyStructurallyComplete varHi.{w} ∧
    IsHereditarilyStructurallyComplete varBr.{w} ∧
    IsHereditarilyStructurallyComplete varBo.{w} :=
  ⟨isHereditarilyStructurallyComplete_varHi,
   isHereditarilyStructurallyComplete_varBr,
   isHereditarilyStructurallyComplete_varBo⟩

private lemma varHo_si_ne_op_closed_aux {D : Type w} (instD : HilbertAlgebra D) (instBot : Bot D)
    {s : hilbertZeroLanguage.Structure D} (heq : @hilbertZeroStructure D instD instBot = s)
    (hZ : @IsHilbertZeroStructure D s) (hSI : @IsSubdirectlyIrreducible hilbertZeroLanguage D s)
    (hcard : (2 : Cardinal.{w}) < Cardinal.mk D) {op : D}
    (hop : @IsOpremum hilbertZeroLanguage hilbertZeroOneTerm D s op)
    {m : ℕ} (f : hilbertZeroLanguage.Functions m) (xs : Fin m → D) (hxs : ∀ i, xs i ≠ op) :
    @Structure.funMap hilbertZeroLanguage D s m f xs ≠ op := by
  subst heq; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  have hop_ne : op ≠ ⊤ := by
    have h := ((isOpremum_iff _ _ _).mp hop).1; rwa [oneVal_def, realize_hilbertZeroOneTerm] at h
  have hcong_eq (x y : D) : congLe hilbertZeroLanguage hilbertZeroOneTerm x y ↔ x ⇨ y = ⊤ := by
    have hpri (a : D) : hilbertZeroFilterOrderIsoCongruence D (HilbertFilter.principal a) =
        Congruence.principal (L := hilbertZeroLanguage) (oneVal hilbertZeroOneTerm D) a := by
      rw [oneVal_def, realize_hilbertZeroOneTerm]
      refine le_antisymm ?_ (Congruence.principal_le_iff.mpr
        ((hilbertZeroFilterOrderIsoCongruence_rel D _ _ _).mpr
          ⟨by simp [HilbertFilter.self_mem_principal a],
           by simp [(HilbertFilter.principal a).top_mem]⟩))
      rw [← (hilbertZeroFilterOrderIsoCongruence D).symm.map_rel_iff,
        (hilbertZeroFilterOrderIsoCongruence D).symm_apply_apply, HilbertFilter.principal_le_iff]
      have h0 : Congruence.principal (L := hilbertZeroLanguage) (⊤ : D) a (⊤ : D) a :=
        Congruence.self_principal _ _
      rw [← (hilbertZeroFilterOrderIsoCongruence D).apply_symm_apply
        (Congruence.principal (⊤ : D) a), hilbertZeroFilterOrderIsoCongruence_rel] at h0
      simpa [HilbertAlgebra.top_himp] using h0.1
    rw [congLe_iff, ← hpri x, ← hpri y, (hilbertZeroFilterOrderIsoCongruence D).le_iff_le,
      HilbertFilter.principal_le_iff, HilbertFilter.mem_principal]
  have hSI_hi : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D) := by
    let e := (hilbertZeroFilterOrderIsoCongruence D).symm.trans (hilbertFilterOrderIsoCongruence D)
    rw [isSubdirectlyIrreducible_iff, ← map_bot e, e.isCompletelyMeetIrred_iff]
    exact isSubdirectlyIrreducible_iff.mp hSI
  have hop_hi : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op := by
    rw [isOpremum_iff]
    refine ⟨by rw [oneVal_def, realize_hilbertOneTerm]; exact hop_ne, fun x hx ↦ ?_⟩
    rw [congLe_hilbertAlgebra_iff, ← hcong_eq]
    exact ((isOpremum_iff _ _ _).mp hop).2 x (by
      rwa [oneVal_def, realize_hilbertZeroOneTerm, ← realize_hilbertOneTerm Empty.elim,
        ← oneVal_def])
  cases f with
  | one => exact hop_ne.symm
  | zero =>
    intro h0; change (⊥ : D) = op at h0; let _ := Classical.propDecidable
    have hle := Cardinal.mk_le_of_surjective (f := fun b : ULift.{w} Bool ↦
      if b.down then (⊤ : D) else ⊥) fun x ↦
      if hx : x = ⊤ then ⟨ULift.up true, by simp [hx]⟩
      else ⟨ULift.up false, by
        have hxo : x ⇨ op = ⊤ := (hcong_eq x op).mp
          (((isOpremum_iff _ _ _).mp hop).2 x (by rwa [oneVal_def, realize_hilbertZeroOneTerm]))
        have hxbot : x ⇨ ⊥ = ⊤ := h0.symm ▸ hxo
        simpa using (HilbertAlgebra.eq_of_himp_eq_top hxbot (hZ.zero_imp x)).symm⟩
    rw [Cardinal.mk_fintype (ULift.{w} Bool), Fintype.card_ulift, Fintype.card_bool] at hle
    exact not_lt_of_ge hle hcard
  | imp =>
    obtain ⟨op', _, S, hop', _, _, hS, _, _, _⟩ :=
      exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl
        ((@mem_varHi_iff ⟨D, hilbertStructure D⟩).mpr
          (@instIsHilbertStructureOfHilbertStructure D instD)) hSI_hi
    obtain rfl : op' = op := IsOpremum.unique (isCongruenceOrderableOn_hilbertAlgebra D) hop' hop_hi
    exact (Set.ext_iff.mp hS _).mp
      (S.fun_mem HilbertOp.imp xs fun i ↦ (Set.ext_iff.mp hS _).mpr (hxs i))

private lemma ho_str_ops_of_eq {A : Type w} (instA : HilbertAlgebra A) (instB : Bot A)
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (c : @Hom hilbertZeroLanguage A A s s) (F₀ : HilbertFilter A) :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A s = ⊤ ∧ c ⊤ = ⊤ ∧
      (∀ u v : A, c (u ⇨ v) = c u ⇨ c v) ∧
      ∃ φ : @Congruence hilbertZeroLanguage A s,
        ∀ x : A, φ (@oneVal hilbertZeroLanguage hilbertZeroOneTerm A s) x ↔ x ∈ F₀ := by
  subst heq; let _ := hilbertZeroStructure A
  have h1 : oneVal hilbertZeroOneTerm A = ⊤ := by rw [oneVal_def, realize_hilbertZeroOneTerm]
  refine ⟨h1, by simpa [h1] using HomClass.map_oneVal c hilbertZeroOneTerm, fun u v ↦ ?_,
    hilbertZeroFilterOrderIsoCongruence A F₀, fun x ↦ ?_⟩
  · have hm := c.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![u, v]
    have ha : (⇑c ∘ ![u, v]) = ![c u, c v] := funext fun j ↦ by fin_cases j <;> rfl
    change c (u ⇨ v) = Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      (⇑c ∘ ![u, v]) at hm; rwa [ha] at hm
  · rw [h1, hilbertZeroFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp,
      HilbertAlgebra.himp_top, and_iff_left F₀.top_mem]

private lemma ho_realize_foldrImp_str_eq {A : Type w} (instA : HilbertAlgebra A) (instB : Bot A)
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    {α : Type*} (ts : List (hilbertZeroLanguage.Term α)) (r : hilbertZeroLanguage.Term α)
    (v : α → A) :
    @Term.realize hilbertZeroLanguage A s α v (foldrImpTerm hilbertZeroImpTerm ts r) =
      (ts.map fun t ↦ @Term.realize hilbertZeroLanguage A s α v t).foldr (· ⇨ ·)
        (@Term.realize hilbertZeroLanguage A s α v r) := by
  subst heq; exact realize_foldrImpTerm_hilbertZero ts r v

private lemma realize_hilbertZeroOne_eq_oneVal {M : Type w} [hilbertZeroLanguage.Structure M]
    {α : Type*} (v : α → M) :
    (hilbertZeroOneTerm : hilbertZeroLanguage.Term α).realize v = oneVal hilbertZeroOneTerm M := by
  have hα : (hilbertZeroOneTerm : hilbertZeroLanguage.Term α).realize v =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default := by
    rw [hilbertZeroOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
        (Subsingleton.elim _ _))
  have h0 : (hilbertZeroOneTerm : hilbertZeroLanguage.Term Empty).realize
      (Empty.elim : Empty → M) =
      Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one default := by
    rw [hilbertZeroOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one)
        (Subsingleton.elim _ _))
  rw [oneVal_def, hα, h0]

/-- **Theorem `thm:translation`** (TeX L2642–2673): for any equational variety `V ⊆ varHo`
and terms `t_1, ..., t_k, r` over `{→, 0, 1}` with `t_i(1̄) = 1` in `F_V(n)`, the quasi-equation
`⋀ t_i = 1 ⟹ r = 1` holds in `F_V(n)` iff `{t_1, ..., t_k} → r = 1` holds in `F_V(n)`. -/
theorem thm_translation {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) {n : ℕ}
    (ts : List (hilbertZeroLanguage.Term (Fin n))) (r : hilbertZeroLanguage.Term (Fin n))
    (ht1 : ∀ t ∈ ts,
      t.realize (fun _ : Fin n ↦ oneVal hilbertZeroOneTerm (FreeHo V n)) =
        oneVal hilbertZeroOneTerm (FreeHo V n)) :
    (⟨n, ts.map (·, hilbertZeroOneTerm), r, hilbertZeroOneTerm⟩ :
        hilbertZeroLanguage.QuasiIdentity).Holds (FreeHo V n) ↔
      SatisfiesEquation (FreeHo V n) (foldrImpTerm hilbertZeroImpTerm ts r) hilbertZeroOneTerm := by
  let F := FreeHo V n
  have hFV := freeAlgebra_mem_of_variety hV n
  have hZ := mem_varHo_iff.mp (hVsub hFV)
  obtain ⟨instF, instBot, heq⟩ :=
    exists_hilbertZeroStr (FreeAlgebra.instStructureFreeAlgebra V _) hZ
  let _ : HilbertAlgebra F := instF; let _ : Bot F := instBot
  let ι : Fin n → F := fun i ↦ FreeAlgebra.iot V _ (ULift.up i)
  let G : Set F := {x : F | ∃ t ∈ ts, t.realize ι = x}
  let F₀ : HilbertFilter F := HilbertFilter.closure G
  let c := constOneEndo hilbertZeroOneTerm hV n
  obtain ⟨h1, hc_top, hc_himp, φ, hφ_iff⟩ := ho_str_ops_of_eq instF instBot heq c F₀
  have hfold_top (L : List F) (hL : ∀ x ∈ L, x = ⊤) (z : F) : L.foldr (· ⇨ ·) z = z := by
    induction L with | nil => rfl | cons x xs ih =>
      rw [List.foldr_cons, hL x List.mem_cons_self, HilbertAlgebra.top_himp]
      exact ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
  constructor
  · intro hq
    have hc_fold (L : List F) (x : F) :
        c (L.foldr (· ⇨ ·) x) = (L.map c).foldr (· ⇨ ·) (c x) := by
      induction L with | nil => rfl | cons u us ih =>
        rw [List.foldr_cons, List.map_cons, List.foldr_cons, hc_himp, ih]
    have hproj : IsProjectiveIn φ.Quotient V := by
      let _ : Finite (Σ m, hilbertZeroLanguage.Functions m) := Finite.of_surjective
        ![⟨0, .one⟩, ⟨0, .zero⟩, ⟨2, .imp⟩]
        (by rintro ⟨_, _ | _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
      refine lem_criteria hilbertZeroOneTerm (hilbertZeroImpTerm (.var 0) (.var 1)) hV
        (fun M hM ↦ isFregean_varHo M (hVsub hM)) (fun ⟨M, s⟩ hM ↦ by
          obtain ⟨instM, instB, rfl⟩ := exists_hilbertZeroStr s (mem_varHo_iff.mp (hVsub hM))
          let _ := hilbertZeroStructure M; rw [isPointedSubtractiveTermOn_iff]
          exact ⟨fun _ ↦ by simp [HilbertAlgebra.himp_self, oneVal_def],
            fun _ ↦ by simp [HilbertAlgebra.top_himp, oneVal_def]⟩)
        (fun D hDV hSI hcard op hop _ f xs hxs ↦ by
          obtain ⟨instD, instBotD, heqD⟩ :=
            exists_hilbertZeroStr D.str (mem_varHo_iff.mp (hVsub hDV))
          exact varHo_si_ne_op_closed_aux instD instBotD heqD (mem_varHo_iff.mp (hVsub hDV))
            hSI hcard hop f xs hxs)
        φ fun a ha ↦ ?_
      obtain ⟨L, hLG, hLa⟩ := HilbertFilter.mem_closure_iff.mp ((hφ_iff a).mp ha)
      have hc_eq := congrArg c hLa
      rw [hc_fold L a, hfold_top (L.map c) (fun y hy ↦ by
          obtain ⟨u, huL, rfl⟩ := List.mem_map.mp hy; obtain ⟨t, ht, rfl⟩ := hLG u huL
          have hcomp : c (t.realize ι) =
              t.realize (fun _ : Fin n ↦ oneVal hilbertZeroOneTerm F) := by
            rw [← HomClass.realize_term c]
            exact congrArg (fun v ↦ t.realize v) (funext fun i ↦ constOneEndo_iot _ _ _ _)
          exact hcomp.trans ((ht1 t ht).trans h1)) (c a), hc_top] at hc_eq
      exact hc_eq.trans h1.symm
    obtain ⟨τ, hkerτ, hrelτ⟩ := (lem_Prop2_6 hV (freeAlgebra_isProjectiveIn hV _) φ).mp hproj
    have hrτ := hq (τ ∘ ι) fun p hp ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      rw [realize_hilbertZeroOne_eq_oneVal, HomClass.realize_term τ]
      exact ((Congruence.ker_rel τ).mp (hkerτ ▸ (hφ_iff _).mpr
        (HilbertFilter.subset_closure G ⟨t, ht, rfl⟩))).symm.trans (HomClass.map_oneVal τ _)
    rw [realize_hilbertZeroOne_eq_oneVal, HomClass.realize_term τ, h1] at hrτ
    obtain ⟨L, hLG, hLr⟩ := HilbertFilter.mem_closure_iff.mp
      ((hφ_iff _).mp (h1 ▸ hrτ ▸ hrelτ (r.realize ι)))
    have hle := HilbertAlgebra.hilbertLe_foldr_himp_of_subset
      (fun u hu ↦ let ⟨t, ht, htu⟩ := hLG u hu; List.mem_map.mpr ⟨t, ht, htu⟩) (r.realize ι)
    rw [HilbertAlgebra.hilbertLe_iff, hLr, HilbertAlgebra.top_himp] at hle
    have hι_eq : (foldrImpTerm hilbertZeroImpTerm ts r).realize ι =
        (hilbertZeroOneTerm : hilbertZeroLanguage.Term (Fin n)).realize ι := by
      rw [ho_realize_foldrImp_str_eq instF instBot heq ts r ι, hle,
        realize_hilbertZeroOne_eq_oneVal, h1]
    rw [satisfiesEquation_iff]; intro v
    let φv : F →[hilbertZeroLanguage] F := FreeAlgebra.liftOfMem hFV (fun u ↦ v u.down)
    have hcon := congrArg φv hι_eq
    rwa [← HomClass.realize_term φv, ← HomClass.realize_term φv,
      show φv ∘ ι = v from funext fun i ↦ FreeAlgebra.liftOfMem_iot _ _ (ULift.up i)] at hcon
  · intro hsat v hv
    have hveq := (satisfiesEquation_iff.mp hsat) v
    rw [ho_realize_foldrImp_str_eq instF instBot heq ts r v,
      realize_hilbertZeroOne_eq_oneVal, h1] at hveq
    rw [hfold_top _ (fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have htv := hv (t, hilbertZeroOneTerm) (List.mem_map_of_mem ht)
      rwa [realize_hilbertZeroOne_eq_oneVal, h1] at htv)] at hveq
    rw [realize_hilbertZeroOne_eq_oneVal, h1]; exact hveq

end CriteriaAndApplications

end Papers.arxiv_2607_18852
