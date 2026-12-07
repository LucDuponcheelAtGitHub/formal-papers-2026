module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.OrderRelations
public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.ModelTheory.Stability.DefinableClosure

/-!
# Dimension-1 Interpretations and Interpreting Linear Orders

This module formalizes Sections 1.1 and 1.3 of Grzegorz Jagiella, *On canonicity of almost linear
minimal orders* (`arXiv:2609.36313v2`), under standard Lean axioms, covering dimension-1
interpretations over all of `M`, formula pullbacks, minimality preservation, quotient linear
orders modulo incomparability, order interpretability predicates, and chain/antichain
characterizations.

## Main declarations

- `DimOneInterprets`, `dimOneInterprets_def`, `dimOneInterprets_iff_exists_setoid`,
  `DimOneInterprets.mkInterpretation`, `DimOneInterprets.mkInterpretation_dim`,
  `DimOneInterprets.toInterpretation`, `interpretable_of_dimOneInterprets`,
  `DimOneInterprets.definable_preimage`, `DimOneInterprets.definable₁_preimage`,
  `isMinimal_of_dimOneInterprets`: dimension-1 interpretations over all of `M`, quotient
  characterization, bridge to `Interpretable`, formula pullback, and preservation of minimality.
- `rel_congr_of_equivalence_relIncomp`, `relIncompSetoid`, `quotientStrictRel`,
  `quotientStrictRel_def`, `quotientStrictRel_mk`, `isStrictTotalOrder_quotientStrictRel`,
  `quotientLinearOrder`, `equivalence_relIncomp_iff_forall_isAntichain_incompSet`: quotient strict
  and linear orders modulo incomparability and antichain equivalence criterion.
- `OrderInterprets`, `orderInterprets_def`, `OrderInterprets.definableRel₂`,
  `OrderInterprets.isStrictOrder`, `OrderInterprets.equivalence_relIncomp`,
  `orderInterprets_iff_exists_surjective`, `dimOneInterprets_strictOrder_iff`,
  `OrderInterprets.infinite_iff_exists_infinite_chain`,
  `exists_orderInterprets_iff_forall_isAntichain_incompSet`: order interpretability, surjective
  projection equivalence, infinite chain characterization, and antichain characterization.
- `InterpretsLinearOrder`, `interpretsLinearOrder_def`, `interpretsLinearOrder_iff`,
  `InterpretsLinearOrder.of_orderInterprets`, `interpretsLinearOrder_iff_exists_max_univ`,
  `interpretsLinearOrder_iff_exists_chain_and_antichain`, `InterpretsOmega`,
  `interpretsOmega_def`, `interpretsOmega_iff`, `InterpretsOmega.interpretsLinearOrder`:
  interpretability of infinite linear orders and of `(ℕ, <)`.

## Source correspondence

- Section 1.1 (`minimal2.tex`, lines 101–103): `DimOneInterprets`,
  `dimOneInterprets_iff_exists_setoid`, `interpretable_of_dimOneInterprets`,
  `isMinimal_of_dimOneInterprets`.
- Section 1.3 (Definition 1.1,
  `minimal2.tex`, lines 130–147): `quotientStrictRel`, `quotientLinearOrder`, `OrderInterprets`,
  `orderInterprets_iff_exists_surjective`, `dimOneInterprets_strictOrder_iff`,
  `OrderInterprets.infinite_iff_exists_infinite_chain`,
  `equivalence_relIncomp_iff_forall_isAntichain_incompSet`,
  `exists_orderInterprets_iff_forall_isAntichain_incompSet`, `InterpretsLinearOrder`,
  `InterpretsOmega`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language

/-! ### 1. Dimension-1 Structure Interpretations and Minimality Transfer -/

section DimOneInterpretations

universe u v u' v' w w'

/-- An `L`-structure `M` *interprets an `L'`-structure `N` in dimension `1`* (with domain all of
`M`) if there exists a surjective map `π : M → N` whose kernel equivalence relation, function
graphs, and relation pullbacks are `M`-definable in `L`. -/
@[expose]
def DimOneInterprets (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (L' : Language.{u', v'}) (N : Type w') [L'.Structure N] : Prop :=
  ∃ π : M → N, Function.Surjective π ∧
    DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y) ∧
    (∀ {m : ℕ} (f : L'.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))}) ∧
    (∀ {m : ℕ} (R : L'.Relations m),
      (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)})

/-- Definitional unfolding of `DimOneInterprets`. -/
theorem dimOneInterprets_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (L' : Language.{u', v'}) (N : Type w') [L'.Structure N] :
    DimOneInterprets L M L' N =
      (∃ π : M → N, Function.Surjective π ∧
        DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y) ∧
        (∀ {m : ℕ} (f : L'.Functions m),
          (Set.univ : Set M).Definable L
            {x : Fin (m + 1) → M |
              Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))}) ∧
        (∀ {m : ℕ} (R : L'.Relations m),
          (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)})) := rfl

/-- Quotient characterization of `DimOneInterprets`: `M` interprets `N` in dimension `1` iff there
exist a `Setoid M` whose relation is `M`-definable in `L`, an `L'`-structure on `Quotient E` whose
fundamental operations and relations pull back to `M`-definable sets, and a first-order isomorphism
`Quotient E ≃[L'] N`. -/
theorem dimOneInterprets_iff_exists_setoid {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] :
    DimOneInterprets L M L' N ↔
      ∃ (E : Setoid M) (_ : L'.Structure (Quotient E)),
        DefinableRel₂ (Set.univ : Set M) L E.r ∧
        (∀ {m : ℕ} (f : L'.Functions m),
          (Set.univ : Set M).Definable L
            {x : Fin (m + 1) → M |
              Structure.funMap f (fun i : Fin m ↦ Quotient.mk E (x i.castSucc)) =
                Quotient.mk E (x (Fin.last m))}) ∧
        (∀ {m : ℕ} (R : L'.Relations m),
          (Set.univ : Set M).Definable L
            {x : Fin m → M | Structure.RelMap R (fun i : Fin m ↦ Quotient.mk E (x i))}) ∧
        Nonempty (Quotient E ≃[L'] N) := by
  constructor
  · rintro ⟨π, hsurj, hker, hfun, hrel⟩
    let E : Setoid M := Setoid.ker π
    let e : Quotient E ≃ N := Setoid.quotientKerEquivOfSurjective π hsurj
    let instQ : L'.Structure (Quotient E) := {
      funMap := fun {m} f xs ↦ e.symm (Structure.funMap f (e ∘ xs))
      RelMap := fun {m} R xs ↦ Structure.RelMap R (e ∘ xs)
    }
    refine ⟨E, instQ, hker, ?_, ?_, ⟨{
      toEquiv := e
      map_fun' := fun {m} f xs ↦ by
        change e (e.symm (Structure.funMap f (e ∘ xs))) = Structure.funMap f (e ∘ xs)
        exact e.apply_symm_apply _
      map_rel' := fun {m} R xs ↦ Iff.rfl
    }⟩⟩
    · intro m f
      have heq_set : {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ Quotient.mk E (x i.castSucc)) =
            Quotient.mk E (x (Fin.last m))} =
          {x : Fin (m + 1) → M |
            Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))} := by
        ext x
        simp only [mem_ofPred_eq]
        change e.symm (Structure.funMap f (e ∘ fun i : Fin m ↦ Quotient.mk E (x i.castSucc))) =
          Quotient.mk E (x (Fin.last m)) ↔
            Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))
        rw [e.symm_apply_eq]
        rfl
      rw [heq_set]
      exact hfun f
    · intro m R
      exact hrel R
  · rintro ⟨E, instQ, hker, hfun, hrel, ⟨iso⟩⟩
    let π : M → N := fun a ↦ iso (Quotient.mk E a)
    have hsurj : Function.Surjective π := iso.surjective.comp Quotient.mk_surjective
    refine ⟨π, hsurj, ?_, ?_, ?_⟩
    · rw [definableRel₂_iff] at hker ⊢
      have heq_ker : {p : M × M | π p.1 = π p.2} = {p : M × M | E.r p.1 p.2} := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, π, iso.injective.eq_iff, Quotient.eq]
      rw [heq_ker]
      exact hker
    · intro m f
      have heq_fun : {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))} =
          {x : Fin (m + 1) → M |
            Structure.funMap f (fun i : Fin m ↦ Quotient.mk E (x i.castSucc)) =
              Quotient.mk E (x (Fin.last m))} := by
        ext x
        simp only [mem_ofPred_eq, π]
        have hmap := StrongHomClass.map_fun iso f (fun i : Fin m ↦ Quotient.mk E (x i.castSucc))
        change Structure.funMap f (iso ∘ fun i : Fin m ↦ Quotient.mk E (x i.castSucc)) =
          iso (Quotient.mk E (x (Fin.last m))) ↔ _
        rw [← hmap, iso.injective.eq_iff]
      rw [heq_fun]
      exact hfun f
    · intro m R
      have heq_rel : {x : Fin m → M | Structure.RelMap R (π ∘ x)} =
          {x : Fin m → M | Structure.RelMap R (fun i : Fin m ↦ Quotient.mk E (x i))} := by
        ext x
        simp only [mem_ofPred_eq]
        exact StrongHomClass.map_rel iso R (fun i : Fin m ↦ Quotient.mk E (x i))
      rw [heq_rel]
      exact hrel R

/-- Constructs a `1`-dimensional `FirstOrder.Language.Interpretation` over `Set.univ : Set M` from
an explicit surjective projection `π : M → N` witnessing `DimOneInterprets L M L' N`. -/
@[expose]
noncomputable def DimOneInterprets.mkInterpretation {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N]
    (π : M → N) (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))})
    (hrel : ∀ {m : ℕ} (R : L'.Relations m),
      (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)}) :
    Interpretation L' N L M (Set.univ : Set M) :=
  let equivPhi := hker.choose
  have hequivPhi := hker.choose_spec
  let domF : L[[(Set.univ : Set M)]].Formula (Fin 1) := ⊤
  let eqF : L[[(Set.univ : Set M)]].Formula (Fin 1 ⊕ Fin 1) :=
    equivPhi.relabel (Fin.cases (Sum.inl 0) (fun _ ↦ Sum.inr 0))
  let coord : {x : Fin 1 → M // domF.Realize x} → N := fun x ↦ π (x.1 0)
  have hcoord_surj : Function.Surjective coord := fun z ↦ by
    obtain ⟨a, rfl⟩ := hsurj z
    exact ⟨⟨fun _ ↦ a, Formula.realize_top.mpr trivial⟩, rfl⟩
  have heq_iff : ∀ x y : {x : Fin 1 → M // domF.Realize x},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    have hmem := Set.ext_iff.mp hequivPhi ![x.1 0, y.1 0]
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    rw [Formula.realize_relabel]
    convert hmem.symm using 2
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  let funF : ∀ {l : ℕ}, L'.Functions l →
      L[[(Set.univ : Set M)]].Formula ((Fin l × Fin 1) ⊕ Fin 1) :=
    fun {l} f ↦ (hfun f).choose.relabel (Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (i, 0)))
  have hfun_iff : ∀ {l : ℕ} (f : L'.Functions l)
      (x : Fin l → {v : Fin 1 → M // domF.Realize v})
      (y : {v : Fin 1 → M // domF.Realize v}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := fun {l} f x y ↦ by
    let tup : Fin (l + 1) → M := Fin.lastCases (y.1 0) (fun i ↦ (x i).1 0)
    have hmem := Set.ext_iff.mp (hfun f).choose_spec tup
    simp only [mem_ofPred_eq, tup, Fin.lastCases_last, Fin.lastCases_castSucc] at hmem
    rw [Formula.realize_relabel]
    convert hmem.symm using 2
    ext i
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  let relF : ∀ {l : ℕ}, L'.Relations l →
      L[[(Set.univ : Set M)]].Formula (Fin l × Fin 1) :=
    fun {l} R ↦ (hrel R).choose.relabel (fun i ↦ (i, 0))
  have hrel_iff : ∀ {l : ℕ} (R : L'.Relations l)
      (x : Fin l → {v : Fin 1 → M // domF.Realize v}),
      (relF R).Realize (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) ↔
        Structure.RelMap R (fun i ↦ coord (x i)) := fun {l} R x ↦ by
    have hmem := Set.ext_iff.mp (hrel R).choose_spec (fun i ↦ (x i).1 0)
    simp only [mem_ofPred_eq, Function.comp_def] at hmem
    rw [Formula.realize_relabel]
    exact hmem.symm
  Interpretation.ofAtomic 1 domF eqF coord hcoord_surj heq_iff funF hfun_iff relF hrel_iff

/-- The tuple dimension of `DimOneInterprets.mkInterpretation` is `1`. -/
@[simp]
theorem DimOneInterprets.mkInterpretation_dim {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N]
    (π : M → N) (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))})
    (hrel : ∀ {m : ℕ} (R : L'.Relations m),
      (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)}) :
    (DimOneInterprets.mkInterpretation π hsurj hker hfun hrel).dim = 1 := rfl

/-- Constructs a `1`-dimensional `FirstOrder.Language.Interpretation` over `Set.univ : Set M` from
a witness of `DimOneInterprets L M L' N`. -/
@[expose]
noncomputable def DimOneInterprets.toInterpretation {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N]
    (h : DimOneInterprets L M L' N) : Interpretation L' N L M (Set.univ : Set M) :=
  DimOneInterprets.mkInterpretation h.choose h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2.1 h.choose_spec.2.2.2

/-- Every dimension-`1` interpretation yields `Interpretable L' N L M`. -/
theorem interpretable_of_dimOneInterprets {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N]
    (h : DimOneInterprets L M L' N) : Interpretable L' N L M :=
  ⟨Set.univ, ⟨h.toInterpretation⟩⟩

/-- Formula pullback along a dimension-`1` interpretation: if `π : M → N` witnesses
`DimOneInterprets L M L' N`, then the preimage `(π ∘ ·) ⁻¹' S` of every `N`-definable `n`-ary set
`S ⊆ (Fin n → N)` is `M`-definable in `L`. -/
theorem DimOneInterprets.definable_preimage {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] {π : M → N}
    (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))})
    (hrel : ∀ {m : ℕ} (R : L'.Relations m),
      (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)})
    {n : ℕ} {S : Set (Fin n → N)} (hS : (Set.univ : Set N).Definable L' S) :
    (Set.univ : Set M).Definable L ((fun x : Fin n → M ↦ π ∘ x) ⁻¹' S) := by
  classical
  obtain ⟨B₀, -, hSB₀⟩ := Set.definable_iff_finitely_definable.mp hS
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hSB₀
  let eB : ↥(B₀ : Set N) ≃ Fin B₀.card := B₀.equivFin
  choose paramLift hparamLift using fun j : Fin B₀.card ↦ hsurj (eB.symm j).1
  let I := DimOneInterprets.mkInterpretation π hsurj hker hfun hrel
  let φ' : L'.Formula (Fin B₀.card ⊕ Fin n) := φ.relabel (Sum.map ⇑eB id)
  let ψ : L[[(Set.univ : Set M)]].Formula ((Fin B₀.card × Fin I.dim) ⊕ (Fin n × Fin I.dim)) :=
    I.translateFormula φ'
  have hψ_def : (Set.univ : Set M).Definable L
      {w : (Fin B₀.card × Fin I.dim) ⊕ (Fin n × Fin I.dim) → M | ψ.Realize w} := ⟨ψ, rfl⟩
  let paramMap : (Fin n → M) → ((Fin B₀.card × Fin I.dim) ⊕ (Fin n × Fin I.dim) → M) :=
    fun x ↦ Sum.elim (fun p ↦ paramLift p.1) (fun q ↦ x q.1)
  have hparamMap : (Set.univ : Set M).DefinableMap L paramMap := fun s ↦ by
    rcases s with ⟨j, _⟩ | ⟨i, _⟩
    · exact L.definableFun_const (Fin n) (mem_univ (paramLift j))
    · exact DefinableFun.proj L (i := i)
  have hpre := hψ_def.preimage_map hparamMap
  convert hpre using 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, paramMap]
  have hdom : ∀ v : Fin I.dim → M, I.domainFormula.Realize v :=
    fun v ↦ (@Formula.realize_top L[[(Set.univ : Set M)]] M _ (Fin 1) v).mpr trivial
  let pDom : Fin B₀.card → {v : Fin I.dim → M // I.domainFormula.Realize v} :=
    fun j ↦ ⟨fun _ ↦ paramLift j, hdom _⟩
  let xDom : Fin n → {v : Fin I.dim → M // I.domainFormula.Realize v} :=
    fun i ↦ ⟨fun _ ↦ x i, hdom _⟩
  have htrans := I.realize_translateFormula_iff φ' pDom xDom
  simp only [ψ]
  refine (htrans.trans ?_).symm
  simp only [φ', Formula.realize_relabel]
  refine Eq.to_iff (congr_arg φ.Realize (funext fun s ↦ ?_))
  rcases s with b | i
  · simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
    have hp : I.coord (pDom (eB b)) = π (paramLift (eB b)) := rfl
    exact hp.symm.trans ((hparamLift (eB b)).trans (congr_arg Subtype.val (eB.symm_apply_apply b)))
  · rfl

/-- Unary preimage definability along a dimension-`1` interpretation witness `π : M → N`. -/
theorem DimOneInterprets.definable₁_preimage {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N] {π : M → N}
    (hsurj : Function.Surjective π)
    (hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y))
    (hfun : ∀ {m : ℕ} (f : L'.Functions m),
      (Set.univ : Set M).Definable L
        {x : Fin (m + 1) → M |
          Structure.funMap f (fun i : Fin m ↦ π (x i.castSucc)) = π (x (Fin.last m))})
    (hrel : ∀ {m : ℕ} (R : L'.Relations m),
      (Set.univ : Set M).Definable L {x : Fin m → M | Structure.RelMap R (π ∘ x)})
    {D : Set N} (hD : (Set.univ : Set N).Definable₁ L' D) :
    (Set.univ : Set M).Definable₁ L (π ⁻¹' D) :=
  DimOneInterprets.definable_preimage hsurj hker hfun hrel hD

/-- Any infinite structure interpreted in dimension `1` in a minimal structure is itself minimal. -/
theorem isMinimal_of_dimOneInterprets {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {L' : Language.{u', v'}} {N : Type w'} [L'.Structure N]
    (hmin : L.IsMinimal M) [Infinite N] (hint : DimOneInterprets L M L' N) :
    L'.IsMinimal N := by
  obtain ⟨π, hsurj, hker, hfun, hrel⟩ := hint
  refine ⟨‹Infinite N›, fun D hD ↦ ?_⟩
  have hpre : (Set.univ : Set M).Definable₁ L (π ⁻¹' D) :=
    DimOneInterprets.definable₁_preimage hsurj hker hfun hrel hD
  rcases hmin.2 (π ⁻¹' D) hpre with hfin | hcfin
  · left
    rw [← hsurj.image_preimage D]
    exact hfin.image π
  · right
    rw [← hsurj.image_preimage Dᶜ, preimage_compl]
    exact hcfin.image π

end DimOneInterpretations

/-! ### 2. Interpreting Linear Orders and Antichain Characterization -/

section InterpretingOrders

section PureOrderQuotient

variable {M : Type*} {R : M → M → Prop}

/-- When `R` is a strict order whose incomparability relation `RelIncomp R` is an equivalence
relation, `R` is invariant under `RelIncomp R` in both arguments. -/
theorem rel_congr_of_equivalence_relIncomp [IsStrictOrder M R] (heq : Equivalence (RelIncomp R))
    {x₁ x₂ y₁ y₂ : M} (hx : RelIncomp R x₁ x₂) (hy : RelIncomp R y₁ y₂) :
    R x₁ y₁ ↔ R x₂ y₂ := by
  have stepL : ∀ {a₁ a₂ b : M}, RelIncomp R a₁ a₂ → R a₁ b → R a₂ b := by
    intro a₁ a₂ b ha hab
    by_contra hna₂b
    by_cases hba₂ : R b a₂
    · exact (relIncomp_iff.mp ha).1 (_root_.trans hab hba₂)
    · have hba₁ : RelIncomp R a₁ b := heq.trans ha (relIncomp_iff.mpr ⟨hna₂b, hba₂⟩)
      exact (relIncomp_iff.mp hba₁).1 hab
  have stepR : ∀ {a b₁ b₂ : M}, RelIncomp R b₁ b₂ → R a b₁ → R a b₂ := by
    intro a b₁ b₂ hb hab
    by_contra hnab₂
    by_cases hb₂a : R b₂ a
    · exact (relIncomp_iff.mp hb).2 (_root_.trans hb₂a hab)
    · have hab₁ : RelIncomp R a b₁ :=
        heq.trans (relIncomp_iff.mpr ⟨hnab₂, hb₂a⟩) (heq.symm hb)
      exact (relIncomp_iff.mp hab₁).1 hab
  exact ⟨fun h ↦ stepR hy (stepL hx h), fun h ↦ stepR (heq.symm hy) (stepL (heq.symm hx) h)⟩

/-- `Setoid` induced on `M` by `RelIncomp R` when `heq : Equivalence (RelIncomp R)`. -/
@[expose, instance_reducible]
def relIncompSetoid (R : M → M → Prop) (heq : Equivalence (RelIncomp R)) : Setoid M :=
  ⟨RelIncomp R, heq⟩

/-- The induced strict relation on `Quotient (relIncompSetoid R heq)` for a strict order `R` with
transitive incomparability. -/
@[expose]
def quotientStrictRel (R : M → M → Prop) [IsStrictOrder M R] (heq : Equivalence (RelIncomp R)) :
    Quotient (relIncompSetoid R heq) → Quotient (relIncompSetoid R heq) → Prop :=
  Quotient.lift₂ R fun _ _ _ _ hx hy ↦
    propext (rel_congr_of_equivalence_relIncomp heq hx hy)

/-- Definitional unfolding of `quotientStrictRel`. -/
theorem quotientStrictRel_def (R : M → M → Prop) [IsStrictOrder M R]
    (heq : Equivalence (RelIncomp R)) :
    quotientStrictRel R heq =
      Quotient.lift₂ R (fun _ _ _ _ hx hy ↦
        propext (rel_congr_of_equivalence_relIncomp heq hx hy)) := rfl

@[simp, grind =]
theorem quotientStrictRel_mk [IsStrictOrder M R] (heq : Equivalence (RelIncomp R)) (x y : M) :
    quotientStrictRel R heq (Quotient.mk (relIncompSetoid R heq) x)
      (Quotient.mk (relIncompSetoid R heq) y) ↔ R x y := Iff.rfl

/-- `quotientStrictRel R heq` is a strict total order on `Quotient (relIncompSetoid R heq)`. -/
instance isStrictTotalOrder_quotientStrictRel (R : M → M → Prop) [IsStrictOrder M R]
    (heq : Equivalence (RelIncomp R)) :
    IsStrictTotalOrder (Quotient (relIncompSetoid R heq)) (quotientStrictRel R heq) where
  irrefl := Quotient.ind fun x ↦ irrefl_of R x
  trans := fun q₁ q₂ q₃ ↦ by
    induction q₁ using Quotient.ind
    induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    exact fun h₁ h₂ ↦ _root_.trans (r := R) h₁ h₂
  trichotomous := Quotient.ind₂ fun x y hxy hyx ↦
    Quotient.sound (relIncomp_iff.mpr ⟨hxy, hyx⟩)

/-- Canonical `LinearOrder` on `Quotient (relIncompSetoid R heq)` induced by `quotientStrictRel`. -/
@[expose, instance_reducible]
noncomputable def quotientLinearOrder (R : M → M → Prop) [IsStrictOrder M R]
    (heq : Equivalence (RelIncomp R)) : LinearOrder (Quotient (relIncompSetoid R heq)) :=
  let _ : LT (Quotient (relIncompSetoid R heq)) := ⟨quotientStrictRel R heq⟩
  linearOrderOfStrictTotalOrder (isStrictTotalOrder_quotientStrictRel R heq)

/-- For a strict partial order `R`, `RelIncomp R` is an equivalence relation if and only if
`incompSet R a` is an `R`-antichain for every `a : M`. -/
theorem equivalence_relIncomp_iff_forall_isAntichain_incompSet [IsStrictOrder M R] :
    Equivalence (RelIncomp R) ↔ ∀ a : M, IsAntichain R (incompSet R a) := by
  constructor
  · intro heq a x hx y hy _ hxy
    have hxy_inc : RelIncomp R x y := heq.trans hx (heq.symm hy)
    exact (relIncomp_iff.mp hxy_inc).1 hxy
  · intro hant
    refine ⟨relIncomp_refl R, fun h ↦ relIncomp_symm h, fun {x y z} hxy hyz ↦ ?_⟩
    rw [relIncomp_iff]
    have hx : x ∈ incompSet R y := hxy
    have hz : z ∈ incompSet R y := relIncomp_symm hyz
    refine ⟨fun hxz ↦ ?_, fun hzx ↦ ?_⟩
    · have hxeq : x = z := (hant y).eq hx hz hxz
      exact irrefl_of R x (hxeq ▸ hxz)
    · have hzeq : z = x := (hant y).eq hz hx hzx
      exact irrefl_of R z (hzeq ▸ hzx)

end PureOrderQuotient

section ModelTheoreticOrderInterpretations

universe u v w w'

/-- A binary relation `R : M → M → Prop` on an `L`-structure `M` *interprets* `(A, <)` if `R` is
`M`-definable in `L`, `R` is a strict partial order on `M`, `RelIncomp R` is an equivalence
relation, and the quotient strict order `(M / RelIncomp R, quotientStrictRel R)` is isomorphic to
`(A, <)`. -/
@[expose]
def OrderInterprets (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (R : M → M → Prop) (A : Type w') [LT A] : Prop :=
  DefinableRel₂ (Set.univ : Set M) L R ∧
    ∃ (hso : IsStrictOrder M R) (heq : Equivalence (RelIncomp R)),
      Nonempty (@quotientStrictRel M R hso heq ≃r ((· < ·) : A → A → Prop))

/-- Definitional unfolding of `OrderInterprets`. -/
theorem orderInterprets_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (R : M → M → Prop) (A : Type w') [LT A] :
    OrderInterprets L M R A =
      (DefinableRel₂ (Set.univ : Set M) L R ∧
        ∃ (hso : IsStrictOrder M R) (heq : Equivalence (RelIncomp R)),
          Nonempty (@quotientStrictRel M R hso heq ≃r ((· < ·) : A → A → Prop))) := rfl

/-- Extracting `M`-definability of `R` from `OrderInterprets L M R A`. -/
theorem OrderInterprets.definableRel₂ {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} {A : Type w'} [LT A] (h : OrderInterprets L M R A) :
    DefinableRel₂ (Set.univ : Set M) L R :=
  h.1

/-- Extracting `IsStrictOrder M R` from `OrderInterprets L M R A`. -/
theorem OrderInterprets.isStrictOrder {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} {A : Type w'} [LT A] (h : OrderInterprets L M R A) :
    IsStrictOrder M R :=
  h.2.choose

/-- Extracting `Equivalence (RelIncomp R)` from `OrderInterprets L M R A`. -/
theorem OrderInterprets.equivalence_relIncomp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} {A : Type w'} [LT A] (h : OrderInterprets L M R A) :
    Equivalence (RelIncomp R) :=
  h.2.choose_spec.choose

/-- Surjective-projection characterization of `OrderInterprets`: when `(A, <)` is a strict total
order (in particular any `LinearOrder`), `OrderInterprets L M R A` holds iff `R` is `M`-definable,
`R` is a strict order, and there exists a surjective map `π : M → A` with `R x y ↔ π x < π y`. -/
theorem orderInterprets_iff_exists_surjective {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} {A : Type w'} [LT A] [IsStrictTotalOrder A (· < ·)] :
    OrderInterprets L M R A ↔
      DefinableRel₂ (Set.univ : Set M) L R ∧ IsStrictOrder M R ∧
        ∃ π : M → A, Function.Surjective π ∧ ∀ x y : M, R x y ↔ π x < π y := by
  constructor
  · rintro ⟨hdef, hso, heq, ⟨iso⟩⟩
    refine ⟨hdef, hso, fun x ↦ iso (Quotient.mk (relIncompSetoid R heq) x),
      iso.surjective.comp Quotient.mk_surjective, fun x y ↦ ?_⟩
    exact (@quotientStrictRel_mk M R hso heq x y).symm.trans iso.map_rel_iff.symm
  · rintro ⟨hdef, hso, π, hsurj, hπ⟩
    have hker : ∀ x y : M, RelIncomp R x y ↔ π x = π y := fun x y ↦ by
      rw [relIncomp_iff, hπ, hπ]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ trichotomous_of (· < ·) (π x) (π y)
        |>.resolve_left h₁ |>.resolve_right h₂,
        fun h ↦ ⟨h ▸ irrefl (π x), h ▸ irrefl (π x)⟩⟩
    have heq : Equivalence (RelIncomp R) :=
      ⟨fun x ↦ (hker x x).mpr rfl,
       fun h ↦ (hker _ _).mpr ((hker _ _).mp h).symm,
       fun h₁ h₂ ↦ (hker _ _).mpr (((hker _ _).mp h₁).trans ((hker _ _).mp h₂))⟩
    let e : Quotient (relIncompSetoid R heq) ≃ A :=
      (Quotient.congrRight fun x y ↦ hker x y).trans (Setoid.quotientKerEquivOfSurjective π hsurj)
    refine ⟨hdef, hso, heq, ⟨{
      toEquiv := e
      map_rel_iff' := fun {q₁ q₂} ↦ by
        induction q₁ using Quotient.ind
        induction q₂ using Quotient.ind
        exact (hπ _ _).symm
    }⟩⟩

/-- Dimension-`1` interpretability of a linear order `(A, <)` (equipped with
`strictOrderStructure A`) in `(L, M)` is equivalent to the existence of `R : M → M → Prop` such that
`OrderInterprets L M R A`. -/
theorem dimOneInterprets_strictOrder_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (A : Type w') [LinearOrder A] :
    @DimOneInterprets L M _ Language.strictOrder A (strictOrderStructure A) ↔
      ∃ R : M → M → Prop, OrderInterprets L M R A := by
  let _ : Language.strictOrder.Structure A := strictOrderStructure A
  constructor
  · rintro ⟨π, hsurj, hker, -, hrel⟩
    let R : M → M → Prop := fun x y ↦ π x < π y
    have hR_def : DefinableRel₂ (Set.univ : Set M) L R := hrel StrictOrderRel.lt
    have hR_so : IsStrictOrder M R := InvImage.isStrictOrder π
    exact ⟨R, orderInterprets_iff_exists_surjective.mpr
      ⟨hR_def, hR_so, π, hsurj, fun _ _ ↦ Iff.rfl⟩⟩
  · rintro ⟨R, hR⟩
    obtain ⟨hR_def, _, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
    have hker : DefinableRel₂ (Set.univ : Set M) L (fun x y ↦ π x = π y) := by
      have hinc : DefinableRel₂ (Set.univ : Set M) L (RelIncomp R) := hR_def.relIncomp
      rw [definableRel₂_iff] at hinc ⊢
      have heq_ker : {p : M × M | π p.1 = π p.2} = {p : M × M | RelIncomp R p.1 p.2} := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, relIncomp_iff, hπ]
        exact ⟨fun h ↦ ⟨h ▸ lt_irrefl _, h ▸ lt_irrefl _⟩,
          fun ⟨h₁, h₂⟩ ↦ le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)⟩
      rw [heq_ker]
      exact hinc
    refine ⟨π, hsurj, hker, fun {_} f ↦ Empty.elim f, fun {m} S ↦ ?_⟩
    cases S
    rw [definableRel₂_iff_definable] at hR_def
    have heq_lt : {x : Fin 2 → M |
        @Structure.RelMap Language.strictOrder A (strictOrderStructure A) 2 .lt (π ∘ x)} =
        {v : Fin 2 → M | R (v 0) (v 1)} := by
      ext x
      exact (hπ (x 0) (x 1)).symm
    rw [heq_lt]
    exact hR_def

/-- When `OrderInterprets L M R A` for a linear order `A`, `A` is infinite if and only if `R` admits
an infinite chain in `M`. -/
theorem OrderInterprets.infinite_iff_exists_infinite_chain {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {R : M → M → Prop} {A : Type w'} [LinearOrder A]
    (hR : OrderInterprets L M R A) :
    Infinite A ↔ ∃ C : Set M, C.Infinite ∧ IsChain R C := by
  classical
  obtain ⟨-, -, π, hsurj, hπ⟩ := orderInterprets_iff_exists_surjective.mp hR
  constructor
  · intro _
    choose s hs using hsurj
    have hsinj : Function.Injective s := Function.RightInverse.injective hs
    refine ⟨Set.range s, Set.infinite_range_of_injective hsinj, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congr_arg s h)
    rw [hπ, hπ, hs, hs]
    exact lt_or_gt_of_ne hab
  · rintro ⟨C, hCinf, hCchain⟩
    have hinj : Set.InjOn π C := fun x hx y hy hxy ↦ by
      by_contra hne
      rcases hCchain hx hy hne with hlt | hgt
      · exact (lt_irrefl (π x)) (hxy ▸ (hπ x y).mp hlt)
      · exact (lt_irrefl (π x)) (hxy ▸ (hπ y x).mp hgt)
    exact Set.infinite_univ_iff.mp ((hCinf.image hinj).mono (subset_univ _))

/-- An `M`-definable strict partial order `R` on `M` interprets some linear order `(A, <)` if and
only if `incompSet R a` is an `R`-antichain for every `a : M`. -/
theorem exists_orderInterprets_iff_forall_isAntichain_incompSet {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {R : M → M → Prop}
    (hdef : DefinableRel₂ (Set.univ : Set M) L R) [IsStrictOrder M R] :
    (∃ (A : Type w) (_ : LinearOrder A), OrderInterprets L M R A) ↔
      ∀ a : M, IsAntichain R (incompSet R a) := by
  rw [← equivalence_relIncomp_iff_forall_isAntichain_incompSet]
  constructor
  · rintro ⟨_, _, hR⟩
    exact hR.equivalence_relIncomp
  · intro heq
    let lin := quotientLinearOrder R heq
    exact ⟨Quotient (relIncompSetoid R heq), lin, hdef, inferInstance, heq,
      ⟨@RelIso.refl _ (quotientStrictRel R heq)⟩⟩

/-- Predicate asserting that `(L, M)` interprets an infinite linear order in dimension `1`. -/
@[expose]
def InterpretsLinearOrder (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ (A : Type w) (_ : LinearOrder A) (R : M → M → Prop), Infinite A ∧ OrderInterprets L M R A

/-- Definitional unfolding of `InterpretsLinearOrder`. -/
theorem interpretsLinearOrder_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    InterpretsLinearOrder L M =
      (∃ (A : Type w) (_ : LinearOrder A) (R : M → M → Prop),
        Infinite A ∧ OrderInterprets L M R A) := rfl

@[simp, grind =]
theorem interpretsLinearOrder_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    InterpretsLinearOrder L M ↔
      ∃ (A : Type w) (_ : LinearOrder A) (R : M → M → Prop),
        Infinite A ∧ OrderInterprets L M R A := Iff.rfl

/-- Universe-polymorphic descent for `InterpretsLinearOrder`: if `(L, M)` interprets an infinite
linear order `A : Type w'` in any universe `w'`, then `InterpretsLinearOrder L M` holds (witnessed
in `Type w` by `M / RelIncomp R`). -/
theorem InterpretsLinearOrder.of_orderInterprets {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Type w'} [LinearOrder A] [Infinite A] {R : M → M → Prop}
    (hR : OrderInterprets L M R A) : InterpretsLinearOrder L M := by
  obtain ⟨hdef, hso, heq, ⟨iso⟩⟩ := hR
  have hinfQ : Infinite (Quotient (relIncompSetoid R heq)) :=
    Infinite.of_injective iso.symm iso.symm.injective
  let lin := @quotientLinearOrder M R hso heq
  exact ⟨Quotient (relIncompSetoid R heq), lin, R, hinfQ, hdef, hso, heq,
    ⟨@RelIso.refl _ (@quotientStrictRel M R hso heq)⟩⟩

/-- Universe-polymorphic equivalence for `InterpretsLinearOrder` across `Type (max w w')`. -/
theorem interpretsLinearOrder_iff_exists_max_univ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    InterpretsLinearOrder L M ↔
      ∃ (A : Type (max w w')) (_ : LinearOrder A) (R : M → M → Prop),
        Infinite A ∧ OrderInterprets L M R A := by
  constructor
  · rintro ⟨A, _, R, _, hdef, hso, heq, ⟨iso⟩⟩
    let eLift : ((· < ·) : A → A → Prop) ≃r
        ((· < ·) : ULift.{w'} A → ULift.{w'} A → Prop) := {
      toEquiv := _root_.Equiv.ulift.symm
      map_rel_iff' := Iff.rfl
    }
    exact ⟨ULift.{w'} A, inferInstance, R,
      Infinite.of_injective _ _root_.Equiv.ulift.symm.injective,
      hdef, hso, heq, ⟨iso.trans eLift⟩⟩
  · rintro ⟨A, _, R, _, hR⟩
    exact InterpretsLinearOrder.of_orderInterprets hR

/-- Antichain-and-chain characterization of `InterpretsLinearOrder`: `(L, M)` interprets an infinite
linear order in dimension `1` iff there exists an `M`-definable strict order `R` on `M` with an
infinite chain whose incomparable sets are all `R`-antichains. -/
theorem interpretsLinearOrder_iff_exists_chain_and_antichain {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    InterpretsLinearOrder L M ↔
      ∃ R : M → M → Prop, DefinableRel₂ (Set.univ : Set M) L R ∧ IsStrictOrder M R ∧
        (∃ C : Set M, C.Infinite ∧ IsChain R C) ∧ ∀ a : M, IsAntichain R (incompSet R a) := by
  constructor
  · rintro ⟨A, _, R, hinfA, hR⟩
    have hso := hR.isStrictOrder
    exact ⟨R, hR.definableRel₂, hso, (hR.infinite_iff_exists_infinite_chain).mp hinfA,
      equivalence_relIncomp_iff_forall_isAntichain_incompSet.mp hR.equivalence_relIncomp⟩
  · rintro ⟨R, hdef, hso, hchain, hant⟩
    have heq : Equivalence (RelIncomp R) :=
      @equivalence_relIncomp_iff_forall_isAntichain_incompSet M R hso |>.mpr hant
    let lin := @quotientLinearOrder M R hso heq
    have hR : OrderInterprets L M R (Quotient (relIncompSetoid R heq)) :=
      ⟨hdef, hso, heq, ⟨@RelIso.refl _ (@quotientStrictRel M R hso heq)⟩⟩
    exact ⟨Quotient (relIncompSetoid R heq), lin, R,
      (hR.infinite_iff_exists_infinite_chain).mpr hchain, hR⟩

/-- Predicate asserting that `(L, M)` interprets `(ℕ, <)` in dimension `1`. -/
@[expose]
def InterpretsOmega (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ R : M → M → Prop, OrderInterprets L M R ℕ

/-- Definitional unfolding of `InterpretsOmega`. -/
theorem interpretsOmega_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    InterpretsOmega L M = (∃ R : M → M → Prop, OrderInterprets L M R ℕ) := rfl

@[simp, grind =]
theorem interpretsOmega_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    InterpretsOmega L M ↔ ∃ R : M → M → Prop, OrderInterprets L M R ℕ := Iff.rfl

/-- Interpreting `(ℕ, <)` implies interpreting an infinite linear order. -/
theorem InterpretsOmega.interpretsLinearOrder {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : InterpretsOmega L M) : InterpretsLinearOrder L M := by
  obtain ⟨_, hR⟩ := h
  exact InterpretsLinearOrder.of_orderInterprets hR

end ModelTheoreticOrderInterpretations

end InterpretingOrders

end Papers.arxiv_2609_36313
