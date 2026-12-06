module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_169.Structures
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Index

/-!
# Polymorphism Conditions, Linear/Height-One Identities, and Coset-Generating Operations

This module formalizes Section 3 and Section 6 of the paper:
* Function signatures, $\sigma$-terms, linear and height-one identities, satisfaction, entailment,
  idempotence, triviality, and consistency;
* **Lemma 2** (`lemma2_extendClone`): clone extension preserving linear identity sets;
* **Lemma 3** (`lemma3_idempotent_linear_consistent_iff`, `lemma3_heightOne_consistent_iff`):
  characterizations of consistency for idempotent linear identities and height-one identities;
* **Lemma 9** (`lemma9_coset_iff`, `lemma9_empty_counterexample`): coset characterization of
  relations preserved by $x y^{-1} z$ (with the nonempty-relation guard and empty counterexample);
* **Lemma 10** (`lemma10_cosetGenerating_iff_heap`, `lemma10_empty_counterexample`): equivalence
  between coset structures and heap polymorphisms (with nonempty-domain guard and counterexample);
* **Proposition 12** (`prop12_coset_not_linear_definable`): coset structures cannot be defined
  by linear identities.
-/

public section

namespace Papers.lipics_icalp_2026_169

/-! ### Function Signatures, Terms, and Identities (§3) -/

/-- A function signature $\sigma$: a type of function symbols together with their arities. -/
structure FnSig where
  /-- Type of function symbols. -/
  Sym : Type
  /-- Arity of each function symbol. -/
  arity : Sym → ℕ

/-- Terms over function signature $\sigma$ and variable set $\mathbb{N}$. -/
inductive Term (σ : FnSig) : Type
  | var (v : ℕ) : Term σ
  | app (f : σ.Sym) (args : Fin (σ.arity f) → Term σ) : Term σ

namespace Term

/-- Evaluate a term under an operation interpretation `I` and variable valuation `α`. -/
@[expose] def eval {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D) (α : ℕ → D) : Term σ → D
  | .var v => α v
  | .app f args => I f (fun i => (args i).eval I α)

@[simp]
theorem eval_var {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D) (α : ℕ → D) (v : ℕ) :
    (Term.var (σ := σ) v).eval I α = α v := rfl

@[simp]
theorem eval_app {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D) (α : ℕ → D)
    (f : σ.Sym) (args : Fin (σ.arity f) → Term σ) :
    (Term.app f args).eval I α = I f (fun i => (args i).eval I α) := rfl

/-- Substitute variables according to `θ : ℕ → ℕ`. -/
@[expose] def subst {σ : FnSig} (θ : ℕ → ℕ) : Term σ → Term σ
  | .var v => .var (θ v)
  | .app f args => .app f (fun i => (args i).subst θ)

theorem eval_subst {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D) (α : ℕ → D) (θ : ℕ → ℕ) (t : Term σ) :
    (t.subst θ).eval I α = t.eval I (α ∘ θ) := by
  induction t with
  | var v => rfl
  | app f args ih =>
    simp only [subst, eval, ih]

/-- Predicate holding iff a term is a bare variable. -/
@[expose] def IsVar {σ : FnSig} : Term σ → Prop
  | .var _ => True
  | .app _ _ => False

/-- Predicate holding iff a term has height exactly one (`f(x_1, ..., x_k)`). -/
@[expose] def IsHeightOne {σ : FnSig} : Term σ → Prop
  | .var _ => False
  | .app _ args => ∀ i, (args i).IsVar

/-- A term is linear if it is either a variable or a height-one term. -/
@[expose] def IsLinear {σ : FnSig} (t : Term σ) : Prop :=
  t.IsVar ∨ t.IsHeightOne

theorem isVar_subst {σ : FnSig} {θ : ℕ → ℕ} {t : Term σ} (h : t.IsVar) :
    (t.subst θ).IsVar := by
  cases t with
  | var _ => trivial
  | app _ _ => cases h

theorem isHeightOne_subst {σ : FnSig} {θ : ℕ → ℕ} {t : Term σ} (h : t.IsHeightOne) :
    (t.subst θ).IsHeightOne := by
  cases t with
  | var _ => cases h
  | app f args => exact fun i => isVar_subst (h i)

theorem isLinear_subst {σ : FnSig} {θ : ℕ → ℕ} {t : Term σ} (h : t.IsLinear) :
    (t.subst θ).IsLinear :=
  h.elim (fun hv => Or.inl (isVar_subst hv)) (fun hh => Or.inr (isHeightOne_subst hh))

/-- Extract the underlying variable index of a variable term (returning `0` on `app`). -/
@[expose] def varIdx {σ : FnSig} : Term σ → ℕ
  | .var v => v
  | .app _ _ => 0

theorem eq_var_of_isVar {σ : FnSig} {t : Term σ} (h : t.IsVar) : t = .var t.varIdx := by
  cases t with
  | var v => rfl
  | app _ _ => cases h

end Term

/-- A $\sigma$-identity $s \approx t$. -/
abbrev Identity (σ : FnSig) := Term σ × Term σ

/-- A set of $\sigma$-identities. -/
abbrev IdSet (σ : FnSig) := Set (Identity σ)

/-- A clone `C` on domain `D` satisfies identity set `S` (`C ⊨ S`) when the symbols of $\sigma$
can be interpreted by operations of `C` making every identity of `S` hold identically. -/
@[expose] def Clone.Satisfies {D : Type*} (C : Clone D) {σ : FnSig} (S : IdSet σ) : Prop :=
  ∃ I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D,
    (∀ f, I f ∈ C.ops (σ.arity f)) ∧
    ∀ e ∈ S, ∀ α : ℕ → D, e.1.eval I α = e.2.eval I α

/-- Convenience predicate: `Pol(B) ⊨ S`. -/
@[expose] def RelStructure.SatisfiesIds (B : RelStructure) {σ : FnSig} (S : IdSet σ) : Prop :=
  B.polClone.Satisfies S

theorem RelStructure.satisfiesIds_iff (B : RelStructure) {σ : FnSig} (S : IdSet σ) :
    B.SatisfiesIds S ↔ B.polClone.Satisfies S := Iff.rfl

/-- Entailment $S_1 \models S_2$: every finite clone satisfying $S_1$ also satisfies $S_2$. -/
@[expose] def Entails {σ₁ σ₂ : FnSig} (S₁ : IdSet σ₁) (S₂ : IdSet σ₂) : Prop :=
  ∀ (D : Type) [Fintype D] (C : Clone D), C.Satisfies S₁ → C.Satisfies S₂

/-- Equational entailment $S \models s \approx t$: every interpretation into a finite clone
validating $S$ also validates $s \approx t$. -/
@[expose] def EntailsEq {σ : FnSig} (S : IdSet σ) (e : Identity σ) : Prop :=
  ∀ (D : Type) [Fintype D] (C : Clone D)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D),
    (∀ f, I f ∈ C.ops (σ.arity f)) →
    (∀ e' ∈ S, ∀ α : ℕ → D, e'.1.eval I α = e'.2.eval I α) →
    ∀ α : ℕ → D, e.1.eval I α = e.2.eval I α

namespace IdSet

/-- `S` is linear if every identity has linear LHS and RHS. -/
@[expose] def IsLinear {σ : FnSig} (S : IdSet σ) : Prop :=
  ∀ e ∈ S, e.1.IsLinear ∧ e.2.IsLinear

/-- `S` is height-one if every identity has height-one LHS and RHS. -/
@[expose] def IsHeightOne {σ : FnSig} (S : IdSet σ) : Prop :=
  ∀ e ∈ S, e.1.IsHeightOne ∧ e.2.IsHeightOne

theorem IsHeightOne.isLinear {σ : FnSig} {S : IdSet σ} (h : S.IsHeightOne) : S.IsLinear :=
  fun e he => ⟨Or.inr (h e he).1, Or.inr (h e he).2⟩

/-- `S` is idempotent if $S \models f(x, \dots, x) \approx x$ for every $f \in \sigma$. -/
@[expose] def IsIdempotent {σ : FnSig} (S : IdSet σ) : Prop :=
  ∀ f : σ.Sym, EntailsEq S (Term.app f (fun _ => .var 0), .var 0)

theorem isIdempotent_of_mem {σ : FnSig} {S : IdSet σ}
    (h : ∀ f : σ.Sym, ∃ v : ℕ, (Term.app f (fun _ => .var v), .var v) ∈ S) :
    S.IsIdempotent := by
  intro f D _ C I _ hI α
  obtain ⟨v, hv⟩ := h f
  have := hI _ hv (fun _ => α 0)
  simpa [Term.eval] using this

/-- A set of identities `S` is trivial if $\text{Proj}_{\{0,1\}} \models S$. -/
@[expose] def IsTrivial {σ : FnSig} (S : IdSet σ) : Prop :=
  (projClone Bool).Satisfies S

/-- `S` is consistent if every non-empty finite set admits idempotent operations
satisfying `S`. -/
@[expose] def IsConsistent {σ : FnSig} (S : IdSet σ) : Prop :=
  ∀ (D : Type) [Fintype D] [Nonempty D], (idempotentClone D).Satisfies S

end IdSet

theorem entails_refl {σ : FnSig} (S : IdSet σ) : Entails S S :=
  fun _ _ _ h => h

theorem entails_trans {σ₁ σ₂ σ₃ : FnSig} {S₁ : IdSet σ₁} {S₂ : IdSet σ₂} {S₃ : IdSet σ₃}
    (h₁₂ : Entails S₁ S₂) (h₂₃ : Entails S₂ S₃) : Entails S₁ S₃ :=
  fun D _ C h => h₂₃ D C (h₁₂ D C h)

/-- Helper: clone satisfaction transports along equivalences `D ≃ D'`. -/
theorem clone_satisfies_equiv {D D' : Type*} (e : D ≃ D') {C : Clone D} {σ : FnSig}
    {S : IdSet σ} (hC : C.Satisfies S) :
    ({ ops := fun k => {g | ∃ f ∈ C.ops k, g = fun a => e (f (fun i => e.symm (a i)))}
       proj := fun {k} j => ⟨_, C.proj j, by ext a; simp⟩
       comp := fun {k m f' g'} ⟨f, hf, hfeq⟩ hg => by
         choose gs hgs hgeq using hg
         refine ⟨_, C.comp hf hgs, by
           ext a
           simp [hfeq, hgeq]⟩ } : Clone D').Satisfies S := by
  obtain ⟨I, hIC, hIS⟩ := hC
  refine ⟨fun f a => e (I f (fun i => e.symm (a i))),
    fun f => ⟨I f, hIC f, rfl⟩, fun id' hid α => ?_⟩
  have heval (t : Term σ) :
      t.eval (fun f a => e (I f (fun i => e.symm (a i)))) α =
      e (t.eval I (fun v => e.symm (α v))) := by
    induction t with
    | var v => simp [Term.eval]
    | app f args ih => simp [Term.eval, ih]
  rw [heval, heval, hIS id' hid]

/-! ### Standard Polymorphism Conditions -/

/-- Unary signature `{()}` of a single operation symbol of arity `r`. -/
@[expose] def singleSymSig (r : ℕ) : FnSig := ⟨Unit, fun _ => r⟩

/-- Maltsev identities $\Sigma_{\text{Maltsev}} = \{m(x,x,y) \approx y, m(y,x,x) \approx y\}$. -/
@[expose] def sigmaMaltsev : IdSet (singleSymSig 3) :=
  {(Term.app () ![.var 0, .var 0, .var 1], .var 1),
   (Term.app () ![.var 1, .var 0, .var 0], .var 1)}

/-- Siggers identity $\Sigma_{\text{Siggers}} = \{s(a,r,e,a) \approx s(r,a,r,e)\}$. -/
@[expose] def sigmaSiggers : IdSet (singleSymSig 4) :=
  {(Term.app () ![.var 0, .var 1, .var 2, .var 0],
    Term.app () ![.var 1, .var 0, .var 1, .var 2])}

/-- Heap identities $\Sigma_{\text{heap}}$ (Maltsev + ternary heap associativity (2)). -/
@[expose] def sigmaHeap : IdSet (singleSymSig 3) :=
  sigmaMaltsev ∪
  {(Term.app () ![.var 0, .var 1, Term.app () ![.var 2, .var 3, .var 4]],
    Term.app () ![Term.app () ![.var 0, .var 1, .var 2], .var 3, .var 4])}

/-- Abelian heap identities $\Sigma_{\text{abheap}}$
($\Sigma_{\text{heap}} + m(x,y,z) \approx m(z,y,x)$). -/
@[expose] def sigmaAbHeap : IdSet (singleSymSig 3) :=
  sigmaHeap ∪
  {(Term.app () ![.var 0, .var 1, .var 2],
    Term.app () ![.var 2, .var 1, .var 0])}

theorem mem_sigmaMaltsev_iff (e : Identity (singleSymSig 3)) :
    e ∈ sigmaMaltsev ↔
      e = (Term.app () ![.var 0, .var 0, .var 1], .var 1) ∨
      e = (Term.app () ![.var 1, .var 0, .var 0], .var 1) := Iff.rfl

theorem mem_sigmaHeap_iff (e : Identity (singleSymSig 3)) :
    e ∈ sigmaHeap ↔
      e ∈ sigmaMaltsev ∨
      e = (Term.app () ![.var 0, .var 1, Term.app () ![.var 2, .var 3, .var 4]],
        Term.app () ![Term.app () ![.var 0, .var 1, .var 2], .var 3, .var 4]) := Iff.rfl

private theorem eval_vec3 {D : Type*}
    (I : ∀ u : (singleSymSig 3).Sym, (Fin ((singleSymSig 3).arity u) → D) → D)
    (t0 t1 t2 : Term (singleSymSig 3)) (α : ℕ → D) :
    (Term.app () ![t0, t1, t2]).eval I α =
      I () ![t0.eval I α, t1.eval I α, t2.eval I α] := by
  simp only [Term.eval]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem eval_vec4 {D : Type*}
    (I : ∀ u : (singleSymSig 4).Sym, (Fin ((singleSymSig 4).arity u) → D) → D)
    (t0 t1 t2 t3 : Term (singleSymSig 4)) (α : ℕ → D) :
    (Term.app () ![t0, t1, t2, t3]).eval I α =
      I () ![t0.eval I α, t1.eval I α, t2.eval I α, t3.eval I α] := by
  simp only [Term.eval]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem satisfies_sigmaMaltsev_iff {D : Type*} (C : Clone D) :
    C.Satisfies sigmaMaltsev ↔ ∃ m ∈ C.ops 3, IsMaltsev m := by
  constructor
  · rintro ⟨I, hIC, hI⟩
    refine ⟨I (), hIC (), fun x y => ⟨?_, ?_⟩⟩
    · have h1 := hI _ (Set.mem_insert _ _) (fun v => if v = 0 then x else y)
      dsimp only at h1; rw [eval_vec3] at h1; simpa [Term.eval] using h1
    · have h2 := hI _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (fun v => if v = 0 then x else y)
      dsimp only at h2; rw [eval_vec3] at h2; simpa [Term.eval] using h2
  · rintro ⟨m, hmC, hm⟩
    let I : ∀ u : (singleSymSig 3).Sym, (Fin ((singleSymSig 3).arity u) → D) → D := fun _ => m
    refine ⟨I, fun _ => hmC, fun e he α => ?_⟩
    rcases he with rfl | rfl
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).1
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).2

theorem satisfies_sigmaSiggers_iff {D : Type*} (C : Clone D) :
    C.Satisfies sigmaSiggers ↔ ∃ s ∈ C.ops 4, IsSiggers s := by
  constructor
  · rintro ⟨I, hIC, hI⟩
    refine ⟨I (), hIC (), fun a r e => ?_⟩
    have h1 := hI _ (Set.mem_singleton _)
      (fun v => if v = 0 then a else if v = 1 then r else e)
    dsimp only at h1; rw [eval_vec4, eval_vec4] at h1; simpa [Term.eval] using h1
  · rintro ⟨s, hsC, hs⟩
    let I : ∀ u : (singleSymSig 4).Sym, (Fin ((singleSymSig 4).arity u) → D) → D := fun _ => s
    refine ⟨I, fun _ => hsC, fun e he α => ?_⟩
    rcases he with rfl
    dsimp only; rw [eval_vec4, eval_vec4]; simpa [I, Term.eval] using hs (α 0) (α 1) (α 2)

/-- Ternary heap property: Maltsev + ternary associativity (2). -/
@[expose] def IsHeap {D : Type*} (m : (Fin 3 → D) → D) : Prop :=
  IsMaltsev m ∧ ∀ x y u v w : D, m ![u, x, m ![v, y, w]] = m ![m ![u, x, v], y, w]

/-- Abelian heap property: heap + symmetry `m(x,y,z) = m(z,y,x)`. -/
@[expose] def IsAbelianHeap {D : Type*} (m : (Fin 3 → D) → D) : Prop :=
  IsHeap m ∧ ∀ x y z : D, m ![x, y, z] = m ![z, y, x]

theorem satisfies_sigmaHeap_iff {D : Type*} (C : Clone D) :
    C.Satisfies sigmaHeap ↔ ∃ m ∈ C.ops 3, IsHeap m := by
  constructor
  · rintro ⟨I, hIC, hI⟩
    have hm : IsMaltsev (I ()) := by
      refine fun x y => ⟨?_, ?_⟩
      · have h1 := hI _ (Set.mem_union_left _ (Set.mem_insert _ _))
          (fun v => if v = 0 then x else y)
        dsimp only at h1; rw [eval_vec3] at h1; simpa [Term.eval] using h1
      · have h2 := hI _ (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (fun v => if v = 0 then x else y)
        dsimp only at h2; rw [eval_vec3] at h2; simpa [Term.eval] using h2
    refine ⟨I (), hIC (), hm, fun x y u v w => ?_⟩
    have ha := hI _ (Set.mem_union_right _ (Set.mem_singleton _))
      (fun n => if n = 0 then u else if n = 1 then x else
        if n = 2 then v else if n = 3 then y else w)
    dsimp only at ha
    rw [eval_vec3, eval_vec3, eval_vec3, eval_vec3] at ha
    simpa [Term.eval] using ha
  · rintro ⟨m, hmC, hm, hassoc⟩
    let I : ∀ u : (singleSymSig 3).Sym, (Fin ((singleSymSig 3).arity u) → D) → D := fun _ => m
    refine ⟨I, fun _ => hmC, fun e he α => ?_⟩
    rcases he with (rfl | rfl) | rfl
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).1
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).2
    · dsimp only; rw [eval_vec3, eval_vec3, eval_vec3, eval_vec3]
      simpa [I, Term.eval] using hassoc (α 1) (α 3) (α 0) (α 2) (α 4)

theorem satisfies_sigmaAbHeap_iff {D : Type*} (C : Clone D) :
    C.Satisfies sigmaAbHeap ↔ ∃ m ∈ C.ops 3, IsAbelianHeap m := by
  constructor
  · rintro ⟨I, hIC, hI⟩
    have hh : IsHeap (I ()) := by
      have hm : IsMaltsev (I ()) := by
        refine fun x y => ⟨?_, ?_⟩
        · have h1 := hI _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))
            (fun v => if v = 0 then x else y)
          dsimp only at h1; rw [eval_vec3] at h1; simpa [Term.eval] using h1
        · have h2 := hI _ (Set.mem_union_left _ (Set.mem_union_left _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            (fun v => if v = 0 then x else y)
          dsimp only at h2; rw [eval_vec3] at h2; simpa [Term.eval] using h2
      have hassoc : ∀ x y u v w : D,
          I () ![u, x, I () ![v, y, w]] = I () ![I () ![u, x, v], y, w] := by
        intro x y u v w
        have ha := hI _ (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _)))
          (fun n => if n = 0 then u else if n = 1 then x else
            if n = 2 then v else if n = 3 then y else w)
        dsimp only at ha
        rw [eval_vec3, eval_vec3, eval_vec3, eval_vec3] at ha
        simpa [Term.eval] using ha
      exact ⟨hm, hassoc⟩
    refine ⟨I (), hIC (), hh, fun x y z => ?_⟩
    have hc := hI _ (Set.mem_union_right _ (Set.mem_singleton _))
      (fun n => if n = 0 then x else if n = 1 then y else z)
    dsimp only at hc
    rw [eval_vec3, eval_vec3] at hc
    simpa [Term.eval] using hc
  · rintro ⟨m, hmC, ⟨hm, hassoc⟩, hsymm⟩
    let I : ∀ u : (singleSymSig 3).Sym, (Fin ((singleSymSig 3).arity u) → D) → D := fun _ => m
    refine ⟨I, fun _ => hmC, fun e he α => ?_⟩
    rcases he with ((rfl | rfl) | rfl) | rfl
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).1
    · dsimp only; rw [eval_vec3]; simpa [I, Term.eval] using (hm (α 0) (α 1)).2
    · dsimp only; rw [eval_vec3, eval_vec3, eval_vec3, eval_vec3]
      simpa [I, Term.eval] using hassoc (α 1) (α 3) (α 0) (α 2) (α 4)
    · dsimp only; rw [eval_vec3, eval_vec3]; simpa [I, Term.eval] using hsymm (α 0) (α 1) (α 2)

theorem sigmaMaltsev_isLinear : sigmaMaltsev.IsLinear := by
  intro e he
  rcases he with rfl | rfl
  · refine ⟨Or.inr fun i => by fin_cases i <;> trivial, Or.inl trivial⟩
  · refine ⟨Or.inr fun i => by fin_cases i <;> trivial, Or.inl trivial⟩

theorem sigmaMaltsev_isIdempotent : sigmaMaltsev.IsIdempotent := by
  intro f D _ C I _ hI α
  cases f
  have h1 := hI _ (Set.mem_insert _ _) (fun _ => α 0)
  dsimp only at h1
  rw [eval_vec3] at h1
  simp only [Term.eval] at h1 ⊢
  refine Eq.trans ?_ h1
  congr 1
  ext i
  fin_cases i <;> rfl

theorem sigmaSiggers_isHeightOne : sigmaSiggers.IsHeightOne := by
  intro e he
  rcases he with rfl
  exact ⟨fun i => by fin_cases i <;> trivial, fun i => by fin_cases i <;> trivial⟩

theorem entails_sigmaMaltsev_sigmaSiggers : Entails sigmaMaltsev sigmaSiggers := by
  intro D _ C h
  obtain ⟨m, hmC, hm⟩ := (satisfies_sigmaMaltsev_iff C).1 h
  exact (satisfies_sigmaSiggers_iff C).2 (siggers_of_maltsev hmC hm)

theorem entails_sigmaHeap_sigmaMaltsev : Entails sigmaHeap sigmaMaltsev := by
  intro D _ C h
  obtain ⟨m, hmC, hh⟩ := (satisfies_sigmaHeap_iff C).1 h
  exact (satisfies_sigmaMaltsev_iff C).2 ⟨m, hmC, hh.1⟩

theorem entails_sigmaAbHeap_sigmaHeap : Entails sigmaAbHeap sigmaHeap := by
  intro D _ C h
  obtain ⟨m, hmC, hab⟩ := (satisfies_sigmaAbHeap_iff C).1 h
  exact (satisfies_sigmaHeap_iff C).2 ⟨m, hmC, hab.1⟩

theorem sigmaMaltsev_not_isTrivial : ¬ IdSet.IsTrivial sigmaMaltsev := by
  intro h
  obtain ⟨m, hmP, hm⟩ := (satisfies_sigmaMaltsev_iff (projClone Bool)).1 h
  obtain ⟨j, rfl⟩ := hmP
  fin_cases j
  · have := (hm false true).1; contradiction
  · have := (hm false true).1; contradiction
  · have := (hm false true).2; contradiction

theorem sigmaSiggers_not_isTrivial : ¬ IdSet.IsTrivial sigmaSiggers := by
  intro h
  obtain ⟨s, hsP, hs⟩ := (satisfies_sigmaSiggers_iff (projClone Bool)).1 h
  obtain ⟨j, rfl⟩ := hsP
  fin_cases j
  · have := hs false true false; contradiction
  · have := hs false true false; contradiction
  · have := hs false true false; contradiction
  · have := hs false false true; contradiction

theorem sigmaMaltsev_isConsistent : IdSet.IsConsistent sigmaMaltsev := by
  intro D _ _
  refine (satisfies_sigmaMaltsev_iff (idempotentClone D)).2 ?_
  classical
  refine ⟨fun a => if a 0 = a 1 then a 2 else a 0, ⟨by decide, fun x => by simp⟩,
    fun x y => ⟨by simp, by by_cases h : y = x <;> simp [h]⟩⟩

theorem sigmaSiggers_isConsistent : IdSet.IsConsistent sigmaSiggers := by
  intro D _ _
  obtain ⟨m, hmC, hm⟩ :=
    (satisfies_sigmaMaltsev_iff (idempotentClone D)).1 (sigmaMaltsev_isConsistent D)
  exact (satisfies_sigmaSiggers_iff (idempotentClone D)).2 (siggers_of_maltsev hmC hm)

/-! ### Lemma 2 & Lemma 3: Clone Extension and Consistency -/

/-- The clone `extendClone C` on `Option D` of all operations whose restriction to `D` belongs
to `C`. (When `C` has domain $C$ and $D = C \cup \{a\}$ with $a \notin C$, this corresponds
canonically via `Option C`.) -/
@[expose] def extendClone {D : Type*} (C : Clone D) : Clone (Option D) where
  ops k := {fHat | ∃ f ∈ C.ops k, ∀ a : Fin k → D, fHat (some ∘ a) = some (f a)}
  proj j := ⟨fun a => a j, C.proj j, fun _ => rfl⟩
  comp {k m f' g'} hf hg := by
    obtain ⟨f, hfC, hfeq⟩ := hf
    choose g hgC hgeq using hg
    refine ⟨fun a => f (fun i => g i a), C.comp hfC hgC, fun a => ?_⟩
    have hg1 : (fun i => g' i (some ∘ a)) = some ∘ (fun i => g i a) :=
      funext fun i => hgeq i a
    dsimp only
    rw [hg1, hfeq]

/-- Substitution-invariant equivalence relation on `σ`-terms generated by `S`. -/
private inductive TermRelEqv {σ : FnSig} (S : IdSet σ) : Term σ → Term σ → Prop
  | of_mem {s t} : (s, t) ∈ S → TermRelEqv S s t
  | subst {s t} (θ : ℕ → ℕ) : TermRelEqv S s t → TermRelEqv S (s.subst θ) (t.subst θ)
  | refl (s) : TermRelEqv S s s
  | symm {s t} : TermRelEqv S s t → TermRelEqv S t s
  | trans {s t u} : TermRelEqv S s t → TermRelEqv S t u → TermRelEqv S s u

private theorem TermRelEqv.sound {σ : FnSig} {S : IdSet σ} {s t : Term σ}
    (h : TermRelEqv S s t) {D : Type*} {I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D}
    (hI : ∀ e ∈ S, ∀ α : ℕ → D, e.1.eval I α = e.2.eval I α) (α : ℕ → D) :
    s.eval I α = t.eval I α := by
  induction h generalizing α with
  | of_mem hm => exact hI _ hm α
  | subst θ _ ih => simp only [Term.eval_subst]; exact ih (α ∘ θ)
  | refl _ => rfl
  | symm _ ih => exact (ih α).symm
  | trans _ _ ih1 ih2 => exact (ih1 α).trans (ih2 α)

private theorem TermRelEqv.var_eq_of_not_entails {σ : FnSig} {S : IdSet σ}
    (hn : ¬ EntailsEq S (.var 0, .var 1)) {u v : ℕ}
    (h : TermRelEqv S (.var u) (.var v)) : u = v := by
  by_contra huv
  apply hn
  intro D _ C I _ hI α
  let θ : ℕ → ℕ := fun n => if n = u then 0 else 1
  have h01 := TermRelEqv.subst θ h
  have hθu : Term.subst θ (.var u : Term σ) = .var 0 := by simp [Term.subst, θ]
  have hθv : Term.subst θ (.var v : Term σ) = .var 1 := by simp [Term.subst, θ, Ne.symm huv]
  rw [hθu, hθv] at h01
  exact h01.sound hI α

private theorem TermRelEqv.app_var_mem {σ : FnSig} {S : IdSet σ}
    (hn : ¬ EntailsEq S (.var 0, .var 1)) {f : σ.Sym} {w : Fin (σ.arity f) → ℕ} {v : ℕ}
    (h : TermRelEqv S (Term.app f (fun i => .var (w i))) (.var v)) :
    ∃ i : Fin (σ.arity f), w i = v := by
  by_contra hno
  push Not at hno
  apply hn
  intro D _ C I _ hI α
  let θ0 : ℕ → ℕ := fun _ => 0
  let θ1 : ℕ → ℕ := fun n => if n = v then 1 else 0
  have heq0 : TermRelEqv S (Term.subst θ0 (Term.app f fun i => Term.var (w i))) (.var 0) := by
    simpa [Term.subst, θ0] using TermRelEqv.subst θ0 h
  have heq1 : TermRelEqv S (Term.subst θ1 (Term.app f fun i => Term.var (w i))) (.var 1) := by
    simpa [Term.subst, θ1] using TermRelEqv.subst θ1 h
  have hs : Term.subst θ0 (Term.app f fun i => Term.var (w i)) =
      Term.subst θ1 (Term.app f fun i => Term.var (w i)) := by
    simp only [Term.subst]
    congr 1
    ext i
    simp [θ0, θ1, hno i]
  have h01 : TermRelEqv S (.var 0 : Term σ) (.var 1) :=
    TermRelEqv.trans (TermRelEqv.symm heq0) (hs ▸ heq1)
  exact h01.sound hI α

private theorem TermRelEqv.var_app_equiv_unique {σ : FnSig} {S : IdSet σ}
    (hn : ¬ EntailsEq S (.var 0, .var 1)) {f : σ.Sym} {args : Fin (σ.arity f) → Term σ}
    {u v : ℕ} (h1 : TermRelEqv S (Term.app f args) (.var u))
    (h2 : TermRelEqv S (Term.app f args) (.var v)) : u = v :=
  TermRelEqv.var_eq_of_not_entails hn (TermRelEqv.trans (TermRelEqv.symm h1) h2)

/-- **Lemma 2**: Let `S` be a set of linear $\sigma$-identities with $S \not\models x \approx y$,
and let `C` be a finite clone satisfying `S`. Then `extendClone C` satisfies `S`. -/
theorem lemma2_extendClone {σ : FnSig} {S : IdSet σ} (hlin : S.IsLinear)
    (hn : ¬ EntailsEq S (.var 0, .var 1)) {D : Type} [Finite D] {C : Clone D}
    (hC : C.Satisfies S) :
    (extendClone C).Satisfies S := by
  classical
  have : Fintype D := Fintype.ofFinite D
  obtain ⟨I, hIC, hIS⟩ := hC
  by_cases hne : Nonempty D
  · obtain ⟨d₀⟩ := hne
    let π : Option D → D := fun x => x.elim d₀ id
    let e := Fintype.equivFin (Option D)
    let ξ : Option D → ℕ := fun x => (e x : ℕ)
    have hξ_inj : Function.Injective ξ := fun x y h => e.injective (Fin.ext h)
    let Ihat : ∀ f : σ.Sym, (Fin (σ.arity f) → Option D) → Option D := fun f a =>
      if h : ∃ i : Fin (σ.arity f),
          TermRelEqv S (Term.app f fun j => .var (ξ (a j))) (.var (ξ (a i)))
      then a h.choose
      else some (I f fun j => π (a j))
    refine ⟨Ihat, fun f => ⟨I f, hIC f, fun c => ?_⟩, fun id' hid β => ?_⟩
    · dsimp only [Ihat]
      split_ifs with h
      · have heqv := h.choose_spec
        let i := h.choose
        let α : ℕ → D := fun n =>
          if hn' : n < Fintype.card (Option D) then π (e.symm ⟨n, hn'⟩) else d₀
        have hs := heqv.sound hIS α
        have hα_j (j : Fin (σ.arity f)) : α (ξ (some (c j))) = c j := by
          simp only [α, ξ, (e (some (c j))).isLt, ↓reduceDIte, π, Fin.eta, Equiv.symm_apply_apply]
          rfl
        have hs' : I f c = c i := by
          simpa [Term.eval, Function.comp_apply, hα_j] using hs
        rw [hs']; rfl
      · rfl
    · have hidL := hlin id' hid
      let θ : ℕ → ℕ := fun v => ξ (β v)
      have eval_char (t : Term σ) (ht : t.IsLinear) :
          ∀ x : Option D,
            TermRelEqv S (t.subst θ) (.var (ξ x)) → t.eval Ihat β = x := by
        cases t with
        | var v =>
          intro x htv
          have hvx := TermRelEqv.var_eq_of_not_entails hn htv
          exact hξ_inj hvx
        | app f args =>
          intro x htv
          have hh : Term.IsHeightOne (Term.app f args) := ht.resolve_left (by simp [Term.IsVar])
          let w : Fin (σ.arity f) → ℕ := fun j => (args j).varIdx
          have hargs (j : Fin (σ.arity f)) : args j = .var (w j) := Term.eq_var_of_isVar (hh j)
          have hsubst : (Term.app f args).subst θ =
              Term.app f fun j => .var (ξ (β (w j))) := by
            simp only [Term.subst]
            congr 1; ext j; rw [hargs j]; rfl
          rw [hsubst] at htv
          obtain ⟨i, hi⟩ := TermRelEqv.app_var_mem hn htv
          have hex : ∃ i' : Fin (σ.arity f),
              TermRelEqv S (Term.app f fun j => .var (ξ (β (w j)))) (.var (ξ (β (w i')))) :=
            ⟨i, hi ▸ htv⟩
          have heval : (Term.app f args).eval Ihat β = Ihat f (fun j => β (w j)) := by
            simp only [Term.eval]
            congr 1; ext j; rw [hargs j]; rfl
          rw [heval]
          by_cases hcond : ∃ i' : Fin (σ.arity f),
              TermRelEqv S (Term.app f fun j => .var (ξ (β (w j)))) (.var (ξ (β (w i'))))
          · simp only [Ihat, hcond, ↓reduceDIte]
            have hchoose := hcond.choose_spec
            have hu := TermRelEqv.var_app_equiv_unique hn hchoose htv
            exact hξ_inj hu
          · exact absurd hex hcond
      have subst_mem : TermRelEqv S (id'.1.subst θ) (id'.2.subst θ) :=
        TermRelEqv.subst θ (TermRelEqv.of_mem hid)
      by_cases h1 : ∃ x : Option D, TermRelEqv S (id'.1.subst θ) (.var (ξ x))
      · obtain ⟨x, hx⟩ := h1
        have hx2 : TermRelEqv S (id'.2.subst θ) (.var (ξ x)) :=
          TermRelEqv.trans (TermRelEqv.symm subst_mem) hx
        rw [eval_char id'.1 hidL.1 x hx, eval_char id'.2 hidL.2 x hx2]
      · have h2 : ¬ ∃ x : Option D, TermRelEqv S (id'.2.subst θ) (.var (ξ x)) := by
          rintro ⟨x, hx⟩
          exact h1 ⟨x, TermRelEqv.trans subst_mem hx⟩
        have hnotvar (t : Term σ) (ht : t.IsLinear)
            (hnex : ¬ ∃ x : Option D, TermRelEqv S (t.subst θ) (.var (ξ x))) :
            ∃ f args, t = Term.app f args ∧
              t.eval Ihat β = some (t.eval I (π ∘ β)) := by
          cases t with
          | var v => exact (hnex ⟨β v, TermRelEqv.refl _⟩).elim
          | app f args =>
            have hh : Term.IsHeightOne (Term.app f args) := ht.resolve_left (by simp [Term.IsVar])
            let w : Fin (σ.arity f) → ℕ := fun j => (args j).varIdx
            have hargs (j : Fin (σ.arity f)) : args j = .var (w j) := Term.eq_var_of_isVar (hh j)
            refine ⟨f, args, rfl, ?_⟩
            have hno' : ¬ ∃ i : Fin (σ.arity f),
                TermRelEqv S (Term.app f fun j => .var (ξ (β (w j)))) (.var (ξ (β (w i)))) := by
              rintro ⟨i, hi⟩
              refine hnex ⟨β (w i), ?_⟩
              simpa [Term.subst, hargs, θ] using hi
            have heval1 : (Term.app f args).eval Ihat β = Ihat f (fun j => β (w j)) := by
              simp only [Term.eval]; congr 1; ext j; rw [hargs j]; rfl
            have heval2 : (Term.app f args).eval I (π ∘ β) =
                I f (fun j => π (β (w j))) := by
              simp only [Term.eval]; congr 1; ext j; rw [hargs j]; rfl
            rw [heval1, heval2]
            simp only [Ihat, hno', ↓reduceDIte]
        obtain ⟨_, _, _, heq1⟩ := hnotvar id'.1 hidL.1 h1
        obtain ⟨_, _, _, heq2⟩ := hnotvar id'.2 hidL.2 h2
        rw [heq1, heq2, hIS id' hid (π ∘ β)]
  · rw [not_nonempty_iff] at hne
    have har : ∀ f : σ.Sym, 0 < σ.arity f := by
      intro f
      by_contra h0
      have hz : σ.arity f = 0 := by omega
      let a : Fin (σ.arity f) → D := fun i => (hz ▸ i).elim0
      exact hne.false (I f a)
    refine ⟨fun _ _ => none, fun f => ?_, fun id' _ β => ?_⟩
    · refine ⟨fun a => a ⟨0, har f⟩, C.proj _, fun a => ?_⟩
      exact (hne.false (a ⟨0, har f⟩)).elim
    · have hunit (t : Term σ) : t.eval (fun _ _ => (none : Option D)) β = none := by
        cases t <;> simp [Term.eval, Subsingleton.elim (β _) none]
      rw [hunit, hunit]

/-- **Lemma 3 (Part 1)**: An idempotent set of linear identities `S` is consistent if and
only if $S \not\models x \approx y$. -/
theorem lemma3_idempotent_linear_consistent_iff {σ : FnSig} {S : IdSet σ}
    (hid : S.IsIdempotent) (hlin : S.IsLinear) :
    S.IsConsistent ↔ ¬ EntailsEq S (.var 0, .var 1) := by
  constructor
  · intro hcons hent
    obtain ⟨I, hIC, hIS⟩ := hcons (Fin 2)
    have h01 := hent (Fin 2) (idempotentClone (Fin 2)) I hIC hIS (fun v => if v = 0 then 0 else 1)
    simp [Term.eval] at h01
  · intro hn D _ hne
    have hcard : 0 < Fintype.card D := Fintype.card_pos
    suffices hfin : ∀ n : ℕ, 0 < n → (idempotentClone (Fin n)).Satisfies S by
      obtain ⟨I, hIC, hIS⟩ := hfin (Fintype.card D) hcard
      let e := (Fintype.equivFin D).symm
      refine ⟨fun f a => e (I f (fun i => e.symm (a i))), fun f => ⟨(hIC f).1, fun x => ?_⟩,
          fun id' hid' α => ?_⟩
      · have hx := (hIC f).2 (e.symm x)
        simp [hx]
      · have heval (t : Term σ) :
            t.eval (fun f a => e (I f (fun i => e.symm (a i)))) α =
            e (t.eval I (fun v => e.symm (α v))) := by
          induction t with
          | var v => simp [Term.eval]
          | app f args ih => simp [Term.eval, ih]
        rw [heval, heval, hIS id' hid']
    intro n hn_pos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn_pos
    induction m with
    | zero =>
      refine ⟨fun _ _ => 0, fun f => ⟨?_, fun _ => Fin.ext (by omega)⟩,
          fun _ _ _ => Fin.ext (by omega)⟩
      by_contra h0
      have hz : σ.arity f = 0 := by omega
      have : EntailsEq S (.var 0, .var 1) := by
        intro D' _ C' I' _ hI' α'
        have hi0 := hid f D' C' I' ‹_› hI' (fun _ => α' 0)
        have hi1 := hid f D' C' I' ‹_› hI' (fun _ => α' 1)
        have heq : (Term.app f fun _ => Term.var 0).eval I' (fun _ => α' 0) =
            (Term.app f fun _ => Term.var 0).eval I' (fun _ => α' 1) := by
          simp only [Term.eval]
          congr 1; ext i; exact (hz ▸ i).elim0
        simpa [Term.eval] using hi0.symm.trans (heq.trans hi1)
      exact hn this
    | succ m ih =>
      have hext := lemma2_extendClone hlin hn ih
      obtain ⟨I, hIC, hIS⟩ := hext
      let e : Option (Fin (m + 1)) ≃ Fin (m + 2) :=
        { toFun := fun x => x.elim 0 Fin.succ
          invFun := Fin.cases none some
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun x => by refine Fin.cases rfl (fun _ => rfl) x }
      have hidC : (idempotentClone (Option (Fin (m + 1)))).Satisfies S := by
        refine ⟨I, fun f => ?_, hIS⟩
        refine ⟨?_, fun x => ?_⟩
        · obtain ⟨g, hg, _⟩ := hIC f
          exact hg.1
        · exact hid f (Option (Fin (m + 1))) (extendClone (idempotentClone (Fin (m + 1))))
            I hIC hIS (fun _ => x)
      obtain ⟨I', hI'C, hI'S⟩ := clone_satisfies_equiv e hidC
      refine ⟨I', fun f => ?_, hI'S⟩
      obtain ⟨g, hg, hIf⟩ := hI'C f
      refine ⟨hg.1, fun x => ?_⟩
      simp [hIf, hg.2 (e.symm x)]

/-- **Lemma 3 (Part 2)**: A set of height-one identities `S` is consistent if and only if
no $f, g \in \sigma$ satisfy $S \models f(x, \dots, x) \approx g(y, \dots, y)$. -/
theorem lemma3_heightOne_consistent_iff {σ : FnSig} {S : IdSet σ} (hht : S.IsHeightOne) :
    S.IsConsistent ↔
      ¬ ∃ f g : σ.Sym,
        EntailsEq S (Term.app f (fun _ => .var 0), Term.app g (fun _ => .var 1)) := by
  constructor
  · intro hcons ⟨f, g, hent⟩
    obtain ⟨I, hIC, hIS⟩ := hcons (Fin 2)
    have h01 := hent (Fin 2) (idempotentClone (Fin 2)) I hIC hIS (fun v => if v = 0 then 0 else 1)
    have h0 : (Term.app f fun _ => Term.var 0).eval I (fun v => if v = 0 then (0 : Fin 2) else 1) =
        I f (fun _ => 0) := by simp [Term.eval]
    have h1 : (Term.app g fun _ => Term.var 1).eval I (fun v => if v = 0 then (0 : Fin 2) else 1) =
        I g (fun _ => 1) := by simp [Term.eval]
    rw [h0, h1, (hIC f).2 0, (hIC g).2 1] at h01
    exact absurd h01 (by decide)
  · intro hnf D _ hne
    have hne01 : ¬ ∃ f g : σ.Sym,
        TermRelEqv S (Term.app f fun _ => .var 0) (Term.app g fun _ => .var 1) := by
      rintro ⟨f, g, heqv⟩
      refine hnf ⟨f, g, fun D' _ C' I' _ hI' α' => heqv.sound hI' α'⟩
    have har : ∀ f : σ.Sym, 0 < σ.arity f := by
      intro f
      by_contra h0
      have hz : σ.arity f = 0 := by omega
      apply hne01
      refine ⟨f, f, ?_⟩
      have heq : (Term.app f fun _ => Term.var 0 : Term σ) = Term.app f fun _ => Term.var 1 := by
        congr 1; ext i; exact (hz ▸ i).elim0
      rw [heq]; exact TermRelEqv.refl _
    classical
    let I2 : ∀ f : σ.Sym, (Fin (σ.arity f) → Bool) → Bool := fun f b =>
      decide (∃ g : σ.Sym, TermRelEqv S
        (Term.app f fun i => .var (if b i then 1 else 0)) (Term.app g fun _ => .var 1))
    have hBool : (idempotentClone Bool).Satisfies S := by
      refine ⟨I2, fun f => ⟨har f, fun x => ?_⟩, fun e he α => ?_⟩
      · cases x
        · simp only [I2, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          rintro ⟨g, hg⟩
          exact hne01 ⟨f, g, hg⟩
        · simp only [I2, ↓reduceIte, decide_eq_true_eq]
          exact ⟨f, TermRelEqv.refl _⟩
      · have h1 := (hht e he).1
        have h2 := (hht e he).2
        cases ht1 : e.1 with
        | var _ => rw [ht1] at h1; cases h1
        | app f₁ a₁ =>
          cases ht2 : e.2 with
          | var _ => rw [ht2] at h2; cases h2
          | app f₂ a₂ =>
            rw [ht1] at h1; rw [ht2] at h2
            let w₁ : Fin (σ.arity f₁) → ℕ := fun i => (a₁ i).varIdx
            let w₂ : Fin (σ.arity f₂) → ℕ := fun i => (a₂ i).varIdx
            have ha₁ (i : Fin (σ.arity f₁)) : a₁ i = .var (w₁ i) := Term.eq_var_of_isVar (h1 i)
            have ha₂ (i : Fin (σ.arity f₂)) : a₂ i = .var (w₂ i) := Term.eq_var_of_isVar (h2 i)
            let θ : ℕ → ℕ := fun v => if α v then 1 else 0
            have hsub0 := TermRelEqv.subst θ (TermRelEqv.of_mem he)
            have hs1 : e.1.subst θ = Term.app f₁ fun i => .var (if α (w₁ i) then 1 else 0) := by
              rw [ht1]; simp only [Term.subst]; congr 1; ext i; rw [ha₁ i]; rfl
            have hs2 : e.2.subst θ = Term.app f₂ fun i => .var (if α (w₂ i) then 1 else 0) := by
              rw [ht2]; simp only [Term.subst]; congr 1; ext i; rw [ha₂ i]; rfl
            rw [hs1, hs2] at hsub0
            have he₁ : (Term.app f₁ a₁).eval I2 α = I2 f₁ (fun i => α (w₁ i)) := by
              simp only [Term.eval]; congr 1; ext i; rw [ha₁ i]; rfl
            have he₂ : (Term.app f₂ a₂).eval I2 α = I2 f₂ (fun i => α (w₂ i)) := by
              simp only [Term.eval]; congr 1; ext i; rw [ha₂ i]; rfl
            rw [he₁, he₂]
            dsimp only [I2]
            refine decide_eq_decide.2 ⟨fun ⟨g, hg⟩ => ⟨g, ?_⟩, fun ⟨g, hg⟩ => ⟨g, ?_⟩⟩
            · exact TermRelEqv.trans (TermRelEqv.symm hsub0) hg
            · exact TermRelEqv.trans hsub0 hg
    let SDelta : IdSet σ := S ∪ Set.range fun f : σ.Sym => (Term.app f fun _ => .var 0, .var 0)
    have hlinDelta : SDelta.IsLinear := by
      intro e he
      rcases he with he | ⟨f, rfl⟩
      · exact hht.isLinear e he
      · exact ⟨Or.inr fun _ => trivial, Or.inl trivial⟩
    have hidDelta : SDelta.IsIdempotent :=
      IdSet.isIdempotent_of_mem fun f => ⟨0, Set.mem_union_right _ ⟨f, rfl⟩⟩
    have hnDelta : ¬ EntailsEq SDelta (.var 0, .var 1) := by
      intro hent
      have hB : (idempotentClone Bool).Satisfies SDelta := by
        obtain ⟨I, hIC, hIS⟩ := hBool
        refine ⟨I, hIC, fun e he α => ?_⟩
        rcases he with he | ⟨f, rfl⟩
        · exact hIS e he α
        · simp [Term.eval, (hIC f).2 (α 0)]
      obtain ⟨I, hIC, hIS⟩ := hB
      have := hent Bool (idempotentClone Bool) I hIC hIS (fun v => if v = 0 then false else true)
      simp [Term.eval] at this
    obtain ⟨I, hIC, hIS⟩ := (lemma3_idempotent_linear_consistent_iff hidDelta hlinDelta).2 hnDelta D
    exact ⟨I, hIC, fun e he α => hIS e (Set.mem_union_left _ he) α⟩

/-! ### Coset-Generating Polymorphisms & Heaps (§6) -/

/-- A ternary operation $m : A^3 \to A$ is coset-generating if $m(x, y, z) = x y^{-1} z$ with
respect to some group structure on $A$. -/
@[expose] def IsCosetGenerating {A : Type*} (m : (Fin 3 → A) → A) : Prop :=
  ∃ (grp : Group A), ∀ x y z : A,
    @Eq A (m ![x, y, z]) (@HMul.hMul A A A (@instHMul A (@MulOneClass.toMul A grp.toMulOneClass))
      (@HMul.hMul A A A (@instHMul A (@MulOneClass.toMul A grp.toMulOneClass)) x
        (@Inv.inv A grp.toInv y)) z)

/-- A relational structure `B` is a coset structure if it has a coset-generating polymorphism. -/
@[expose] def RelStructure.IsCosetStructure (B : RelStructure) : Prop :=
  ∃ m : (Fin 3 → Fin B.card) → Fin B.card, B.IsPoly m ∧ IsCosetGenerating m

/-- A relational structure `B` is an abelian coset structure if it has a coset-generating
polymorphism from an abelian group on `Fin B.card`. -/
@[expose] def RelStructure.IsAbelianCosetStructure (B : RelStructure) : Prop :=
  ∃ m : (Fin 3 → Fin B.card) → Fin B.card,
    B.IsPoly m ∧ ∃ (grp : CommGroup (Fin B.card)),
      ∀ x y z : Fin B.card,
        @Eq (Fin B.card) (m ![x, y, z])
          (@HMul.hMul (Fin B.card) (Fin B.card) (Fin B.card)
            (@instHMul _ grp.toMul)
            (@HMul.hMul (Fin B.card) (Fin B.card) (Fin B.card)
              (@instHMul _ grp.toMul) x (@Inv.inv _ grp.toInv y)) z)

/-- **Lemma 9 (with non-empty relation guard)**: A non-empty relation $R \subseteq G^k$ is
preserved by $m(x, y, z) = x y^{-1} z$ iff $R = g H$ is a left coset of some subgroup
$H \le G^k$. -/
theorem lemma9_coset_iff {G : Type*} [Group G] {k : ℕ} {R : Set (Fin k → G)} (hR : R.Nonempty) :
    Cslib.Logic.IsPolymorphism (fun a : Fin 3 → G => a 0 * (a 1)⁻¹ * a 2) R ↔
      ∃ (g : Fin k → G) (H : Subgroup (Fin k → G)), R = {x | ∃ h ∈ H, x = g * h} := by
  constructor
  · intro hm
    obtain ⟨y, hy⟩ := hR
    let Hcarrier : Set (Fin k → G) := {h | y * h ∈ R}
    have hmul : ∀ {a b : Fin k → G}, a ∈ Hcarrier → b ∈ Hcarrier → a * b ∈ Hcarrier := by
      intro a b ha hb
      have hm1 := hm ![y * a, y, y * b] (fun j => by fin_cases j <;> assumption)
      have heq : (fun i => (y * a) i * (y i)⁻¹ * (y * b) i) = y * (a * b) := by
        ext i; simp [mul_assoc]
      change (fun i => (y * a) i * (y i)⁻¹ * (y * b) i) ∈ R at hm1
      rw [heq] at hm1
      exact hm1
    have hone : (1 : Fin k → G) ∈ Hcarrier := by
      simpa [Hcarrier] using hy
    have hinv : ∀ {a : Fin k → G}, a ∈ Hcarrier → a⁻¹ ∈ Hcarrier := by
      intro a ha
      have hm1 := hm ![y, y * a, y] (fun j => by fin_cases j <;> assumption)
      change (fun i => y i * ((y * a) i)⁻¹ * y i) ∈ R at hm1
      have heq : (fun i => y i * ((y * a) i)⁻¹ * y i) = y * a⁻¹ := by
        ext i; simp [mul_assoc]
      rw [heq] at hm1
      exact hm1
    refine ⟨y, { carrier := Hcarrier, mul_mem' := hmul, one_mem' := hone, inv_mem' := hinv }, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨y⁻¹ * x, ?_, by simp⟩
      change y * (y⁻¹ * x) ∈ R
      simpa using hx
    · rintro ⟨h, hh, rfl⟩
      exact hh
  · rintro ⟨g, H, rfl⟩ a ha
    choose h hh heq using ha
    have heq' (j : Fin 3) (i : Fin k) : a j i = g i * h j i := by
      rw [heq j]; rfl
    refine ⟨h 0 * (h 1)⁻¹ * h 2, H.mul_mem (H.mul_mem (hh 0) (H.inv_mem (hh 1))) (hh 2), ?_⟩
    ext i
    simp [heq', mul_assoc]

/-- Counterexample showing the literal omission of `R.Nonempty` in Lemma 9 fails:
the empty relation `∅ ⊆ (Fin 1 → Unit)` is preserved by `x * y⁻¹ * z` yet is not a coset `g H`. -/
theorem lemma9_empty_counterexample :
    Cslib.Logic.IsPolymorphism (fun a : Fin 3 → Unit => a 0 * (a 1)⁻¹ * a 2)
      (∅ : Set (Fin 1 → Unit)) ∧
    ¬ ∃ (g : Fin 1 → Unit) (H : Subgroup (Fin 1 → Unit)),
      (∅ : Set (Fin 1 → Unit)) = {x | ∃ h ∈ H, x = g * h} := by
  refine ⟨fun a ha => absurd (ha 0) (Set.notMem_empty _), ?_⟩
  rintro ⟨g, H, hEq⟩
  have hmem : g ∈ ({x | ∃ h ∈ H, x = g * h} : Set (Fin 1 → Unit)) := ⟨1, H.one_mem, by simp⟩
  rw [← hEq] at hmem
  exact Set.notMem_empty g hmem

/-- **Lemma 10 (with non-empty domain guard)**: On any non-empty type `A`, an operation
$m : A^3 \to A$ is coset-generating iff it is a heap operation. -/
theorem lemma10_cosetGenerating_iff_heap {A : Type*} [Nonempty A] (m : (Fin 3 → A) → A) :
    IsCosetGenerating m ↔ IsHeap m := by
  constructor
  · rintro ⟨grp, hm⟩
    let _ : Group A := grp
    refine ⟨fun x y => ⟨?_, ?_⟩, fun x y u v w => ?_⟩
    · rw [hm x x y]; simp
    · rw [hm y x x]; simp
    · rw [hm v y w, hm u x (v * y⁻¹ * w), hm u x v, hm (u * x⁻¹ * v) y w]
      simp [mul_assoc]
  · rintro ⟨hmalt, hassoc⟩
    obtain ⟨e⟩ := ‹Nonempty A›
    let mulA : A → A → A := fun x y => m ![x, e, y]
    let invA : A → A := fun x => m ![e, x, e]
    let grp : Group A :=
      { mul := mulA
        one := e
        inv := invA
        mul_assoc := fun a b c => (hassoc e e a b c).symm
        one_mul := fun a => (hmalt e a).1
        mul_one := fun a => (hmalt e a).2
        inv_mul_cancel := fun a => by
          change m ![m ![e, a, e], e, a] = e
          rw [← hassoc a e e e a, (hmalt e a).1, (hmalt a e).2] }
    refine ⟨grp, fun x y z => ?_⟩
    have hstep1 : m ![m ![e, y, e], e, z] = m ![e, y, z] := by
      rw [← hassoc y e e e z, (hmalt e z).1]
    have hstep2 : m ![x, e, m ![e, y, z]] = m ![x, y, z] := by
      rw [hassoc e y x e z, (hmalt e x).2]
    change m ![x, y, z] = mulA (mulA x (invA y)) z
    dsimp only [mulA, invA]
    rw [← hassoc e e x (m ![e, y, e]) z, hstep1, hstep2]

/-- Variant of Lemma 10 on abelian groups / abelian heaps. -/
theorem lemma_abelianCosetGenerating_iff_abelianHeap {A : Type*} [Nonempty A]
    (m : (Fin 3 → A) → A) :
    (∃ (grp : CommGroup A), ∀ x y z : A,
      @Eq A (m ![x, y, z]) (@HMul.hMul A A A (@instHMul A grp.toMul)
        (@HMul.hMul A A A (@instHMul A grp.toMul) x (@Inv.inv A grp.toInv y)) z)) ↔
      IsAbelianHeap m := by
  constructor
  · rintro ⟨grp, hm⟩
    let _ : CommGroup A := grp
    refine ⟨(lemma10_cosetGenerating_iff_heap m).1 ⟨grp.toGroup, hm⟩, fun x y z => ?_⟩
    rw [hm x y z, hm z y x, mul_assoc, mul_comm y⁻¹ z, ← mul_assoc, mul_comm x z,
      mul_right_comm]
  · rintro ⟨hh, hcomm⟩
    obtain ⟨grp, hm⟩ := (lemma10_cosetGenerating_iff_heap m).2 hh
    let _ : Group A := grp
    let e : A := 1
    have hmul (x y : A) : x * y = m ![x, e, y] := by
      rw [hm x e y]; simp [e]
    let cgrp : CommGroup A :=
      { grp with
        mul_comm := fun a b => by rw [hmul a b, hmul b a, hcomm a e b] }
    exact ⟨cgrp, hm⟩

/-- Counterexample showing the literal omission of `Nonempty` in Lemma 10 fails:
the empty structure `⟨0, []⟩` has a heap polymorphism yet admits no group structure. -/
theorem lemma10_empty_counterexample :
    (∃ m : (Fin 3 → Fin (RelStructure.mk 0 []).card) → Fin (RelStructure.mk 0 []).card,
      (RelStructure.mk 0 []).IsPoly m ∧ IsHeap m) ∧
    ¬ (RelStructure.mk 0 []).IsCosetStructure := by
  refine ⟨⟨fun a => (a 0).elim0, fun i => i.elim0, ⟨fun x => x.elim0, fun x => x.elim0⟩⟩, ?_⟩
  rintro ⟨_, _, grp, _⟩
  exact Fin.elim0 grp.one

/-- **Lemma 10 for non-empty structures**: For `0 < B.card`, `B` is a coset structure iff
`Pol(B) ⊨ Σ_heap`. -/
theorem RelStructure.isCosetStructure_iff_satisfies_sigmaHeap {B : RelStructure}
    (hB : 0 < B.card) :
    B.IsCosetStructure ↔ B.SatisfiesIds sigmaHeap := by
  have : Nonempty (Fin B.card) := Fin.pos_iff_nonempty.mp hB
  constructor
  · rintro ⟨m, hmB, hcos⟩
    exact (satisfies_sigmaHeap_iff B.polClone).2
      ⟨m, hmB, (lemma10_cosetGenerating_iff_heap m).1 hcos⟩
  · intro hsat
    obtain ⟨m, hmB, hheap⟩ := (satisfies_sigmaHeap_iff B.polClone).1 hsat
    exact ⟨m, hmB, (lemma10_cosetGenerating_iff_heap m).2 hheap⟩

/-- Abelian coset structure equivalence for `0 < B.card`:
`B.IsAbelianCosetStructure ↔ Pol(B) ⊨ Σ_abheap`. -/
theorem RelStructure.isAbelianCosetStructure_iff_satisfies_sigmaAbHeap {B : RelStructure}
    (hB : 0 < B.card) :
    B.IsAbelianCosetStructure ↔ B.SatisfiesIds sigmaAbHeap := by
  have : Nonempty (Fin B.card) := Fin.pos_iff_nonempty.mp hB
  constructor
  · rintro ⟨m, hmB, grp, hcos⟩
    exact (satisfies_sigmaAbHeap_iff B.polClone).2
      ⟨m, hmB, (lemma_abelianCosetGenerating_iff_abelianHeap m).1 ⟨grp, hcos⟩⟩
  · intro hsat
    obtain ⟨m, hmB, hab⟩ := (satisfies_sigmaAbHeap_iff B.polClone).1 hsat
    obtain ⟨grp, hcos⟩ := (lemma_abelianCosetGenerating_iff_abelianHeap m).2 hab
    exact ⟨m, hmB, grp, hcos⟩

/-! ### Proposition 12: Coset Structures Are Not Definable by Linear Identities -/

private theorem card_coset_relation_dvd {G : Type} (grp : Group G)
    {R : Set (Fin 1 → G)} (hR : R.Nonempty)
    (hm : Cslib.Logic.IsPolymorphism (fun a : Fin 3 → G =>
      @HMul.hMul G G G (@instHMul G grp.toMul)
        (@HMul.hMul G G G (@instHMul G grp.toMul) (a 0) (@Inv.inv G grp.toInv (a 1))) (a 2))
      R) :
    Nat.card R ∣ Nat.card G := by
  let _ : Group G := grp
  obtain ⟨g, H, hEq⟩ := (lemma9_coset_iff (G := G) hR).1 hm
  have hHcard : Nat.card R = Nat.card H := by
    let eH : H ≃ R :=
      { toFun := fun h => ⟨g * h.1, by rw [hEq]; exact ⟨h.1, h.2, rfl⟩⟩
        invFun := fun y =>
          have hy : y.1 ∈ {x | ∃ h ∈ H, x = g * h} := hEq ▸ y.2
          ⟨g⁻¹ * y.1, by obtain ⟨h, hh, heq⟩ := hy; rw [heq, inv_mul_cancel_left]; exact hh⟩
        left_inv := fun h => Subtype.ext (inv_mul_cancel_left g h.1)
        right_inv := fun y => Subtype.ext (mul_inv_cancel_left g y.1) }
    rw [Nat.card_congr eH]
  have hdvd : Nat.card H ∣ Nat.card (Fin 1 → G) := H.card_subgroup_dvd_card
  rwa [← hHcard, Nat.card_fun, Nat.card_fin, pow_one] at hdvd

/-- **Proposition 12**: For every set of linear $\sigma$-identities `S` with
$S \not\models x \approx y$, there exists a well-formed non-empty relational structure
$\mathfrak{B}$ such that $\text{Pol}(\mathfrak{B}) \models S$ yet $\mathfrak{B}$ has no
coset-generating polymorphism. -/
theorem prop12_coset_not_linear_definable {σ : FnSig} {S : IdSet σ}
    (hlin : S.IsLinear) (hn : ¬ EntailsEq S (.var 0, .var 1)) :
    ∃ B : RelStructure, B.WellFormed ∧ 0 < B.card ∧ B.SatisfiesIds S ∧ ¬ B.IsCosetStructure := by
  have hex : ∃ (D : Type) (_ : Fintype D) (C : Clone D),
      C.Satisfies S ∧ 2 ≤ Fintype.card D := by
    by_contra hno
    apply hn
    intro D _ C I hIC hI α
    have hlt : Fintype.card D < 2 := by
      by_contra hge
      exact hno ⟨D, inferInstance, C, ⟨I, hIC, hI⟩, by omega⟩
    have hsub : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _
  obtain ⟨D, instFintype, C, hC, hcardD⟩ := hex
  let n := Fintype.card D
  let eD := Fintype.equivFin D
  have hFin : (fullClone (Fin n)).Satisfies S := by
    obtain ⟨I, _, hIS⟩ := clone_satisfies_equiv eD hC
    exact ⟨I, fun _ => Set.mem_univ _, hIS⟩
  let unaryTuples : List (List ℕ) := (List.range n).map fun x => [x]
  let B : RelStructure := ⟨n + 1, [(1, unaryTuples)]⟩
  have hBwf : B.WellFormed := by
    intro p hp t ht
    simp only [B, List.mem_singleton] at hp
    subst hp
    simp only [unaryTuples, List.mem_map, List.mem_range] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    dsimp only [B]
    omega
  have hBpos : 0 < B.card := by simp [B]
  let eOpt : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun x => x.elim ⟨n, by omega⟩ Fin.castSucc
      invFun := fun i => if h : i.1 < n then some ⟨i.1, h⟩ else none
      left_inv := fun x => by cases x with
        | none => simp
        | some j => simp
      right_inv := fun i => by
        by_cases h : i.1 < n
        · simp [h]
        · have hi : i.1 = n := by omega
          simp [Fin.ext_iff, hi] }
  have hext := lemma2_extendClone hlin hn hFin
  obtain ⟨I, hIC, hIS⟩ := clone_satisfies_equiv eOpt hext
  have hrpos : 0 < B.rels.length := by simp [B]
  let idx0 : Fin B.rels.length := ⟨0, hrpos⟩
  have har0 : (B.rels[idx0]).1 = 1 := rfl
  let p0 : Fin (B.rels[idx0]).1 := ⟨0, by rw [har0]; exact Nat.one_pos⟩
  have hBsat : B.SatisfiesIds S := by
    refine ⟨I, fun f => ?_, hIS⟩
    intro i a ha
    have hi0 : i = idx0 := by
      have hi1 := i.isLt
      simp only [B, List.length_singleton] at hi1
      exact Fin.ext (by change i.1 = 0; omega)
    subst hi0
    have hmem (j : Fin (σ.arity f)) : ((a j) p0 : ℕ) < n := by
      have haj := ha j
      change [((a j p0 : Fin (n + 1)) : ℕ)] ∈ unaryTuples at haj
      simp only [unaryTuples, List.mem_map, List.mem_range, List.cons.injEq, and_true] at haj
      obtain ⟨x, hx, hx0⟩ := haj
      exact hx0 ▸ hx
    obtain ⟨f₀, hf₀C, hf₀⟩ := hIC f
    let c₀ : Fin (σ.arity f) → Fin n := fun j => ⟨(a j p0).1, hmem j⟩
    have ha_eq : (fun j => eOpt.symm (a j p0)) = some ∘ c₀ := by
      ext j
      simp [eOpt, c₀, hmem j]
    obtain ⟨g, _, hgeq⟩ := hf₀C
    have hcalc : eOpt (f₀ (fun j => eOpt.symm (a j p0))) = (g c₀).castSucc := by
      rw [ha_eq, hgeq c₀]
      rfl
    change (List.ofFn fun p =>
      ((I f (fun j => a j p) : Fin (n + 1)) : ℕ)) ∈ unaryTuples
    have heval_eq (p : Fin (B.rels[idx0]).1) : p = p0 := by
      have hp1 : p.1 < 1 := har0 ▸ p.isLt
      exact Fin.ext (by change p.1 = 0; omega)
    have hlist : (List.ofFn fun p => ((I f (fun j => a j p) : Fin (n + 1)) : ℕ)) =
        [(I f (fun j => a j p0) : ℕ)] := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.getElem_ofFn, List.length_singleton] at hk2 ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem_singleton]
      exact congrArg (fun q => (I f (fun j => a j q) : ℕ)) (heval_eq _)
    rw [hlist, hf₀]
    dsimp only
    rw [hcalc]
    simp only [unaryTuples, List.mem_map, List.mem_range, List.cons.injEq, and_true]
    exact ⟨(g c₀).1, (g c₀).isLt, rfl⟩
  refine ⟨B, hBwf, hBpos, hBsat, ?_⟩
  rintro ⟨m, hmB, grp, hcos⟩
  have hpoly : Cslib.Logic.IsPolymorphism (fun a : Fin 3 → Fin B.card =>
      @HMul.hMul _ _ _ (@instHMul _ grp.toMul)
        (@HMul.hMul _ _ _ (@instHMul _ grp.toMul) (a 0) (@Inv.inv _ grp.toInv (a 1))) (a 2))
      (B.relSet idx0) := by
    intro a ha
    have heq := hmB idx0 a ha
    have hfun : (fun i => @HMul.hMul _ _ _ (@instHMul _ grp.toMul)
        (@HMul.hMul _ _ _ (@instHMul _ grp.toMul) (a 0 i) (@Inv.inv _ grp.toInv (a 1 i)))
        (a 2 i)) = fun i => m (fun j => a j i) := by
      funext i
      rw [← hcos (a 0 i) (a 1 i) (a 2 i)]
      congr 1
      ext j
      fin_cases j <;> rfl
    rwa [hfun]
  have hneR : (B.relSet idx0).Nonempty := by
    refine ⟨fun _ => ⟨0, by dsimp only [B]; omega⟩, ?_⟩
    change [0] ∈ unaryTuples
    simp only [unaryTuples, List.mem_map, List.mem_range]
    exact ⟨0, by omega, rfl⟩
  have hRcard : Nat.card (B.relSet idx0) = n := by
    let eR : Fin n ≃ B.relSet idx0 :=
      { toFun := fun x => ⟨fun _ => ⟨x.1, by dsimp only [B]; omega⟩, by
          change [x.1] ∈ unaryTuples
          simp only [unaryTuples, List.mem_map, List.mem_range]
          exact ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨(y.1 p0).1, by
          have hy : [((y.1 p0 : Fin (n + 1)) : ℕ)] ∈ unaryTuples := y.2
          simp only [unaryTuples, List.mem_map, List.mem_range, List.cons.injEq, and_true] at hy
          obtain ⟨x, hx, hx0⟩ := hy
          exact hx0 ▸ hx⟩
        left_inv := fun x => Fin.ext rfl
        right_inv := fun y => Subtype.ext (funext fun p => by
          have hp1 : p.1 < 1 := har0 ▸ p.isLt
          have hp0 : p = p0 := Fin.ext (by change p.1 = 0; omega)
          rw [hp0]) }
    rw [← Nat.card_congr eR, Nat.card_fin]
  have hdvd : Nat.card (B.relSet idx0) ∣ Nat.card (Fin B.card) :=
    card_coset_relation_dvd grp hneR hpoly
  rw [hRcard, Nat.card_fin] at hdvd
  change n ∣ n + 1 at hdvd
  have h1 : n ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hdvd
  have hn1 : n ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
  omega

end Papers.lipics_icalp_2026_169
