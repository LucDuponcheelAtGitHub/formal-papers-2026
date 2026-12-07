module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Closure-Preserving
   Rate-Distortion for Reversible Logging", arXiv:2606.16592 (v2),
   https://arxiv.org/abs/2606.16592v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2606_16592.ClosureCore

import Mathlib.Tactic.Push

/-!
# Reversible Causal Nets: Discipline-Indexed Closures and Frontier Cores

This module formalizes the RCN background interface, discipline-indexed closures, and frontier
core results (`\label{sec:rcn-theory}`, together with the `(Summ)` summary-rule schema from
`\label{sec:rcn-nontrivial-gamma0}`) of Jianfeng Xu's preprint
*"Closure-Preserving Rate--Distortion for Reversible Logging"* (`arXiv:2606.16592v2`) in Lean with
standard Lean axioms (note that `\label{sec:rpes-instantiation}` states no formal theorem-level rPES
proofs in `v1`):

1. **RCN background interface**: `RcnNet P T B` encoding
   backward-to-forward pairing, preset/inhibitor arcs, sustained causation, and static concurrency;
   structural causality `rcnCauses` and conflict `rcnConflicts`; the 15-predicate ground signature
   `RcnAtom P T B` with `Fintype` and `LinearOrder` instances; static background `rcnBackground`
   and run log fact bases `rcnLogFactBase`.
2. **Ground Horn rule schemas and reversing disciplines**:
   rule families `r1Rules`, `r2Rules`, `cc1Rules`, `cc2Rules`, `cr1Rules`, `ic1Rules`, and
   `summRules`; reversing disciplines `RcnDiscipline` (`.causal`, `.cr`, `.inv`); induced rule
   systems `rcnRules`, background-conditioned closures `rcnClosure`, and rollback query sets
   `rcnQuerySet`.
3. **Frontier characterization**:
   the maximal frontier `rcnFrontier`, configuration acyclicity `IsCauseStarAcyclic`, the general
   downward-closure frontier-core theorem `frontier_core_of_downward`, specializations
   `frontier_core_causal` and `frontier_core_cr`, the 2-transition inverse-causal counterexample
   `exists_inverse_core_ne_frontier`, and a non-degenerate 3-transition fork net witness.

## Main declarations

- `Papers.arxiv_2606_16592.RcnNet`, `Papers.arxiv_2606_16592.rcnCauses`,
  `Papers.arxiv_2606_16592.rcnConflicts`
- `Papers.arxiv_2606_16592.RcnAtom`, `Papers.arxiv_2606_16592.rcnAtomEquiv`,
  `Papers.arxiv_2606_16592.instFintypeRcnAtom`, `Papers.arxiv_2606_16592.rcnAtomKey`,
  `Papers.arxiv_2606_16592.instLinearOrderRcnAtom`
- `Papers.arxiv_2606_16592.rcnBackground`, `Papers.arxiv_2606_16592.rcnLogFactBase`,
  `Papers.arxiv_2606_16592.notMem_in_rcnBackground`
- `Papers.arxiv_2606_16592.r1Rules`, `Papers.arxiv_2606_16592.r2Rules`,
  `Papers.arxiv_2606_16592.cc1Rules`, `Papers.arxiv_2606_16592.cc2Rules`,
  `Papers.arxiv_2606_16592.cr1Rules`, `Papers.arxiv_2606_16592.ic1Rules`,
  `Papers.arxiv_2606_16592.summRules`
- `Papers.arxiv_2606_16592.RcnDiscipline`, `Papers.arxiv_2606_16592.rcnRules`,
  `Papers.arxiv_2606_16592.rcnClosure`, `Papers.arxiv_2606_16592.rcnQuerySet`
- `Papers.arxiv_2606_16592.rcnFrontier`, `Papers.arxiv_2606_16592.rcnFrontierNet`,
  `Papers.arxiv_2606_16592.IsCauseStarAcyclic`,
  `Papers.arxiv_2606_16592.frontier_core_of_downward`,
  `Papers.arxiv_2606_16592.frontier_core_causal`,
  `Papers.arxiv_2606_16592.frontier_core_cr`,
  `Papers.arxiv_2606_16592.exists_inverse_core_ne_frontier`,
  `Papers.arxiv_2606_16592.forkNetFin3_frontier_core_witness`

## Source correspondence

Corresponds to `main.tex`, Sections `\label{sec:rcn-theory}` and
`\label{sec:rcn-nontrivial-gamma0}` (`arXiv:2606.16592v2`):

- `\label{sec:rcn-background-interface}`: `RcnNet`, `rcnCauses`, `rcnConflicts`, `RcnAtom`,
  `rcnBackground`, `rcnLogFactBase`
- `\label{sec:rcn-common-rules}`: `r1Rules`, `r2Rules`
- `\label{sec:rcn-causal-closure}`: `cc1Rules`, `cc2Rules`, `RcnDiscipline.causal`, `rcnRules`,
  `rcnClosure`, `rcnQuerySet`
- `\label{sec:rcn-cause-respecting-closure}`: `cr1Rules`, `RcnDiscipline.cr`
- `\label{sec:rcn-inverse-causal-closure}`: `ic1Rules`, `RcnDiscipline.inv`
- `\label{sec:rcn-nontrivial-gamma0}`: `summRules`
- `\label{sec:rcn-frontier-core}`, `\label{assm:rcn-acyclic}`: `rcnFrontier`, `rcnFrontierNet`,
  `IsCauseStarAcyclic`
- `\label{prop:frontier-core-downward}`: `frontier_core_of_downward`
- `\label{cor:frontier-core-causal}`: `frontier_core_causal`
- `\label{cor:frontier-core-cr}`: `frontier_core_cr`
- `\label{prop:inverse-core-not-frontier}`: `exists_inverse_core_ne_frontier`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16592

/-! ### 1. Reversible Causal Nets and Structural Relations -/

/-- A reversible causal net over place identifiers `P`, forward transition identifiers `T`, and
backward transition identifiers `B`, carrying pairing, presets, inhibitor sets, sustained
causation, and static concurrency background relations. -/
@[ext]
structure RcnNet (P T B : Type*) where
  /-- Pairing map sending each backward transition to its forward counterpart. -/
  pair : B → T
  /-- Preset of places consumed by a forward transition. -/
  pre : T → Finset P
  /-- Inhibitor places guarding a forward transition. -/
  inhib : T → Finset P
  /-- Precomputed sustained-causation successors for cause-respecting reversal. -/
  sust : T → Finset T := fun _ ↦ ∅
  /-- Precomputed static concurrency successors for admissible pair summaries. -/
  conc : T → Finset T := fun _ ↦ ∅

/-- Structural forward causality induced by inhibitor arcs: `t` causes `t'` iff their preset and
inhibitor sets intersect. -/
def rcnCauses {P T B : Type*} (net : RcnNet P T B) (t t' : T) : Prop :=
  ¬ Disjoint (net.pre t) (net.inhib t')

/-- Definitional unfolding of `rcnCauses`. -/
theorem rcnCauses_def {P T B : Type*} (net : RcnNet P T B) (t t' : T) :
    rcnCauses net t t' = ¬ Disjoint (net.pre t) (net.inhib t') :=
  rfl

/-- Elementwise witness characterization of `rcnCauses`. -/
@[simp, grind =]
theorem rcnCauses_iff {P T B : Type*} {net : RcnNet P T B} {t t' : T} :
    rcnCauses net t t' ↔ ∃ p ∈ net.pre t, p ∈ net.inhib t' := by
  rw [rcnCauses_def, Finset.not_disjoint_iff]

/-- Structural forward conflict induced by shared presets: `t` and `t'` conflict iff their
presets intersect. -/
def rcnConflicts {P T B : Type*} (net : RcnNet P T B) (t t' : T) : Prop :=
  ¬ Disjoint (net.pre t) (net.pre t')

/-- Definitional unfolding of `rcnConflicts`. -/
theorem rcnConflicts_def {P T B : Type*} (net : RcnNet P T B) (t t' : T) :
    rcnConflicts net t t' = ¬ Disjoint (net.pre t) (net.pre t') :=
  rfl

/-- Elementwise witness characterization of `rcnConflicts`. -/
@[simp, grind =]
theorem rcnConflicts_iff {P T B : Type*} {net : RcnNet P T B} {t t' : T} :
    rcnConflicts net t t' ↔ ∃ p ∈ net.pre t, p ∈ net.pre t' := by
  rw [rcnConflicts_def, Finset.not_disjoint_iff]

/-! ### 2. RCN Ground-Atom Signature, Background, and Log Fact Bases -/

/-- Ground predicates for RCN structure, run presence, discipline-specific rollback evidence, and
admissible concurrency summaries. -/
inductive RcnAtom (P T B : Type*)
  /-- `Pre(p, t)`: place `p` belongs to the preset of forward transition `t`. -/
  | pre (p : P) (t : T)
  /-- `Inhib(p, t)`: place `p` belongs to the inhibitor set of forward transition `t`. -/
  | inhib (p : P) (t : T)
  /-- `Pair(b, t)`: backward transition `b` pairs with forward transition `t`. -/
  | pair (b : B) (t : T)
  /-- `In(t)`: forward transition `t` is present in the logged configuration. -/
  | in_ (t : T)
  /-- `Cause(t, t')`: direct inhibitor-induced forward causality from `t` to `t'`. -/
  | cause (t t' : T)
  /-- `CauseStar(t, t')`: transitive closure of inhibitor-induced forward causality. -/
  | causeStar (t t' : T)
  /-- `Conf(t, t')`: structural shared-preset conflict between distinct `t` and `t'`. -/
  | conf (t t' : T)
  /-- `NonMax(t)`: present transition `t` has a present strict causal successor. -/
  | nonMax (t : T)
  /-- `Blocked(b)`: backward transition `b` is blocked from undoing. -/
  | blocked (b : B)
  /-- `MustUndoBefore(b₁, b₂)`: `b₁` must be undone before `b₂`. -/
  | mustUndoBefore (b₁ b₂ : B)
  /-- `Sust(t, u)`: static sustained-causation relation between `t` and `u`. -/
  | sust (t u : T)
  /-- `NonMaxSust(t)`: present transition `t` has a present sustained-causation successor. -/
  | nonMaxSust (t : T)
  /-- `CausePresent(u, t)`: cause `u` of `t` is currently present (inverse-causal blocker). -/
  | causePresent (u t : T)
  /-- `Conc(t, u)`: static concurrency relation between `t` and `u`. -/
  | conc (t u : T)
  /-- `Summ(t, u)`: admissible summary atom witnessing concurrent presence of `t` and `u`. -/
  | summ (t u : T)
  deriving DecidableEq, Repr

/-- Canonical equivalence decomposing `RcnAtom P T B` into sums and products of `P`, `T`, `B`. -/
def rcnAtomEquiv (P T B : Type*) :
    RcnAtom P T B ≃
      (((P × T) ⊕ (P × T)) ⊕ ((B × T) ⊕ (B × B))) ⊕
        ((T ⊕ T ⊕ T ⊕ B) ⊕
          ((T × T) ⊕ (T × T) ⊕ (T × T) ⊕ (T × T) ⊕ (T × T) ⊕ (T × T) ⊕ (T × T))) where
  toFun
    | .pre p t => Sum.inl (Sum.inl (Sum.inl (p, t)))
    | .inhib p t => Sum.inl (Sum.inl (Sum.inr (p, t)))
    | .pair b t => Sum.inl (Sum.inr (Sum.inl (b, t)))
    | .mustUndoBefore b₁ b₂ => Sum.inl (Sum.inr (Sum.inr (b₁, b₂)))
    | .in_ t => Sum.inr (Sum.inl (Sum.inl t))
    | .nonMax t => Sum.inr (Sum.inl (Sum.inr (Sum.inl t)))
    | .nonMaxSust t => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl t))))
    | .blocked b => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr b))))
    | .cause t t' => Sum.inr (Sum.inr (Sum.inl (t, t')))
    | .causeStar t t' => Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, t'))))
    | .conf t t' => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, t')))))
    | .sust t u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, u))))))
    | .causePresent u t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, t)))))))
    | .conc t u =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, u))))))))
    | .summ t u =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, u))))))))
  invFun
    | Sum.inl (Sum.inl (Sum.inl (p, t))) => .pre p t
    | Sum.inl (Sum.inl (Sum.inr (p, t))) => .inhib p t
    | Sum.inl (Sum.inr (Sum.inl (b, t))) => .pair b t
    | Sum.inl (Sum.inr (Sum.inr (b₁, b₂))) => .mustUndoBefore b₁ b₂
    | Sum.inr (Sum.inl (Sum.inl t)) => .in_ t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl t))) => .nonMax t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl t)))) => .nonMaxSust t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr b)))) => .blocked b
    | Sum.inr (Sum.inr (Sum.inl (t, t'))) => .cause t t'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, t')))) => .causeStar t t'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, t'))))) => .conf t t'
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, u)))))) => .sust t u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, t))))))) =>
        .causePresent u t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, u)))))))) =>
        .conc t u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, u)))))))) =>
        .summ t u
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with ((⟨p, t⟩ | ⟨p, t⟩) | (⟨b, t⟩ | ⟨b₁, b₂⟩)) |
      ((t | t | t | b) | (⟨t, t'⟩ | ⟨t, t'⟩ | ⟨t, t'⟩ | ⟨t, u⟩ | ⟨u, t⟩ | ⟨t, u⟩ | ⟨t, u⟩)) <;> rfl

/-- Finite enumeration of `RcnAtom P T B` induced via `rcnAtomEquiv`. -/
instance instFintypeRcnAtom (P T B : Type*) [Fintype P] [Fintype T] [Fintype B] :
    Fintype (RcnAtom P T B) :=
  Fintype.ofEquiv _ (rcnAtomEquiv P T B).symm

/-- Lexicographic key embedding `RcnAtom P T B` into `Fin 15 ×ₗ (P ⊕ₗ T ⊕ₗ B) ×ₗ (P ⊕ₗ T ⊕ₗ B)`. -/
def rcnAtomKey (P T B : Type*) : RcnAtom P T B → Fin 15 ×ₗ (P ⊕ₗ T ⊕ₗ B) ×ₗ (P ⊕ₗ T ⊕ₗ B)
  | .pre p t => toLex (0, toLex (toLex (Sum.inl p), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .inhib p t => toLex (1, toLex (toLex (Sum.inl p), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .pair b t =>
      toLex (2, toLex (toLex (Sum.inr (toLex (Sum.inr b))), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .in_ t =>
      toLex (3, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .cause t t' =>
      toLex (4, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t')))))
  | .causeStar t t' =>
      toLex (5, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t')))))
  | .conf t t' =>
      toLex (6, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t')))))
  | .nonMax t =>
      toLex (7, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .blocked b =>
      toLex (8, toLex (toLex (Sum.inr (toLex (Sum.inr b))), toLex (Sum.inr (toLex (Sum.inr b)))))
  | .mustUndoBefore b₁ b₂ =>
      toLex (9, toLex (toLex (Sum.inr (toLex (Sum.inr b₁))), toLex (Sum.inr (toLex (Sum.inr b₂)))))
  | .sust t u =>
      toLex (10, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl u)))))
  | .nonMaxSust t =>
      toLex (11, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .causePresent u t =>
      toLex (12, toLex (toLex (Sum.inr (toLex (Sum.inl u))), toLex (Sum.inr (toLex (Sum.inl t)))))
  | .conc t u =>
      toLex (13, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl u)))))
  | .summ t u =>
      toLex (14, toLex (toLex (Sum.inr (toLex (Sum.inl t))), toLex (Sum.inr (toLex (Sum.inl u)))))

/-- Injectivity of `rcnAtomKey`. -/
theorem rcnAtomKey_injective (P T B : Type*) : Function.Injective (rcnAtomKey P T B) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [rcnAtomKey, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.reduceEq, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, false_and, true_and, and_self] at h
  all_goals rcases h with ⟨rfl, rfl⟩; rfl

/-- Computable linear order on `RcnAtom P T B` induced from `[LinearOrder P]`, `[LinearOrder T]`,
and `[LinearOrder B]` via `rcnAtomKey`, reusing the derived `DecidableEq` instance. -/
instance instLinearOrderRcnAtom (P T B : Type*)
    [LinearOrder P] [LinearOrder T] [LinearOrder B] :
    LinearOrder (RcnAtom P T B) :=
  let _ : LE (RcnAtom P T B) := ⟨fun a b ↦ rcnAtomKey P T B a ≤ rcnAtomKey P T B b⟩
  let _ : LT (RcnAtom P T B) := ⟨fun a b ↦ rcnAtomKey P T B a < rcnAtomKey P T B b⟩
  let _ : Max (RcnAtom P T B) :=
    ⟨fun a b ↦ if rcnAtomKey P T B a ≤ rcnAtomKey P T B b then b else a⟩
  let _ : Min (RcnAtom P T B) :=
    ⟨fun a b ↦ if rcnAtomKey P T B a ≤ rcnAtomKey P T B b then a else b⟩
  let _ : Ord (RcnAtom P T B) :=
    ⟨fun a b ↦ compare (rcnAtomKey P T B a) (rcnAtomKey P T B b)⟩
  let _ : DecidableLE (RcnAtom P T B) :=
    fun a b ↦ inferInstanceAs (Decidable (rcnAtomKey P T B a ≤ rcnAtomKey P T B b))
  let _ : DecidableLT (RcnAtom P T B) :=
    fun a b ↦ inferInstanceAs (Decidable (rcnAtomKey P T B a < rcnAtomKey P T B b))
  Function.Injective.linearOrder (rcnAtomKey P T B) (rcnAtomKey_injective P T B) Iff.rfl Iff.rfl
    (fun _ _ ↦ (apply_ite (rcnAtomKey P T B) _ _ _).trans (min_def _ _).symm)
    (fun _ _ ↦ (apply_ite (rcnAtomKey P T B) _ _ _).trans (max_def _ _).symm)
    (fun _ _ ↦ rfl)

section BackgroundAndLog

variable {P T B : Type*}

/-- Static background theory `B_rcn` generated by an `RcnNet P T B`: ground `Pre`, `Inhib`,
`Pair`, `Sust`, and `Conc` facts. -/
def rcnBackground [Fintype T] [Fintype B] [DecidableEq P] [DecidableEq T] [DecidableEq B]
    (net : RcnNet P T B) : Finset (RcnAtom P T B) :=
  (Finset.univ.biUnion fun t : T ↦ (net.pre t).image fun p ↦ RcnAtom.pre p t) ∪
    (Finset.univ.biUnion fun t : T ↦ (net.inhib t).image fun p ↦ RcnAtom.inhib p t) ∪
    (Finset.univ.image fun b : B ↦ RcnAtom.pair b (net.pair b)) ∪
    (Finset.univ.biUnion fun t : T ↦ (net.sust t).image fun u ↦ RcnAtom.sust t u) ∪
    (Finset.univ.biUnion fun t : T ↦ (net.conc t).image fun u ↦ RcnAtom.conc t u)

/-- Definitional unfolding of `rcnBackground`. -/
theorem rcnBackground_def [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] (net : RcnNet P T B) :
    rcnBackground net =
      (Finset.univ.biUnion fun t : T ↦ (net.pre t).image fun p ↦ RcnAtom.pre p t) ∪
        (Finset.univ.biUnion fun t : T ↦ (net.inhib t).image fun p ↦ RcnAtom.inhib p t) ∪
        (Finset.univ.image fun b : B ↦ RcnAtom.pair b (net.pair b)) ∪
        (Finset.univ.biUnion fun t : T ↦ (net.sust t).image fun u ↦ RcnAtom.sust t u) ∪
        (Finset.univ.biUnion fun t : T ↦ (net.conc t).image fun u ↦ RcnAtom.conc t u) :=
  rfl

/-- Membership characterization for `rcnBackground net`. -/
@[simp, grind =]
theorem mem_rcnBackground_iff [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {net : RcnNet P T B} {a : RcnAtom P T B} :
    a ∈ rcnBackground net ↔
      (∃ p t, a = RcnAtom.pre p t ∧ p ∈ net.pre t) ∨
      (∃ p t, a = RcnAtom.inhib p t ∧ p ∈ net.inhib t) ∨
      (∃ b, a = RcnAtom.pair b (net.pair b)) ∨
      (∃ t u, a = RcnAtom.sust t u ∧ u ∈ net.sust t) ∨
      (∃ t u, a = RcnAtom.conc t u ∧ u ∈ net.conc t) := by
  simp only [rcnBackground_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((((⟨t, p, hp, rfl⟩ | ⟨t, p, hp, rfl⟩) | ⟨b, rfl⟩) | ⟨t, u, hu, rfl⟩) | ⟨t, u, hu, rfl⟩)
    · exact Or.inl ⟨p, t, rfl, hp⟩
    · exact Or.inr (Or.inl ⟨p, t, rfl, hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, u, rfl, hu⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, u, rfl, hu⟩)))
  · rintro (⟨p, t, rfl, hp⟩ | ⟨p, t, rfl, hp⟩ | ⟨b, rfl⟩ | ⟨t, u, rfl, hu⟩ | ⟨t, u, rfl, hu⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨t, p, hp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t, p, hp, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨b, rfl⟩))
    · exact Or.inl (Or.inr ⟨t, u, hu, rfl⟩)
    · exact Or.inr ⟨t, u, hu, rfl⟩

/-- No `In(t)` atom belongs to `rcnBackground net`. -/
theorem notMem_in_rcnBackground [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] (net : RcnNet P T B) (t : T) :
    RcnAtom.in_ t ∉ rcnBackground net := by
  simp

/-- Run-specific log fact base `S_O^{rcn}(X) = {In(t) | t ∈ X}` for a configuration `X`. -/
def rcnLogFactBase [DecidableEq P] [DecidableEq T] [DecidableEq B]
    (X : Finset T) : Finset (RcnAtom P T B) :=
  X.image RcnAtom.in_

/-- Definitional unfolding of `rcnLogFactBase`. -/
theorem rcnLogFactBase_def [DecidableEq P] [DecidableEq T] [DecidableEq B] (X : Finset T) :
    (rcnLogFactBase X : Finset (RcnAtom P T B)) = X.image RcnAtom.in_ :=
  rfl

/-- Membership characterization for `rcnLogFactBase X`. -/
@[simp, grind =]
theorem mem_rcnLogFactBase_iff [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {X : Finset T} {a : RcnAtom P T B} :
    a ∈ (rcnLogFactBase X : Finset (RcnAtom P T B)) ↔ ∃ t ∈ X, a = RcnAtom.in_ t := by
  simp [rcnLogFactBase_def, eq_comm]

/-- Membership of `RcnAtom.in_ t` in `rcnLogFactBase X` is equivalent to `t ∈ X`. -/
@[grind =]
theorem in_mem_rcnLogFactBase_iff [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {X : Finset T} {t : T} :
    RcnAtom.in_ t ∈ (rcnLogFactBase X : Finset (RcnAtom P T B)) ↔ t ∈ X := by
  simp [rcnLogFactBase_def]

end BackgroundAndLog

/-! ### 3. Ground Horn Rule Families and Reversing Disciplines -/

section RuleFamilies

/-- `(R1)` rules encoding inhibitor-induced forward causality `Cause` and its transitive closure
`CauseStar`. -/
def r1Rules (P T B : Type*) [Fintype P] [Fintype T]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  ((Finset.univ : Finset (P × T × T)).image fun x ↦
      ⟨{RcnAtom.pre x.1 x.2.1, RcnAtom.inhib x.1 x.2.2}, RcnAtom.cause x.2.1 x.2.2⟩) ∪
    ((Finset.univ : Finset (T × T)).image fun x ↦
      ⟨{RcnAtom.cause x.1 x.2}, RcnAtom.causeStar x.1 x.2⟩) ∪
    ((Finset.univ : Finset (T × T × T)).image fun x ↦
      ⟨{RcnAtom.causeStar x.1 x.2.1, RcnAtom.causeStar x.2.1 x.2.2},
        RcnAtom.causeStar x.1 x.2.2⟩)

/-- Membership characterization for `r1Rules`. -/
theorem mem_r1Rules_iff {P T B : Type*} [Fintype P] [Fintype T]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ r1Rules P T B ↔
      (∃ p t t', r = ⟨{RcnAtom.pre p t, RcnAtom.inhib p t'}, RcnAtom.cause t t'⟩) ∨
      (∃ t t', r = ⟨{RcnAtom.cause t t'}, RcnAtom.causeStar t t'⟩) ∨
      (∃ t u t', r =
        ⟨{RcnAtom.causeStar t u, RcnAtom.causeStar u t'}, RcnAtom.causeStar t t'⟩) := by
  simp only [r1Rules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨by rintro ((⟨p, t, t', rfl⟩ | ⟨t, t', rfl⟩) | ⟨t, u, t', rfl⟩) <;>
      first | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr (Or.inl ⟨_, _, rfl⟩) |
        exact Or.inr (Or.inr ⟨_, _, _, rfl⟩),
    by rintro (⟨p, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩) <;>
      first | exact Or.inl (Or.inl ⟨_, _, _, rfl⟩) | exact Or.inl (Or.inr ⟨_, _, rfl⟩) |
        exact Or.inr ⟨_, _, _, rfl⟩⟩

/-- `(R2)` rules encoding shared-preset structural conflict `Conf(t, t')` for `t ≠ t'`. -/
def r2Rules (P T B : Type*) [Fintype P] [Fintype T]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  ((Finset.univ : Finset (P × T × T)).filter fun x ↦ x.2.1 ≠ x.2.2).image fun x ↦
    ⟨{RcnAtom.pre x.1 x.2.1, RcnAtom.pre x.1 x.2.2}, RcnAtom.conf x.2.1 x.2.2⟩

/-- Membership characterization for `r2Rules`. -/
theorem mem_r2Rules_iff {P T B : Type*} [Fintype P] [Fintype T]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ r2Rules P T B ↔
      ∃ p t t', t ≠ t' ∧ r = ⟨{RcnAtom.pre p t, RcnAtom.pre p t'}, RcnAtom.conf t t'⟩ := by
  simp only [r2Rules, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨p, t, t', h, he⟩ ↦ ⟨p, t, t', h, he.symm⟩,
    fun ⟨p, t, t', h, he⟩ ↦ ⟨p, t, t', h, he.symm⟩⟩

/-- `(CC1)` rules encoding causal downward closure `In(t) ∧ CauseStar(u, t) ⇒ In(u)`. -/
def cc1Rules (P T B : Type*) [Fintype T] [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  (Finset.univ : Finset (T × T)).image fun x ↦
    ⟨{RcnAtom.in_ x.1, RcnAtom.causeStar x.2 x.1}, RcnAtom.in_ x.2⟩

/-- Membership characterization for `cc1Rules`. -/
theorem mem_cc1Rules_iff {P T B : Type*} [Fintype T]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ cc1Rules P T B ↔
      ∃ t u, r = ⟨{RcnAtom.in_ t, RcnAtom.causeStar u t}, RcnAtom.in_ u⟩ := by
  simp only [cc1Rules, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨t, u, h⟩ ↦ ⟨t, u, h.symm⟩, fun ⟨t, u, h⟩ ↦ ⟨t, u, h.symm⟩⟩

/-- `(CC2)` rules encoding causal non-maximality, rollback blockers, and undo ordering. -/
def cc2Rules (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  ((Finset.univ : Finset (T × T)).image fun x ↦
      ⟨{RcnAtom.in_ x.1, RcnAtom.causeStar x.1 x.2, RcnAtom.in_ x.2}, RcnAtom.nonMax x.1⟩) ∪
    ((Finset.univ : Finset (B × T)).image fun x ↦
      ⟨{RcnAtom.nonMax x.2, RcnAtom.pair x.1 x.2}, RcnAtom.blocked x.1⟩) ∪
    ((Finset.univ : Finset (T × T × B × B)).image fun x ↦
      ⟨{RcnAtom.in_ x.1, RcnAtom.in_ x.2.1, RcnAtom.pair x.2.2.1 x.1,
          RcnAtom.pair x.2.2.2 x.2.1, RcnAtom.causeStar x.1 x.2.1},
        RcnAtom.mustUndoBefore x.2.2.1 x.2.2.2⟩)

/-- Membership characterization for `cc2Rules`. -/
theorem mem_cc2Rules_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ cc2Rules P T B ↔
      (∃ t u, r = ⟨{RcnAtom.in_ t, RcnAtom.causeStar t u, RcnAtom.in_ u}, RcnAtom.nonMax t⟩) ∨
      (∃ b t, r = ⟨{RcnAtom.nonMax t, RcnAtom.pair b t}, RcnAtom.blocked b⟩) ∨
      (∃ t u b₁ b₂, r =
        ⟨{RcnAtom.in_ t, RcnAtom.in_ u, RcnAtom.pair b₁ t,
            RcnAtom.pair b₂ u, RcnAtom.causeStar t u},
          RcnAtom.mustUndoBefore b₁ b₂⟩) := by
  simp only [cc2Rules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (⟨t, u, h⟩ | ⟨b, t, h⟩) | ⟨t, u, b₁, b₂, h⟩
    exacts [Or.inl ⟨t, u, h.symm⟩, Or.inr (Or.inl ⟨b, t, h.symm⟩),
      Or.inr (Or.inr ⟨t, u, b₁, b₂, h.symm⟩)]
  · rcases h with ⟨t, u, h⟩ | ⟨b, t, h⟩ | ⟨t, u, b₁, b₂, h⟩
    exacts [Or.inl (Or.inl ⟨t, u, h.symm⟩), Or.inl (Or.inr ⟨b, t, h.symm⟩),
      Or.inr ⟨t, u, b₁, b₂, h.symm⟩]

/-- `(CR1)` rules encoding sustained-causation non-maximality and cause-respecting blockers. -/
def cr1Rules (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  ((Finset.univ : Finset (T × T)).image fun x ↦
      ⟨{RcnAtom.in_ x.1, RcnAtom.sust x.1 x.2, RcnAtom.in_ x.2}, RcnAtom.nonMaxSust x.1⟩) ∪
    ((Finset.univ : Finset (B × T)).image fun x ↦
      ⟨{RcnAtom.nonMaxSust x.2, RcnAtom.pair x.1 x.2}, RcnAtom.blocked x.1⟩)

/-- Membership characterization for `cr1Rules`. -/
theorem mem_cr1Rules_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ cr1Rules P T B ↔
      (∃ t u, r =
        ⟨{RcnAtom.in_ t, RcnAtom.sust t u, RcnAtom.in_ u}, RcnAtom.nonMaxSust t⟩) ∨
      (∃ b t, r = ⟨{RcnAtom.nonMaxSust t, RcnAtom.pair b t}, RcnAtom.blocked b⟩) := by
  simp only [cr1Rules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with ⟨t, u, h⟩ | ⟨b, t, h⟩ <;>
    first | exact Or.inl ⟨t, u, h.symm⟩ | exact Or.inr ⟨b, t, h.symm⟩

/-- `(IC1)` rules encoding inverse-causal blockers triggered by present causes. -/
def ic1Rules (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  ((Finset.univ : Finset (T × T)).image fun x ↦
      ⟨{RcnAtom.in_ x.1, RcnAtom.causeStar x.1 x.2}, RcnAtom.causePresent x.1 x.2⟩) ∪
    ((Finset.univ : Finset (T × T × B)).image fun x ↦
      ⟨{RcnAtom.causePresent x.1 x.2.1, RcnAtom.pair x.2.2 x.2.1},
        RcnAtom.blocked x.2.2⟩)

/-- Membership characterization for `ic1Rules`. -/
theorem mem_ic1Rules_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ ic1Rules P T B ↔
      (∃ u t, r = ⟨{RcnAtom.in_ u, RcnAtom.causeStar u t}, RcnAtom.causePresent u t⟩) ∨
      (∃ u t b, r = ⟨{RcnAtom.causePresent u t, RcnAtom.pair b t}, RcnAtom.blocked b⟩) := by
  simp only [ic1Rules, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with ⟨u, t, h⟩ | ⟨u, t, b, h⟩ <;>
    first | exact Or.inl ⟨u, t, h.symm⟩ | exact Or.inr ⟨u, t, b, h.symm⟩

/-- `(Summ)` summary-rule schema for ordered concurrent transition pairs `t < u`: introduces
`Summ(t, u)` from `In(t) ∧ In(u) ∧ Conc(t, u)` and projects back to `In(t)` and `In(u)`. -/
def summRules (P T B : Type*) [Fintype T] [DecidableEq P] [LinearOrder T] [DecidableEq B] :
    Finset (HornRule (RcnAtom P T B)) :=
  (((Finset.univ : Finset (T × T)).filter fun x ↦ x.1 < x.2).image fun x ↦
      ⟨{RcnAtom.in_ x.1, RcnAtom.in_ x.2, RcnAtom.conc x.1 x.2}, RcnAtom.summ x.1 x.2⟩) ∪
    (((Finset.univ : Finset (T × T)).filter fun x ↦ x.1 < x.2).image fun x ↦
      ⟨{RcnAtom.summ x.1 x.2}, RcnAtom.in_ x.1⟩) ∪
    (((Finset.univ : Finset (T × T)).filter fun x ↦ x.1 < x.2).image fun x ↦
      ⟨{RcnAtom.summ x.1 x.2}, RcnAtom.in_ x.2⟩)

/-- Membership characterization for `summRules`. -/
theorem mem_summRules_iff {P T B : Type*} [Fintype T]
    [DecidableEq P] [LinearOrder T] [DecidableEq B]
    {r : HornRule (RcnAtom P T B)} :
    r ∈ summRules P T B ↔
      (∃ t u, t < u ∧
        r = ⟨{RcnAtom.in_ t, RcnAtom.in_ u, RcnAtom.conc t u}, RcnAtom.summ t u⟩) ∨
      (∃ t u, t < u ∧ r = ⟨{RcnAtom.summ t u}, RcnAtom.in_ t⟩) ∨
      (∃ t u, t < u ∧ r = ⟨{RcnAtom.summ t u}, RcnAtom.in_ u⟩) := by
  simp only [summRules, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨by rintro ((⟨t, u, h, rfl⟩ | ⟨t, u, h, rfl⟩) | ⟨t, u, h, rfl⟩) <;>
      first | exact Or.inl ⟨_, _, h, rfl⟩ | exact Or.inr (Or.inl ⟨_, _, h, rfl⟩) |
        exact Or.inr (Or.inr ⟨_, _, h, rfl⟩),
    by rintro (⟨t, u, h, rfl⟩ | ⟨t, u, h, rfl⟩ | ⟨t, u, h, rfl⟩) <;>
      first | exact Or.inl (Or.inl ⟨_, _, h, rfl⟩) | exact Or.inl (Or.inr ⟨_, _, h, rfl⟩) |
        exact Or.inr ⟨_, _, h, rfl⟩⟩

end RuleFamilies

/-- Reversing disciplines for RCN semantic closures: causal-consistent (`causal`),
cause-respecting (`cr`), and inverse causal (`inv`). -/
inductive RcnDiscipline
  /-- Causal-consistent reversibility: `(R1)--(R2)` plus `(CC1)--(CC2)`. -/
  | causal
  /-- Cause-respecting reversibility: `(R1)--(R2)` plus `(CC1)` and `(CR1)`. -/
  | cr
  /-- Inverse-causal reversibility: `(R1)--(R2)` plus `(IC1)`. -/
  | inv
  deriving DecidableEq, Repr

section DisciplineOperators

variable (P T B : Type*) [Fintype P] [Fintype T] [Fintype B]
  [DecidableEq P] [DecidableEq T] [DecidableEq B]

/-- Discipline-indexed Horn proof system `PS_{rcn}^{disc}`. -/
def rcnRules : RcnDiscipline → Finset (HornRule (RcnAtom P T B))
  | .causal => r1Rules P T B ∪ r2Rules P T B ∪ cc1Rules P T B ∪ cc2Rules P T B
  | .cr => r1Rules P T B ∪ r2Rules P T B ∪ cc1Rules P T B ∪ cr1Rules P T B
  | .inv => r1Rules P T B ∪ r2Rules P T B ∪ ic1Rules P T B

/-- Definitional unfolding of `rcnRules` on `.causal`. -/
@[simp, grind =]
theorem rcnRules_causal :
    rcnRules P T B .causal =
      r1Rules P T B ∪ r2Rules P T B ∪ cc1Rules P T B ∪ cc2Rules P T B :=
  rfl

/-- Definitional unfolding of `rcnRules` on `.cr`. -/
@[simp, grind =]
theorem rcnRules_cr :
    rcnRules P T B .cr =
      r1Rules P T B ∪ r2Rules P T B ∪ cc1Rules P T B ∪ cr1Rules P T B :=
  rfl

/-- Definitional unfolding of `rcnRules` on `.inv`. -/
@[simp, grind =]
theorem rcnRules_inv :
    rcnRules P T B .inv = r1Rules P T B ∪ r2Rules P T B ∪ ic1Rules P T B :=
  rfl

/-- `(R1)` is contained in `rcnRules P T B disc` for every discipline `disc`. -/
theorem r1Rules_subset_rcnRules (disc : RcnDiscipline) :
    r1Rules P T B ⊆ rcnRules P T B disc := by
  cases disc <;> intro r hr <;> simp [rcnRules, hr]

/-- `(CC1)` is contained in `rcnRules P T B .causal`. -/
theorem cc1Rules_subset_rcnRules_causal :
    cc1Rules P T B ⊆ rcnRules P T B .causal := by
  intro r hr; simp [rcnRules, hr]

/-- `(CC1)` is contained in `rcnRules P T B .cr`. -/
theorem cc1Rules_subset_rcnRules_cr :
    cc1Rules P T B ⊆ rcnRules P T B .cr := by
  intro r hr; simp [rcnRules, hr]

variable {P T B}

/-- Discipline-indexed RCN semantic closure operator
`Cn_{rcn}^{disc}(S) = hornClosure (rcnRules P T B disc) (rcnBackground net ∪ S)`. -/
def rcnClosure (net : RcnNet P T B) (disc : RcnDiscipline) :
    ClosureOperator (Finset (RcnAtom P T B)) :=
  backgroundClosure (hornClosure (rcnRules P T B disc)) (rcnBackground net)

/-- Definitional unfolding of `rcnClosure`. -/
theorem rcnClosure_def (net : RcnNet P T B) (disc : RcnDiscipline) :
    rcnClosure net disc =
      backgroundClosure (hornClosure (rcnRules P T B disc)) (rcnBackground net) :=
  rfl

/-- Applying `rcnClosure net disc` evaluates to `hornClosure` over `rcnBackground net ∪ S`. -/
@[simp, grind =]
theorem rcnClosure_apply (net : RcnNet P T B) (disc : RcnDiscipline)
    (S : Finset (RcnAtom P T B)) :
    rcnClosure net disc S =
      hornClosure (rcnRules P T B disc) (rcnBackground net ∪ S) :=
  rfl

end DisciplineOperators

section QuerySet

/-- Discipline-indexed rollback query vocabulary `Q_{rb}^{disc}`. -/
def rcnQuerySet (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    RcnDiscipline → Finset (RcnAtom P T B)
  | .causal =>
      (Finset.univ.image RcnAtom.blocked) ∪
        (Finset.univ.image RcnAtom.nonMax) ∪
        ((Finset.univ : Finset (B × B)).image fun p ↦ RcnAtom.mustUndoBefore p.1 p.2)
  | .cr =>
      (Finset.univ.image RcnAtom.blocked) ∪ (Finset.univ.image RcnAtom.nonMaxSust)
  | .inv =>
      (Finset.univ.image RcnAtom.blocked) ∪
        ((Finset.univ : Finset (T × T)).image fun p ↦ RcnAtom.causePresent p.1 p.2)

/-- Definitional unfolding of `rcnQuerySet` for `.causal`. -/
theorem rcnQuerySet_causal_def (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    rcnQuerySet P T B .causal =
      (Finset.univ.image RcnAtom.blocked) ∪
        (Finset.univ.image RcnAtom.nonMax) ∪
        ((Finset.univ : Finset (B × B)).image fun p ↦ RcnAtom.mustUndoBefore p.1 p.2) :=
  rfl

/-- Definitional unfolding of `rcnQuerySet` for `.cr`. -/
theorem rcnQuerySet_cr_def (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    rcnQuerySet P T B .cr =
      (Finset.univ.image RcnAtom.blocked) ∪ (Finset.univ.image RcnAtom.nonMaxSust) :=
  rfl

/-- Definitional unfolding of `rcnQuerySet` for `.inv`. -/
theorem rcnQuerySet_inv_def (P T B : Type*) [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] :
    rcnQuerySet P T B .inv =
      (Finset.univ.image RcnAtom.blocked) ∪
        ((Finset.univ : Finset (T × T)).image fun p ↦ RcnAtom.causePresent p.1 p.2) :=
  rfl

/-- Membership characterization for `rcnQuerySet P T B .causal`. -/
@[simp, grind =]
theorem mem_rcnQuerySet_causal_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] {a : RcnAtom P T B} :
    a ∈ rcnQuerySet P T B .causal ↔
      (∃ b, a = RcnAtom.blocked b) ∨
      (∃ t, a = RcnAtom.nonMax t) ∨
      (∃ b₁ b₂, a = RcnAtom.mustUndoBefore b₁ b₂) := by
  simp only [rcnQuerySet_causal_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists, eq_comm]
  tauto

/-- Membership characterization for `rcnQuerySet P T B .cr`. -/
@[simp, grind =]
theorem mem_rcnQuerySet_cr_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] {a : RcnAtom P T B} :
    a ∈ rcnQuerySet P T B .cr ↔
      (∃ b, a = RcnAtom.blocked b) ∨ (∃ t, a = RcnAtom.nonMaxSust t) := by
  simp only [rcnQuerySet_cr_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, eq_comm]

/-- Membership characterization for `rcnQuerySet P T B .inv`. -/
@[simp, grind =]
theorem mem_rcnQuerySet_inv_iff {P T B : Type*} [Fintype T] [Fintype B]
    [DecidableEq P] [DecidableEq T] [DecidableEq B] {a : RcnAtom P T B} :
    a ∈ rcnQuerySet P T B .inv ↔
      (∃ b, a = RcnAtom.blocked b) ∨ (∃ u t, a = RcnAtom.causePresent u t) := by
  simp only [rcnQuerySet_inv_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists, eq_comm]

end QuerySet

/-! ### 4. Frontier Characterization and Core Structure by Discipline -/

section FrontierCore

variable {P T B : Type*} [Fintype P] [Fintype T] [Fintype B]
  [DecidableEq P] [DecidableEq T] [DecidableEq B]

/-- Maximal frontier `Fr(X)` of a configuration `X` with respect to `CauseStar` derived under
`rules` from background `B₀`. -/
def rcnFrontier (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T) : Finset T :=
  X.filter fun t ↦ ¬ ∃ u ∈ X, t ≠ u ∧ RcnAtom.causeStar t u ∈ hornClosure rules B₀

/-- Definitional unfolding of `rcnFrontier`. -/
theorem rcnFrontier_def (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T) :
    rcnFrontier rules B₀ X =
      X.filter fun t ↦ ¬ ∃ u ∈ X, t ≠ u ∧ RcnAtom.causeStar t u ∈ hornClosure rules B₀ :=
  rfl

/-- Membership characterization for `rcnFrontier`. -/
@[simp, grind =]
theorem mem_rcnFrontier_iff {rules : Finset (HornRule (RcnAtom P T B))}
    {B₀ : Finset (RcnAtom P T B)} {X : Finset T} {t : T} :
    t ∈ rcnFrontier rules B₀ X ↔
      t ∈ X ∧ ¬ ∃ u ∈ X, t ≠ u ∧ RcnAtom.causeStar t u ∈ hornClosure rules B₀ :=
  Finset.mem_filter

/-- Frontier of `X` specialized to an `RcnNet` and reversing discipline `disc`. -/
def rcnFrontierNet (net : RcnNet P T B) (disc : RcnDiscipline) (X : Finset T) : Finset T :=
  rcnFrontier (rcnRules P T B disc) (rcnBackground net) X

/-- Definitional unfolding of `rcnFrontierNet`. -/
theorem rcnFrontierNet_def (net : RcnNet P T B) (disc : RcnDiscipline) (X : Finset T) :
    rcnFrontierNet net disc X = rcnFrontier (rcnRules P T B disc) (rcnBackground net) X :=
  rfl

/-- `rcnFrontier rules B₀ X` is a subset of `X`. -/
theorem rcnFrontier_subset (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T) :
    rcnFrontier rules B₀ X ⊆ X :=
  Finset.filter_subset _ X

/-- Acyclicity of strict `CauseStar` reachability restricted to a configuration `X`. -/
def IsCauseStarAcyclic (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T) : Prop :=
  ∀ t ∈ X,
    ¬ Relation.TransGen
      (fun x y ↦ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ RcnAtom.causeStar x y ∈ hornClosure rules B₀) t t

/-- Definitional unfolding of `IsCauseStarAcyclic`. -/
theorem isCauseStarAcyclic_def (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T) :
    IsCauseStarAcyclic rules B₀ X =
      (∀ t ∈ X,
        ¬ Relation.TransGen
          (fun x y ↦ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ RcnAtom.causeStar x y ∈ hornClosure rules B₀) t t) :=
  rfl

private lemma finset_erase_decidableEq_congr {α : Type*} (d₁ d₂ : DecidableEq α)
    (S : Finset α) (a : α) :
    @Finset.erase α d₁ S a = @Finset.erase α d₂ S a := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma causeStar_trans_of_r1Rules {rules : Finset (HornRule (RcnAtom P T B))}
    {B₀ : Finset (RcnAtom P T B)} (hr1 : r1Rules P T B ⊆ rules)
    {x y z : T} (hxy : RcnAtom.causeStar x y ∈ hornClosure rules B₀)
    (hyz : RcnAtom.causeStar y z ∈ hornClosure rules B₀) :
    RcnAtom.causeStar x z ∈ hornClosure rules B₀ := by
  have hr : ⟨{RcnAtom.causeStar x y, RcnAtom.causeStar y z}, RcnAtom.causeStar x z⟩ ∈ rules :=
    hr1 (mem_r1Rules_iff.mpr (Or.inr (Or.inr ⟨x, y, z, rfl⟩)))
  have hclosed := (isClosed_hornClosure_iff rules _).mp ((hornClosure rules).isClosed_closure B₀)
  refine hclosed _ hr ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption

private lemma exists_frontier_reach_of_acyclic {rules : Finset (HornRule (RcnAtom P T B))}
    {B₀ : Finset (RcnAtom P T B)} {X : Finset T}
    (hr1 : r1Rules P T B ⊆ rules) (hacyc : IsCauseStarAcyclic rules B₀ X) :
    ∀ {t : T}, t ∈ X →
      ∃ f ∈ rcnFrontier rules B₀ X,
        t = f ∨ (t ≠ f ∧ RcnAtom.causeStar t f ∈ hornClosure rules B₀) := by
  classical
  let stepRel : T → T → Prop :=
    fun x y ↦ x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ RcnAtom.causeStar x y ∈ hornClosure rules B₀
  let succSet : T → Finset T := fun x ↦ X.filter fun z ↦ Relation.TransGen stepRel x z
  have hAux : ∀ n : ℕ, ∀ t ∈ X, (succSet t).card ≤ n →
      ∃ f ∈ rcnFrontier rules B₀ X,
        t = f ∨ (t ≠ f ∧ RcnAtom.causeStar t f ∈ hornClosure rules B₀) := by
    intro n
    induction n with
    | zero =>
      intro t ht hle
      by_cases hfront : t ∈ rcnFrontier rules B₀ X
      · exact ⟨t, hfront, Or.inl rfl⟩
      · exfalso
        rw [mem_rcnFrontier_iff] at hfront
        push Not at hfront
        obtain ⟨u, huX, htu, hcs⟩ := hfront ht
        have huMem : u ∈ succSet t := Finset.mem_filter.mpr
          ⟨huX, Relation.TransGen.single ⟨ht, huX, htu, hcs⟩⟩
        have hpos : 0 < (succSet t).card := Finset.card_pos.mpr ⟨u, huMem⟩
        omega
    | succ n ih =>
      intro t ht hle
      by_cases hfront : t ∈ rcnFrontier rules B₀ X
      · exact ⟨t, hfront, Or.inl rfl⟩
      · rw [mem_rcnFrontier_iff] at hfront
        push Not at hfront
        obtain ⟨u, huX, htu, hcs⟩ := hfront ht
        have hStep : stepRel t u := ⟨ht, huX, htu, hcs⟩
        have hss : succSet u ⊂ succSet t := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzX, huz⟩
            exact Finset.mem_filter.mpr ⟨hzX, Relation.TransGen.head hStep huz⟩
          · intro heq
            have huMemT : u ∈ succSet t :=
              Finset.mem_filter.mpr ⟨huX, Relation.TransGen.single hStep⟩
            rw [← heq] at huMemT
            exact hacyc u huX (Finset.mem_filter.mp huMemT).2
        have hlt : (succSet u).card < (succSet t).card := Finset.card_lt_card hss
        obtain ⟨f, hfFront, hfRel⟩ := ih u huX (by omega)
        refine ⟨f, hfFront, Or.inr ?_⟩
        rcases hfRel with rfl | ⟨huf, hcsuf⟩
        · exact ⟨htu, hcs⟩
        · have hcsTf := causeStar_trans_of_r1Rules hr1 hcs hcsuf
          refine ⟨fun htf ↦ ?_, hcsTf⟩
          subst htf
          have hfX : t ∈ X := rcnFrontier_subset rules B₀ X hfFront
          have hBack : stepRel u t := ⟨huX, hfX, huf, hcsuf⟩
          exact hacyc t ht (Relation.TransGen.tail (Relation.TransGen.single hStep) hBack)
  intro t ht
  exact hAux (succSet t).card t ht le_rfl

private lemma frontier_notMem_closure_erase {rules : Finset (HornRule (RcnAtom P T B))}
    {B₀ : Finset (RcnAtom P T B)} {X : Finset T}
    (hr1 : r1Rules P T B ⊆ rules)
    (hNoIn : ∀ r ∈ rules \ cc1Rules P T B, ∀ t, r.conclusion ≠ RcnAtom.in_ t)
    (hNoR1Head : ∀ r ∈ rules \ r1Rules P T B,
      (∀ p t, r.conclusion ≠ RcnAtom.pre p t) ∧
      (∀ p t, r.conclusion ≠ RcnAtom.inhib p t) ∧
      (∀ t t', r.conclusion ≠ RcnAtom.cause t t') ∧
      (∀ t t', r.conclusion ≠ RcnAtom.causeStar t t'))
    (hNotIn : ∀ t, RcnAtom.in_ t ∉ B₀)
    {f : T} (hf : f ∈ rcnFrontier rules B₀ X) :
    RcnAtom.in_ f ∉
      (backgroundClosure (hornClosure rules) B₀) ((rcnLogFactBase X).erase (RcnAtom.in_ f)) := by
  let I : Set (RcnAtom P T B) := {a |
    match a with
    | .pre _ _ => a ∈ hornClosure rules B₀
    | .inhib _ _ => a ∈ hornClosure rules B₀
    | .cause _ _ => a ∈ hornClosure rules B₀
    | .causeStar _ _ => a ∈ hornClosure rules B₀
    | .in_ u => ∃ g ∈ X, g ≠ f ∧ (u = g ∨ RcnAtom.causeStar u g ∈ hornClosure rules B₀)
    | _ => True}
  have hBase : ((B₀ ∪ (rcnLogFactBase X).erase (RcnAtom.in_ f) : Finset (RcnAtom P T B)) :
      Set (RcnAtom P T B)) ⊆ I := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_union] at ha
    rcases ha with haB | haS
    · have haCl : a ∈ hornClosure rules B₀ := (hornClosure rules).le_closure B₀ haB
      cases a with
      | pre _ _ => exact haCl
      | inhib _ _ => exact haCl
      | cause _ _ => exact haCl
      | causeStar _ _ => exact haCl
      | in_ t => exact absurd haB (hNotIn t)
      | _ => trivial
    · rcases Finset.mem_erase.mp haS with ⟨hne, hmem⟩
      rcases mem_rcnLogFactBase_iff.mp hmem with ⟨g, hgX, rfl⟩
      have hgf : g ≠ f := fun heq ↦ hne (congrArg RcnAtom.in_ heq)
      exact ⟨g, hgX, hgf, Or.inl rfl⟩
  have hRules : ∀ r ∈ (rules : Set (HornRule (RcnAtom P T B))), r.SatisfiedBy I := by
    intro r hr hprem
    rw [Finset.mem_coe] at hr
    have hR1Prem : r ∈ r1Rules P T B → r.conclusion ∈ I := by
      intro hr1Mem
      have hclosed :=
        (isClosed_hornClosure_iff rules _).mp ((hornClosure rules).isClosed_closure B₀)
      have hsub : r.premises ⊆ hornClosure rules B₀ := by
        intro p hp
        have hpI : p ∈ I := hprem (Finset.mem_coe.mpr hp)
        rcases mem_r1Rules_iff.mp hr1Mem with
          ⟨p₀, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact hpI
        · simp only [Finset.mem_singleton] at hp
          subst hp; exact hpI
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> exact hpI
      have hconclCl : r.conclusion ∈ hornClosure rules B₀ := hclosed r hr hsub
      rcases mem_r1Rules_iff.mp hr1Mem with
        ⟨p₀, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩ <;> exact hconclCl
    cases hc : r.conclusion with
    | pre p t =>
      by_contra hnot
      exact (hNoR1Head r (Finset.mem_sdiff.mpr ⟨hr, fun h ↦ hnot (hc ▸ hR1Prem h)⟩)).1 p t hc
    | inhib p t =>
      by_contra hnot
      exact (hNoR1Head r (Finset.mem_sdiff.mpr ⟨hr, fun h ↦ hnot (hc ▸ hR1Prem h)⟩)).2.1 p t hc
    | cause t t' =>
      by_contra hnot
      exact (hNoR1Head r (Finset.mem_sdiff.mpr ⟨hr, fun h ↦ hnot (hc ▸ hR1Prem h)⟩)).2.2.1 t t' hc
    | causeStar t t' =>
      by_contra hnot
      exact (hNoR1Head r (Finset.mem_sdiff.mpr ⟨hr, fun h ↦ hnot (hc ▸ hR1Prem h)⟩)).2.2.2 t t' hc
    | in_ u =>
      have hrCC1 : r ∈ cc1Rules P T B := by
        by_contra hnot
        exact hNoIn r (Finset.mem_sdiff.mpr ⟨hr, hnot⟩) u hc
      rcases mem_cc1Rules_iff.mp hrCC1 with ⟨t, v, hrEq⟩
      have hvu : v = u := by
        have := congrArg HornRule.conclusion hrEq
        simpa [hc] using this.symm
      subst hvu
      have htI : RcnAtom.in_ t ∈ I := hprem (by simp [hrEq])
      have hcsI : RcnAtom.causeStar v t ∈ I := hprem (by simp [hrEq])
      rcases htI with ⟨g, hgX, hgf, heq | htg⟩
      · exact ⟨g, hgX, hgf, Or.inr (heq ▸ hcsI)⟩
      · exact ⟨g, hgX, hgf, Or.inr (causeStar_trans_of_r1Rules hr1 hcsI htg)⟩
    | pair _ _ => exact trivial
    | conf _ _ => exact trivial
    | nonMax _ => exact trivial
    | blocked _ => exact trivial
    | mustUndoBefore _ _ => exact trivial
    | sust _ _ => exact trivial
    | nonMaxSust _ => exact trivial
    | causePresent _ _ => exact trivial
    | conc _ _ => exact trivial
    | summ _ _ => exact trivial
  intro hmem
  rw [backgroundClosure_apply, mem_hornClosure_iff_hornDerivable,
    hornDerivable_iff_forall_satisfiedBy] at hmem
  have hfI : RcnAtom.in_ f ∈ I := hmem I hBase hRules
  rcases hfI with ⟨g, hgX, hgf, heq | hfg⟩
  · exact hgf heq.symm
  · exact (mem_rcnFrontier_iff.mp hf).2 ⟨g, hgX, hgf.symm, hfg⟩

/-- **Frontier core for downward-closed presence**: assuming acyclicity of `CauseStar` on `X`,
presence of `(R1)` and `(CC1)`, no other rules deriving `In(·)` or `(R1)` predicates, and no
`In(·)` atoms in `B₀`, the deletion-scan core of `rcnLogFactBase X` equals `rcnLogFactBase` of
the frontier `rcnFrontier rules B₀ X` for any linear scan order on `RcnAtom P T B`. -/
theorem frontier_core_of_downward [hOrd : LinearOrder (RcnAtom P T B)]
    (rules : Finset (HornRule (RcnAtom P T B)))
    (B₀ : Finset (RcnAtom P T B)) (X : Finset T)
    (hr1 : r1Rules P T B ⊆ rules)
    (hcc1 : cc1Rules P T B ⊆ rules)
    (hNoIn : ∀ r ∈ rules \ cc1Rules P T B, ∀ t, r.conclusion ≠ RcnAtom.in_ t)
    (hNoR1Head : ∀ r ∈ rules \ r1Rules P T B,
      (∀ p t, r.conclusion ≠ RcnAtom.pre p t) ∧
      (∀ p t, r.conclusion ≠ RcnAtom.inhib p t) ∧
      (∀ t t', r.conclusion ≠ RcnAtom.cause t t') ∧
      (∀ t t', r.conclusion ≠ RcnAtom.causeStar t t'))
    (hNotIn : ∀ t, RcnAtom.in_ t ∉ B₀)
    (hacyc : IsCauseStarAcyclic rules B₀ X) :
    semanticCore (backgroundClosure (hornClosure rules) B₀) (rcnLogFactBase X) =
      rcnLogFactBase (rcnFrontier rules B₀ X) := by
  let dAtom : DecidableEq (RcnAtom P T B) := @instDecidableEqRcnAtom P T B _ _ _
  let c := @backgroundClosure (RcnAtom P T B) dAtom
    (@hornClosure (RcnAtom P T B) _ dAtom rules) B₀
  let S₀ : Finset (RcnAtom P T B) := rcnLogFactBase X
  let F := rcnFrontier rules B₀ X
  let SF : Finset (RcnAtom P T B) := rcnLogFactBase F
  let K := semanticCore c S₀
  have hSF_sub_K : SF ⊆ K := by
    intro a ha
    rcases mem_rcnLogFactBase_iff.mp ha with ⟨f, hfF, rfl⟩
    have hfX : f ∈ X := rcnFrontier_subset rules B₀ X hfF
    have hnot : RcnAtom.in_ f ∉
        c (@Finset.erase (RcnAtom P T B) hOrd.toDecidableEq S₀ (RcnAtom.in_ f)) := by
      rw [finset_erase_decidableEq_congr hOrd.toDecidableEq dAtom S₀ (RcnAtom.in_ f)]
      exact frontier_notMem_closure_erase hr1 hNoIn hNoR1Head hNotIn hfF
    exact mem_semanticCore_of_notMem_closure_erase c (in_mem_rcnLogFactBase_iff.mpr hfX) hnot
  have hK_sub_SF : K ⊆ SF := by
    intro a haK
    have haS₀ : a ∈ S₀ := semanticCore_subset c S₀ haK
    rcases mem_rcnLogFactBase_iff.mp haS₀ with ⟨t, htX, rfl⟩
    by_cases htF : t ∈ F
    · exact in_mem_rcnLogFactBase_iff.mpr htF
    · exfalso
      obtain ⟨f, hfF, hrel⟩ := exists_frontier_reach_of_acyclic hr1 hacyc htX
      rcases hrel with rfl | ⟨htf, hcs⟩
      · exact htF hfF
      · have hfK : RcnAtom.in_ f ∈ K := hSF_sub_K (in_mem_rcnLogFactBase_iff.mpr hfF)
        have hnot : RcnAtom.in_ t ∉
            c (@Finset.erase (RcnAtom P T B) hOrd.toDecidableEq K (RcnAtom.in_ t)) :=
          notMem_closure_erase_of_mem_semanticCore c haK
        rw [finset_erase_decidableEq_congr hOrd.toDecidableEq dAtom K (RcnAtom.in_ t)] at hnot
        let KE := @Finset.erase (RcnAtom P T B) dAtom K (RcnAtom.in_ t)
        have hfErase : RcnAtom.in_ f ∈ KE :=
          (@Finset.mem_erase (RcnAtom P T B) dAtom _ _ _).mpr
            ⟨fun heq ↦ htf (RcnAtom.in_.inj heq).symm, hfK⟩
        have hclosed :=
          (@isClosed_hornClosure_iff (RcnAtom P T B) _ dAtom rules _).mp
            ((@hornClosure (RcnAtom P T B) _ dAtom rules).isClosed_closure (B₀ ∪ KE))
        have hrCC1 : ⟨{RcnAtom.in_ f, RcnAtom.causeStar t f}, RcnAtom.in_ t⟩ ∈ rules :=
          hcc1 (mem_cc1Rules_iff.mpr ⟨f, t, rfl⟩)
        have hprem :
            {RcnAtom.in_ f, RcnAtom.causeStar t f} ⊆
              @hornClosure (RcnAtom P T B) _ dAtom rules (B₀ ∪ KE) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact (@hornClosure (RcnAtom P T B) _ dAtom rules).le_closure _
              (Finset.mem_union_right _ hfErase)
          · exact (@hornClosure (RcnAtom P T B) _ dAtom rules).monotone
              Finset.subset_union_left hcs
        exact hnot (hclosed _ hrCC1 hprem)
  exact Finset.Subset.antisymm hK_sub_SF hSF_sub_K

private lemma rcnRules_causal_noIn :
    ∀ r ∈ rcnRules P T B .causal \ cc1Rules P T B, ∀ t, r.conclusion ≠ RcnAtom.in_ t := by
  intro r hr t hconcl
  rcases Finset.mem_sdiff.mp hr with ⟨hrCausal, hrNotCC1⟩
  simp only [rcnRules_causal, Finset.mem_union] at hrCausal
  rcases hrCausal with ((hr1 | hr2) | hrcc1) | hrcc2
  · rcases mem_r1Rules_iff.mp hr1 with ⟨p, a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, u, b, rfl⟩ <;>
      simp at hconcl
  · rcases mem_r2Rules_iff.mp hr2 with ⟨p, a, b, _, rfl⟩; simp at hconcl
  · exact hrNotCC1 hrcc1
  · rcases mem_cc2Rules_iff.mp hrcc2 with ⟨a, b, rfl⟩ | ⟨b, a, rfl⟩ | ⟨a, u, b₁, b₂, rfl⟩ <;>
      simp at hconcl

private lemma rcnRules_causal_noR1Head :
    ∀ r ∈ rcnRules P T B .causal \ r1Rules P T B,
      (∀ p t, r.conclusion ≠ RcnAtom.pre p t) ∧
      (∀ p t, r.conclusion ≠ RcnAtom.inhib p t) ∧
      (∀ t t', r.conclusion ≠ RcnAtom.cause t t') ∧
      (∀ t t', r.conclusion ≠ RcnAtom.causeStar t t') := by
  intro r hr
  rcases Finset.mem_sdiff.mp hr with ⟨hrCausal, hrNotR1⟩
  simp only [rcnRules_causal, Finset.mem_union] at hrCausal
  rcases hrCausal with ((hr1 | hr2) | hrcc1) | hrcc2
  · exact absurd hr1 hrNotR1
  · rcases mem_r2Rules_iff.mp hr2 with ⟨p, a, b, _, rfl⟩; simp
  · rcases mem_cc1Rules_iff.mp hrcc1 with ⟨a, b, rfl⟩; simp
  · rcases mem_cc2Rules_iff.mp hrcc2 with ⟨a, b, rfl⟩ | ⟨b, a, rfl⟩ | ⟨a, u, b₁, b₂, rfl⟩ <;> simp

private lemma rcnRules_cr_noIn :
    ∀ r ∈ rcnRules P T B .cr \ cc1Rules P T B, ∀ t, r.conclusion ≠ RcnAtom.in_ t := by
  intro r hr t hconcl
  rcases Finset.mem_sdiff.mp hr with ⟨hrCr, hrNotCC1⟩
  simp only [rcnRules_cr, Finset.mem_union] at hrCr
  rcases hrCr with ((hr1 | hr2) | hrcc1) | hrcr1
  · rcases mem_r1Rules_iff.mp hr1 with ⟨p, a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, u, b, rfl⟩ <;>
      simp at hconcl
  · rcases mem_r2Rules_iff.mp hr2 with ⟨p, a, b, _, rfl⟩; simp at hconcl
  · exact hrNotCC1 hrcc1
  · rcases mem_cr1Rules_iff.mp hrcr1 with ⟨a, b, rfl⟩ | ⟨b, a, rfl⟩ <;> simp at hconcl

private lemma rcnRules_cr_noR1Head :
    ∀ r ∈ rcnRules P T B .cr \ r1Rules P T B,
      (∀ p t, r.conclusion ≠ RcnAtom.pre p t) ∧
      (∀ p t, r.conclusion ≠ RcnAtom.inhib p t) ∧
      (∀ t t', r.conclusion ≠ RcnAtom.cause t t') ∧
      (∀ t t', r.conclusion ≠ RcnAtom.causeStar t t') := by
  intro r hr
  rcases Finset.mem_sdiff.mp hr with ⟨hrCr, hrNotR1⟩
  simp only [rcnRules_cr, Finset.mem_union] at hrCr
  rcases hrCr with ((hr1 | hr2) | hrcc1) | hrcr1
  · exact absurd hr1 hrNotR1
  · rcases mem_r2Rules_iff.mp hr2 with ⟨p, a, b, _, rfl⟩; simp
  · rcases mem_cc1Rules_iff.mp hrcc1 with ⟨a, b, rfl⟩; simp
  · rcases mem_cr1Rules_iff.mp hrcr1 with ⟨a, b, rfl⟩ | ⟨b, a, rfl⟩ <;> simp

/-- **Frontier is the core under causal closure**: under `rcnClosure net .causal` and acyclicity
of `CauseStar` on `X`, the deletion-scan core of `rcnLogFactBase X` equals `rcnLogFactBase` of
the frontier. -/
theorem frontier_core_causal [LinearOrder (RcnAtom P T B)]
    (net : RcnNet P T B) (X : Finset T)
    (hacyc : IsCauseStarAcyclic (rcnRules P T B .causal) (rcnBackground net) X) :
    semanticCore (rcnClosure net .causal) (rcnLogFactBase X) =
      rcnLogFactBase (rcnFrontier (rcnRules P T B .causal) (rcnBackground net) X) :=
  frontier_core_of_downward (rcnRules P T B .causal) (rcnBackground net) X
    (r1Rules_subset_rcnRules P T B .causal)
    (cc1Rules_subset_rcnRules_causal P T B)
    rcnRules_causal_noIn rcnRules_causal_noR1Head (notMem_in_rcnBackground net) hacyc

/-- **Frontier is the core under cause-respecting closure**: under `rcnClosure net .cr` and
acyclicity of `CauseStar` on `X`, the deletion-scan core of `rcnLogFactBase X` equals
`rcnLogFactBase` of the frontier. -/
theorem frontier_core_cr [LinearOrder (RcnAtom P T B)]
    (net : RcnNet P T B) (X : Finset T)
    (hacyc : IsCauseStarAcyclic (rcnRules P T B .cr) (rcnBackground net) X) :
    semanticCore (rcnClosure net .cr) (rcnLogFactBase X) =
      rcnLogFactBase (rcnFrontier (rcnRules P T B .cr) (rcnBackground net) X) :=
  frontier_core_of_downward (rcnRules P T B .cr) (rcnBackground net) X
    (r1Rules_subset_rcnRules P T B .cr)
    (cc1Rules_subset_rcnRules_cr P T B)
    rcnRules_cr_noIn rcnRules_cr_noR1Head (notMem_in_rcnBackground net) hacyc

end FrontierCore

/-! ### 5. Concrete Inverse-Causal Counterexample and Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp

private lemma fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  rcases t with ⟨v, hv⟩; have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

/-- Two-transition causal chain `0 < 1` on `P = Fin 1`, `T = Fin 2`, `B = Fin 2` demonstrating
that the inverse-causal core can strictly contain the frontier. -/
def invChainNet : RcnNet (Fin 1) (Fin 2) (Fin 2) where
  pair := id
  pre t := if t = 0 then {0} else ∅
  inhib t := if t = 1 then {0} else ∅

private lemma causeStar_0_1_invChainNet :
    RcnAtom.causeStar (0 : Fin 2) 1 ∈
      hornClosure (rcnRules (Fin 1) (Fin 2) (Fin 2) .inv) (rcnBackground invChainNet) := by
  let rules : Set (HornRule (RcnAtom (Fin 1) (Fin 2) (Fin 2))) :=
    rcnRules (Fin 1) (Fin 2) (Fin 2) .inv
  let bg : Set (RcnAtom (Fin 1) (Fin 2) (Fin 2)) := rcnBackground invChainNet
  rw [mem_hornClosure_iff_hornDerivable]
  change HornDerivable rules bg (RcnAtom.causeStar 0 1)
  have hpre : HornDerivable rules bg (RcnAtom.pre 0 0) :=
    HornDerivable.base (Finset.mem_coe.mpr
      (mem_rcnBackground_iff.mpr (Or.inl ⟨0, 0, rfl, by simp [invChainNet]⟩)))
  have hinhib : HornDerivable rules bg (RcnAtom.inhib 0 1) :=
    HornDerivable.base (Finset.mem_coe.mpr
      (mem_rcnBackground_iff.mpr (Or.inr (Or.inl ⟨0, 1, rfl, by simp [invChainNet]⟩))))
  have hcause : HornDerivable rules bg (RcnAtom.cause 0 1) := by
    refine HornDerivable.rule
      (r := ⟨{RcnAtom.pre 0 0, RcnAtom.inhib 0 1}, RcnAtom.cause 0 1⟩)
      (Finset.mem_coe.mpr
        (r1Rules_subset_rcnRules _ _ _ .inv (mem_r1Rules_iff.mpr (Or.inl ⟨0, 0, 1, rfl⟩)))) ?_
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  refine HornDerivable.rule
    (r := ⟨{RcnAtom.cause 0 1}, RcnAtom.causeStar 0 1⟩)
    (Finset.mem_coe.mpr
      (r1Rules_subset_rcnRules _ _ _ .inv (mem_r1Rules_iff.mpr (Or.inr (Or.inl ⟨0, 1, rfl⟩))))) ?_
  intro p hp
  simp only [Finset.mem_singleton] at hp
  exact hp ▸ hcause

private lemma causeStar_invChainNet_imp {x y : Fin 2}
    (hcs : RcnAtom.causeStar x y ∈
      hornClosure (rcnRules (Fin 1) (Fin 2) (Fin 2) .inv) (rcnBackground invChainNet)) :
    x = 0 ∧ y = 1 := by
  let I : Set (RcnAtom (Fin 1) (Fin 2) (Fin 2)) := {a |
    match a with
    | .pre _ t => t = 0
    | .inhib _ t => t = 1
    | .pair b t => b = t
    | .cause t t' => t = 0 ∧ t' = 1
    | .causeStar t t' => t = 0 ∧ t' = 1
    | _ => False}
  rw [mem_hornClosure_iff_hornDerivable, hornDerivable_iff_forall_satisfiedBy] at hcs
  refine hcs I ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, mem_rcnBackground_iff] at ha
    rcases ha with ⟨p, t, rfl, hp⟩ | ⟨p, t, rfl, hp⟩ | ⟨b, rfl⟩ | ⟨t, u, rfl, hu⟩ | ⟨t, u, rfl, hu⟩
    · simp only [invChainNet] at hp; rcases fin2_cases t with rfl | rfl <;> simp_all [I]
    · simp only [invChainNet] at hp; rcases fin2_cases t with rfl | rfl <;> simp_all [I]
    · rfl
    · simp [invChainNet] at hu
    · simp [invChainNet] at hu
  · intro r hr hprem
    rw [Finset.mem_coe, rcnRules_inv] at hr
    rcases Finset.mem_union.mp hr with hr12 | hric1
    · rcases Finset.mem_union.mp hr12 with hr1 | hr2
      · rcases mem_r1Rules_iff.mp hr1 with ⟨p, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩
        · have hp : RcnAtom.pre p t ∈ I := hprem (by simp)
          have hi : RcnAtom.inhib p t' ∈ I := hprem (by simp)
          exact ⟨hp, hi⟩
        · have hc : RcnAtom.cause t t' ∈ I := hprem (by simp)
          exact hc
        · have h1 : RcnAtom.causeStar t u ∈ I := hprem (by simp)
          have h2 : RcnAtom.causeStar u t' ∈ I := hprem (by simp)
          exact absurd (h1.2.symm.trans h2.1) (by decide)
      · rcases mem_r2Rules_iff.mp hr2 with ⟨p, t, t', hne, rfl⟩
        have ht : RcnAtom.pre p t ∈ I := hprem (by simp)
        have ht' : RcnAtom.pre p t' ∈ I := hprem (by simp)
        exact absurd (ht.trans ht'.symm) hne
    · rcases mem_ic1Rules_iff.mp hric1 with ⟨u, t, rfl⟩ | ⟨u, t, b, rfl⟩
      · have h1 : RcnAtom.in_ u ∈ I := hprem (by simp)
        exact False.elim h1
      · have h1 : RcnAtom.causePresent u t ∈ I := hprem (by simp)
        exact False.elim h1

private lemma invChainNet_frontier :
    rcnFrontier (rcnRules (Fin 1) (Fin 2) (Fin 2) .inv) (rcnBackground invChainNet)
        ({0, 1} : Finset (Fin 2)) =
      ({1} : Finset (Fin 2)) := by
  ext t
  rw [mem_rcnFrontier_iff]
  rcases fin2_cases t with rfl | rfl
  · simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, true_and,
      Fin.reduceEq, or_false, iff_false, not_not]
    exact ⟨1, Or.inr rfl, by decide, causeStar_0_1_invChainNet⟩
  · simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, or_true, true_and, iff_true]
    rintro ⟨u, _, _, hcs⟩
    exact absurd (causeStar_invChainNet_imp hcs).1 (by decide)

private lemma notMem_in_inv_closure_erase {P T B : Type*} (net : RcnNet P T B)
    [Fintype P] [Fintype T] [Fintype B] [DecidableEq P] [DecidableEq T] [DecidableEq B]
    (S : Finset (RcnAtom P T B)) (t : T) :
    RcnAtom.in_ t ∉ (rcnClosure net .inv) (S.erase (RcnAtom.in_ t)) := by
  intro hmem
  rw [rcnClosure_apply, mem_hornClosure_iff_hornDerivable,
    hornDerivable_iff_forall_satisfiedBy] at hmem
  let I : Set (RcnAtom P T B) := {a | a ≠ RcnAtom.in_ t}
  refine hmem I ?_ ?_ rfl
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_union] at ha
    rcases ha with haBg | haErase
    · intro heq; subst heq; exact notMem_in_rcnBackground net t haBg
    · exact (Finset.mem_erase.mp haErase).1
  · intro r hr _
    rw [Finset.mem_coe, rcnRules_inv] at hr
    rcases Finset.mem_union.mp hr with hr12 | hric1
    · rcases Finset.mem_union.mp hr12 with hr1 | hr2
      · rcases mem_r1Rules_iff.mp hr1 with ⟨p, a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, u, b, rfl⟩ <;>
          simp [I]
      · rcases mem_r2Rules_iff.mp hr2 with ⟨p, a, b, _, rfl⟩; simp [I]
    · rcases mem_ic1Rules_iff.mp hric1 with ⟨u, a, rfl⟩ | ⟨u, a, b, rfl⟩ <;> simp [I]

/-- **Inverse-causal core need not equal the frontier**: on the 2-transition chain `invChainNet`
and configuration `X = {0, 1}`, `rcnFrontier` is `{1}` whereas the deletion-scan core under
`rcnClosure invChainNet .inv` retains all of `rcnLogFactBase {0, 1}`. -/
theorem exists_inverse_core_ne_frontier :
    ∃ (net : RcnNet (Fin 1) (Fin 2) (Fin 2)) (X : Finset (Fin 2)),
      rcnFrontier (rcnRules (Fin 1) (Fin 2) (Fin 2) .inv) (rcnBackground net) X = {1} ∧
      semanticCore (rcnClosure net .inv) (rcnLogFactBase X) = rcnLogFactBase X ∧
      semanticCore (rcnClosure net .inv) (rcnLogFactBase X) ≠
        rcnLogFactBase (rcnFrontier (rcnRules (Fin 1) (Fin 2) (Fin 2) .inv)
          (rcnBackground net) X) := by
  let X : Finset (Fin 2) := {0, 1}
  have hcore :
      semanticCore (rcnClosure invChainNet .inv) (rcnLogFactBase X) = rcnLogFactBase X := by
    refine Finset.Subset.antisymm (semanticCore_subset (rcnClosure invChainNet .inv) _) ?_
    intro a ha
    rcases mem_rcnLogFactBase_iff.mp ha with ⟨t, _, rfl⟩
    have hnot :
        RcnAtom.in_ t ∉
          (rcnClosure invChainNet .inv)
            (@Finset.erase (RcnAtom (Fin 1) (Fin 2) (Fin 2))
              (instLinearOrderRcnAtom (Fin 1) (Fin 2) (Fin 2)).toDecidableEq
              (rcnLogFactBase X) (RcnAtom.in_ t)) := by
      rw [finset_erase_decidableEq_congr _ (@instDecidableEqRcnAtom (Fin 1) (Fin 2) (Fin 2) _ _ _)
        (rcnLogFactBase X) (RcnAtom.in_ t)]
      exact notMem_in_inv_closure_erase invChainNet (rcnLogFactBase X) t
    exact mem_semanticCore_of_notMem_closure_erase (rcnClosure invChainNet .inv) ha hnot
  refine ⟨invChainNet, X, invChainNet_frontier, hcore, ?_⟩
  rw [hcore, invChainNet_frontier]
  intro heq
  have hmem : RcnAtom.in_ (0 : Fin 2) ∈
      (rcnLogFactBase ({1} : Finset (Fin 2)) : Finset (RcnAtom (Fin 1) (Fin 2) (Fin 2))) := by
    rw [← heq]
    exact in_mem_rcnLogFactBase_iff.mpr (by simp [X])
  simp at hmem

/-- Non-degenerate 3-transition fork net on `P = Fin 1`, `T = Fin 3`, `B = Fin 3`, with transition
`0` causing both `1` and `2`, sustained causation `0 ↦ {1}`, and concurrency `1 ↦ {2}`. -/
def forkNetFin3 : RcnNet (Fin 1) (Fin 3) (Fin 3) where
  pair := id
  pre t := if t = 0 then {0} else ∅
  inhib t := if t = 0 then ∅ else {0}
  sust t := if t = 0 then {1} else ∅
  conc t := if t = 1 then {2} else ∅

private lemma forkNetFin3_causeStar_0_of_ne {u : Fin 3} (hu : u ≠ 0) (disc : RcnDiscipline) :
    @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3)
      (RcnAtom.causeStar 0 u) := by
  have hpre : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3) (RcnAtom.pre 0 0) :=
    HornDerivable.base (Finset.mem_coe.mpr
      (mem_rcnBackground_iff.mpr (Or.inl ⟨0, 0, rfl, by simp [forkNetFin3]⟩)))
  have hinhib : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3) (RcnAtom.inhib 0 u) :=
    HornDerivable.base (Finset.mem_coe.mpr
      (mem_rcnBackground_iff.mpr (Or.inr (Or.inl ⟨0, u, rfl, by simp [forkNetFin3, hu]⟩))))
  have hcause : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3) (RcnAtom.cause 0 u) := by
    refine HornDerivable.rule
      (r := ⟨{RcnAtom.pre 0 0, RcnAtom.inhib 0 u}, RcnAtom.cause 0 u⟩)
      (Finset.mem_coe.mpr
        (r1Rules_subset_rcnRules _ _ _ disc (mem_r1Rules_iff.mpr (Or.inl ⟨0, 0, u, rfl⟩)))) ?_
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  refine HornDerivable.rule
    (r := ⟨{RcnAtom.cause 0 u}, RcnAtom.causeStar 0 u⟩)
    (Finset.mem_coe.mpr
      (r1Rules_subset_rcnRules _ _ _ disc (mem_r1Rules_iff.mpr (Or.inr (Or.inl ⟨0, u, rfl⟩))))) ?_
  intro p hp; simp only [Finset.mem_singleton] at hp; exact hp ▸ hcause

private def forkNetModel : Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)) := {a |
  match a with
  | .pre _ t => t = 0
  | .inhib _ t => t = 1 ∨ t = 2
  | .pair b t => b = t
  | .sust t u => t = 0 ∧ u = 1
  | .conc t u => t = 1 ∧ u = 2
  | .cause t t' => t = 0 ∧ (t' = 1 ∨ t' = 2)
  | .causeStar t t' => t = 0 ∧ (t' = 1 ∨ t' = 2)
  | _ => False}

private lemma causeStar_forkNetFin3_imp {disc : RcnDiscipline} (hnotInv : disc ≠ .inv)
    {x y : Fin 3}
    (hcs : @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
      (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3)
      (RcnAtom.causeStar x y)) :
    x = 0 ∧ (y = 1 ∨ y = 2) := by
  rw [hornDerivable_iff_forall_satisfiedBy] at hcs
  refine hcs forkNetModel ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, mem_rcnBackground_iff] at ha
    rcases ha with ⟨p, t, rfl, hp⟩ | ⟨p, t, rfl, hp⟩ | ⟨b, rfl⟩ | ⟨t, u, rfl, hu⟩ | ⟨t, u, rfl, hu⟩
    · simp only [forkNetFin3] at hp; split_ifs at hp with ht <;> first | exact ht | simp at hp
    · simp only [forkNetFin3] at hp; split_ifs at hp with ht
      · simp at hp
      · rcases fin3_cases t with rfl | rfl | rfl
        exacts [absurd rfl ht, Or.inl rfl, Or.inr rfl]
    · rfl
    · simp only [forkNetFin3] at hu
      split_ifs at hu with ht <;> first | exact ⟨ht, by simpa using hu⟩ | simp at hu
    · simp only [forkNetFin3] at hu
      split_ifs at hu with ht <;> first | exact ⟨ht, by simpa using hu⟩ | simp at hu
  · intro r hr hprem
    rw [Finset.mem_coe] at hr
    have hrCases : r ∈ r1Rules (Fin 1) (Fin 3) (Fin 3) ∨
        r ∈ r2Rules (Fin 1) (Fin 3) (Fin 3) ∨
        r ∈ cc1Rules (Fin 1) (Fin 3) (Fin 3) ∨
        r ∈ cc2Rules (Fin 1) (Fin 3) (Fin 3) ∨
        r ∈ cr1Rules (Fin 1) (Fin 3) (Fin 3) := by
      cases disc with
      | causal =>
        rw [rcnRules_causal] at hr; simp only [Finset.mem_union] at hr
        rcases hr with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inl h)))]
      | cr =>
        rw [rcnRules_cr] at hr; simp only [Finset.mem_union] at hr
        rcases hr with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inr h)))]
      | inv => exact absurd rfl hnotInv
    rcases hrCases with hr1 | hr2 | hrcc1 | hrcc2 | hrcr1
    · rcases mem_r1Rules_iff.mp hr1 with ⟨p, t, t', rfl⟩ | ⟨t, t', rfl⟩ | ⟨t, u, t', rfl⟩
      · have hp : RcnAtom.pre p t ∈ forkNetModel := hprem (by simp)
        have hi : RcnAtom.inhib p t' ∈ forkNetModel := hprem (by simp)
        exact ⟨hp, hi⟩
      · have hc : RcnAtom.cause t t' ∈ forkNetModel := hprem (by simp)
        exact hc
      · have h1 : RcnAtom.causeStar t u ∈ forkNetModel := hprem (by simp)
        have h2 : RcnAtom.causeStar u t' ∈ forkNetModel := hprem (by simp)
        simp only [forkNetModel, Set.mem_ofPred_eq] at h1 h2
        rcases h1.2 with rfl | rfl <;> simp at h2
    · rcases mem_r2Rules_iff.mp hr2 with ⟨p, t, t', hne, rfl⟩
      have ht : RcnAtom.pre p t ∈ forkNetModel := hprem (by simp)
      have ht' : RcnAtom.pre p t' ∈ forkNetModel := hprem (by simp)
      exact absurd (ht.trans ht'.symm) hne
    · rcases mem_cc1Rules_iff.mp hrcc1 with ⟨t, u, rfl⟩
      exact False.elim (hprem (by simp : (RcnAtom.in_ t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))
    · rcases mem_cc2Rules_iff.mp hrcc2 with ⟨t, u, rfl⟩ | ⟨b, t, rfl⟩ | ⟨t, u, b₁, b₂, rfl⟩
      · exact False.elim (hprem (by simp : (RcnAtom.in_ t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))
      · exact False.elim
          (hprem (by simp : (RcnAtom.nonMax t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))
      · exact False.elim (hprem (by simp : (RcnAtom.in_ t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))
    · rcases mem_cr1Rules_iff.mp hrcr1 with ⟨t, u, rfl⟩ | ⟨b, t, rfl⟩
      · exact False.elim (hprem (by simp : (RcnAtom.in_ t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))
      · exact False.elim
          (hprem (by simp : (RcnAtom.nonMaxSust t : RcnAtom (Fin 1) (Fin 3) (Fin 3)) ∈ _))

private lemma forkNetFin3_acyclic {disc : RcnDiscipline} (hnotInv : disc ≠ .inv) :
    IsCauseStarAcyclic (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3)
      Finset.univ := by
  intro t _ htrans
  simp only [mem_hornClosure_iff_hornDerivable] at htrans
  have htransOut : ∀ x y : Fin 3,
      Relation.TransGen
        (fun a b ↦ a ∈ (Finset.univ : Finset (Fin 3)) ∧ b ∈ (Finset.univ : Finset (Fin 3)) ∧
          a ≠ b ∧ @HornDerivable (RcnAtom (Fin 1) (Fin 3) (Fin 3))
            (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3)
            (RcnAtom.causeStar a b)) x y →
      x = 0 ∧ (y = 1 ∨ y = 2) := by
    intro x y hxy
    induction hxy with
    | single h => exact causeStar_forkNetFin3_imp hnotInv h.2.2.2
    | tail _ h ih =>
      rcases causeStar_forkNetFin3_imp hnotInv h.2.2.2 with ⟨rfl, _⟩
      rcases ih.2 with h | h <;> simp at h
  rcases htransOut t t htrans with ⟨rfl, h | h⟩ <;> simp at h

private lemma forkNetFin3_frontier {disc : RcnDiscipline} (hnotInv : disc ≠ .inv) :
    rcnFrontier (rcnRules (Fin 1) (Fin 3) (Fin 3) disc) (rcnBackground forkNetFin3) Finset.univ =
      ({1, 2} : Finset (Fin 3)) := by
  ext t
  rw [mem_rcnFrontier_iff]
  simp only [mem_hornClosure_iff_hornDerivable]
  rcases fin3_cases t with rfl | rfl | rfl
  · simp only [Fin.isValue, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, iff_false, not_not]
    exact ⟨1, by decide, forkNetFin3_causeStar_0_of_ne (by decide) disc⟩
  · simp only [Fin.isValue, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, true_or, iff_true]
    rintro ⟨u, _, hcs⟩
    exact absurd (causeStar_forkNetFin3_imp hnotInv hcs).1 (by decide)
  · simp only [Fin.isValue, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, or_true, iff_true]
    rintro ⟨u, _, hcs⟩
    exact absurd (causeStar_forkNetFin3_imp hnotInv hcs).1 (by decide)

/-- **Joint non-vacuity witness on a 3-transition fork net**: `forkNetFin3` satisfies
`IsCauseStarAcyclic` under both `.causal` and `.cr`, has nontrivial frontier `{1, 2}`, and
achieves the frontier core under `frontier_core_causal` and `frontier_core_cr`. -/
theorem forkNetFin3_frontier_core_witness :
    IsCauseStarAcyclic (rcnRules (Fin 1) (Fin 3) (Fin 3) .causal)
        (rcnBackground forkNetFin3) Finset.univ ∧
      IsCauseStarAcyclic (rcnRules (Fin 1) (Fin 3) (Fin 3) .cr)
        (rcnBackground forkNetFin3) Finset.univ ∧
      semanticCore (rcnClosure forkNetFin3 .causal) (rcnLogFactBase Finset.univ) =
        rcnLogFactBase ({1, 2} : Finset (Fin 3)) ∧
      semanticCore (rcnClosure forkNetFin3 .cr) (rcnLogFactBase Finset.univ) =
        rcnLogFactBase ({1, 2} : Finset (Fin 3)) ∧
      RcnAtom.blocked 0 ∈ rcnClosure forkNetFin3 .cr (rcnLogFactBase Finset.univ) := by
  have hAcycC := forkNetFin3_acyclic (disc := .causal) (by decide)
  have hAcycCr := forkNetFin3_acyclic (disc := .cr) (by decide)
  have hCoreC := frontier_core_causal forkNetFin3 Finset.univ hAcycC
  have hCoreCr := frontier_core_cr forkNetFin3 Finset.univ hAcycCr
  rw [forkNetFin3_frontier (disc := .causal) (by decide)] at hCoreC
  rw [forkNetFin3_frontier (disc := .cr) (by decide)] at hCoreCr
  refine ⟨hAcycC, hAcycCr, hCoreC, hCoreCr, ?_⟩
  let rules : Set (HornRule (RcnAtom (Fin 1) (Fin 3) (Fin 3))) :=
    rcnRules (Fin 1) (Fin 3) (Fin 3) .cr
  let seed : Set (RcnAtom (Fin 1) (Fin 3) (Fin 3)) :=
    (rcnBackground forkNetFin3 ∪ rcnLogFactBase (Finset.univ : Finset (Fin 3)) :
      Finset (RcnAtom (Fin 1) (Fin 3) (Fin 3)))
  rw [rcnClosure_apply, mem_hornClosure_iff_hornDerivable]
  change HornDerivable rules seed (RcnAtom.blocked 0)
  have hIn0 : HornDerivable rules seed (RcnAtom.in_ 0) :=
    HornDerivable.base (Finset.mem_coe.mpr (Finset.mem_union_right _
      (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ 0))))
  have hIn1 : HornDerivable rules seed (RcnAtom.in_ 1) :=
    HornDerivable.base (Finset.mem_coe.mpr (Finset.mem_union_right _
      (in_mem_rcnLogFactBase_iff.mpr (Finset.mem_univ 1))))
  have hSust01 : HornDerivable rules seed (RcnAtom.sust 0 1) :=
    HornDerivable.base (Finset.mem_coe.mpr (Finset.mem_union_left _
      (mem_rcnBackground_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, 1, rfl, by simp [forkNetFin3]⟩)))))))
  have hPair00 : HornDerivable rules seed (RcnAtom.pair 0 0) :=
    HornDerivable.base (Finset.mem_coe.mpr (Finset.mem_union_left _
      (mem_rcnBackground_iff.mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))))
  have hR1 : ⟨{RcnAtom.in_ 0, RcnAtom.sust 0 1, RcnAtom.in_ 1}, RcnAtom.nonMaxSust 0⟩ ∈
      rcnRules (Fin 1) (Fin 3) (Fin 3) .cr := by
    rw [rcnRules_cr]; exact Finset.mem_union_right _ (mem_cr1Rules_iff.mpr (Or.inl ⟨0, 1, rfl⟩))
  have hR2 : ⟨{RcnAtom.nonMaxSust 0, RcnAtom.pair 0 0}, RcnAtom.blocked 0⟩ ∈
      rcnRules (Fin 1) (Fin 3) (Fin 3) .cr := by
    rw [rcnRules_cr]; exact Finset.mem_union_right _ (mem_cr1Rules_iff.mpr (Or.inr ⟨0, 0, rfl⟩))
  have hNonMaxSust : HornDerivable rules seed (RcnAtom.nonMaxSust 0) := by
    refine HornDerivable.rule
      (r := ⟨{RcnAtom.in_ 0, RcnAtom.sust 0 1, RcnAtom.in_ 1}, RcnAtom.nonMaxSust 0⟩)
      (Finset.mem_coe.mpr hR1) ?_
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  refine HornDerivable.rule
    (r := ⟨{RcnAtom.nonMaxSust 0, RcnAtom.pair 0 0}, RcnAtom.blocked 0⟩)
    (Finset.mem_coe.mpr hR2) ?_
  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> assumption

end ConcreteWitnesses

end Papers.arxiv_2606_16592
