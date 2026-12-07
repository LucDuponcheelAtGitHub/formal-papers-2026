module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Luckraz, "Time Structure in
   Infinite Extensive Games", arXiv:2606.26582 (v3), https://arxiv.org/abs/2606.26582v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26582.Defs
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# Transitive Reductions and Quotient Characterizations

Formalization of Section 2 (`Order` transitive reductions), Section 6
(`\label{sec:acyclicity-uniqueTR}`, generalized finite/countable quotient characterization and
redundant information), and Appendix finite SCC lifting from Shravan Luckraz, "Time Structure in
Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under standard Lean axioms. Bounded walks,
countable topological sorting into `ℚ`, and stabilization algorithms live in
`WalksAndStabilization.lean`.

## Main declarations

- Order transitive reductions: `covBy_le_of_transGen_eq_lt`, `le_covBy_of_isTransitiveReduction`,
  `isTransitiveReduction_iff_covBy_and_transGen`, `covBy_isTransitiveReduction_of_isIntervalFinite`,
  `existsUnique_isTransitiveReduction_of_isIntervalFinite`,
  `not_exists_isTransitiveReduction_of_denselyOrdered`.
- Quotient & Section 6 characterizations: `SymQuot.partialOrderOfIsAcyclic`,
  `SymQuot.covBy_isTransitiveReduction_of_isIntervalFinite`,
  `SymQuot.thm_generalized_finite_countable`,
  `deleteEdge`, `reachable_deleteEdge_iff_exists_between`, `HasRedundantOutgoingEdge`,
  `ContainsRedundantInfo`, `not_containsRedundantInfo_iff_of_finite`,
  `cor_no_redundantInfo_iff_of_finite`,
  `forall_not_hasRedundantOutgoingEdge_iff_isDigraphTransitiveReduction_self`.
- Finite SCC reduction & lifting: `condensation_covBy_isTransitiveReduction_of_finite`,
  `exists_lift_covBy_reachable_of_finite`, `exists_isDigraphTransitiveReduction_of_finite`,
  `isDigraphTransitiveReduction_cross_scc_unique`.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation

section IntervalFinitePosets

variable {X : Type*}

/-- Every relation on a partial order whose positive transitive closure equals `(· < ·)`
contains the cover relation `(· ⋖ ·)`. -/
theorem covBy_le_of_transGen_eq_lt [PartialOrder X] {F : X → X → Prop}
    (hF : TransGen F = (· < ·)) : (· ⋖ ·) ≤ F :=
  Order.covBy_le_of_transGen_eq_lt hF

/-- Every transitive reduction of `(· < ·)` on a partial order is contained in `(· ⋖ ·)`. -/
theorem le_covBy_of_isTransitiveReduction [PartialOrder X] {F : X → X → Prop}
    (hTR : IsTransitiveReduction (· < ·) F) : F ≤ (· ⋖ ·) :=
  Order.le_covBy_of_isTransitiveReduction hTR

/-- Sharp characterization of transitive reductions on any partial order: `F` is a transitive
reduction of `(· < ·)` if and only if `F = (· ⋖ ·)` and `TransGen (· ⋖ ·) = (· < ·)`. -/
theorem isTransitiveReduction_iff_covBy_and_transGen [PartialOrder X] {F : X → X → Prop} :
    IsTransitiveReduction (· < ·) F ↔
      F = (· ⋖ ·) ∧ TransGen (· ⋖ · : X → X → Prop) = (· < ·) :=
  Order.isTransitiveReduction_iff_covBy_and_transGen

/-- On any partial order, every transitive reduction of `(· < ·)` equals `(· ⋖ ·)`. -/
theorem eq_covBy_of_isTransitiveReduction [PartialOrder X] {F : X → X → Prop}
    (hTR : IsTransitiveReduction (· < ·) F) : F = (· ⋖ ·) :=
  Order.eq_covBy_of_isTransitiveReduction hTR

/-- In an interval-finite partial order, the positive transitive closure of `(· ⋖ ·)` equals
`(· < ·)`. -/
theorem transGen_covBy_eq_lt_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    TransGen (· ⋖ · : X → X → Prop) = (· < ·) :=
  Order.transGen_covBy_eq_lt_of_isIntervalFinite hfin

/-- In an interval-finite partial order, `(· ⋖ ·)` is a transitive reduction of `(· < ·)`. -/
theorem covBy_isTransitiveReduction_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    IsTransitiveReduction (· < · : X → X → Prop) (· ⋖ ·) :=
  Order.covBy_isTransitiveReduction_of_isIntervalFinite hfin

/-- In an interval-finite partial order, `(· < ·)` admits a unique transitive reduction, namely
`(· ⋖ ·)`. -/
theorem existsUnique_isTransitiveReduction_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    ∃! F : X → X → Prop, IsTransitiveReduction (· < ·) F :=
  Order.existsUnique_isTransitiveReduction_of_isIntervalFinite hfin

/-- Any densely ordered partial order with at least one strict pair `x < y` admits no transitive
reduction of `(· < ·)`. -/
theorem not_exists_isTransitiveReduction_of_denselyOrdered [PartialOrder X] [DenselyOrdered X]
    {x y : X} (hxy : x < y) :
    ¬ ∃ F : X → X → Prop, IsTransitiveReduction (· < ·) F :=
  Order.not_exists_isTransitiveReduction_of_denselyOrdered hxy

end IntervalFinitePosets

section GeneralizedCharacterization

variable {V : Type*}

namespace SymQuot

/-- Partial order structure on `SymQuot D` induced by `SymQuot.le D` whenever
`SymQuot.IsAcyclic D` holds, with strict order definitionally equal to `SymQuot.strictRel D`. -/
@[instance_reducible]
def partialOrderOfIsAcyclic (D : Digraph V) (h : IsAcyclic D) : PartialOrder (SymQuot D) where
  le := le D
  lt := strictRel D
  le_refl := le_refl D
  le_trans _ _ _ := le_trans
  le_antisymm := isAcyclic_iff_antisymm.mp h
  lt_iff_le_not_ge x y := by
    rw [strictRel_iff]
    exact ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (isAcyclic_iff_antisymm.mp h x y hxy hyx)⟩,
      fun ⟨hxy, hnot⟩ ↦ ⟨hxy, fun heq ↦ hnot (heq ▸ le_refl D x)⟩⟩

/-- Characterization of `≤` in `SymQuot.partialOrderOfIsAcyclic`. -/
lemma partialOrderOfIsAcyclic_le (D : Digraph V) (h : IsAcyclic D) (x y : SymQuot D) :
    @LE.le (SymQuot D) (partialOrderOfIsAcyclic D h).toLE x y ↔ le D x y :=
  Iff.rfl

/-- Characterization of `<` in `SymQuot.partialOrderOfIsAcyclic`. -/
@[simp]
lemma partialOrderOfIsAcyclic_lt (D : Digraph V) (h : IsAcyclic D) (x y : SymQuot D) :
    @LT.lt (SymQuot D) (partialOrderOfIsAcyclic D h).toLT x y ↔ strictRel D x y :=
  Iff.rfl

/-- Necessity (Sec. 6): if some relation `F` satisfies `TransGen F = SymQuot.strictRel D`, then
`SymQuot.IsAcyclic D` holds. -/
theorem isAcyclic_of_transGen_eq_strictRel {D : Digraph V} {F : SymQuot D → SymQuot D → Prop}
    (hF : TransGen F = strictRel D) : IsAcyclic D := by
  have htr_idem : ∀ a b : SymQuot D, TransGen (TransGen F) a b → TransGen F a b := by
    intro a b hab
    induction hab with
    | single h => exact h
    | tail _ h ih => exact ih.trans h
  rw [isAcyclic_def]
  intro x hxx
  have htr : TransGen (TransGen F) x x := hF ▸ hxx
  have hstrict : strictRel D x x := hF ▸ htr_idem x x htr
  exact (strictRel_iff.mp hstrict).2 rfl

/-- Necessity (Sec. 6): if `SymQuot.strictRel D` admits a transitive reduction, then
`SymQuot.IsAcyclic D` holds. -/
theorem isAcyclic_of_isTransitiveReduction {D : Digraph V} {F : SymQuot D → SymQuot D → Prop}
    (hTR : IsTransitiveReduction (strictRel D) F) : IsAcyclic D :=
  isAcyclic_of_transGen_eq_strictRel (isTransitiveReduction_iff.mp hTR).1

/-- Sufficiency under interval-finiteness (Sec. 6): if `SymQuot.IsAcyclic D` holds and the
quotient partial order is interval-finite, then `CovBy` is the unique transitive reduction of
`SymQuot.strictRel D`. -/
theorem covBy_isTransitiveReduction_of_isIntervalFinite {D : Digraph V} (hacyc : IsAcyclic D)
    (hfin : @IsIntervalFinite (SymQuot D) (partialOrderOfIsAcyclic D hacyc)) :
    IsTransitiveReduction (strictRel D)
        (@CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
      ∀ F : SymQuot D → SymQuot D → Prop,
        IsTransitiveReduction (strictRel D) F →
          F = @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT := by
  let _ := partialOrderOfIsAcyclic D hacyc
  have hlt : (· < · : SymQuot D → SymQuot D → Prop) = strictRel D := rfl
  refine ⟨?_, fun F hF ↦ ?_⟩
  · rw [← hlt]
    exact Order.covBy_isTransitiveReduction_of_isIntervalFinite hfin
  · rw [← hlt] at hF
    exact Order.eq_covBy_of_isTransitiveReduction hF

/-- Finite case (Sec. 6): if `SymQuot D` is finite and `SymQuot.IsAcyclic D` holds, then `CovBy`
is the unique transitive reduction of `SymQuot.strictRel D`. -/
theorem covBy_isTransitiveReduction_of_finite (D : Digraph V) [Finite (SymQuot D)]
    (hacyc : IsAcyclic D) :
    IsTransitiveReduction (strictRel D)
        (@CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
      ∀ F : SymQuot D → SymQuot D → Prop,
        IsTransitiveReduction (strictRel D) F →
          F = @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT := by
  let _ := partialOrderOfIsAcyclic D hacyc
  exact covBy_isTransitiveReduction_of_isIntervalFinite hacyc (Order.isIntervalFinite_of_finite _)

/-- **Theorem (Generalized finite/countable characterization)** (Sec. 6):
1. Necessity: if `SymQuot.strictRel D` admits a unique transitive reduction, then
   `SymQuot.IsAcyclic D` holds.
2. Sufficiency under interval-finiteness: if `SymQuot.IsAcyclic D` holds and the quotient partial
   order is interval-finite, then `CovBy` is the unique transitive reduction of
   `SymQuot.strictRel D`.
3. Finite case: if `SymQuot D` is finite and `SymQuot.IsAcyclic D` holds, then `CovBy` is the
   unique transitive reduction of `SymQuot.strictRel D`. -/
theorem thm_generalized_finite_countable (D : Digraph V) :
    ((∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (strictRel D) F) →
        IsAcyclic D) ∧
      (∀ (hacyc : IsAcyclic D),
        @IsIntervalFinite (SymQuot D) (partialOrderOfIsAcyclic D hacyc) →
          IsTransitiveReduction (strictRel D)
              (@CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
            ∀ F : SymQuot D → SymQuot D → Prop,
              IsTransitiveReduction (strictRel D) F →
                F = @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
      (Finite (SymQuot D) → ∀ (hacyc : IsAcyclic D),
        IsTransitiveReduction (strictRel D)
            (@CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) ∧
          ∀ F : SymQuot D → SymQuot D → Prop,
            IsTransitiveReduction (strictRel D) F →
              F = @CovBy (SymQuot D) (partialOrderOfIsAcyclic D hacyc).toLT) :=
  ⟨fun ⟨_, hF, _⟩ ↦ isAcyclic_of_isTransitiveReduction hF,
    fun hacyc hfin ↦ covBy_isTransitiveReduction_of_isIntervalFinite hacyc hfin,
    fun hfin hacyc ↦ @covBy_isTransitiveReduction_of_finite V D hfin hacyc⟩

end SymQuot

/-- Directed `n`-cycle digraph `0 → 1 → ⋯ → n - 1 → 0` on `Fin n`. -/
def cycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := v.val = (u.val + 1) % n

/-- Definitional expansion of `cycleDigraph`. -/
lemma cycleDigraph_def (n : ℕ) :
    cycleDigraph n = ⟨fun u v : Fin n ↦ v.val = (u.val + 1) % n⟩ := by
  unfold cycleDigraph; rfl

/-- Adjacency characterization for `cycleDigraph`. -/
@[simp, grind =]
lemma cycleDigraph_adj (n : ℕ) (u v : Fin n) :
    (cycleDigraph n).Adj u v ↔ v.val = (u.val + 1) % n := by
  unfold cycleDigraph; rfl

private lemma cycleDigraph_ne_succ {n : ℕ} (hn : 2 ≤ n) (u v : Fin n)
    (h : (cycleDigraph n).Adj u v) : u ≠ v := by
  rw [cycleDigraph_adj] at h
  intro heq; subst heq
  have hu : u.val < n := u.isLt
  by_cases hlt : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have heq : u.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at h; omega

private lemma cycleDigraph_reach_add {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) :
    Reachable (cycleDigraph n) u ⟨(u.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction k with
  | zero =>
    have heq : (⟨(u.val + 0) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = u :=
      Fin.ext (by simp [Nat.mod_eq_of_lt u.isLt])
    rw [heq]
  | succ k ih =>
    have hstep : (cycleDigraph n).Adj ⟨(u.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        ⟨(u.val + (k + 1)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
      rw [cycleDigraph_adj, Nat.mod_add_mod, add_assoc]
    exact ih.trans (Reachable.single hstep)

/-- In `cycleDigraph n` (`n ≥ 1`), every vertex reaches every other vertex. -/
theorem cycleDigraph_reachable {n : ℕ} [NeZero n] (u v : Fin n) :
    Reachable (cycleDigraph n) u v := by
  have h := cycleDigraph_reach_add u (v.val + n - u.val)
  have hpos : u.val < n := u.isLt
  have hmod : (u.val + (v.val + n - u.val)) % n = v.val := by
    have heq : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  exact (Fin.ext hmod :
    (⟨(u.val + (v.val + n - u.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = v) ▸ h

/-- In `(cycleDigraph n).reverse` (`n ≥ 1`), every vertex reaches every other vertex. -/
theorem cycleDigraph_reverse_reachable {n : ℕ} [NeZero n] (u v : Fin n) :
    Reachable (cycleDigraph n).reverse u v := by
  rw [reachable_iff, Digraph.reflTransGen_reverse_iff]
  exact reachable_iff.mp (cycleDigraph_reachable v u)

/-- For `n ≥ 2`, `cycleDigraph n` is a digraph transitive reduction of the complete loopless
digraph on `Fin n`. -/
theorem cycleDigraph_isDigraphTransitiveReduction {n : ℕ} (hn : 2 ≤ n) :
    IsDigraphTransitiveReduction (⊤ : Digraph (Fin n)).loopless (cycleDigraph n) := by
  have : NeZero n := ⟨by omega⟩
  rw [isDigraphTransitiveReduction_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    rw [Digraph.loopless_adj]
    exact ⟨trivial, cycleDigraph_ne_succ hn u v huv⟩
  · intro u v
    refine ⟨fun _ ↦ ?_, fun _ ↦ cycleDigraph_reachable u v⟩
    by_cases huv : u = v
    · subst huv; exact reachable_refl _ _
    · exact Reachable.single (by simp [Digraph.loopless_adj, huv])
  · intro H' hle hreach
    refine le_antisymm hle fun u v huv ↦ ?_
    have hne := cycleDigraph_ne_succ hn u v huv
    have hr := (hreach u v).mpr (Reachable.single (by simp [Digraph.loopless_adj, hne]))
    rcases ReflTransGen.cases_head (reachable_iff.mp hr) with heq | ⟨w, huw, -⟩
    · exact (hne heq).elim
    · have hw1 := (cycleDigraph_adj n u w).mp (hle huw)
      have hv1 := (cycleDigraph_adj n u v).mp huv
      exact (Fin.ext (hw1.trans hv1.symm) : w = v) ▸ huw

/-- For `n ≥ 2`, `(cycleDigraph n).reverse` is a digraph transitive reduction of the complete
loopless digraph on `Fin n`. -/
theorem cycleDigraph_reverse_isDigraphTransitiveReduction {n : ℕ} (hn : 2 ≤ n) :
    IsDigraphTransitiveReduction (⊤ : Digraph (Fin n)).loopless (cycleDigraph n).reverse := by
  have h :=
    Digraph.isDigraphTransitiveReduction_reverse (cycleDigraph_isDigraphTransitiveReduction hn)
  simpa only [Digraph.reverse_loopless, Digraph.reverse_top] using h

/-- Reversing a directed cycle of length `n ≥ 3` yields a distinct digraph. -/
theorem cycleDigraph_ne_reverse {n : ℕ} (hn : 3 ≤ n) :
    cycleDigraph n ≠ (cycleDigraph n).reverse := by
  intro heq
  have h1 : (cycleDigraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have h2 := heq ▸ h1
  rw [Digraph.reverse_adj, cycleDigraph_adj] at h2
  simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at h2

/-- Cycle nonuniqueness for `ReflTransGen` on cycles of length `≥ 3`: reversing `cycleDigraph n`
produces a distinct minimal generating subdigraph for the universal reachability relation. -/
theorem cycleDigraph_nonunique_reflTransGen {n : ℕ} (hn : 3 ≤ n) :
    ∃ H₁ H₂ : Digraph (Fin n), H₁ ≠ H₂ ∧
      (∀ u v : Fin n, Reachable H₁ u v) ∧ (∀ u v : Fin n, Reachable H₂ u v) ∧
      IsDigraphTransitiveReduction (⊤ : Digraph (Fin n)).loopless H₁ ∧
      IsDigraphTransitiveReduction (⊤ : Digraph (Fin n)).loopless H₂ := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨cycleDigraph n, (cycleDigraph n).reverse, cycleDigraph_ne_reverse hn,
    cycleDigraph_reachable, cycleDigraph_reverse_reachable,
    cycleDigraph_isDigraphTransitiveReduction (by omega),
    cycleDigraph_reverse_isDigraphTransitiveReduction (by omega)⟩

/-- Digraph obtained from `D` by deleting a single directed arc `(u, v)`. -/
abbrev deleteEdge (D : Digraph V) (u v : V) : Digraph V :=
  Digraph.deleteEdge D u v

/-- Definitional expansion of `deleteEdge`. -/
lemma deleteEdge_def (D : Digraph V) (u v : V) :
    deleteEdge D u v = ⟨fun a b ↦ D.Adj a b ∧ ¬ (a = u ∧ b = v)⟩ :=
  Digraph.deleteEdge_def D u v

/-- Adjacency characterization for `deleteEdge`. -/
@[grind =]
lemma deleteEdge_adj (D : Digraph V) (u v a b : V) :
    (deleteEdge D u v).Adj a b ↔ D.Adj a b ∧ ¬ (a = u ∧ b = v) :=
  Digraph.deleteEdge_adj D u v a b

/-- Deleting an arc yields a spanning subdigraph of `D`. -/
lemma deleteEdge_le (D : Digraph V) (u v : V) : deleteEdge D u v ≤ D :=
  Digraph.deleteEdge_le D u v

/-- A vertex `u` has a redundant outgoing edge in `D` if removing some outgoing arc `(u, v)`
leaves the reachability relation `Reachable D` unchanged. -/
def HasRedundantOutgoingEdge (D : Digraph V) (u : V) : Prop :=
  ∃ v : V, D.Adj u v ∧ ∀ x y : V, Reachable (deleteEdge D u v) x y ↔ Reachable D x y

/-- Definitional expansion of `HasRedundantOutgoingEdge`. -/
lemma hasRedundantOutgoingEdge_def (D : Digraph V) (u : V) :
    HasRedundantOutgoingEdge D u =
      ∃ v : V, D.Adj u v ∧ ∀ x y : V, Reachable (deleteEdge D u v) x y ↔ Reachable D x y := by
  unfold HasRedundantOutgoingEdge; rfl

/-- Characterization of `HasRedundantOutgoingEdge`. -/
@[simp, grind =]
lemma hasRedundantOutgoingEdge_iff {D : Digraph V} {u : V} :
    HasRedundantOutgoingEdge D u ↔
      ∃ v : V, D.Adj u v ∧ ∀ x y : V, Reachable (deleteEdge D u v) x y ↔ Reachable D x y := by
  unfold HasRedundantOutgoingEdge; rfl

/-- A digraph `D` contains redundant information (Def. 6.3) if the transitive reduction of its
quotient strict reachability relation `SymQuot.strictRel D` is not unique. -/
def ContainsRedundantInfo (D : Digraph V) : Prop :=
  ¬ ∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F

/-- Definitional expansion of `ContainsRedundantInfo`. -/
lemma containsRedundantInfo_def (D : Digraph V) :
    ContainsRedundantInfo D =
      ¬ ∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F := by
  unfold ContainsRedundantInfo; rfl

/-- Characterization of `ContainsRedundantInfo`. -/
@[simp, grind =]
lemma containsRedundantInfo_iff {D : Digraph V} :
    ContainsRedundantInfo D ↔
      ¬ ∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F := by
  unfold ContainsRedundantInfo; rfl

private lemma reachable_deleteEdge_of_not_reach_right {D : Digraph V} {u v a b : V}
    (hab : Reachable D a b) (hnot : ¬ Reachable D v b) :
    Reachable (deleteEdge D u v) a b := by
  rw [reachable_iff] at hab ⊢
  induction hab with
  | refl => exact ReflTransGen.refl
  | @tail c d _ hcd ih =>
    have hcnot : ¬ Reachable D v c := fun hvc ↦ hnot (hvc.trans (Reachable.single hcd))
    exact (ih hcnot).tail
      ((deleteEdge_adj D u v c d).mpr ⟨hcd, fun ⟨_, heq⟩ ↦ hnot (heq ▸ reachable_refl D d)⟩)

private lemma reachable_deleteEdge_of_not_reach_left {D : Digraph V} {u v a b : V}
    (hab : Reachable D a b) (hnot : ¬ Reachable D a u) :
    Reachable (deleteEdge D u v) a b := by
  suffices haux : ∀ x : V, ReflTransGen D.Adj x b → ¬ Reachable D x u →
      ReflTransGen (deleteEdge D u v).Adj x b from
    reachable_iff.mpr (haux a (reachable_iff.mp hab) hnot)
  intro x hxb
  refine ReflTransGen.head_induction_on hxb (fun _ ↦ ReflTransGen.refl) ?_
  intro c d hcd _ ih hcnot
  have hdnot : ¬ Reachable D d u := fun hdu ↦ hcnot ((Reachable.single hcd).trans hdu)
  exact ReflTransGen.head
    ((deleteEdge_adj D u v c d).mpr ⟨hcd, fun ⟨heq, _⟩ ↦ hcnot (heq ▸ reachable_refl D c)⟩)
    (ih hdnot)

private lemma reachable_deleteEdge_of_bypass {D : Digraph V} {u v : V}
    (hdel_uv : Reachable (deleteEdge D u v) u v) (x y : V) :
    Reachable (deleteEdge D u v) x y ↔ Reachable D x y := by
  refine ⟨Digraph.Reachable.mono (deleteEdge_le D u v), fun hxy ↦ ?_⟩
  rw [reachable_iff] at hxy ⊢
  induction hxy with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih =>
    by_cases heq : a = u ∧ b = v
    · rcases heq with ⟨rfl, rfl⟩; exact ih.trans (reachable_iff.mp hdel_uv)
    · exact ih.tail ((deleteEdge_adj D u v a b).mpr ⟨hab, heq⟩)

/-- Edge-removability theorem: in an acyclic digraph `D`, deleting an arc `(u, v)` preserves all
reachability relations if and only if there is an intermediate vertex `w ≠ u, v` reachable from
`u` and reaching `v`. -/
theorem reachable_deleteEdge_iff_exists_between {D : Digraph V} (hacyc : D.IsAcyclic)
    {u v : V} (huv : D.Adj u v) :
    (∀ x y : V, Reachable (deleteEdge D u v) x y ↔ Reachable D x y) ↔
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v :=
  Digraph.reachable_deleteEdge_iff_exists_between hacyc huv

/-- In an acyclic digraph, a vertex `u` has a redundant outgoing edge iff there exist `v` and an
intermediate vertex `w ≠ u, v` with `D.Adj u v`, `Reachable D u w`, and `Reachable D w v`. -/
theorem hasRedundantOutgoingEdge_iff_of_isAcyclic {D : Digraph V} (hacyc : D.IsAcyclic)
    {u : V} :
    HasRedundantOutgoingEdge D u ↔
      ∃ v : V, D.Adj u v ∧ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v := by
  rw [hasRedundantOutgoingEdge_iff]
  exact exists_congr fun v ↦ and_congr_right fun huv ↦
    reachable_deleteEdge_iff_exists_between hacyc huv

/-- Corollary 6.4 (finite quotient redundancy equivalence): when `SymQuot D` is finite, `D`
contains no redundant information iff the transitive reduction of `SymQuot.strictRel D` is unique
iff `SymQuot.IsAcyclic D` holds (in which case `CovBy` is the unique transitive reduction). -/
theorem not_containsRedundantInfo_iff_of_finite (D : Digraph V) [Finite (SymQuot D)] :
    ¬ ContainsRedundantInfo D ↔ SymQuot.IsAcyclic D := by
  rw [containsRedundantInfo_iff, not_not]
  refine ⟨fun ⟨F, hF, _⟩ ↦ SymQuot.isAcyclic_of_isTransitiveReduction hF, fun hacyc ↦ ?_⟩
  let _ := SymQuot.partialOrderOfIsAcyclic D hacyc
  have hTR := SymQuot.covBy_isTransitiveReduction_of_finite D hacyc
  exact ⟨(· ⋖ ·), hTR.1, hTR.2⟩

/-- **Corollary (Section 6.3, 3-way quotient redundancy equivalence)**: when `SymQuot D` is
finite, the following three conditions are equivalent:
1. `¬ ContainsRedundantInfo D`,
2. `∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F`,
3. `∃ hacyc : SymQuot.IsAcyclic D, IsTransitiveReduction (SymQuot.strictRel D)
   (@CovBy (SymQuot D) (SymQuot.partialOrderOfIsAcyclic D hacyc).toLT)` (with `CovBy` unique). -/
theorem cor_no_redundantInfo_iff_of_finite (D : Digraph V) [Finite (SymQuot D)] :
    (¬ ContainsRedundantInfo D ↔
        ∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F) ∧
      ((∃! F : SymQuot D → SymQuot D → Prop, IsTransitiveReduction (SymQuot.strictRel D) F) ↔
        ∃ hacyc : SymQuot.IsAcyclic D,
          IsTransitiveReduction (SymQuot.strictRel D)
            (@CovBy (SymQuot D) (SymQuot.partialOrderOfIsAcyclic D hacyc).toLT) ∧
          ∀ F : SymQuot D → SymQuot D → Prop,
            IsTransitiveReduction (SymQuot.strictRel D) F →
              F = @CovBy (SymQuot D) (SymQuot.partialOrderOfIsAcyclic D hacyc).toLT) := by
  refine ⟨containsRedundantInfo_iff.not_left, ⟨fun ⟨F, hF, _⟩ ↦ ?_, fun ⟨_, hTR, huniq⟩ ↦ ?_⟩⟩
  · have hacyc := SymQuot.isAcyclic_of_isTransitiveReduction hF
    have hcov := SymQuot.covBy_isTransitiveReduction_of_finite D hacyc
    exact ⟨hacyc, hcov.1, hcov.2⟩
  · exact ⟨_, hTR, huniq⟩

/-- **Vertex-level redundancy characterization (Sec. 6.3)**: for any finite acyclic digraph `D`,
no vertex has a redundant outgoing edge if and only if `D` is its own digraph transitive
reduction. -/
theorem forall_not_hasRedundantOutgoingEdge_iff_isDigraphTransitiveReduction_self
    [Finite V] {D : Digraph V} (hacyc : D.IsAcyclic) :
    (∀ u : V, ¬ HasRedundantOutgoingEdge D u) ↔ IsDigraphTransitiveReduction D D := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableRel D.Adj := Classical.decRel D.Adj
  have hTR := Digraph.finiteCandidateReduction_isDigraphTransitiveReduction hacyc
  rw [Digraph.finiteCandidateReduction_eq_minimalEdges] at hTR
  constructor
  · intro hno
    have hDeq : D = Digraph.minimalEdges D := by
      refine le_antisymm (fun u v huv ↦ (Digraph.minimalEdges_adj D u v).mpr ⟨huv, ?_⟩)
        (Digraph.minimalEdges_le D)
      rintro ⟨w, hwu, hwv, huw, hwv_r⟩
      exact hno u ((hasRedundantOutgoingEdge_iff_of_isAcyclic hacyc).mpr
        ⟨v, huv, w, hwu, hwv, huw, hwv_r⟩)
    nth_rw 2 [hDeq]
    exact hTR.1
  · intro hself u hred
    obtain ⟨v, huv, w, hwu, hwv, huw, hwv_r⟩ :=
      (hasRedundantOutgoingEdge_iff_of_isAcyclic hacyc).mp hred
    have hDeq : D = Digraph.minimalEdges D := hTR.2 D hself
    have huv' : (Digraph.minimalEdges D).Adj u v := hDeq ▸ huv
    exact ((Digraph.minimalEdges_adj D u v).mp huv').2 ⟨w, hwu, hwv, huw, hwv_r⟩

end GeneralizedCharacterization

section FiniteSCCReduction

variable {V : Type*}

/-- On a finite digraph `D`, `CovBy` on `D.SCC` is the unique transitive reduction of the strict
condensation order `TransGen D.condensation.Adj = (· < ·)`. -/
theorem condensation_covBy_isTransitiveReduction_of_finite [Finite V] (D : Digraph V) :
    IsTransitiveReduction (TransGen D.condensation.Adj) (· ⋖ ·) ∧
      ∀ F : D.SCC → D.SCC → Prop,
        IsTransitiveReduction (TransGen D.condensation.Adj) F → F = (· ⋖ ·) := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  have hlt : TransGen D.condensation.Adj = (· < ·) := by
    ext C₁ C₂; exact Digraph.transGen_condensation_iff_lt
  rw [hlt]
  exact ⟨Order.covBy_isTransitiveReduction_of_isIntervalFinite
      (Order.isIntervalFinite_of_finite D.SCC),
    fun _ hF ↦ Order.eq_covBy_of_isTransitiveReduction hF⟩

private lemma exists_witness_adj_of_covBy {D : Digraph V} {C₁ C₂ : D.SCC} (hcov : C₁ ⋖ C₂) :
    ∃ u v : V, D.toSCC u = C₁ ∧ D.toSCC v = C₂ ∧ D.Adj u v := by
  have hle : (· ⋖ · : D.SCC → D.SCC → Prop) ≤ D.condensation.Adj :=
    Order.covBy_le_of_transGen_eq_lt (by ext A B; exact Digraph.transGen_condensation_iff_lt)
  exact ((Digraph.condensation_adj D C₁ C₂).mp (hle C₁ C₂ hcov)).2

private lemma exists_cross_edge_of_reachable_eq {D H : Digraph V} (hle : H ≤ D)
    (hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v)
    {C₁ C₂ : D.SCC} (hcov : C₁ ⋖ C₂) :
    ∃ u v : V, D.toSCC u = C₁ ∧ D.toSCC v = C₂ ∧ H.Adj u v := by
  obtain ⟨x, hx⟩ := C₁.carrier_nonempty
  obtain ⟨y, hy⟩ := C₂.carrier_nonempty
  rw [Digraph.SCC.mem_carrier] at hx hy
  have hHx := (hreach x y).mpr
    (reachable_iff.mpr (Digraph.toSCC_le_iff.mp (hx.symm ▸ hy.symm ▸ hcov.le)))
  have hstep : ∀ {a b : V}, ReflTransGen H.Adj a b → C₁ ≤ D.toSCC a → D.toSCC b ≤ C₂ →
      D.toSCC a < D.toSCC b → ∃ u v : V, D.toSCC u = C₁ ∧ D.toSCC v = C₂ ∧ H.Adj u v := by
    intro a b hab
    induction hab with
    | refl => intro _ _ hlt; exact (lt_irrefl _ hlt).elim
    | @tail a' b' haa' ha'b' ih =>
      intro hCa hCb hlt
      have hCa' := Digraph.toSCC_le_iff.mpr (ReflTransGen.mono hle _ _ haa')
      rcases eq_or_lt_of_le (Digraph.toSCC_le_of_adj (hle ha'b')) with heq | hlt'
      · exact ih hCa (heq.symm ▸ hCb) (heq ▸ hlt)
      · have h1 : D.toSCC a' = C₁ := (hCa.trans hCa').eq_or_lt.elim Eq.symm fun h ↦
          (hcov.2 h (hlt'.trans_le hCb)).elim
        have h2 : D.toSCC b' = C₂ := hCb.eq_or_lt.elim id fun h ↦
          (hcov.2 (h1 ▸ hlt') h).elim
        exact ⟨a', b', h1, h2, ha'b'⟩
  exact hstep (reachable_iff.mp hHx) (hx ▸ le_rfl) (hy ▸ le_rfl)
    (hx.symm ▸ hy.symm ▸ hcov.lt)

private lemma reachable_internal_of_reachable_eq {D H : Digraph V} (hle : H ≤ D)
    (hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v) {u v : V}
    (heq : D.toSCC u = D.toSCC v) :
    Reachable (⟨fun a b ↦ H.Adj a b ∧ D.toSCC a = D.toSCC b⟩ : Digraph V) u v := by
  have hHuv := (hreach u v).mpr (reachable_iff.mpr (Digraph.toSCC_le_iff.mp heq.le))
  have haux : ∀ {a b : V}, ReflTransGen H.Adj a b → D.toSCC u ≤ D.toSCC a →
      D.toSCC b ≤ D.toSCC u →
      ReflTransGen (⟨fun x y ↦ H.Adj x y ∧ D.toSCC x = D.toSCC y⟩ : Digraph V).Adj a b := by
    intro a b hab
    induction hab with
    | refl => intro _ _; exact ReflTransGen.refl
    | @tail c d hac hcd ih =>
      intro hua hdu
      have hcd_le := Digraph.toSCC_le_of_adj (hle hcd)
      have huc := hua.trans (Digraph.toSCC_le_iff.mpr (ReflTransGen.mono hle _ _ hac))
      exact (ih hua (hcd_le.trans hdu)).tail ⟨hcd, le_antisymm hcd_le (hdu.trans huc)⟩
  exact reachable_iff.mpr (haux (reachable_iff.mp hHuv) le_rfl heq.ge)

/-- Lifting from `D.SCC` to `V` (Appendix finite uniqueness): choosing one witnessing arc
`(u', v')` in `D` for each cover pair `C₁ ⋖ C₂` of `D.SCC`, together with internal SCC arcs of
`D`, yields a spanning subdigraph `H ≤ D` preserving reachability that is minimal across distinct
SCCs. -/
theorem exists_lift_covBy_reachable_of_finite [Finite V] (D : Digraph V) :
    ∃ H : Digraph V, H ≤ D ∧ (∀ u v : V, Reachable H u v ↔ Reachable D u v) ∧
      (∀ u v : V, D.toSCC u ≠ D.toSCC v → H.Adj u v →
        ∀ H' : Digraph V, H' ≤ H → (∀ a b : V, Reachable H' a b ↔ Reachable D a b) →
          H'.Adj u v) := by
  classical
  let witness (C₁ C₂ : D.SCC) (hcov : C₁ ⋖ C₂) : V × V :=
    let h := exists_witness_adj_of_covBy hcov
    (h.choose, h.choose_spec.choose)
  let H : Digraph V :=
    ⟨fun u v ↦ D.Adj u v ∧
      (D.toSCC u = D.toSCC v ∨
        ∃ C₁ C₂ : D.SCC, ∃ hcov : C₁ ⋖ C₂, D.toSCC u = C₁ ∧ D.toSCC v = C₂ ∧
          witness C₁ C₂ hcov = (u, v))⟩
  have hHD : H ≤ D := fun _ _ h ↦ h.1
  have hSCC : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  have hcov_tr : TransGen (· ⋖ · : D.SCC → D.SCC → Prop) = (· < ·) :=
    Order.transGen_covBy_eq_lt_of_isIntervalFinite (Order.isIntervalFinite_of_finite D.SCC)
  have hle_same : (⟨fun a b ↦ D.Adj a b ∧ D.toSCC a = D.toSCC b⟩ : Digraph V) ≤ H :=
    fun _ _ h ↦ ⟨h.1, Or.inl h.2⟩
  have hreach_same : ∀ u v : V, D.toSCC u = D.toSCC v → Reachable H u v := fun u v heq ↦
    Digraph.Reachable.mono hle_same
      (reachable_internal_of_reachable_eq (H := D) le_rfl (fun _ _ ↦ Iff.rfl) heq)
  have hreach_cov : ∀ {C₁ C₂ : D.SCC} (hcov : C₁ ⋖ C₂) {a b : V},
      D.toSCC a = C₁ → D.toSCC b = C₂ → Reachable H a b := by
    intro C₁ C₂ hcov a b ha hb
    let h := exists_witness_adj_of_covBy hcov
    have hspec := h.choose_spec.choose_spec
    have hHu'v' : H.Adj h.choose h.choose_spec.choose :=
      ⟨hspec.2.2, Or.inr ⟨C₁, C₂, hcov, hspec.1, hspec.2.1, rfl⟩⟩
    exact (hreach_same a _ (ha.trans hspec.1.symm)).trans
      ((Reachable.single hHu'v').trans
        (hreach_same _ b (hspec.2.1.trans hb.symm)))
  have hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v := by
    intro u v
    refine ⟨Digraph.Reachable.mono hHD, fun h ↦ ?_⟩
    rcases eq_or_lt_of_le (Digraph.toSCC_le_iff.mpr (reachable_iff.mp h)) with heq | hlt
    · exact hreach_same u v heq
    · have hind : ∀ {C₁ C₂ : D.SCC}, TransGen (· ⋖ ·) C₁ C₂ →
          ∀ a b : V, D.toSCC a = C₁ → D.toSCC b = C₂ → Reachable H a b := by
        intro C₁ C₂ htr'
        induction htr' with
        | single hcov => exact fun a b ha hb ↦ hreach_cov hcov ha hb
        | @tail C₂ _ _ hcov ih =>
          intro a b ha hb
          obtain ⟨c, hc⟩ := C₂.carrier_nonempty
          rw [Digraph.SCC.mem_carrier] at hc
          exact (ih a c ha hc).trans (hreach_cov hcov hc hb)
      exact hind (hcov_tr ▸ hlt) u v rfl rfl
  refine ⟨H, hHD, hreach, fun u v hne huv H' hH'H hreach' ↦ ?_⟩
  rcases huv.2 with heq | ⟨C₁, C₂, hcov, hu, hv, hw⟩
  · exact (hne heq).elim
  · obtain ⟨a, b, ha, hb, hH'ab⟩ :=
      exists_cross_edge_of_reachable_eq (hH'H.trans hHD) hreach' hcov
    rcases (hH'H hH'ab).2 with heqab | ⟨C₁', C₂', hcov', ha', hb', hw'⟩
    · exact (hcov.ne (ha.symm.trans (heqab.trans hb))).elim
    · have hc1 : C₁ = C₁' := ha.symm.trans ha'
      have hc2 : C₂ = C₂' := hb.symm.trans hb'
      subst hc1 hc2
      have hpair : (a, b) = (u, v) := hw'.symm.trans hw
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact hH'ab

/-- Existence of a full `IsDigraphTransitiveReduction D H` for every finite digraph `D`. -/
theorem exists_isDigraphTransitiveReduction_of_finite [Finite V] (D : Digraph V) :
    ∃ H : Digraph V, IsDigraphTransitiveReduction D H := by
  classical
  have : Finite (Digraph V) := Finite.of_injective Digraph.Adj Digraph.adj_injective
  let S : Set (Digraph V) :=
    {H : Digraph V | H ≤ D ∧ ∀ u v : V, Reachable H u v ↔ Reachable D u v}
  obtain ⟨H, hHS, hmin⟩ := (Set.toFinite S).exists_minimalFor id S ⟨D, le_rfl, fun _ _ ↦ Iff.rfl⟩
  refine ⟨H, ?_⟩
  rw [isDigraphTransitiveReduction_iff]
  exact ⟨hHS.1, hHS.2, fun H' hH'H hreach' ↦
    le_antisymm hH'H (hmin ⟨hH'H.trans hHS.1, hreach'⟩ hH'H)⟩

/-- For any digraph `D`, every `IsDigraphTransitiveReduction D H` has cross-SCC arcs precisely
over covering pairs `D.toSCC u ⋖ D.toSCC v`, with a unique cross-SCC arc per cover pair. -/
theorem isDigraphTransitiveReduction_cross_scc_unique {D H : Digraph V}
    (hTR : IsDigraphTransitiveReduction D H) :
    (∀ u v : V, D.toSCC u ≠ D.toSCC v → H.Adj u v → D.toSCC u ⋖ D.toSCC v) ∧
      (∀ C₁ C₂ : D.SCC, C₁ ⋖ C₂ →
        ∃! p : V × V, D.toSCC p.1 = C₁ ∧ D.toSCC p.2 = C₂ ∧ H.Adj p.1 p.2) := by
  rw [isDigraphTransitiveReduction_iff] at hTR
  rcases hTR with ⟨hHD, hreach, hmin⟩
  have hcross_cov : ∀ u v : V, D.toSCC u ≠ D.toSCC v → H.Adj u v → D.toSCC u ⋖ D.toSCC v := by
    intro u v hne huv
    by_contra hncov
    obtain ⟨C, huC, hCv⟩ := exists_lt_lt_of_not_covBy
      (lt_of_le_of_ne (Digraph.toSCC_le_of_adj (hHD huv)) hne) hncov
    obtain ⟨w, hw⟩ := C.carrier_nonempty
    rw [Digraph.SCC.mem_carrier] at hw
    have hHuw := (hreach u w).mpr (reachable_iff.mpr (Digraph.toSCC_le_iff.mp (hw ▸ huC.le)))
    have hHwv := (hreach w v).mpr (reachable_iff.mpr (Digraph.toSCC_le_iff.mp (hw ▸ hCv.le)))
    have hnot_vw : ¬ Reachable H v w := fun hvw ↦
      hCv.not_ge (hw ▸ Digraph.toSCC_le_iff.mpr
        (Digraph.reachable_iff.mp (Digraph.Reachable.mono hHD hvw)))
    have hnot_wu : ¬ Reachable H w u := fun hwu ↦
      huC.not_ge (hw ▸ Digraph.toSCC_le_iff.mpr
        (Digraph.reachable_iff.mp (Digraph.Reachable.mono hHD hwu)))
    have hdel_uv := (reachable_deleteEdge_of_not_reach_right hHuw hnot_vw).trans
      (reachable_deleteEdge_of_not_reach_left hHwv hnot_wu)
    have hreach' : ∀ a b : V, Reachable (deleteEdge H u v) a b ↔ Reachable D a b := fun a b ↦
      (reachable_deleteEdge_of_bypass hdel_uv a b).trans (hreach a b)
    have heq := hmin (deleteEdge H u v) (deleteEdge_le H u v) hreach'
    have hnot : ¬ (deleteEdge H u v).Adj u v :=
      fun h ↦ ((deleteEdge_adj H u v u v).mp h).2 ⟨rfl, rfl⟩
    rw [heq] at hnot
    exact hnot huv
  refine ⟨hcross_cov, fun C₁ C₂ hcov ↦ ?_⟩
  obtain ⟨u, v, hu, hv, huv⟩ := exists_cross_edge_of_reachable_eq hHD hreach hcov
  refine ⟨(u, v), ⟨hu, hv, huv⟩, fun ⟨u', v'⟩ ⟨hu', hv', hu'v'⟩ ↦ ?_⟩
  by_contra hne
  have hsub_le : (⟨fun a b ↦ H.Adj a b ∧ D.toSCC a = D.toSCC b⟩ : Digraph V) ≤
      deleteEdge H u' v' := fun a b ⟨hab, heq⟩ ↦
    (deleteEdge_adj H u' v' a b).mpr
      ⟨hab, fun ⟨h1, h2⟩ ↦ hcov.ne (hu'.symm.trans ((h1 ▸ h2 ▸ heq).trans hv'))⟩
  have hdel1 := Digraph.Reachable.mono hsub_le
    (reachable_internal_of_reachable_eq hHD hreach (hu'.trans hu.symm))
  have hdel2 := Digraph.Reachable.mono hsub_le
    (reachable_internal_of_reachable_eq hHD hreach (hv.trans hv'.symm))
  have hdel_uv : (deleteEdge H u' v').Adj u v :=
    (deleteEdge_adj H u' v' u v).mpr ⟨huv, fun h ↦ hne (Prod.ext h.1.symm h.2.symm)⟩
  have hreach' : ∀ a b : V, Reachable (deleteEdge H u' v') a b ↔ Reachable D a b := fun a b ↦
    (reachable_deleteEdge_of_bypass (hdel1.trans ((Reachable.single hdel_uv).trans hdel2))
      a b).trans (hreach a b)
  have heq := hmin (deleteEdge H u' v') (deleteEdge_le H u' v') hreach'
  have hnot : ¬ (deleteEdge H u' v').Adj u' v' :=
    fun h ↦ ((deleteEdge_adj H u' v' u' v').mp h).2 ⟨rfl, rfl⟩
  rw [heq] at hnot
  exact hnot hu'v'

end FiniteSCCReduction

end Papers.arxiv_2606_26582
