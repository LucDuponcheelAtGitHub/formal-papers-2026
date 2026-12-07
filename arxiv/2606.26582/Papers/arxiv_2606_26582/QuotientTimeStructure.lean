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
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components

import Mathlib.Data.Fintype.EquivFin

/-!
# Symmetric-Part Quotient and Finite Characterization

Formalization of Section 3 and Section 4 from
Shravan Luckraz, "Time Structure in Infinite Extensive Games" (`arXiv:2606.26582v3`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The core `SymQuot.preorder` and `SymQuot.partialOrder` definitions live in `Defs.lean`, and the
three TikZ extensive-form game counterexamples live in `FigureGamesCounterexamples.lean`.

## Main declarations

- Section 3: `SymQuot.le_iff_forall_rep`, `symQuot_antisymm_iff`,
  `symQuot_isAcyclic_iff_reachable_symRel`, `symQuotToSCC`, `scc_le_antisymm`,
  `exists_fin_three_symQuot_not_antisymm`, `IsWeakTimeStructure.toSymQuot`,
  `IsWeakTimeStructure.le_of_symQuot_le`, `IsWeakTimeStructure.lt_of_symQuot_strictRel`.
- Section 4: `exists_isWeakTimeStructure_iff_symQuot_isAcyclic`,
  `exists_isStrongTimeStructure_iff_isAcyclic`, `SymQuot.coverDigraph`,
  `SymQuot.isDigraphTransitiveReduction_coverDigraph`, `SymQuot.liftedCoverSubdigraph`,
  `exists_minimal_classLevel_subdigraph`, `reachability_liftedCover_sup_internal`.
-/

public section

namespace Papers.arxiv_2606_26582

open Function Relation

section QuotientOrderAndAntisymmetry

variable {V : Type*}

/-- Independence of representatives for `SymQuot.le`: `x ≼ y` holds if and only if every pair
of representatives `(u, v)` with `u ∈ x` and `v ∈ y` satisfies `Reachable D u v`. -/
theorem SymQuot.le_iff_forall_rep {D : Digraph V} {x y : SymQuot D} :
    SymQuot.le D x y ↔
      ∀ u v : V, SymQuot.mk D u = x → SymQuot.mk D v = y → Reachable D u v := by
  induction x using SymQuot.ind with
  | h u₀ =>
    induction y using SymQuot.ind with
    | h v₀ =>
      rw [SymQuot.le_mk_iff]
      refine ⟨fun h u v hu hv ↦ ?_, fun h ↦ h u₀ v₀ rfl rfl⟩
      have hu' := (symRel_reachable (SymQuot.mk_eq_mk_iff.mp hu)).1
      have hv' := (symRel_reachable (SymQuot.mk_eq_mk_iff.mp hv)).2
      exact hu'.trans (h.trans hv')

/-- Exact characterization of antisymmetry on `SymQuot D`: `SymQuot.le D` is antisymmetric if
and only if mutual reachability in `D` collapses into `symRel D`, i.e. every strongly connected
component of `D` is a single `symRel`-equivalence class. -/
theorem symQuot_antisymm_iff (D : Digraph V) :
    (∀ x y : SymQuot D, SymQuot.le D x y → SymQuot.le D y x → x = y) ↔
      (∀ u v : V, Reachable D u v → Reachable D v u → symRel D u v) := by
  constructor
  · intro hanti u v huv hvu
    exact SymQuot.mk_eq_mk_iff.mp (hanti (SymQuot.mk D u) (SymQuot.mk D v)
      (SymQuot.le_mk_iff.mpr huv) (SymQuot.le_mk_iff.mpr hvu))
  · intro h x y hxy hyx
    induction x using SymQuot.ind with
    | h u =>
      induction y using SymQuot.ind with
      | h v =>
        exact SymQuot.sound (h u v (SymQuot.le_mk_iff.mp hxy) (SymQuot.le_mk_iff.mp hyx))

/-- `SymQuot.IsAcyclic D` holds if and only if mutual reachability implies `symRel`-equivalence.
-/
theorem symQuot_isAcyclic_iff_reachable_symRel (D : Digraph V) :
    SymQuot.IsAcyclic D ↔ ∀ u v : V, Reachable D u v → Reachable D v u → symRel D u v :=
  SymQuot.isAcyclic_iff_antisymm.trans (symQuot_antisymm_iff D)

/-- Every `symRel`-equivalence class is contained in a single strongly connected component. -/
lemma toSCC_eq_of_symRel {D : Digraph V} {u v : V} (h : symRel D u v) :
    D.toSCC u = D.toSCC v := by
  obtain ⟨huv, hvu⟩ := symRel_reachable h
  exact D.toSCC_eq_iff.mpr ⟨reachable_iff.mp huv, reachable_iff.mp hvu⟩

/-- Canonical quotient projection from `SymQuot D` onto the strongly connected components
`D.SCC` of `D`. -/
def symQuotToSCC (D : Digraph V) : SymQuot D → D.SCC :=
  SymQuot.lift D.toSCC fun _ _ h ↦ toSCC_eq_of_symRel h

/-- Evaluation of `symQuotToSCC` on a class representative. -/
@[simp, grind =]
lemma symQuotToSCC_mk (D : Digraph V) (u : V) :
    symQuotToSCC D (SymQuot.mk D u) = D.toSCC u := by
  unfold symQuotToSCC
  exact SymQuot.lift_mk D.toSCC _ u

/-- `symQuotToSCC D` is surjective. -/
theorem symQuotToSCC_surjective (D : Digraph V) : Surjective (symQuotToSCC D) := by
  intro C
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C
  exact ⟨SymQuot.mk D u, symQuotToSCC_mk D u⟩

/-- `symQuotToSCC D` reflects and preserves reachability order between `SymQuot.le D` and
`D.SCC`. -/
theorem symQuotToSCC_le_iff (D : Digraph V) {x y : SymQuot D} :
    symQuotToSCC D x ≤ symQuotToSCC D y ↔ SymQuot.le D x y := by
  induction x using SymQuot.ind with
  | h u =>
    induction y using SymQuot.ind with
    | h v =>
      rw [symQuotToSCC_mk, symQuotToSCC_mk, D.toSCC_le_iff, SymQuot.le_mk_iff, reachable_iff]

/-- `SymQuot.le D` is antisymmetric if and only if `symQuotToSCC D` is injective. -/
theorem symQuotToSCC_injective_iff (D : Digraph V) :
    Injective (symQuotToSCC D) ↔
      ∀ x y : SymQuot D, SymQuot.le D x y → SymQuot.le D y x → x = y := by
  constructor
  · intro hinj x y hxy hyx
    exact hinj (le_antisymm ((symQuotToSCC_le_iff D).mpr hxy) ((symQuotToSCC_le_iff D).mpr hyx))
  · intro hanti x y hxy
    exact hanti x y ((symQuotToSCC_le_iff D).mp hxy.le) ((symQuotToSCC_le_iff D).mp hxy.ge)

/-- `SymQuot.le D` is antisymmetric if and only if every strongly connected component of `D` is
a single `symRel`-equivalence class. -/
theorem symQuot_antisymm_iff_scc_eq_symRel (D : Digraph V) :
    (∀ x y : SymQuot D, SymQuot.le D x y → SymQuot.le D y x → x = y) ↔
      (∀ u v : V, D.toSCC u = D.toSCC v → symRel D u v) := by
  rw [symQuot_antisymm_iff]
  refine ⟨fun h u v heq ↦ ?_, fun h u v huv hvu ↦ h u v ?_⟩
  · obtain ⟨huv, hvu⟩ := D.toSCC_eq_iff.mp heq
    exact h u v (reachable_iff.mpr huv) (reachable_iff.mpr hvu)
  · exact D.toSCC_eq_iff.mpr ⟨reachable_iff.mp huv, reachable_iff.mp hvu⟩

/-- Unconditional antisymmetry of the reachability order on `D.SCC`. -/
theorem scc_le_antisymm (D : Digraph V) :
    ∀ C₁ C₂ : D.SCC, C₁ ≤ C₂ → C₂ ≤ C₁ → C₁ = C₂ :=
  fun _ _ h₁ h₂ ↦ le_antisymm h₁ h₂

/-- Explicit counterexample on `Fin 3` (the directed 3-cycle) showing that `SymQuot.le D` need
not be antisymmetric and `(SymQuot.preorder D).lt` can differ strictly from
`SymQuot.strictRel D`. -/
theorem exists_fin_three_symQuot_not_antisymm :
    ∃ D : Digraph (Fin 3),
      ∃ x y : SymQuot D,
        SymQuot.le D x y ∧ SymQuot.le D y x ∧ x ≠ y ∧
        SymQuot.strictRel D x y ∧ ¬ (SymQuot.preorder D).lt x y := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hsym : ∀ u v : Fin 3, SymGen D u v → u = v := by
    rintro u v h
    rw [symGen_iff] at h
    rcases h with rfl | ⟨huv, hvu⟩
    · rfl
    · change v = u + 1 at huv; change u = v + 1 at hvu
      fin_cases u <;> fin_cases v <;> contradiction
  have hrel : ∀ u v : Fin 3, symRel D u v → u = v := by
    intro u v h
    rw [symRel_iff] at h
    induction h with
    | rel _ _ hxy => exact hsym _ _ hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let x := SymQuot.mk D 0
  let y := SymQuot.mk D 1
  have hxy : SymQuot.le D x y := SymQuot.le_of_adj (show D.Adj 0 1 from rfl)
  have hyx : SymQuot.le D y x := SymQuot.le_mk_iff.mpr
    ((Reachable.single (show D.Adj 1 2 from rfl)).trans
      (Reachable.single (show D.Adj 2 0 from rfl)))
  have hne : x ≠ y := fun h ↦ by
    have := hrel 0 1 (SymQuot.mk_eq_mk_iff.mp h)
    omega
  refine ⟨D, x, y, hxy, hyx, hne, SymQuot.strictRel_iff.mpr ⟨hxy, hne⟩, fun hlt ↦ ?_⟩
  rw [SymQuot.preorder_lt_iff] at hlt
  exact hlt.2 hyx

end QuotientOrderAndAntisymmetry

section WeakTimeLifting

variable {V : Type*}

/-- Lift a weak time structure `f : V → ℝ` to a real-valued function on `SymQuot D`. -/
def IsWeakTimeStructure.toSymQuot {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) : SymQuot D → ℝ :=
  SymQuot.lift f fun _ _ h ↦ hf.eq_of_symRel h

/-- Definitional expansion of `IsWeakTimeStructure.toSymQuot`. -/
lemma IsWeakTimeStructure.toSymQuot_def {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) :
    hf.toSymQuot = SymQuot.lift f fun _ _ h ↦ hf.eq_of_symRel h := by
  unfold IsWeakTimeStructure.toSymQuot
  rfl

/-- Evaluation of `IsWeakTimeStructure.toSymQuot` on a class representative. -/
@[simp, grind =]
lemma IsWeakTimeStructure.toSymQuot_mk {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) (u : V) :
    hf.toSymQuot (SymQuot.mk D u) = f u := by
  unfold IsWeakTimeStructure.toSymQuot
  exact SymQuot.lift_mk f _ u

/-- A weak time structure is monotone along directed reachability in `D`. -/
theorem IsWeakTimeStructure.le_of_reachable {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) {u v : V} (h : Reachable D u v) : f u ≤ f v := by
  have hmono := (isWeakTimeStructure_iff.mp hf).1
  rw [reachable_iff] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (hmono hadj)

/-- A weak time structure increases strictly along any directed walk between distinct
`symRel`-equivalence classes. -/
theorem IsWeakTimeStructure.lt_of_reachable_of_ne_mk {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) {u v : V} (h : Reachable D u v)
    (hne : SymQuot.mk D u ≠ SymQuot.mk D v) : f u < f v := by
  have hprops := isWeakTimeStructure_iff.mp hf
  rw [reachable_iff] at h
  induction h with
  | refl => exact (hne rfl).elim
  | @tail b c hab hbc ih =>
    by_cases hcb : SymQuot.mk D u = SymQuot.mk D b
    · have hneq : SymQuot.mk D b ≠ SymQuot.mk D c := fun h' ↦ hne (hcb.trans h')
      rw [hf.eq_of_symRel (SymQuot.mk_eq_mk_iff.mp hcb)]
      exact hprops.2 hneq hbc
    · exact lt_of_lt_of_le (ih hcb) (hprops.1 hbc)

/-- A weak time structure lifted to `SymQuot D` is monotone along `SymQuot.le D`. -/
theorem IsWeakTimeStructure.le_of_symQuot_le {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) {x y : SymQuot D} (h : SymQuot.le D x y) :
    hf.toSymQuot x ≤ hf.toSymQuot y := by
  induction x using SymQuot.ind with
  | h u =>
    induction y using SymQuot.ind with
    | h v =>
      rw [hf.toSymQuot_mk, hf.toSymQuot_mk]
      exact hf.le_of_reachable (SymQuot.le_mk_iff.mp h)

/-- A weak time structure lifted to `SymQuot D` is strictly monotone along
`SymQuot.strictRel D`. -/
theorem IsWeakTimeStructure.lt_of_symQuot_strictRel {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) {x y : SymQuot D} (h : SymQuot.strictRel D x y) :
    hf.toSymQuot x < hf.toSymQuot y := by
  induction x using SymQuot.ind with
  | h u =>
    induction y using SymQuot.ind with
    | h v =>
      rw [hf.toSymQuot_mk, hf.toSymQuot_mk]
      rw [SymQuot.strictRel_iff, SymQuot.le_mk_iff] at h
      exact hf.lt_of_reachable_of_ne_mk h.1 h.2

/-- Existence of a weak time structure on `D` implies acyclicity of `SymQuot D`. -/
theorem IsWeakTimeStructure.symQuot_isAcyclic {D : Digraph V} {f : V → ℝ}
    (hf : IsWeakTimeStructure D f) : SymQuot.IsAcyclic D := by
  rw [SymQuot.isAcyclic_def]
  intro x hx
  have hlt : ∀ {a b : SymQuot D}, TransGen (SymQuot.strictRel D) a b →
      hf.toSymQuot a < hf.toSymQuot b := by
    intro a b hab
    induction hab with
    | single h => exact hf.lt_of_symQuot_strictRel h
    | tail _ hbc ih => exact ih.trans (hf.lt_of_symQuot_strictRel hbc)
  exact lt_irrefl (hf.toSymQuot x) (hlt hx)

/-- Any function on `SymQuot D` strictly increasing along `SymQuot.strictRel D` lifts back to a
weak time structure on `D`. -/
theorem isWeakTimeStructure_of_strictMono_symQuot {D : Digraph V} {g : SymQuot D → ℝ}
    (hg : ∀ ⦃x y : SymQuot D⦄, SymQuot.strictRel D x y → g x < g y) :
    IsWeakTimeStructure D (fun v ↦ g (SymQuot.mk D v)) := by
  rw [isWeakTimeStructure_iff]
  refine ⟨fun u v huv ↦ ?_, fun u v hne huv ↦ hg (SymQuot.strictRel_of_adj hne huv)⟩
  by_cases heq : SymQuot.mk D u = SymQuot.mk D v
  · rw [heq]
  · exact (hg (SymQuot.strictRel_of_adj heq huv)).le

end WeakTimeLifting

section FiniteCharacterization

variable {V : Type*}

/-- **Finite corrected characterization (weak time structures)**: on a finite vertex type, a
digraph `D` admits a weak time structure if and only if `SymQuot.IsAcyclic D` holds. -/
theorem exists_isWeakTimeStructure_iff_symQuot_isAcyclic [Finite V] (D : Digraph V) :
    (∃ f : V → ℝ, IsWeakTimeStructure D f) ↔ SymQuot.IsAcyclic D := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf.symQuot_isAcyclic
  · intro hacyc
    have hfin : Finite (SymQuot D) :=
      Finite.of_surjective (SymQuot.mk D) (SymQuot.mk_surjective D)
    let _ : Fintype (SymQuot D) := Fintype.ofFinite (SymQuot D)
    obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp (SymQuot.isAcyclic_iff.mp hacyc)
    let g : SymQuot D → ℝ := fun x ↦ (σ x : ℝ)
    refine ⟨fun v ↦ g (SymQuot.mk D v),
      isWeakTimeStructure_of_strictMono_symQuot fun x y hxy ↦ ?_⟩
    exact Nat.cast_lt.mpr (hσ (SymQuot.toDigraph_adj.mpr hxy))

/-- **Finite strong time-structure characterization**: on a finite vertex type, a digraph `D`
admits a strong time structure if and only if `D` itself is acyclic. -/
theorem exists_isStrongTimeStructure_iff_isAcyclic [Finite V] (D : Digraph V) :
    (∃ f : V → ℝ, IsStrongTimeStructure D f) ↔ D.IsAcyclic := by
  constructor
  · rintro ⟨f, hf⟩ v hv
    have hstr := isStrongTimeStructure_iff.mp hf
    have hlt : ∀ {a b : V}, TransGen D.Adj a b → f a < f b := by
      intro a b hab
      induction hab with
      | single h => exact hstr h
      | tail _ hbc ih => exact ih.trans (hstr hbc)
    exact lt_irrefl (f v) (hlt hv)
  · intro hacyc
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
    refine ⟨fun v ↦ (σ v : ℝ), isStrongTimeStructure_iff.mpr fun u v huv ↦ ?_⟩
    exact Nat.cast_lt.mpr (hσ huv)

/-- The cover digraph on `SymQuot D`, having an arc `(x, y)` whenever `x ≺ y` (`strictRel`)
and no intermediate class `z` satisfies `x ≺ z ≺ y`. -/
def SymQuot.coverDigraph (D : Digraph V) : Digraph (SymQuot D) where
  Adj x y := SymQuot.strictRel D x y ∧
    ∀ z : SymQuot D, ¬ (SymQuot.strictRel D x z ∧ SymQuot.strictRel D z y)

/-- Definitional expansion of `SymQuot.coverDigraph`. -/
lemma SymQuot.coverDigraph_def (D : Digraph V) :
    SymQuot.coverDigraph D = ⟨fun x y ↦ SymQuot.strictRel D x y ∧
      ∀ z : SymQuot D, ¬ (SymQuot.strictRel D x z ∧ SymQuot.strictRel D z y)⟩ := by
  unfold SymQuot.coverDigraph
  rfl

/-- Adjacency characterization for `SymQuot.coverDigraph`. -/
@[simp, grind =]
lemma SymQuot.coverDigraph_adj {D : Digraph V} {x y : SymQuot D} :
    (SymQuot.coverDigraph D).Adj x y ↔
      SymQuot.strictRel D x y ∧
        ∀ z : SymQuot D, ¬ (SymQuot.strictRel D x z ∧ SymQuot.strictRel D z y) := by
  unfold SymQuot.coverDigraph
  rfl

/-- On an acyclic quotient, adjacency in `SymQuot.coverDigraph D` coincides with Mathlib's
cover relation `CovBy` for `SymQuot.partialOrder D h`. -/
theorem SymQuot.coverDigraph_adj_iff_covBy {D : Digraph V} (h : SymQuot.IsAcyclic D)
    {x y : SymQuot D} :
    (SymQuot.coverDigraph D).Adj x y ↔
      @CovBy (SymQuot D) (SymQuot.partialOrder D h).toLT x y := by
  let _ : PartialOrder (SymQuot D) := SymQuot.partialOrder D h
  rw [SymQuot.coverDigraph_adj, covBy_iff_lt_and_eq_or_eq]
  simp only [SymQuot.partialOrder_lt, SymQuot.partialOrder_le]
  refine ⟨fun ⟨hxy, hno⟩ ↦ ⟨hxy, fun z hxz hzy ↦ ?_⟩,
    fun ⟨hxy, heq⟩ ↦ ⟨hxy, fun z ⟨hxz, hzy⟩ ↦ ?_⟩⟩
  · by_contra hnor
    push Not at hnor
    exact hno z ⟨SymQuot.strictRel_iff.mpr ⟨hxz, hnor.1.symm⟩,
      SymQuot.strictRel_iff.mpr ⟨hzy, hnor.2⟩⟩
  · rw [SymQuot.strictRel_iff] at hxz hzy
    rcases heq z hxz.1 hzy.1 with rfl | rfl
    · exact hxz.2 rfl
    · exact hzy.2 rfl

/-- When `V` is finite and `SymQuot.IsAcyclic D` holds, positive reachability along
`SymQuot.coverDigraph D` coincides with `SymQuot.strictRel D`. -/
theorem SymQuot.transGen_coverDigraph_iff_strictRel [Finite V] {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D) {x y : SymQuot D} :
    TransGen (SymQuot.coverDigraph D).Adj x y ↔ SymQuot.strictRel D x y := by
  constructor
  · intro h
    induction h with
    | single hadj => exact hadj.1
    | tail _ hadj ih =>
      have ih' := SymQuot.strictRel_iff.mp ih
      have hadj' := SymQuot.strictRel_iff.mp hadj.1
      refine SymQuot.strictRel_iff.mpr ⟨SymQuot.le_trans ih'.1 hadj'.1, fun heq ↦ ih'.2 ?_⟩
      subst heq
      exact (SymQuot.isAcyclic_iff_antisymm.mp hacyc) _ _ ih'.1 hadj'.1
  · intro hxy
    have hfin : Finite (SymQuot D) :=
      Finite.of_surjective (SymQuot.mk D) (SymQuot.mk_surjective D)
    let _ : Fintype (SymQuot D) := Fintype.ofFinite (SymQuot D)
    classical
    have hind : ∀ n : ℕ, ∀ a b : SymQuot D, SymQuot.strictRel D a b →
        (Finset.univ.filter fun z : SymQuot D ↦ SymQuot.le D a z ∧ SymQuot.le D z b).card ≤ n →
        TransGen (SymQuot.coverDigraph D).Adj a b := by
      intro n
      induction n with
      | zero =>
        intro a b hab hcard
        have hamem : a ∈ Finset.univ.filter fun z ↦ SymQuot.le D a z ∧ SymQuot.le D z b := by
          simp [(SymQuot.strictRel_iff.mp hab).1]
        have hpos := Finset.card_pos.mpr ⟨a, hamem⟩
        omega
      | succ n ih =>
        intro a b hab hcard
        by_cases hcov : (SymQuot.coverDigraph D).Adj a b
        · exact TransGen.single hcov
        · rw [SymQuot.coverDigraph_adj] at hcov
          push Not at hcov
          obtain ⟨z, haz, hzb⟩ := hcov hab
          have hab' := SymQuot.strictRel_iff.mp hab
          have haz' := SymQuot.strictRel_iff.mp haz
          have hzb' := SymQuot.strictRel_iff.mp hzb
          have hsub₁ :
              (Finset.univ.filter fun w ↦ SymQuot.le D a w ∧ SymQuot.le D w z) ⊂
                (Finset.univ.filter fun w ↦ SymQuot.le D a w ∧ SymQuot.le D w b) := by
            refine Finset.ssubset_iff_of_subset (fun w hw ↦ ?_) |>.mpr ⟨b, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨hw.1, SymQuot.le_trans hw.2 hzb'.1⟩
            · simp [hab'.1]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
              intro _ hbz
              exact hzb'.2 ((SymQuot.isAcyclic_iff_antisymm.mp hacyc) z b hzb'.1 hbz)
          have hsub₂ :
              (Finset.univ.filter fun w ↦ SymQuot.le D z w ∧ SymQuot.le D w b) ⊂
                (Finset.univ.filter fun w ↦ SymQuot.le D a w ∧ SymQuot.le D w b) := by
            refine Finset.ssubset_iff_of_subset (fun w hw ↦ ?_) |>.mpr ⟨a, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
              exact ⟨SymQuot.le_trans haz'.1 hw.1, hw.2⟩
            · simp [hab'.1]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
              intro hza _
              exact haz'.2 ((SymQuot.isAcyclic_iff_antisymm.mp hacyc) a z haz'.1 hza)
          have hc₁ := Finset.card_lt_card hsub₁
          have hc₂ := Finset.card_lt_card hsub₂
          exact (ih a z haz (by omega)).trans (ih z b hzb (by omega))
    exact hind _ x y hxy le_rfl

private lemma exists_ne_first_step_of_reflTransGen {α : Type*} {r : α → α → Prop}
    {x y : α} (hxy : ReflTransGen r x y) (hne : x ≠ y) :
    ∃ z : α, z ≠ x ∧ r x z ∧ ReflTransGen r z y := by
  refine ReflTransGen.head_induction_on hxy (fun h ↦ (h rfl).elim) ?_ hne
  intro a b hab hby ih hab_ne
  by_cases hba : b = a
  · subst hba
    exact ih hab_ne
  · exact ⟨b, hba, hab, hby⟩

private lemma SymQuot.reachable_toDigraph_iff {D : Digraph V} {x y : SymQuot D} :
    Reachable (SymQuot.toDigraph D) x y ↔ SymQuot.le D x y := by
  constructor
  · intro h
    rw [reachable_iff] at h
    induction h with
    | refl => exact SymQuot.le_refl D _
    | tail _ hadj ih =>
      exact SymQuot.le_trans ih (SymQuot.strictRel_iff.mp (SymQuot.toDigraph_adj.mp hadj)).1
  · intro h
    by_cases hxy : x = y
    · subst hxy
      exact reachable_refl _ _
    · exact (StrictReach.single (SymQuot.toDigraph_adj.mpr
        (SymQuot.strictRel_iff.mpr ⟨h, hxy⟩))).toReachable

/-- When `V` is finite and `SymQuot.IsAcyclic D`, `SymQuot.coverDigraph D` is the unique
digraph transitive reduction of `SymQuot.toDigraph D`. -/
theorem SymQuot.isDigraphTransitiveReduction_coverDigraph [Finite V] {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D) :
    IsDigraphTransitiveReduction (SymQuot.toDigraph D) (SymQuot.coverDigraph D) ∧
      ∀ H : Digraph (SymQuot D),
        (∀ x y : SymQuot D, Reachable H x y ↔ Reachable (SymQuot.toDigraph D) x y) →
        SymQuot.coverDigraph D ≤ H := by
  have hle : SymQuot.coverDigraph D ≤ SymQuot.toDigraph D :=
    fun _ _ h ↦ SymQuot.toDigraph_adj.mpr h.1
  have hreach_cov : ∀ x y : SymQuot D,
      Reachable (SymQuot.coverDigraph D) x y ↔ Reachable (SymQuot.toDigraph D) x y := by
    intro x y
    rw [SymQuot.reachable_toDigraph_iff, reachable_iff, reflTransGen_iff_eq_or_transGen,
      SymQuot.transGen_coverDigraph_iff_strictRel hacyc]
    constructor
    · rintro (rfl | h)
      · exact SymQuot.le_refl D _
      · exact (SymQuot.strictRel_iff.mp h).1
    · intro h
      by_cases hxy : x = y
      · exact Or.inl hxy.symm
      · exact Or.inr (SymQuot.strictRel_iff.mpr ⟨h, hxy⟩)
  have hmin : ∀ H : Digraph (SymQuot D),
      (∀ x y : SymQuot D, Reachable H x y ↔ Reachable (SymQuot.toDigraph D) x y) →
      SymQuot.coverDigraph D ≤ H := by
    intro H hH x y hcov
    have hcov' := SymQuot.strictRel_iff.mp hcov.1
    have hxy : Reachable H x y := (hH x y).mpr (SymQuot.reachable_toDigraph_iff.mpr hcov'.1)
    obtain ⟨z, hzx, hxz, hzy⟩ :=
      exists_ne_first_step_of_reflTransGen (reachable_iff.mp hxy) hcov'.2
    have hle_xz := SymQuot.reachable_toDigraph_iff.mp ((hH x z).mp (Reachable.single hxz))
    have hle_zy := SymQuot.reachable_toDigraph_iff.mp ((hH z y).mp (reachable_iff.mpr hzy))
    by_cases hzy_eq : z = y
    · subst hzy_eq; exact hxz
    · exact (hcov.2 z ⟨SymQuot.strictRel_iff.mpr ⟨hle_xz, hzx.symm⟩,
        SymQuot.strictRel_iff.mpr ⟨hle_zy, hzy_eq⟩⟩).elim
  refine ⟨?_, hmin⟩
  rw [isDigraphTransitiveReduction_iff]
  exact ⟨hle, hreach_cov, fun H' hH'le hH'reach ↦ le_antisymm hH'le (hmin H' hH'reach)⟩

/-- Every cover pair `(x, y)` in `SymQuot.coverDigraph D` is witnessed by at least one direct
edge `(u, v)` in `D` with `u ∈ x` and `v ∈ y`. -/
theorem SymQuot.exists_adj_of_cover {D : Digraph V} {x y : SymQuot D}
    (hcov : (SymQuot.coverDigraph D).Adj x y) :
    ∃ u v : V, SymQuot.mk D u = x ∧ SymQuot.mk D v = y ∧ D.Adj u v := by
  have hcov' := SymQuot.strictRel_iff.mp hcov.1
  obtain ⟨u₀, hu₀⟩ := SymQuot.exists_rep x
  obtain ⟨v₀, hv₀⟩ := SymQuot.exists_rep y
  have huv₀ := reachable_iff.mp (SymQuot.le_iff_forall_rep.mp hcov'.1 u₀ v₀ hu₀ hv₀)
  have haux : ∀ {a : V}, ReflTransGen D.Adj a v₀ → SymQuot.mk D a = x →
      ∃ u v : V, SymQuot.mk D u = x ∧ SymQuot.mk D v = y ∧ D.Adj u v := by
    intro a hav₀
    refine ReflTransGen.head_induction_on hav₀ (fun hax ↦ (hcov'.2 (hax.symm.trans hv₀)).elim) ?_
    intro a b hab hbv₀ ih hax
    by_cases hbx : SymQuot.mk D b = x
    · exact ih hbx
    · by_cases hby : SymQuot.mk D b = y
      · exact ⟨a, b, hax, hby, hab⟩
      · exfalso
        have hle_xb := hax ▸ SymQuot.le_of_adj hab
        have hle_by := hv₀ ▸ SymQuot.le_mk_iff.mpr (reachable_iff.mpr hbv₀)
        exact hcov.2 (SymQuot.mk D b)
          ⟨SymQuot.strictRel_iff.mpr ⟨hle_xb, fun h' ↦ hbx h'.symm⟩,
            SymQuot.strictRel_iff.mpr ⟨hle_by, hby⟩⟩
  exact haux huv₀ hu₀

/-- Chosen witnessing edge in `D` for a cover pair `(x, y)` of `SymQuot.coverDigraph D`. -/
noncomputable def SymQuot.coverEdge (D : Digraph V) (x y : SymQuot D)
    (hcov : (SymQuot.coverDigraph D).Adj x y) : V × V :=
  let h := SymQuot.exists_adj_of_cover hcov
  (h.choose, h.choose_spec.choose)

/-- Specification of the witnessing edge `SymQuot.coverEdge`. -/
lemma SymQuot.coverEdge_spec (D : Digraph V) (x y : SymQuot D)
    (hcov : (SymQuot.coverDigraph D).Adj x y) :
    SymQuot.mk D (SymQuot.coverEdge D x y hcov).1 = x ∧
      SymQuot.mk D (SymQuot.coverEdge D x y hcov).2 = y ∧
      D.Adj (SymQuot.coverEdge D x y hcov).1 (SymQuot.coverEdge D x y hcov).2 := by
  unfold SymQuot.coverEdge
  exact (SymQuot.exists_adj_of_cover hcov).choose_spec.choose_spec

/-- Subdigraph of `D` formed by lifting each cover pair of `SymQuot.coverDigraph D` to a single
chosen edge of `D`. -/
noncomputable def SymQuot.liftedCoverSubdigraph (D : Digraph V) : Digraph V where
  Adj u v := ∃ (x y : SymQuot D) (hcov : (SymQuot.coverDigraph D).Adj x y),
    (u, v) = SymQuot.coverEdge D x y hcov

/-- Adjacency characterization for `SymQuot.liftedCoverSubdigraph`. -/
@[simp]
lemma SymQuot.liftedCoverSubdigraph_adj {D : Digraph V} {u v : V} :
    (SymQuot.liftedCoverSubdigraph D).Adj u v ↔
      ∃ (x y : SymQuot D) (hcov : (SymQuot.coverDigraph D).Adj x y),
        (u, v) = SymQuot.coverEdge D x y hcov := by
  unfold SymQuot.liftedCoverSubdigraph
  rfl

/-- Quotient projection of any subdigraph `H : Digraph V` onto `SymQuot D`. -/
def SymQuot.projDigraph (D H : Digraph V) : Digraph (SymQuot D) where
  Adj x y := ∃ u v : V, SymQuot.mk D u = x ∧ SymQuot.mk D v = y ∧ H.Adj u v

/-- Adjacency characterization for `SymQuot.projDigraph`. -/
@[simp, grind =]
lemma SymQuot.projDigraph_adj {D H : Digraph V} {x y : SymQuot D} :
    (SymQuot.projDigraph D H).Adj x y ↔
      ∃ u v : V, SymQuot.mk D u = x ∧ SymQuot.mk D v = y ∧ H.Adj u v := by
  unfold SymQuot.projDigraph
  rfl

/-- `SymQuot.liftedCoverSubdigraph D` is a spanning subdigraph of `D`. -/
theorem SymQuot.liftedCoverSubdigraph_le (D : Digraph V) :
    SymQuot.liftedCoverSubdigraph D ≤ D := by
  intro u v huv
  obtain ⟨x, y, hcov, heq⟩ := SymQuot.liftedCoverSubdigraph_adj.mp huv
  rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
  exact (SymQuot.coverEdge_spec D x y hcov).2.2

/-- When `SymQuot.IsAcyclic D` holds, `SymQuot.liftedCoverSubdigraph D` is acyclic. -/
theorem SymQuot.liftedCoverSubdigraph_isAcyclic {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D) : (SymQuot.liftedCoverSubdigraph D).IsAcyclic := by
  rw [SymQuot.isAcyclic_def] at hacyc
  intro u hu
  have hstep : ∀ {a b : V}, (SymQuot.liftedCoverSubdigraph D).Adj a b →
      SymQuot.strictRel D (SymQuot.mk D a) (SymQuot.mk D b) := by
    intro a b hab
    obtain ⟨x, y, hcov, heq⟩ := SymQuot.liftedCoverSubdigraph_adj.mp hab
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    have hspec := SymQuot.coverEdge_spec D x y hcov
    rw [hspec.1, hspec.2.1]
    exact hcov.1
  have htrans : ∀ {a b : V}, TransGen (SymQuot.liftedCoverSubdigraph D).Adj a b →
      TransGen (SymQuot.strictRel D) (SymQuot.mk D a) (SymQuot.mk D b) := by
    intro a b hab
    induction hab with
    | single h => exact TransGen.single (hstep h)
    | tail _ hbc ih => exact ih.tail (hstep hbc)
  exact hacyc (SymQuot.mk D u) (htrans hu)

/-- The quotient projection of `SymQuot.liftedCoverSubdigraph D` equals
`SymQuot.coverDigraph D`. -/
theorem SymQuot.projDigraph_liftedCoverSubdigraph (D : Digraph V) :
    SymQuot.projDigraph D (SymQuot.liftedCoverSubdigraph D) = SymQuot.coverDigraph D := by
  ext x y
  rw [SymQuot.projDigraph_adj]
  constructor
  · rintro ⟨u, v, rfl, rfl, huv⟩
    obtain ⟨x', y', hcov, heq⟩ := SymQuot.liftedCoverSubdigraph_adj.mp huv
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    have hspec := SymQuot.coverEdge_spec D x' y' hcov
    rw [hspec.1, hspec.2.1]
    exact hcov
  · intro hcov
    exact ⟨_, _, (SymQuot.coverEdge_spec D x y hcov).1, (SymQuot.coverEdge_spec D x y hcov).2.1,
      SymQuot.liftedCoverSubdigraph_adj.mpr ⟨x, y, hcov, rfl⟩⟩

/-- **Lifting the cover relation to a minimal class-level subdigraph**: when `V` is finite and
`SymQuot.IsAcyclic D` holds, `H = SymQuot.liftedCoverSubdigraph D` is an acyclic spanning
subdigraph of `D` whose quotient projection equals `SymQuot.coverDigraph D`, preserves class-level
reachability, and is minimal with this property. -/
theorem exists_minimal_classLevel_subdigraph [Finite V] {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D) :
    ∃ H : Digraph V,
      H ≤ D ∧
      H.IsAcyclic ∧
      SymQuot.projDigraph D H = SymQuot.coverDigraph D ∧
      (∀ x y : SymQuot D, Reachable (SymQuot.projDigraph D H) x y ↔ SymQuot.le D x y) ∧
      (∀ H' : Digraph V, H' ≤ H →
        (∀ x y : SymQuot D, Reachable (SymQuot.projDigraph D H') x y ↔ SymQuot.le D x y) →
        H' = H) := by
  let H := SymQuot.liftedCoverSubdigraph D
  have hred := SymQuot.isDigraphTransitiveReduction_coverDigraph hacyc
  have hreach_H : ∀ x y : SymQuot D,
      Reachable (SymQuot.projDigraph D H) x y ↔ SymQuot.le D x y := by
    intro x y
    rw [SymQuot.projDigraph_liftedCoverSubdigraph]
    exact ((isDigraphTransitiveReduction_iff.mp hred.1).2.1 x y).trans
      SymQuot.reachable_toDigraph_iff
  refine ⟨H, SymQuot.liftedCoverSubdigraph_le D,
    SymQuot.liftedCoverSubdigraph_isAcyclic hacyc,
    SymQuot.projDigraph_liftedCoverSubdigraph D, hreach_H, ?_⟩
  intro H' hH'le hH'reach
  refine le_antisymm hH'le fun u v huv ↦ ?_
  obtain ⟨x, y, hcov, heq⟩ := SymQuot.liftedCoverSubdigraph_adj.mp huv
  rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
  have hcov_proj : SymQuot.coverDigraph D ≤ SymQuot.projDigraph D H' :=
    hred.2 (SymQuot.projDigraph D H') fun a b ↦
      (hH'reach a b).trans SymQuot.reachable_toDigraph_iff.symm
  obtain ⟨u', v', hu', hv', hu'v'⟩ := SymQuot.projDigraph_adj.mp (hcov_proj hcov)
  obtain ⟨x', y', hcov', heq'⟩ := SymQuot.liftedCoverSubdigraph_adj.mp (hH'le hu'v')
  rcases Prod.ext_iff.mp heq' with ⟨rfl, rfl⟩
  have hspec' := SymQuot.coverEdge_spec D x' y' hcov'
  have hxx' : x = x' := hu'.symm.trans hspec'.1
  have hyy' : y = y' := hv'.symm.trans hspec'.2.1
  subst hxx'
  subst hyy'
  exact hu'v'

/-- Subdigraph of edges of `D` internal to `symRel`-equivalence classes. -/
def SymQuot.internalDigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ SymQuot.mk D u = SymQuot.mk D v

/-- Adjacency characterization for `SymQuot.internalDigraph`. -/
@[simp, grind =]
lemma SymQuot.internalDigraph_adj {D : Digraph V} {u v : V} :
    (SymQuot.internalDigraph D).Adj u v ↔
      D.Adj u v ∧ SymQuot.mk D u = SymQuot.mk D v := by
  unfold SymQuot.internalDigraph
  rfl

/-- Every `symRel`-equivalent pair is mutually reachable using only internal edges of `D`. -/
lemma SymQuot.reachable_internalDigraph_of_symRel {D : Digraph V} {u v : V}
    (h : symRel D u v) : Reachable (SymQuot.internalDigraph D) u v := by
  have hboth : ∀ {a b : V}, EqvGen (SymGen D) a b →
      Reachable (SymQuot.internalDigraph D) a b ∧ Reachable (SymQuot.internalDigraph D) b a := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      rw [symGen_iff] at hxy
      rcases hxy with rfl | ⟨hxy, hyx⟩
      · exact ⟨reachable_refl _ _, reachable_refl _ _⟩
      · have hmk := SymQuot.sound (symRel_of_adj_symm hxy hyx)
        exact ⟨Reachable.single (SymQuot.internalDigraph_adj.mpr ⟨hxy, hmk⟩),
          Reachable.single (SymQuot.internalDigraph_adj.mpr ⟨hyx, hmk.symm⟩)⟩
    | refl x => exact ⟨reachable_refl _ _, reachable_refl _ _⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₂.2.trans ih₁.2⟩
  rw [symRel_iff] at h
  exact (hboth h).1

/-- Combining `SymQuot.liftedCoverSubdigraph D` with `SymQuot.internalDigraph D` preserves
full vertex-level reachability of `D`, and every reachability-preserving subdigraph of `D` must
keep at least one edge lifting each cover pair of `SymQuot.coverDigraph D`. -/
theorem reachability_liftedCover_sup_internal [Finite V] {D : Digraph V}
    (hacyc : SymQuot.IsAcyclic D) :
    let H := SymQuot.liftedCoverSubdigraph D ⊔ SymQuot.internalDigraph D
    H ≤ D ∧
      (∀ u v : V, Reachable H u v ↔ Reachable D u v) ∧
      (∀ H' : Digraph V, (∀ u v : V, Reachable H' u v ↔ Reachable D u v) →
        SymQuot.coverDigraph D ≤ SymQuot.projDigraph D H') := by
  intro H
  have hle : H ≤ D := fun u v huv ↦ huv.elim (fun h ↦ SymQuot.liftedCoverSubdigraph_le D h)
    fun hint ↦ (SymQuot.internalDigraph_adj.mp hint).1
  have hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v := by
    intro u v
    refine ⟨fun huv ↦ reachable_iff.mpr (ReflTransGen.mono (fun _ _ h ↦ hle h) _ _
        (reachable_iff.mp huv)), fun huv ↦ ?_⟩
    have hred := (SymQuot.isDigraphTransitiveReduction_coverDigraph hacyc).1
    rw [isDigraphTransitiveReduction_iff] at hred
    have hcov_reach : Reachable (SymQuot.coverDigraph D) (SymQuot.mk D u) (SymQuot.mk D v) := by
      rw [hred.2.1, SymQuot.reachable_toDigraph_iff]
      exact SymQuot.le_mk_iff.mpr huv
    have hint_sub : ∀ {a b : V}, symRel D a b → Reachable H a b := fun hab ↦
      reachable_iff.mpr (ReflTransGen.mono (fun _ _ ↦ Or.inr) _ _
        (reachable_iff.mp (SymQuot.reachable_internalDigraph_of_symRel hab)))
    have hwalk : ∀ {x y : SymQuot D}, ReflTransGen (SymQuot.coverDigraph D).Adj x y →
        ∀ {a b : V}, SymQuot.mk D a = x → SymQuot.mk D b = y → Reachable H a b := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro a b ha hb
        exact hint_sub (SymQuot.mk_eq_mk_iff.mp (ha.trans hb.symm))
      | @tail y z _ hyz ih =>
        intro a b ha hb
        have hspec := SymQuot.coverEdge_spec D y z hyz
        have hu₁_v₁ : H.Adj (SymQuot.coverEdge D y z hyz).1 (SymQuot.coverEdge D y z hyz).2 :=
          Or.inl (SymQuot.liftedCoverSubdigraph_adj.mpr ⟨y, z, hyz, rfl⟩)
        exact (ih ha hspec.1).trans ((Reachable.single hu₁_v₁).trans
          (hint_sub (SymQuot.mk_eq_mk_iff.mp (hspec.2.1.trans hb.symm))))
    exact hwalk (reachable_iff.mp hcov_reach) rfl rfl
  refine ⟨hle, hreach, fun H' hH' x y hcov ↦ ?_⟩
  have hproj_reach : ∀ a b : SymQuot D,
      Reachable (SymQuot.projDigraph D H') a b ↔ Reachable (SymQuot.toDigraph D) a b := by
    intro a b
    rw [SymQuot.reachable_toDigraph_iff]
    constructor
    · intro hab
      rw [reachable_iff] at hab
      induction hab with
      | refl => exact SymQuot.le_refl D _
      | tail _ hadj ih =>
        obtain ⟨u', v', rfl, rfl, hu'v'⟩ := SymQuot.projDigraph_adj.mp hadj
        exact SymQuot.le_trans ih
          (SymQuot.le_mk_iff.mpr ((hH' u' v').mp (Reachable.single hu'v')))
    · intro hab
      obtain ⟨u', hu'⟩ := SymQuot.exists_rep a
      obtain ⟨v', hv'⟩ := SymQuot.exists_rep b
      have hH'_uv := reachable_iff.mp
        ((hH' u' v').mpr (SymQuot.le_iff_forall_rep.mp hab u' v' hu' hv'))
      have hproj_uv : ∀ {w : V}, ReflTransGen H'.Adj u' w →
          Reachable (SymQuot.projDigraph D H') (SymQuot.mk D u') (SymQuot.mk D w) := by
        intro w hw
        induction hw with
        | refl => exact reachable_refl _ _
        | tail _ hadj ih =>
          exact ih.trans (Reachable.single (SymQuot.projDigraph_adj.mpr ⟨_, _, rfl, rfl, hadj⟩))
      have hres := hproj_uv hH'_uv
      rwa [hu', hv'] at hres
  exact (SymQuot.isDigraphTransitiveReduction_coverDigraph hacyc).2
    (SymQuot.projDigraph D H') hproj_reach hcov

end FiniteCharacterization

end Papers.arxiv_2606_26582
