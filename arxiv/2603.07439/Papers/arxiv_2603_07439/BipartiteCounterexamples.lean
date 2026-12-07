module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2603_07439.Defs

/-!
# Disconnectedness of Bipartite and Non-Bipartite Realization Subgraphs

This module formalizes the counterexample families and path-obstruction theorems showing that the
subgraphs of the realization graph $\mathcal{G}(d)$ induced by bipartite graphs and by
non-bipartite graphs are disconnected in general (`arXiv:2603.07439v3`), under standard Lean
axioms.

## Main declarations

- **Bipartite counterexample family**: `bipartiteCounterexampleA` ($B_n$),
  `bipartiteCounterexampleB` ($B'_n$), `bipartiteCounterexampleDegSeq`,
  `bipartiteCounterexampleA_isBipartite`, `bipartiteCounterexampleB_isBipartite`,
  `hasDegreeSeq_bipartiteCounterexampleA`, `hasDegreeSeq_bipartiteCounterexampleB`,
  `not_iso_bipartiteCounterexample`, `bipartiteCounterexampleA_twoSwitch`,
  `bipartiteCounterexampleA_twoSwitch_of_iso`,
  `not_isConstrainedSwitchSeq_isBipartite_bipartiteCounterexampleA`,
  `exists_nonBipartite_on_switchSeq_bipartiteCounterexampleA`,
  `not_preconnected_bipartiteRealizationGraph`, `not_connected_bipartiteRealizationGraph`, and
  explicit $n = 3$ specializations.
- **Non-bipartite counterexample family**: `nonBipartiteCounterexampleA` ($N_k$),
  `nonBipartiteCounterexampleB` ($N'_k$), `nonBipartiteCounterexampleDegSeq`,
  `not_isBipartite_nonBipartiteCounterexampleA`, `not_isBipartite_nonBipartiteCounterexampleB`,
  `hasDegreeSeq_nonBipartiteCounterexampleA`, `hasDegreeSeq_nonBipartiteCounterexampleB`,
  `not_iso_nonBipartiteCounterexample`, `nonBipartiteCounterexampleA_twoSwitch_isTree`,
  `nonBipartiteCounterexampleA_twoSwitch_of_iso`,
  `not_isConstrainedSwitchSeq_nonBipartite_of_ne`,
  `not_isConstrainedSwitchSeq_nonBipartite_of_not_iso`,
  `exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_ne`,
  `exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_not_iso`,
  `not_preconnected_nonBipartiteRealizationGraph`, `not_connected_nonBipartiteRealizationGraph`,
  and explicit $k = 4$ specializations.

## Source correspondence

Corresponds to the compiled TeX source of `arXiv:2603.07439v3`:
- Section 7 (`\label{sec_bipartite_nonbip}`, L787–1113):
  - Bipartite family $B_n, B'_n$ ($n \ge 3$, L846–856) and Figure 1 (`\label{contrabipartitos}`,
    L1003–1054, case $n = 3$).
  - Non-bipartite family $N_k, N'_k$ ($k \ge 4$, L1058–1061) and Figure 2
    (`\label{contranobipartitos}`, L1062–1113, case $k = 4$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Internal Structural and Symmetry Helpers -/

section PrivateHelpers

private lemma fin2_cases (ℓ : Fin 2) : ℓ = 0 ∨ ℓ = 1 := by
  have h := ℓ.isLt
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h := i.isLt
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  change i.val = 0 ∨ i.val = 1 ∨ i.val = 2
  omega

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : ¬ G.IsBipartite := by
  rintro ⟨c⟩
  have h1 : (c u).val ≠ (c v).val := fun h ↦ c.valid huv (Fin.ext h)
  have h2 : (c v).val ≠ (c w).val := fun h ↦ c.valid hvw (Fin.ext h)
  have h3 : (c u).val ≠ (c w).val := fun h ↦ c.valid huw (Fin.ext h)
  have hu := (c u).isLt; have hv := (c v).isLt; have hw := (c w).isLt
  omega

private lemma iso_isBipartite_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.IsBipartite ↔ H.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp φ.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp φ.toHom⟩⟩

private lemma iso_ncard_neighborSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  have heq : H.neighborSet (φ v) = φ '' G.neighborSet v := by
    ext w
    simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩,
      fun ⟨u, hu, h⟩ ↦ h ▸ φ.map_adj_iff.mpr hu⟩
    rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact hw
  rw [heq, Set.ncard_image_of_injective _ φ.injective]

private def mapTwoSwitch {V W : Type*} (e : V ≃ W) (τ : TwoSwitch V) : TwoSwitch W :=
  ⟨e τ.a, e τ.b, e τ.c, e τ.d⟩

private lemma mapTwoSwitch_isValid {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    (mapTwoSwitch φ.toEquiv τ).IsValid H := by
  rw [TwoSwitch.isValid_iff] at hτ ⊢
  rcases hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨φ.injective.ne hab, φ.injective.ne hac, φ.injective.ne had,
    φ.injective.ne hbc, φ.injective.ne hbd, φ.injective.ne hcd,
    φ.map_adj_iff.mpr eab, φ.map_adj_iff.mpr ecd,
    fun h ↦ nac (φ.map_adj_iff.mp h), fun h ↦ nbd (φ.map_adj_iff.mp h)⟩

private noncomputable def applyTwoSwitchIso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    τ.apply G ≃g (mapTwoSwitch φ.toEquiv τ).apply H where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    have hτ' := mapTwoSwitch_isValid φ hτ
    rw [(mapTwoSwitch φ.toEquiv τ).adj_apply_of_isValid hτ', τ.adj_apply_of_isValid hτ]
    dsimp only [mapTwoSwitch]
    have sym2_eq : ∀ p q : V,
        s(φ.toEquiv u, φ.toEquiv v) = s(φ.toEquiv p, φ.toEquiv q) ↔ s(u, v) = s(p, q) := by
      intro p q
      simp only [Sym2.eq_iff, Equiv.apply_eq_iff_eq]
    have hadj : H.Adj (φ.toEquiv u) (φ.toEquiv v) ↔ G.Adj u v := φ.map_adj_iff
    rw [hadj, ne_eq, ne_eq, sym2_eq τ.a τ.b, sym2_eq τ.c τ.d, sym2_eq τ.a τ.c, sym2_eq τ.b τ.d]

private def swapRows {V : Type*} (τ : TwoSwitch V) : TwoSwitch V :=
  ⟨τ.c, τ.d, τ.a, τ.b⟩

private lemma swapRows_isValid {V : Type*} {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) : (swapRows τ).IsValid G := by
  rw [TwoSwitch.isValid_iff] at hτ ⊢
  rcases hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨hcd, hac.symm, hbc.symm, had.symm, hbd.symm, hab, ecd, eab,
    fun h ↦ nac h.symm, fun h ↦ nbd h.symm⟩

private lemma swapRows_apply {V : Type*} {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) : (swapRows τ).apply G = τ.apply G := by
  ext u v
  rw [(swapRows τ).adj_apply_of_isValid (swapRows_isValid hτ), τ.adj_apply_of_isValid hτ]
  dsimp only [swapRows]
  have hca : s(τ.c, τ.a) = s(τ.a, τ.c) := Sym2.eq_swap
  have hdb : s(τ.d, τ.b) = s(τ.b, τ.d) := Sym2.eq_swap
  rw [hca, hdb]
  tauto

private def flipRows {V : Type*} (τ : TwoSwitch V) : TwoSwitch V :=
  ⟨τ.b, τ.a, τ.d, τ.c⟩

private lemma flipRows_isValid {V : Type*} {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) : (flipRows τ).IsValid G := by
  rw [TwoSwitch.isValid_iff] at hτ ⊢
  rcases hτ with ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, nac, nbd⟩
  exact ⟨hab.symm, hbd, hbc, had, hac, hcd.symm, eab.symm, ecd.symm, nbd, nac⟩

private lemma flipRows_apply {V : Type*} {G : SimpleGraph V} {τ : TwoSwitch V}
    (hτ : τ.IsValid G) : (flipRows τ).apply G = τ.apply G := by
  ext u v
  rw [(flipRows τ).adj_apply_of_isValid (flipRows_isValid hτ), τ.adj_apply_of_isValid hτ]
  dsimp only [flipRows]
  have hba : s(τ.b, τ.a) = s(τ.a, τ.b) := Sym2.eq_swap
  have hdc : s(τ.d, τ.c) = s(τ.c, τ.d) := Sym2.eq_swap
  rw [hba, hdc]
  tauto

private lemma exists_prefix_not_of_isSwitchSeq_not_constrained {V : Type*}
    {P : SimpleGraph V → Prop} {G H : SimpleGraph V} {θ : List (TwoSwitch V)}
    (hseq : IsSwitchSeq G H θ) (hnot : ¬ IsConstrainedSwitchSeq P G H θ) :
    ∃ θ₁ θ₂ : List (TwoSwitch V), θ = θ₁ ++ θ₂ ∧ ¬ P (applySwitchSeq G θ₁) := by
  induction θ generalizing G with
  | nil =>
    have heq := (isSwitchSeq_nil G H).mp hseq
    refine ⟨[], [], rfl, fun hp ↦ ?_⟩
    rw [applySwitchSeq_nil] at hp
    exact hnot ((isConstrainedSwitchSeq_nil P G H).mpr ⟨hp, heq⟩)
  | cons τ θ ih =>
    obtain ⟨hτ, hrest⟩ := (isSwitchSeq_cons G H τ θ).mp hseq
    by_cases hp : P G
    · have hnot' : ¬ IsConstrainedSwitchSeq P (τ.apply G) H θ :=
        fun hc ↦ hnot ((isConstrainedSwitchSeq_cons P G H τ θ).mpr ⟨hp, hτ, hc⟩)
      obtain ⟨θ₁, θ₂, rfl, hnP⟩ := ih hrest hnot'
      refine ⟨τ :: θ₁, θ₂, rfl, ?_⟩
      rwa [applySwitchSeq_cons]
    · refine ⟨[], τ :: θ, rfl, ?_⟩
      rwa [applySwitchSeq_nil]

private lemma exists_isConstrainedSwitchSeq_of_reachable {V : Type*} {d : V → ℕ}
    {P : SimpleGraph V → Prop} {G H : ConstrainedRealization d P}
    (hr : (constrainedRealizationGraph d P).Reachable G H) :
    ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq P G.1.1 H.1.1 θ := by
  obtain ⟨w⟩ := hr
  induction w with
  | @nil u => exact ⟨[], (isConstrainedSwitchSeq_nil P _ _).mpr ⟨u.2, rfl⟩⟩
  | @cons u v z hadj w ih =>
    obtain ⟨τ, hτ, happly⟩ :=
      (adjByTwoSwitch_iff _ _).mp ((constrainedRealizationGraph_adj d P u v).mp hadj)
    obtain ⟨θ, hθ⟩ := ih
    rw [← happly] at hθ
    exact ⟨τ :: θ, (isConstrainedSwitchSeq_cons P _ _ τ θ).mpr ⟨u.2, hτ, hθ⟩⟩

end PrivateHelpers

/-! ### 2. General Bipartite Counterexample Family $B_n, B'_n$ ($n \ge 3$) -/

section BipartiteFamily

private def bipAdjA (n : ℕ) :
    (Fin n ⊕ Fin n) ⊕ Fin 2 → (Fin n ⊕ Fin n) ⊕ Fin 2 → Prop
  | .inl (.inl _), .inl (.inr _) => True
  | .inl (.inr _), .inl (.inl _) => True
  | .inr ℓ, .inl (.inl i) => ℓ.val = 0 ∧ i.val = 0
  | .inl (.inl i), .inr ℓ => ℓ.val = 0 ∧ i.val = 0
  | .inr ℓ, .inl (.inr j) => ℓ.val = 1 ∧ j.val = 0
  | .inl (.inr j), .inr ℓ => ℓ.val = 1 ∧ j.val = 0
  | _, _ => False

/-- The bipartite graph $B_n$ obtained from $K_{n,n}$ on `Fin n ⊕ Fin n` by attaching one leaf
`Sum.inr 0` to `Sum.inl (Sum.inl 0)` on the left part and one leaf `Sum.inr 1` to
`Sum.inl (Sum.inr 0)` on the right part, so the two leaves lie at distance `3`. -/
def bipartiteCounterexampleA (n : ℕ) : SimpleGraph ((Fin n ⊕ Fin n) ⊕ Fin 2) where
  Adj := bipAdjA n
  symm := ⟨by rintro ((i | j) | ℓ) ((i' | j') | ℓ') h <;> exact h⟩
  loopless := ⟨by rintro ((i | j) | ℓ) h <;> cases h⟩

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inl_inl_inl (n : ℕ) (i i' : Fin n) :
    ¬ (bipartiteCounterexampleA n).Adj (.inl (.inl i)) (.inl (.inl i')) := fun h ↦ by cases h

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inr_inl_inr (n : ℕ) (j j' : Fin n) :
    ¬ (bipartiteCounterexampleA n).Adj (.inl (.inr j)) (.inl (.inr j')) := fun h ↦ by cases h

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inl_inl_inr (n : ℕ) (i j : Fin n) :
    (bipartiteCounterexampleA n).Adj (.inl (.inl i)) (.inl (.inr j)) := trivial

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inr_inl_inl (n : ℕ) (j i : Fin n) :
    (bipartiteCounterexampleA n).Adj (.inl (.inr j)) (.inl (.inl i)) := trivial

@[simp]
lemma bipartiteCounterexampleA_adj_inr_inl_inl (n : ℕ) (ℓ : Fin 2) (i : Fin n) :
    (bipartiteCounterexampleA n).Adj (.inr ℓ) (.inl (.inl i)) ↔ ℓ.val = 0 ∧ i.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inl_inr (n : ℕ) (i : Fin n) (ℓ : Fin 2) :
    (bipartiteCounterexampleA n).Adj (.inl (.inl i)) (.inr ℓ) ↔ ℓ.val = 0 ∧ i.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleA_adj_inr_inl_inr (n : ℕ) (ℓ : Fin 2) (j : Fin n) :
    (bipartiteCounterexampleA n).Adj (.inr ℓ) (.inl (.inr j)) ↔ ℓ.val = 1 ∧ j.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleA_adj_inl_inr_inr (n : ℕ) (j : Fin n) (ℓ : Fin 2) :
    (bipartiteCounterexampleA n).Adj (.inl (.inr j)) (.inr ℓ) ↔ ℓ.val = 1 ∧ j.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleA_adj_inr_inr (n : ℕ) (ℓ ℓ' : Fin 2) :
    ¬ (bipartiteCounterexampleA n).Adj (.inr ℓ) (.inr ℓ') := fun h ↦ by cases h

private def bipCoreLeftB (n : ℕ) : (Fin n ⊕ Fin n) → Prop
  | .inl i => i.val ≠ 1
  | .inr j => j.val = 0

private def bipAdjB (n : ℕ) :
    (Fin n ⊕ Fin n) ⊕ Fin 2 → (Fin n ⊕ Fin n) ⊕ Fin 2 → Prop
  | .inl u, .inl v => (bipCoreLeftB n u ∧ ¬ bipCoreLeftB n v) ∨
      (¬ bipCoreLeftB n u ∧ bipCoreLeftB n v)
  | .inr ℓ, .inl (.inl i) => ℓ.val = 0 ∧ i.val = 0
  | .inl (.inl i), .inr ℓ => ℓ.val = 0 ∧ i.val = 0
  | .inr ℓ, .inl (.inr j) => ℓ.val = 1 ∧ j.val = 0
  | .inl (.inr j), .inr ℓ => ℓ.val = 1 ∧ j.val = 0
  | _, _ => False

/-- The bipartite graph $B'_n$ on `(Fin n ⊕ Fin n) ⊕ Fin 2` realizing the exact same labeled
degree sequence as `bipartiteCounterexampleA n`, obtained from $K_{n,n}$ by attaching both leaves
`Sum.inr 0` and `Sum.inr 1` to distinct vertices in the same partite set of $K_{n,n}$ (at distance
`4`), with `Sum.inl (Sum.inl 1)` and `Sum.inl (Sum.inr 0)` transposed so `Sum.inl (Sum.inl 0)` and
`Sum.inl (Sum.inr 0)` remain the two vertices of degree `n + 1`. -/
def bipartiteCounterexampleB (n : ℕ) : SimpleGraph ((Fin n ⊕ Fin n) ⊕ Fin 2) where
  Adj := bipAdjB n
  symm := ⟨by
    rintro (u | ℓ) (v | ℓ') h
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
    · cases u <;> exact h
    · cases v <;> exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | ℓ) h
    · rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact h2 h1
    · cases h⟩

@[simp]
lemma bipartiteCounterexampleB_adj_inr_inl_inl (n : ℕ) (ℓ : Fin 2) (i : Fin n) :
    (bipartiteCounterexampleB n).Adj (.inr ℓ) (.inl (.inl i)) ↔ ℓ.val = 0 ∧ i.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleB_adj_inl_inl_inr (n : ℕ) (i : Fin n) (ℓ : Fin 2) :
    (bipartiteCounterexampleB n).Adj (.inl (.inl i)) (.inr ℓ) ↔ ℓ.val = 0 ∧ i.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleB_adj_inr_inl_inr (n : ℕ) (ℓ : Fin 2) (j : Fin n) :
    (bipartiteCounterexampleB n).Adj (.inr ℓ) (.inl (.inr j)) ↔ ℓ.val = 1 ∧ j.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleB_adj_inl_inr_inr (n : ℕ) (j : Fin n) (ℓ : Fin 2) :
    (bipartiteCounterexampleB n).Adj (.inl (.inr j)) (.inr ℓ) ↔ ℓ.val = 1 ∧ j.val = 0 := by rfl

@[simp]
lemma bipartiteCounterexampleB_adj_inr_inr (n : ℕ) (ℓ ℓ' : Fin 2) :
    ¬ (bipartiteCounterexampleB n).Adj (.inr ℓ) (.inr ℓ') := fun h ↦ by cases h

/-- Common labeled degree sequence of `bipartiteCounterexampleA n` and
`bipartiteCounterexampleB n` for `n ≥ 3`: vertices `Sum.inl (Sum.inl 0)` and
`Sum.inl (Sum.inr 0)` have degree `n + 1`, the remaining `2 * n - 2` core vertices have degree
`n`, and both leaves `Sum.inr 0, Sum.inr 1` have degree `1`. -/
def bipartiteCounterexampleDegSeq (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Fin 2 → ℕ
  | .inl (.inl i) => if i.val = 0 then n + 1 else n
  | .inl (.inr j) => if j.val = 0 then n + 1 else n
  | .inr _ => 1

lemma bipartiteCounterexampleDegSeq_def (n : ℕ) :
    bipartiteCounterexampleDegSeq n = fun v ↦ match v with
      | .inl (.inl i) => if i.val = 0 then n + 1 else n
      | .inl (.inr j) => if j.val = 0 then n + 1 else n
      | .inr _ => 1 := by rfl

@[simp]
lemma bipartiteCounterexampleDegSeq_inl_inl (n : ℕ) (i : Fin n) :
    bipartiteCounterexampleDegSeq n (.inl (.inl i)) = if i.val = 0 then n + 1 else n := by rfl

@[simp]
lemma bipartiteCounterexampleDegSeq_inl_inr (n : ℕ) (j : Fin n) :
    bipartiteCounterexampleDegSeq n (.inl (.inr j)) = if j.val = 0 then n + 1 else n := by rfl

@[simp]
lemma bipartiteCounterexampleDegSeq_inr (n : ℕ) (ℓ : Fin 2) :
    bipartiteCounterexampleDegSeq n (.inr ℓ) = 1 := by rfl

/-- The counterexample graph `bipartiteCounterexampleA n` ($B_n$) is bipartite for every `n`. -/
theorem bipartiteCounterexampleA_isBipartite (n : ℕ) :
    (bipartiteCounterexampleA n).IsBipartite := by
  let s : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) :=
    Set.range (Sum.inl ∘ Sum.inl) ∪ {v | ∃ ℓ : Fin 2, v = .inr ℓ ∧ ℓ.val = 1}
  let t : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) :=
    Set.range (Sum.inl ∘ Sum.inr) ∪ {v | ∃ ℓ : Fin 2, v = .inr ℓ ∧ ℓ.val = 0}
  refine IsBipartiteWith.isBipartite (s := s) (t := t) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v (⟨i, rfl⟩ | ⟨ℓ, rfl, h1⟩) (⟨j, hj⟩ | ⟨ℓ', h2, h0⟩) <;> simp_all
  · rintro ((i | j) | ℓ) ((i' | j') | ℓ') hadj
    · cases hadj
    · exact Or.inl ⟨Or.inl ⟨i, rfl⟩, Or.inl ⟨j', rfl⟩⟩
    · exact Or.inl ⟨Or.inl ⟨i, rfl⟩, Or.inr ⟨ℓ', rfl, hadj.1⟩⟩
    · exact Or.inr ⟨Or.inl ⟨j, rfl⟩, Or.inl ⟨i', rfl⟩⟩
    · cases hadj
    · exact Or.inr ⟨Or.inl ⟨j, rfl⟩, Or.inr ⟨ℓ', rfl, hadj.1⟩⟩
    · exact Or.inr ⟨Or.inr ⟨ℓ, rfl, hadj.1⟩, Or.inl ⟨i', rfl⟩⟩
    · exact Or.inl ⟨Or.inr ⟨ℓ, rfl, hadj.1⟩, Or.inl ⟨j', rfl⟩⟩
    · cases hadj

/-- The counterexample graph `bipartiteCounterexampleB n` ($B'_n$) is bipartite for every `n`. -/
theorem bipartiteCounterexampleB_isBipartite (n : ℕ) :
    (bipartiteCounterexampleB n).IsBipartite := by
  let s : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) := {v | ∃ u, v = .inl u ∧ bipCoreLeftB n u}
  let t : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) :=
    {v | ∃ u, v = .inl u ∧ ¬ bipCoreLeftB n u} ∪ Set.range Sum.inr
  refine IsBipartiteWith.isBipartite (s := s) (t := t) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨u, rfl, hu⟩ (⟨u', heq, hnu⟩ | ⟨ℓ, heq⟩) <;> [cases heq; cases heq]
    exact hnu hu
  · rintro (u | ℓ) (v | ℓ') hadj
    · exact hadj.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨⟨u, rfl, hu⟩, Or.inl ⟨v, rfl, hv⟩⟩)
        (fun ⟨hu, hv⟩ ↦ Or.inr ⟨Or.inl ⟨u, rfl, hu⟩, ⟨v, rfl, hv⟩⟩)
    · cases u with
      | inl i =>
        exact Or.inl ⟨⟨.inl i, rfl, by have := hadj.2; dsimp [bipCoreLeftB]; omega⟩,
          Or.inr ⟨ℓ', rfl⟩⟩
      | inr j => exact Or.inl ⟨⟨.inr j, rfl, hadj.2⟩, Or.inr ⟨ℓ', rfl⟩⟩
    · cases v with
      | inl i =>
        exact Or.inr ⟨Or.inr ⟨ℓ, rfl⟩,
          ⟨.inl i, rfl, by have := hadj.2; dsimp [bipCoreLeftB]; omega⟩⟩
      | inr j => exact Or.inr ⟨Or.inr ⟨ℓ, rfl⟩, ⟨.inr j, rfl, hadj.2⟩⟩
    · cases hadj

private lemma ncard_range_fin_comp {n : ℕ} {α : Type*} {f : Fin n → α}
    (hf : Function.Injective f) : (Set.range f).ncard = n := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For every `n ≥ 3`, `bipartiteCounterexampleA n` ($B_n$) has labeled degree sequence
`bipartiteCounterexampleDegSeq n`. -/
theorem hasDegreeSeq_bipartiteCounterexampleA {n : ℕ} (hn : 3 ≤ n) :
    HasDegreeSeq (bipartiteCounterexampleDegSeq n) (bipartiteCounterexampleA n) := by
  rw [hasDegreeSeq_iff]
  have hinjL : Function.Injective
      (fun i : Fin n ↦ (Sum.inl (Sum.inl i) : (Fin n ⊕ Fin n) ⊕ Fin 2)) :=
    fun _ _ h ↦ by injection h with h'; injection h'
  have hinjR : Function.Injective
      (fun j : Fin n ↦ (Sum.inl (Sum.inr j) : (Fin n ⊕ Fin n) ⊕ Fin 2)) :=
    fun _ _ h ↦ by injection h with h'; injection h'
  rintro ((i | j) | ℓ)
  · by_cases hi : i.val = 0
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inl (.inl i)) =
          insert (.inr 0) (Set.range fun j : Fin n ↦ .inl (.inr j)) := by
        ext w; rcases w with ((i' | j') | ℓ')
        · simp
        · simp
        · rcases fin2_cases ℓ' with rfl | rfl <;> simp [hi]
      rw [hns, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), ncard_range_fin_comp hinjR]
      simp [hi]
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inl (.inl i)) =
          Set.range fun j : Fin n ↦ .inl (.inr j) := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [hi]
      rw [hns, ncard_range_fin_comp hinjR]; simp [hi]
  · by_cases hj : j.val = 0
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inl (.inr j)) =
          insert (.inr 1) (Set.range fun i : Fin n ↦ .inl (.inl i)) := by
        ext w; rcases w with ((i' | j') | ℓ')
        · simp
        · simp
        · rcases fin2_cases ℓ' with rfl | rfl <;> simp [hj]
      rw [hns, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), ncard_range_fin_comp hinjL]
      simp [hj]
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inl (.inr j)) =
          Set.range fun i : Fin n ↦ .inl (.inl i) := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [hj]
      rw [hns, ncard_range_fin_comp hinjL]; simp [hj]
  · rcases fin2_cases ℓ with rfl | rfl
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inr 0) =
          {.inl (.inl ⟨0, by omega⟩)} := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [Fin.ext_iff]
      rw [hns, Set.ncard_singleton, bipartiteCounterexampleDegSeq_inr]
    · have hns : (bipartiteCounterexampleA n).neighborSet (.inr 1) =
          {.inl (.inr ⟨0, by omega⟩)} := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [Fin.ext_iff]
      rw [hns, Set.ncard_singleton, bipartiteCounterexampleDegSeq_inr]

/-- For every `n ≥ 3`, `bipartiteCounterexampleB n` ($B'_n$) has the exact same pointwise degree
sequence `bipartiteCounterexampleDegSeq n` as `bipartiteCounterexampleA n` ($B_n$). -/
theorem hasDegreeSeq_bipartiteCounterexampleB {n : ℕ} (hn : 3 ≤ n) :
    HasDegreeSeq (bipartiteCounterexampleDegSeq n) (bipartiteCounterexampleB n) := by
  rw [hasDegreeSeq_iff]
  let X' : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) := Sum.inl '' {u | bipCoreLeftB n u}
  let Y' : Set ((Fin n ⊕ Fin n) ⊕ Fin 2) := Sum.inl '' {u | ¬ bipCoreLeftB n u}
  let j₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hinjR : Function.Injective
      (fun j : Fin n ↦ (Sum.inl (Sum.inr j) : (Fin n ⊕ Fin n) ⊕ Fin 2)) :=
    fun _ _ h ↦ by injection h with h'; injection h'
  have hY'_eq : Y' =
      insert (.inl (.inl i₁)) ((fun j : Fin n ↦ .inl (.inr j)) '' (Set.univ \ {j₀})) := by
    ext w
    rcases w with ((i | j) | ℓ)
    · simp only [Y', Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_ofPred_eq,
        bipCoreLeftB, not_not, Set.mem_insert_iff, reduceCtorEq, and_false, exists_false,
        or_false, i₁, Fin.ext_iff]
    · simp only [Y', Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_ofPred_eq,
        bipCoreLeftB, Set.mem_insert_iff, reduceCtorEq, false_or, Sum.inr.injEq, Set.mem_sdiff,
        Set.mem_univ, Set.mem_singleton_iff, true_and]
      simp [j₀, Fin.ext_iff]
    · simp [Y']
  have hY'_card : Y'.ncard = n := by
    rw [hY'_eq, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective _ hinjR,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ j₀), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hX'_card : X'.ncard = n := by
    have hdisj : Disjoint X' Y' := by
      rw [Set.disjoint_left]
      rintro w ⟨u, hu, rfl⟩ ⟨u', hnu, heq⟩
      cases heq; exact hnu hu
    have hunion : X' ∪ Y' = Set.range (Sum.inl : Fin n ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Fin 2) := by
      ext w
      rcases w with (u | ℓ)
      · simp only [X', Y', Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
          Set.mem_ofPred_eq, Set.mem_range, exists_eq, iff_true]
        exact em (bipCoreLeftB n u)
      · simp [X', Y']
    have htot : (X' ∪ Y').ncard = 2 * n := by
      rw [hunion, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      omega
    have hadd := Set.ncard_union_eq hdisj (Set.toFinite X') (Set.toFinite Y')
    omega
  rintro ((i | j) | ℓ)
  · by_cases hi0 : i.val = 0
    · have hns : (bipartiteCounterexampleB n).neighborSet (.inl (.inl i)) =
          insert (.inr 0) Y' := by
        ext w; rcases w with (v | ℓ')
        · have hl : bipCoreLeftB n (.inl i) := by dsimp [bipCoreLeftB]; omega
          simp [Y', bipartiteCounterexampleB, bipAdjB, hl]
        · rcases fin2_cases ℓ' with rfl | rfl <;> simp [Y', hi0]
      rw [hns, Set.ncard_insert_of_notMem (by simp [Y']) (Set.toFinite _), hY'_card]
      simp [hi0]
    · by_cases hi1 : i.val = 1
      · have hns : (bipartiteCounterexampleB n).neighborSet (.inl (.inl i)) = X' := by
          ext w; rcases w with (v | ℓ')
          · have hnl : ¬ bipCoreLeftB n (.inl i) := by dsimp [bipCoreLeftB]; omega
            simp [X', bipartiteCounterexampleB, bipAdjB, hnl]
          · simp [X', hi0]
        rw [hns, hX'_card]; simp [hi0]
      · have hns : (bipartiteCounterexampleB n).neighborSet (.inl (.inl i)) = Y' := by
          ext w; rcases w with (v | ℓ')
          · have hl : bipCoreLeftB n (.inl i) := hi1
            simp [Y', bipartiteCounterexampleB, bipAdjB, hl]
          · simp [Y', hi0]
        rw [hns, hY'_card]; simp [hi0]
  · by_cases hj0 : j.val = 0
    · have hns : (bipartiteCounterexampleB n).neighborSet (.inl (.inr j)) =
          insert (.inr 1) Y' := by
        ext w; rcases w with (v | ℓ')
        · have hl : bipCoreLeftB n (.inr j) := hj0
          simp [Y', bipartiteCounterexampleB, bipAdjB, hl]
        · rcases fin2_cases ℓ' with rfl | rfl <;> simp [Y', hj0]
      rw [hns, Set.ncard_insert_of_notMem (by simp [Y']) (Set.toFinite _), hY'_card]
      simp [hj0]
    · have hns : (bipartiteCounterexampleB n).neighborSet (.inl (.inr j)) = X' := by
        ext w; rcases w with (v | ℓ')
        · have hnl : ¬ bipCoreLeftB n (.inr j) := hj0
          simp [X', bipartiteCounterexampleB, bipAdjB, hnl]
        · simp [X', hj0]
      rw [hns, hX'_card]; simp [hj0]
  · rcases fin2_cases ℓ with rfl | rfl
    · have hns : (bipartiteCounterexampleB n).neighborSet (.inr 0) =
          {.inl (.inl ⟨0, by omega⟩)} := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [Fin.ext_iff]
      rw [hns, Set.ncard_singleton, bipartiteCounterexampleDegSeq_inr]
    · have hns : (bipartiteCounterexampleB n).neighborSet (.inr 1) =
          {.inl (.inr ⟨0, by omega⟩)} := by
        ext w; rcases w with ((i' | j') | ℓ') <;> simp [Fin.ext_iff]
      rw [hns, Set.ncard_singleton, bipartiteCounterexampleDegSeq_inr]

/-- For every `n ≥ 3`, `bipartiteCounterexampleA n` ($B_n$) and `bipartiteCounterexampleB n`
($B'_n$) are not isomorphic: the unique two vertices of degree `n + 1` are adjacent in $B_n$ and
non-adjacent in $B'_n$. -/
theorem not_iso_bipartiteCounterexample {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty (bipartiteCounterexampleA n ≃g bipartiteCounterexampleB n) := by
  rintro ⟨φ⟩
  have hdA := (hasDegreeSeq_iff _ _).mp (hasDegreeSeq_bipartiteCounterexampleA hn)
  have hdB := (hasDegreeSeq_iff _ _).mp (hasDegreeSeq_bipartiteCounterexampleB hn)
  let u₀ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inl ⟨0, by omega⟩)
  let v₀ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inr ⟨0, by omega⟩)
  have deg_iff : ∀ w : (Fin n ⊕ Fin n) ⊕ Fin 2,
      bipartiteCounterexampleDegSeq n w = n + 1 ↔ w = u₀ ∨ w = v₀ := by
    rintro ((i | j) | ℓ)
    · by_cases hi : i.val = 0 <;> simp [u₀, v₀, Fin.ext_iff, hi]
    · by_cases hj : j.val = 0 <;> simp [u₀, v₀, Fin.ext_iff, hj]
    · simp only [bipartiteCounterexampleDegSeq_inr, u₀, v₀, reduceCtorEq, or_self, iff_false]
      omega
  have hu₀ : φ u₀ = u₀ ∨ φ u₀ = v₀ := by
    rw [← deg_iff, ← hdB (φ u₀), iso_ncard_neighborSet_eq φ u₀, hdA u₀, deg_iff]
    exact Or.inl rfl
  have hv₀ : φ v₀ = u₀ ∨ φ v₀ = v₀ := by
    rw [← deg_iff, ← hdB (φ v₀), iso_ncard_neighborSet_eq φ v₀, hdA v₀, deg_iff]
    exact Or.inr rfl
  have hne : φ u₀ ≠ φ v₀ := φ.injective.ne (by simp [u₀, v₀])
  have hadjB : (bipartiteCounterexampleB n).Adj (φ u₀) (φ v₀) := φ.map_adj_iff.mpr trivial
  have hnadjB : ¬ (bipartiteCounterexampleB n).Adj u₀ v₀ := by
    simp [bipartiteCounterexampleB, bipAdjB, bipCoreLeftB, u₀, v₀]
  rcases hu₀ with h1 | h1 <;> rcases hv₀ with h2 | h2
  · exact hne (h1.trans h2.symm)
  · rw [h1, h2] at hadjB; exact hnadjB hadjB
  · rw [h1, h2] at hadjB; exact hnadjB hadjB.symm
  · exact hne (h1.trans h2.symm)

private def isCoreVert {n : ℕ} : (Fin n ⊕ Fin n) ⊕ Fin 2 → Bool
  | .inl _ => true
  | .inr _ => false

private lemma sym2_core_ne {n : ℕ} {u v p q : (Fin n ⊕ Fin n) ⊕ Fin 2}
    (h1 : u ≠ p ∨ v ≠ q) (h2 : u ≠ q ∨ v ≠ p) : s(u, v) ≠ s(p, q) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact h1.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  · exact h2.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

private lemma bipA_twoSwitch_leaf_core {n : ℕ} (hn : 3 ≤ n)
    {τ : TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hτ : τ.IsValid (bipartiteCounterexampleA n))
    (ha : ∃ ℓ : Fin 2, τ.a = .inr ℓ) (hc : ∃ u, τ.c = .inl u) (hd : ∃ v, τ.d = .inl v) :
    ¬ (τ.apply (bipartiteCounterexampleA n)).IsBipartite := by
  obtain ⟨ℓ, haℓ⟩ := ha; obtain ⟨u, hcu⟩ := hc; obtain ⟨v, hdv⟩ := hd
  obtain ⟨_, _, _, _, _, _, eab, ecd, _, nbd⟩ := (τ.isValid_iff _).mp hτ
  rcases fin2_cases ℓ with rfl | rfl
  · have hb : τ.b = .inl (.inl ⟨0, by omega⟩) := by
      rw [haℓ] at eab
      rcases hb' : τ.b with ((i | j) | ℓ') <;> rw [hb'] at eab
      · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext eab.2)
      · cases eab.1
      · cases eab
    rcases v with (x | y)
    · rcases u with (x' | y)
      · rw [hcu, hdv] at ecd; cases ecd
      · obtain ⟨y', hy'⟩ : ∃ y' : Fin n, y' ≠ y :=
          if hy0 : y.val = 0 then
            ⟨⟨1, by omega⟩, fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
          else ⟨⟨0, by omega⟩, fun h ↦ hy0 (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
        let w : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inr y')
        have h1 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.b τ.d := by
          rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr rfl)
        have h2 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.b w := by
          rw [τ.adj_apply_of_isValid hτ]
          refine Or.inl ⟨by rw [hb]; trivial, ?_, ?_⟩
          · rw [hb, haℓ]; exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w]))
          · rw [hb, hcu, hdv]
            exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w, hy']))
        have h3 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.d w := by
          rw [τ.adj_apply_of_isValid hτ]
          refine Or.inl ⟨by rw [hdv]; trivial, ?_, ?_⟩
          · rw [hdv, haℓ]; exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w]))
          · rw [hdv, hcu]
            exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w, hy']))
        exact not_isBipartite_of_triangle h1 h3 h2
    · rw [hb, hdv] at nbd; exact False.elim (nbd trivial)
  · have hb : τ.b = .inl (.inr ⟨0, by omega⟩) := by
      rw [haℓ] at eab
      rcases hb' : τ.b with ((i | j) | ℓ') <;> rw [hb'] at eab
      · cases eab.1
      · exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext eab.2)
      · cases eab
    rcases v with (x | y)
    · rw [hb, hdv] at nbd; exact False.elim (nbd trivial)
    · rcases u with (x | y')
      · obtain ⟨x', hx'⟩ : ∃ x' : Fin n, x' ≠ x :=
          if hx0 : x.val = 0 then
            ⟨⟨1, by omega⟩, fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega⟩
          else ⟨⟨0, by omega⟩, fun h ↦ hx0 (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
        let w : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inl x')
        have h1 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.b τ.d := by
          rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr rfl)
        have h2 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.b w := by
          rw [τ.adj_apply_of_isValid hτ]
          refine Or.inl ⟨by rw [hb]; trivial, ?_, ?_⟩
          · rw [hb, haℓ]; exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w]))
          · rw [hb, hcu, hdv]
            exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w, hx']))
        have h3 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.d w := by
          rw [τ.adj_apply_of_isValid hτ]
          refine Or.inl ⟨by rw [hdv]; trivial, ?_, ?_⟩
          · rw [hdv, haℓ]; exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w]))
          · rw [hdv, hcu]
            exact sym2_core_ne (Or.inl (by simp)) (Or.inr (by simp [w, hx']))
        exact not_isBipartite_of_triangle h1 h3 h2
      · rw [hcu, hdv] at ecd; cases ecd

private lemma bipA_twoSwitch_core_core {n : ℕ} (hn : 3 ≤ n)
    {τ : TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hτ : τ.IsValid (bipartiteCounterexampleA n))
    (ha : ∃ x : Fin n, τ.a = .inl (.inl x)) (hb : ∃ y : Fin n, τ.b = .inl (.inr y))
    (hc : ∃ u, τ.c = .inl u) (hd : ∃ v, τ.d = .inl v) :
    ¬ (τ.apply (bipartiteCounterexampleA n)).IsBipartite := by
  obtain ⟨x, hax⟩ := ha; obtain ⟨y, hby⟩ := hb; obtain ⟨u, hcu⟩ := hc; obtain ⟨v, hdv⟩ := hd
  obtain ⟨_, _, _, _, _, _, _, ecd, nac, _⟩ := (τ.isValid_iff _).mp hτ
  rcases u with (x' | y')
  · rcases v with (x'' | y')
    · rw [hcu, hdv] at ecd; cases ecd
    · obtain ⟨y'', hy1, hy2⟩ : ∃ y'' : Fin n, y'' ≠ y ∧ y'' ≠ y' := by
        let s : Finset (Fin n) := Finset.univ \ {y, y'}
        have hcard : 0 < s.card := by
          have hsub : ({y, y'} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          have hdiff := Finset.card_sdiff_add_card_inter Finset.univ ({y, y'} : Finset (Fin n))
          have hinter : (Finset.univ ∩ ({y, y'} : Finset (Fin n))).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hsub
          have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
          dsimp only [s]; omega
        obtain ⟨y'', hy''⟩ := Finset.card_pos.mp hcard
        simp only [s, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          not_or, true_and] at hy''
        exact ⟨y'', hy''⟩
      let w : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inr y'')
      have h1 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.a τ.c := by
        rw [τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inl rfl)
      have h2 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.a w := by
        rw [τ.adj_apply_of_isValid hτ]
        refine Or.inl ⟨by rw [hax]; trivial, ?_, ?_⟩
        · rw [hax, hby]; exact sym2_core_ne (Or.inr (by simp [w, hy1])) (Or.inl (by simp))
        · rw [hax, hcu, hdv]; exact sym2_core_ne (Or.inr (by simp [w, hy2])) (Or.inl (by simp))
      have h3 : (τ.apply (bipartiteCounterexampleA n)).Adj τ.c w := by
        rw [τ.adj_apply_of_isValid hτ]
        refine Or.inl ⟨by rw [hcu]; trivial, ?_, ?_⟩
        · rw [hcu, hax, hby]; exact sym2_core_ne (Or.inr (by simp [w, hy1])) (Or.inl (by simp))
        · rw [hcu, hdv]; exact sym2_core_ne (Or.inr (by simp [w, hy2])) (Or.inl (by simp))
      exact not_isBipartite_of_triangle h1 h3 h2
  · rw [hax, hcu] at nac; exact False.elim (nac trivial)

private def swapLeavesEquiv (n : ℕ) :
    ((Fin n ⊕ Fin n) ⊕ Fin 2) ≃ ((Fin n ⊕ Fin n) ⊕ Fin 2) where
  toFun
    | .inl u => .inl u
    | .inr ℓ => .inr (if ℓ = 0 then 1 else 0)
  invFun
    | .inl u => .inl u
    | .inr ℓ => .inr (if ℓ = 0 then 1 else 0)
  left_inv := by
    rintro (u | ℓ)
    · rfl
    · rcases fin2_cases ℓ with rfl | rfl <;> rfl
  right_inv := by
    rintro (u | ℓ)
    · rfl
    · rcases fin2_cases ℓ with rfl | rfl <;> rfl

private lemma bipA_twoSwitch_leaf_leaf {n : ℕ} (hn : 3 ≤ n)
    {τ : TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hτ : τ.IsValid (bipartiteCounterexampleA n))
    (hab_leaf : ¬ (isCoreVert τ.a = true ∧ isCoreVert τ.b = true))
    (hcd_leaf : ¬ (isCoreVert τ.c = true ∧ isCoreVert τ.d = true)) :
    Nonempty (τ.apply (bipartiteCounterexampleA n) ≃g bipartiteCounterexampleA n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let l₀ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inl i₀)
  let r₀ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inl (.inr i₀)
  let z₀ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inr 0
  let z₁ : (Fin n ⊕ Fin n) ⊕ Fin 2 := .inr 1
  have leaf_edge_iff : ∀ u v : (Fin n ⊕ Fin n) ⊕ Fin 2,
      (bipartiteCounterexampleA n).Adj u v →
      ¬ (isCoreVert u = true ∧ isCoreVert v = true) →
      s(u, v) = s(z₀, l₀) ∨ s(u, v) = s(z₁, r₀) := by
    rintro ((i | j) | ℓ) ((i' | j') | ℓ') hadj hnc
    · cases hadj
    · exact False.elim (hnc ⟨rfl, rfl⟩)
    · rcases fin2_cases ℓ' with rfl | rfl
      · left; rw [Sym2.eq_swap]; simp [z₀, l₀, i₀, Fin.ext_iff, hadj.2]
      · cases hadj.1
    · exact False.elim (hnc ⟨rfl, rfl⟩)
    · cases hadj
    · rcases fin2_cases ℓ' with rfl | rfl
      · cases hadj.1
      · right; rw [Sym2.eq_swap]; simp [z₁, r₀, i₀, Fin.ext_iff, hadj.2]
    · rcases fin2_cases ℓ with rfl | rfl
      · left; simp [z₀, l₀, i₀, Fin.ext_iff, hadj.2]
      · cases hadj.1
    · rcases fin2_cases ℓ with rfl | rfl
      · cases hadj.1
      · right; simp [z₁, r₀, i₀, Fin.ext_iff, hadj.2]
    · cases hadj
  obtain ⟨_, hac, had, _, _, _, eab, ecd, nac, nbd⟩ := (τ.isValid_iff _).mp hτ
  have he1 := leaf_edge_iff τ.a τ.b eab hab_leaf
  have he2 := leaf_edge_iff τ.c τ.d ecd hcd_leaf
  have hne_edges : s(τ.a, τ.b) ≠ s(τ.c, τ.d) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hac h; exact had h]
  let τ₀ : TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2) := ⟨z₀, l₀, r₀, z₁⟩
  have hτ₀_val : τ₀.IsValid (bipartiteCounterexampleA n) := by
    rw [TwoSwitch.isValid_iff]
    dsimp only [τ₀, z₀, z₁, l₀, r₀]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> simp
  have heq_apply :
      τ.apply (bipartiteCounterexampleA n) = τ₀.apply (bipartiteCounterexampleA n) := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact False.elim (hne_edges (h1.trans h2.symm))
    · rcases Sym2.eq_iff.mp h1 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩
      · rw [hb0, hd0] at nbd; exact False.elim (nbd trivial)
      · have hτ_eq : τ = τ₀ := by ext <;> assumption
        rw [hτ_eq]
      · have hτ_eq : τ = flipRows τ₀ := by ext <;> assumption
        rw [hτ_eq, flipRows_apply hτ₀_val]
      · rw [ha0, hc0] at nac; exact False.elim (nac trivial)
    · rcases Sym2.eq_iff.mp h1 with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩
      · rw [hb0, hd0] at nbd; exact False.elim (nbd trivial)
      · have hτ_eq : τ = flipRows (swapRows τ₀) := by ext <;> assumption
        rw [hτ_eq, flipRows_apply (swapRows_isValid hτ₀_val), swapRows_apply hτ₀_val]
      · have hτ_eq : τ = swapRows τ₀ := by ext <;> assumption
        rw [hτ_eq, swapRows_apply hτ₀_val]
      · rw [ha0, hc0] at nac; exact False.elim (nac trivial)
    · exact False.elim (hne_edges (h1.trans h2.symm))
  rw [heq_apply]
  refine ⟨{
    toEquiv := swapLeavesEquiv n
    map_rel_iff' := by
      rintro ((i | j) | ℓ) ((i' | j') | ℓ')
      all_goals
        rw [τ₀.adj_apply_of_isValid hτ₀_val]
        dsimp only [τ₀, z₀, z₁, l₀, r₀, swapLeavesEquiv, Equiv.coe_fn_mk]
      · simp
      · simp
      · rcases fin2_cases ℓ' with rfl | rfl <;> simp [i₀, Fin.ext_iff]
      · simp
      · simp
      · rcases fin2_cases ℓ' with rfl | rfl <;> simp [i₀, Fin.ext_iff]
      · rcases fin2_cases ℓ with rfl | rfl <;> simp [i₀, Fin.ext_iff]
      · rcases fin2_cases ℓ with rfl | rfl <;> simp [i₀, Fin.ext_iff]
      · rcases fin2_cases ℓ with rfl | rfl <;> rcases fin2_cases ℓ' with rfl | rfl <;> simp
  }⟩

/-- One-step 2-switch dichotomy on `bipartiteCounterexampleA n` ($B_n$) for `n ≥ 3`: for every
valid 2-switch `τ` on $B_n$, either `τ(B_n)` is non-bipartite (containing a triangle when at least
one switched edge lies in $K_{n,n}$) or `τ(B_n)` is isomorphic to $B_n$ (when `τ` switches the two
leaf edges). -/
theorem bipartiteCounterexampleA_twoSwitch {n : ℕ} (hn : 3 ≤ n)
    {τ : TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hτ : τ.IsValid (bipartiteCounterexampleA n)) :
    ¬ (τ.apply (bipartiteCounterexampleA n)).IsBipartite ∨
      Nonempty (τ.apply (bipartiteCounterexampleA n) ≃g bipartiteCounterexampleA n) := by
  by_cases hab : isCoreVert τ.a = true ∧ isCoreVert τ.b = true
  · by_cases hcd : isCoreVert τ.c = true ∧ isCoreVert τ.d = true
    · left
      rcases ha : τ.a with ((x | y) | ℓ)
      · rcases hb : τ.b with ((x' | y') | ℓ')
        · have eab := ((τ.isValid_iff _).mp hτ).2.2.2.2.2.2.1; rw [ha, hb] at eab; cases eab
        · rcases hc : τ.c with (u | ℓc)
          · rcases hd : τ.d with (v | ℓd)
            · exact bipA_twoSwitch_core_core hn hτ ⟨x, ha⟩ ⟨y', hb⟩ ⟨u, hc⟩ ⟨v, hd⟩
            · rw [hd] at hcd; cases hcd.2
          · rw [hc] at hcd; cases hcd.1
        · rw [hb] at hab; cases hab.2
      · rcases hb : τ.b with ((x | y') | ℓ')
        · rw [← flipRows_apply hτ]
          rcases hc : τ.c with (u | ℓc)
          · rcases hd : τ.d with (v | ℓd)
            · exact bipA_twoSwitch_core_core hn (flipRows_isValid hτ)
                ⟨x, hb⟩ ⟨y, ha⟩ ⟨v, hd⟩ ⟨u, hc⟩
            · rw [hd] at hcd; cases hcd.2
          · rw [hc] at hcd; cases hcd.1
        · have eab := ((τ.isValid_iff _).mp hτ).2.2.2.2.2.2.1; rw [ha, hb] at eab; cases eab
        · rw [hb] at hab; cases hab.2
      · rw [ha] at hab; cases hab.1
    · left
      rw [← swapRows_apply hτ]
      have hτ' := swapRows_isValid hτ
      rcases ha : τ.a with (u | ℓa)
      · rcases hb : τ.b with (v | ℓb)
        · rcases hc : τ.c with (w | ℓc)
          · rcases hd : τ.d with (z | ℓd)
            · exact False.elim (hcd ⟨by rw [hc]; rfl, by rw [hd]; rfl⟩)
            · rw [← flipRows_apply hτ']
              exact bipA_twoSwitch_leaf_core hn (flipRows_isValid hτ') ⟨ℓd, hd⟩ ⟨v, hb⟩ ⟨u, ha⟩
          · exact bipA_twoSwitch_leaf_core hn hτ' ⟨ℓc, hc⟩ ⟨u, ha⟩ ⟨v, hb⟩
        · rw [hb] at hab; cases hab.2
      · rw [ha] at hab; cases hab.1
  · by_cases hcd : isCoreVert τ.c = true ∧ isCoreVert τ.d = true
    · left
      rcases hc : τ.c with (u | ℓc)
      · rcases hd : τ.d with (v | ℓd)
        · rcases ha : τ.a with (w | ℓa)
          · rcases hb : τ.b with (z | ℓb)
            · exact False.elim (hab ⟨by rw [ha]; rfl, by rw [hb]; rfl⟩)
            · rw [← flipRows_apply hτ]
              exact bipA_twoSwitch_leaf_core hn (flipRows_isValid hτ) ⟨ℓb, hb⟩ ⟨v, hd⟩ ⟨u, hc⟩
          · exact bipA_twoSwitch_leaf_core hn hτ ⟨ℓa, ha⟩ ⟨u, hc⟩ ⟨v, hd⟩
        · rw [hd] at hcd; cases hcd.2
      · rw [hc] at hcd; cases hcd.1
    · exact Or.inr (bipA_twoSwitch_leaf_leaf hn hτ hab hcd)

/-- Isomorphism-invariant one-step 2-switch dichotomy for $B_n$ (`n ≥ 3`): for any graph `G`
isomorphic to `bipartiteCounterexampleA n` and any valid 2-switch `τ` on `G`, either `τ(G)` is not
bipartite or `τ(G)` is again isomorphic to `bipartiteCounterexampleA n`. -/
theorem bipartiteCounterexampleA_twoSwitch_of_iso {V : Type*} {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph V} (φ : G ≃g bipartiteCounterexampleA n)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    ¬ (τ.apply G).IsBipartite ∨ Nonempty (τ.apply G ≃g bipartiteCounterexampleA n) := by
  let ψ := applyTwoSwitchIso φ hτ
  rcases bipartiteCounterexampleA_twoSwitch hn (mapTwoSwitch_isValid φ hτ) with hnb | hiso
  · exact Or.inl fun hb ↦ hnb ((iso_isBipartite_iff ψ).mp hb)
  · obtain ⟨η⟩ := hiso
    exact Or.inr ⟨ψ.trans η⟩

private lemma iso_of_isConstrainedSwitchSeq_isBipartite {V : Type*} {n : ℕ} (hn : 3 ≤ n)
    {G B : SimpleGraph V} (hiso : Nonempty (G ≃g bipartiteCounterexampleA n))
    {θ : List (TwoSwitch V)} (hseq : IsConstrainedSwitchSeq SimpleGraph.IsBipartite G B θ) :
    Nonempty (B ≃g bipartiteCounterexampleA n) := by
  induction θ generalizing G with
  | nil => obtain ⟨_, rfl⟩ := (isConstrainedSwitchSeq_nil _ G B).mp hseq; exact hiso
  | cons τ θ ih =>
    obtain ⟨_, hτ, hrest⟩ := (isConstrainedSwitchSeq_cons _ G B τ θ).mp hseq
    obtain ⟨φ⟩ := hiso
    exact (bipartiteCounterexampleA_twoSwitch_of_iso hn φ hτ).elim
      (fun hnb ↦ False.elim (hnb hrest.left)) (fun hiso' ↦ ih hiso' hrest)

/-- Path-obstruction theorem for $B_n$ (`n ≥ 3`): no valid 2-switch sequence from
`bipartiteCounterexampleA n` to a graph `B` not isomorphic to `bipartiteCounterexampleA n` can
remain entirely within the class of bipartite graphs. -/
theorem not_isConstrainedSwitchSeq_isBipartite_bipartiteCounterexampleA {n : ℕ} (hn : 3 ≤ n)
    {B : SimpleGraph ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hnotIso : ¬ Nonempty (B ≃g bipartiteCounterexampleA n))
    (θ : List (TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2))) :
    ¬ IsConstrainedSwitchSeq SimpleGraph.IsBipartite (bipartiteCounterexampleA n) B θ :=
  fun hseq ↦ hnotIso (iso_of_isConstrainedSwitchSeq_isBipartite hn ⟨Iso.refl⟩ hseq)

/-- Explicit intermediate-witness form of the path-obstruction theorem for $B_n$ (`n ≥ 3`): every
valid 2-switch sequence transforming `bipartiteCounterexampleA n` into a graph `B` with
`¬ Nonempty (B ≃g bipartiteCounterexampleA n)` passes through a non-bipartite intermediate
graph. -/
theorem exists_nonBipartite_on_switchSeq_bipartiteCounterexampleA {n : ℕ} (hn : 3 ≤ n)
    {B : SimpleGraph ((Fin n ⊕ Fin n) ⊕ Fin 2)}
    (hnotIso : ¬ Nonempty (B ≃g bipartiteCounterexampleA n))
    {θ : List (TwoSwitch ((Fin n ⊕ Fin n) ⊕ Fin 2))}
    (hseq : IsSwitchSeq (bipartiteCounterexampleA n) B θ) :
    ∃ θ₁ θ₂, θ = θ₁ ++ θ₂ ∧
      ¬ (applySwitchSeq (bipartiteCounterexampleA n) θ₁).IsBipartite :=
  exists_prefix_not_of_isSwitchSeq_not_constrained hseq
    (not_isConstrainedSwitchSeq_isBipartite_bipartiteCounterexampleA hn hnotIso θ)

/-- For every `n ≥ 3`, the bipartite realization subgraph
`bipartiteRealizationGraph (bipartiteCounterexampleDegSeq n)` is not preconnected: the bipartite
realizations $B_n$ and $B'_n$ lie in distinct connected components. -/
theorem not_preconnected_bipartiteRealizationGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (bipartiteRealizationGraph (bipartiteCounterexampleDegSeq n)).Preconnected := by
  intro hpre
  let xA : ConstrainedRealization (bipartiteCounterexampleDegSeq n) SimpleGraph.IsBipartite :=
    ⟨⟨bipartiteCounterexampleA n, hasDegreeSeq_bipartiteCounterexampleA hn⟩,
      bipartiteCounterexampleA_isBipartite n⟩
  let xB : ConstrainedRealization (bipartiteCounterexampleDegSeq n) SimpleGraph.IsBipartite :=
    ⟨⟨bipartiteCounterexampleB n, hasDegreeSeq_bipartiteCounterexampleB hn⟩,
      bipartiteCounterexampleB_isBipartite n⟩
  obtain ⟨θ, hθ⟩ := exists_isConstrainedSwitchSeq_of_reachable (hpre xA xB)
  exact not_isConstrainedSwitchSeq_isBipartite_bipartiteCounterexampleA hn
    (fun ⟨φ⟩ ↦ not_iso_bipartiteCounterexample hn ⟨φ.symm⟩) θ hθ

/-- For every `n ≥ 3`, the subgraph of $\mathcal{G}(d)$ induced by bipartite realizations of
`bipartiteCounterexampleDegSeq n` is disconnected. -/
theorem not_connected_bipartiteRealizationGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (bipartiteRealizationGraph (bipartiteCounterexampleDegSeq n)).Connected :=
  fun hc ↦ not_preconnected_bipartiteRealizationGraph hn hc.preconnected

/-- Eight-vertex specialization ($n = 3$): no valid 2-switch sequence from $B_3$ to $B'_3$ stays
within bipartite graphs. -/
theorem not_isConstrainedSwitchSeq_bipartiteCounterexample_three
    (θ : List (TwoSwitch ((Fin 3 ⊕ Fin 3) ⊕ Fin 2))) :
    ¬ IsConstrainedSwitchSeq SimpleGraph.IsBipartite
        (bipartiteCounterexampleA 3) (bipartiteCounterexampleB 3) θ :=
  not_isConstrainedSwitchSeq_isBipartite_bipartiteCounterexampleA (le_refl 3)
    (fun ⟨φ⟩ ↦ not_iso_bipartiteCounterexample (le_refl 3) ⟨φ.symm⟩) θ

/-- Eight-vertex specialization ($n = 3$): every valid 2-switch sequence transforming $B_3$ into
$B'_3$ passes through a non-bipartite graph. -/
theorem exists_nonBipartite_on_switchSeq_bipartiteCounterexample_three
    {θ : List (TwoSwitch ((Fin 3 ⊕ Fin 3) ⊕ Fin 2))}
    (hseq : IsSwitchSeq (bipartiteCounterexampleA 3) (bipartiteCounterexampleB 3) θ) :
    ∃ θ₁ θ₂, θ = θ₁ ++ θ₂ ∧
      ¬ (applySwitchSeq (bipartiteCounterexampleA 3) θ₁).IsBipartite :=
  exists_nonBipartite_on_switchSeq_bipartiteCounterexampleA (le_refl 3)
    (fun ⟨φ⟩ ↦ not_iso_bipartiteCounterexample (le_refl 3) ⟨φ.symm⟩) hseq

/-- Eight-vertex specialization ($n = 3$): the bipartite realization subgraph for
`bipartiteCounterexampleDegSeq 3` is not preconnected. -/
theorem not_preconnected_bipartiteRealizationGraph_three :
    ¬ (bipartiteRealizationGraph (bipartiteCounterexampleDegSeq 3)).Preconnected :=
  not_preconnected_bipartiteRealizationGraph (le_refl 3)

/-- Eight-vertex specialization ($n = 3$): the bipartite realization subgraph for
`bipartiteCounterexampleDegSeq 3` is disconnected. -/
theorem not_connected_bipartiteRealizationGraph_three :
    ¬ (bipartiteRealizationGraph (bipartiteCounterexampleDegSeq 3)).Connected :=
  not_connected_bipartiteRealizationGraph (le_refl 3)

end BipartiteFamily

/-! ### 3. General Non-Bipartite Counterexample Family $N_k, N'_k$ ($k \ge 4$) -/

section NonBipartiteFamily

private def nonBipAdjA (k : ℕ) : Fin 3 ⊕ Fin k → Fin 3 ⊕ Fin k → Prop
  | .inl x, .inl y => x ≠ y
  | .inr x, .inr y => (x.val = 0 ∧ y.val ≠ 0) ∨ (x.val ≠ 0 ∧ y.val = 0)
  | _, _ => False

/-- The non-bipartite graph $N_k$ on `Fin 3 ⊕ Fin k` formed as the disjoint union of a triangle
$K_3$ on `Fin 3` and a star $S_k$ on `Fin k` centered at vertex `0`. -/
def nonBipartiteCounterexampleA (k : ℕ) : SimpleGraph (Fin 3 ⊕ Fin k) where
  Adj := nonBipAdjA k
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h.symm
    · cases h
    · cases h
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h rfl
    · rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact h2 h1⟩

@[simp]
lemma nonBipartiteCounterexampleA_adj_inl_inl (k : ℕ) (x y : Fin 3) :
    (nonBipartiteCounterexampleA k).Adj (.inl x) (.inl y) ↔ x ≠ y := by rfl

@[simp]
lemma nonBipartiteCounterexampleA_adj_inr_inr (k : ℕ) (x y : Fin k) :
    (nonBipartiteCounterexampleA k).Adj (.inr x) (.inr y) ↔
      (x.val = 0 ∧ y.val ≠ 0) ∨ (x.val ≠ 0 ∧ y.val = 0) := by rfl

@[simp]
lemma nonBipartiteCounterexampleA_adj_inl_inr (k : ℕ) (x : Fin 3) (y : Fin k) :
    ¬ (nonBipartiteCounterexampleA k).Adj (.inl x) (.inr y) := fun h ↦ by cases h

@[simp]
lemma nonBipartiteCounterexampleA_adj_inr_inl (k : ℕ) (x : Fin k) (y : Fin 3) :
    ¬ (nonBipartiteCounterexampleA k).Adj (.inr x) (.inl y) := fun h ↦ by cases h

private def nonBipAdjB (k : ℕ) : Fin 3 ⊕ Fin k → Fin 3 ⊕ Fin k → Prop
  | .inl x, .inl y => x.val < 2 ∧ y.val < 2 ∧ x ≠ y
  | .inl i, .inr j => (i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ (j.val = 1 ∨ j.val = 2))
  | .inr j, .inl i => (i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ (j.val = 1 ∨ j.val = 2))
  | .inr x, .inr y => (x.val = 0 ∧ 3 ≤ y.val) ∨ (3 ≤ x.val ∧ y.val = 0)

/-- The non-bipartite graph $N'_k$ on `Fin 3 ⊕ Fin k` ($k \ge 4$) realizing the exact same labeled
degree sequence as `nonBipartiteCounterexampleA k`, consisting of two connected components: a path
of order `3` centered at `Sum.inl 2` with leaves `Sum.inr 1, Sum.inr 2`, and a triangle on
`{Sum.inl 0, Sum.inl 1, Sum.inr 0}` with `k - 3` leaves `Sum.inr 3, …, Sum.inr (k - 1)` attached
to `Sum.inr 0`. -/
def nonBipartiteCounterexampleB (k : ℕ) : SimpleGraph (Fin 3 ⊕ Fin k) where
  Adj := nonBipAdjB k
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h.2.2 rfl
    · rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> omega⟩

@[simp]
lemma nonBipartiteCounterexampleB_adj_inl_inl (k : ℕ) (x y : Fin 3) :
    (nonBipartiteCounterexampleB k).Adj (.inl x) (.inl y) ↔ x.val < 2 ∧ y.val < 2 ∧ x ≠ y := by
  rfl

@[simp]
lemma nonBipartiteCounterexampleB_adj_inl_inr (k : ℕ) (i : Fin 3) (j : Fin k) :
    (nonBipartiteCounterexampleB k).Adj (.inl i) (.inr j) ↔
      (i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ (j.val = 1 ∨ j.val = 2)) := by rfl

@[simp]
lemma nonBipartiteCounterexampleB_adj_inr_inl (k : ℕ) (j : Fin k) (i : Fin 3) :
    (nonBipartiteCounterexampleB k).Adj (.inr j) (.inl i) ↔
      (i.val < 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ (j.val = 1 ∨ j.val = 2)) := by rfl

@[simp]
lemma nonBipartiteCounterexampleB_adj_inr_inr (k : ℕ) (x y : Fin k) :
    (nonBipartiteCounterexampleB k).Adj (.inr x) (.inr y) ↔
      (x.val = 0 ∧ 3 ≤ y.val) ∨ (3 ≤ x.val ∧ y.val = 0) := by rfl

/-- Common labeled degree sequence of `nonBipartiteCounterexampleA k` and
`nonBipartiteCounterexampleB k` for `k ≥ 4`: the three `Fin 3` vertices have degree `2`, vertex
`Sum.inr 0` has degree `k - 1`, and the remaining `k - 1` vertices of `Fin k` have degree `1`. -/
def nonBipartiteCounterexampleDegSeq (k : ℕ) : Fin 3 ⊕ Fin k → ℕ
  | .inl _ => 2
  | .inr j => if j.val = 0 then k - 1 else 1

lemma nonBipartiteCounterexampleDegSeq_def (k : ℕ) :
    nonBipartiteCounterexampleDegSeq k = fun v ↦ match v with
      | .inl _ => 2
      | .inr j => if j.val = 0 then k - 1 else 1 := by rfl

@[simp]
lemma nonBipartiteCounterexampleDegSeq_inl (k : ℕ) (i : Fin 3) :
    nonBipartiteCounterexampleDegSeq k (.inl i) = 2 := by rfl

@[simp]
lemma nonBipartiteCounterexampleDegSeq_inr (k : ℕ) (j : Fin k) :
    nonBipartiteCounterexampleDegSeq k (.inr j) = if j.val = 0 then k - 1 else 1 := by rfl

/-- `nonBipartiteCounterexampleA k` ($N_k$) is not bipartite for any `k`, as its `Fin 3` component
is a triangle. -/
theorem not_isBipartite_nonBipartiteCounterexampleA (k : ℕ) :
    ¬ (nonBipartiteCounterexampleA k).IsBipartite :=
  not_isBipartite_of_triangle (u := .inl 0) (v := .inl 1) (w := .inl 2)
    (by simp) (by simp) (by simp)

/-- For every `k ≥ 4`, `nonBipartiteCounterexampleB k` ($N'_k$) is not bipartite, as
`{Sum.inl 0, Sum.inl 1, Sum.inr 0}` induces a triangle. -/
theorem not_isBipartite_nonBipartiteCounterexampleB {k : ℕ} (hk : 4 ≤ k) :
    ¬ (nonBipartiteCounterexampleB k).IsBipartite :=
  not_isBipartite_of_triangle (u := .inl 0) (v := .inl 1) (w := .inr ⟨0, by omega⟩)
    (by simp) (Or.inl ⟨by simp, rfl⟩) (Or.inl ⟨by simp, rfl⟩)

/-- For every `k ≥ 4`, `nonBipartiteCounterexampleA k` ($N_k$) has labeled degree sequence
`nonBipartiteCounterexampleDegSeq k`. -/
theorem hasDegreeSeq_nonBipartiteCounterexampleA {k : ℕ} (hk : 4 ≤ k) :
    HasDegreeSeq (nonBipartiteCounterexampleDegSeq k) (nonBipartiteCounterexampleA k) := by
  rw [hasDegreeSeq_iff]
  rintro (i | j)
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hns : (nonBipartiteCounterexampleA k).neighborSet (.inl 0) = {.inl 1, .inl 2} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp
      rw [hns, Set.ncard_pair (by simp), nonBipartiteCounterexampleDegSeq_inl]
    · have hns : (nonBipartiteCounterexampleA k).neighborSet (.inl 1) = {.inl 0, .inl 2} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp
      rw [hns, Set.ncard_pair (by simp), nonBipartiteCounterexampleDegSeq_inl]
    · have hns : (nonBipartiteCounterexampleA k).neighborSet (.inl 2) = {.inl 0, .inl 1} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp
      rw [hns, Set.ncard_pair (by simp), nonBipartiteCounterexampleDegSeq_inl]
  · by_cases hj : j.val = 0
    · let r₀ : Fin k := ⟨0, by omega⟩
      have hns : (nonBipartiteCounterexampleA k).neighborSet (.inr j) =
          Sum.inr '' (Set.univ \ {r₀}) := by
        ext w; rcases w with (x | y)
        · simp
        · simp only [mem_neighborSet, nonBipartiteCounterexampleA_adj_inr_inr, hj, true_and,
            ne_eq, not_true_eq_false, false_and, or_false, Set.mem_image, Sum.inr.injEq,
            exists_eq_right, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff]
          simp [r₀, Fin.ext_iff]
      rw [hns, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_sdiff_singleton_of_mem (Set.mem_univ r₀), Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      simp [hj]
    · have hns : (nonBipartiteCounterexampleA k).neighborSet (.inr j) = {.inr ⟨0, by omega⟩} := by
        ext w; rcases w with (x | y) <;> simp [hj, Fin.ext_iff]
      rw [hns, Set.ncard_singleton]
      simp [hj]

/-- For every `k ≥ 4`, `nonBipartiteCounterexampleB k` ($N'_k$) has the same pointwise degree
sequence `nonBipartiteCounterexampleDegSeq k` as `nonBipartiteCounterexampleA k` ($N_k$). -/
theorem hasDegreeSeq_nonBipartiteCounterexampleB {k : ℕ} (hk : 4 ≤ k) :
    HasDegreeSeq (nonBipartiteCounterexampleDegSeq k) (nonBipartiteCounterexampleB k) := by
  rw [hasDegreeSeq_iff]
  let r₀ : Fin k := ⟨0, by omega⟩
  let r₁ : Fin k := ⟨1, by omega⟩
  let r₂ : Fin k := ⟨2, by omega⟩
  rintro (i | j)
  · rcases fin3_cases i with rfl | rfl | rfl
    · have hns : (nonBipartiteCounterexampleB k).neighborSet (.inl 0) = {.inl 1, .inr r₀} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp [r₀, Fin.ext_iff]
      rw [hns, Set.ncard_pair (by simp), nonBipartiteCounterexampleDegSeq_inl]
    · have hns : (nonBipartiteCounterexampleB k).neighborSet (.inl 1) = {.inl 0, .inr r₀} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp [r₀, Fin.ext_iff]
      rw [hns, Set.ncard_pair (by simp), nonBipartiteCounterexampleDegSeq_inl]
    · have hns : (nonBipartiteCounterexampleB k).neighborSet (.inl 2) = {.inr r₁, .inr r₂} := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp
        · simp [r₁, r₂, Fin.ext_iff]
      rw [hns, Set.ncard_pair (by simp [r₁, r₂]), nonBipartiteCounterexampleDegSeq_inl]
  · by_cases hj0 : j.val = 0
    · have hns : (nonBipartiteCounterexampleB k).neighborSet (.inr j) =
          insert (.inl 0) (insert (.inl 1) (Sum.inr '' (((Set.univ \ {r₀}) \ {r₁}) \ {r₂}))) := by
        ext w; rcases w with (x | y)
        · rcases fin3_cases x with rfl | rfl | rfl <;> simp [hj0]
        · simp only [mem_neighborSet, nonBipartiteCounterexampleB_adj_inr_inr, hj0, true_and,
            Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_image, Sum.inr.injEq,
            exists_eq_right, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff]
          simp only [r₀, r₁, r₂, Fin.ext_iff]
          omega
      have hc3 : ((((Set.univ : Set (Fin k)) \ {r₀}) \ {r₁}) \ {r₂}).ncard = k - 3 := by
        have hm1 : r₁ ∈ (Set.univ : Set (Fin k)) \ {r₀} := by simp [r₀, r₁]
        have hm2 : r₂ ∈ ((Set.univ : Set (Fin k)) \ {r₀}) \ {r₁} := by simp [r₀, r₁, r₂]
        rw [Set.ncard_sdiff_singleton_of_mem hm2, Set.ncard_sdiff_singleton_of_mem hm1,
          Set.ncard_sdiff_singleton_of_mem (Set.mem_univ r₀), Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      rw [hns, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inr_injective, hc3]
      simp only [nonBipartiteCounterexampleDegSeq_inr, hj0, ↓reduceIte]
      omega
    · by_cases hj12 : j.val = 1 ∨ j.val = 2
      · have hns : (nonBipartiteCounterexampleB k).neighborSet (.inr j) = {.inl 2} := by
          ext w; rcases w with (x | y)
          · rcases fin3_cases x with rfl | rfl | rfl <;> simp [hj12, hj0]
          · simp only [mem_neighborSet, nonBipartiteCounterexampleB_adj_inr_inr, hj0, false_and,
              false_or, Set.mem_singleton_iff, reduceCtorEq, iff_false]
            omega
        rw [hns, Set.ncard_singleton]
        simp [hj0]
      · have hj3 : 3 ≤ j.val := by omega
        have hns : (nonBipartiteCounterexampleB k).neighborSet (.inr j) = {.inr r₀} := by
          ext w; rcases w with (x | y)
          · rcases fin3_cases x with rfl | rfl | rfl <;> simp <;> omega
          · simp only [mem_neighborSet, nonBipartiteCounterexampleB_adj_inr_inr, hj3, true_and,
              Set.mem_singleton_iff, Sum.inr.injEq, r₀, Fin.ext_iff]
            omega
        rw [hns, Set.ncard_singleton]
        simp [hj0]

/-- For every `k ≥ 4`, `nonBipartiteCounterexampleA k` ($N_k$) and `nonBipartiteCounterexampleB k`
($N'_k$) are not isomorphic: the unique vertex of degree `k - 1` has only degree-`1` neighbors in
$N_k$, whereas in $N'_k$ it is adjacent to two vertices of degree `2`. -/
theorem not_iso_nonBipartiteCounterexample {k : ℕ} (hk : 4 ≤ k) :
    ¬ Nonempty (nonBipartiteCounterexampleA k ≃g nonBipartiteCounterexampleB k) := by
  rintro ⟨φ⟩
  have hdA := (hasDegreeSeq_iff _ _).mp (hasDegreeSeq_nonBipartiteCounterexampleA hk)
  have hdB := (hasDegreeSeq_iff _ _).mp (hasDegreeSeq_nonBipartiteCounterexampleB hk)
  let c₀ : Fin 3 ⊕ Fin k := .inr ⟨0, by omega⟩
  have deg_c₀_iff : ∀ w : Fin 3 ⊕ Fin k,
      nonBipartiteCounterexampleDegSeq k w = k - 1 ↔ w = c₀ := by
    rintro (i | j)
    · simp only [nonBipartiteCounterexampleDegSeq_inl, c₀, reduceCtorEq, iff_false]; omega
    · by_cases hj : j.val = 0
      · simp [c₀, Fin.ext_iff, hj]
      · rw [nonBipartiteCounterexampleDegSeq_inr]
        refine ⟨fun h ↦ ?_, fun h ↦ absurd (congrArg Fin.val (Sum.inr.inj h)) hj⟩
        split_ifs at h; omega
  have hφc₀ : φ c₀ = c₀ := by
    rw [← deg_c₀_iff, ← hdB (φ c₀), iso_ncard_neighborSet_eq φ c₀, hdA c₀]; simp [c₀]
  let u := φ.symm (.inl 0)
  have hadjB : (nonBipartiteCounterexampleB k).Adj (φ c₀) (φ u) := by
    rw [hφc₀, φ.apply_symm_apply]; exact Or.inl ⟨by simp, rfl⟩
  have hadjA : (nonBipartiteCounterexampleA k).Adj c₀ u := φ.map_adj_iff.mp hadjB
  have hdeg_u : ((nonBipartiteCounterexampleA k).neighborSet u).ncard = 2 := by
    rw [← iso_ncard_neighborSet_eq φ u, φ.apply_symm_apply, hdB (.inl 0)]; rfl
  rcases u with (i | j)
  · simp [c₀] at hadjA
  · simp only [c₀, nonBipartiteCounterexampleA_adj_inr_inr, true_and, ne_eq, not_true_eq_false,
      false_and, or_false] at hadjA
    rw [hdA (.inr j)] at hdeg_u
    simp [hadjA] at hdeg_u

private lemma canonical_twoSwitch_isTree {k : ℕ} (hk : 4 ≤ k) {x₁ x₂ : Fin 3}
    {r₀ y₁ : Fin k} (hr₀ : r₀.val = 0) (hy₁ : y₁.val ≠ 0)
    {τ : TwoSwitch (Fin 3 ⊕ Fin k)}
    (hτ : τ.IsValid (nonBipartiteCounterexampleA k))
    (ha : τ.a = .inl x₁) (hb : τ.b = .inl x₂) (hc : τ.c = .inr r₀) (hd : τ.d = .inr y₁) :
    (τ.apply (nonBipartiteCounterexampleA k)).IsTree := by
  classical
  let H := τ.apply (nonBipartiteCounterexampleA k)
  have hx12 : x₁ ≠ x₂ := by
    have eab := ((τ.isValid_iff _).mp hτ).2.2.2.2.2.2.1
    rwa [ha, hb, nonBipartiteCounterexampleA_adj_inl_inl] at eab
  let x₃ : Fin 3 := ⟨3 - x₁.val - x₂.val, by
    have := x₁.isLt; have := x₂.isLt; have : x₁.val ≠ x₂.val := fun h ↦ hx12 (Fin.ext h); omega⟩
  have hx31 : x₃ ≠ x₁ := by
    intro h; have h' := congrArg Fin.val h; dsimp [x₃] at h'
    have := x₁.isLt; have := x₂.isLt; have : x₁.val ≠ x₂.val := fun e ↦ hx12 (Fin.ext e); omega
  have hx32 : x₃ ≠ x₂ := by
    intro h; have h' := congrArg Fin.val h; dsimp [x₃] at h'
    have := x₁.isLt; have := x₂.isLt; have : x₁.val ≠ x₂.val := fun e ↦ hx12 (Fin.ext e); omega
  have hadj_ac : H.Adj (.inl x₁) (.inr r₀) := by
    rw [← ha, ← hc, τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inl rfl)
  have hadj_bd : H.Adj (.inl x₂) (.inr y₁) := by
    rw [← hb, ← hd, τ.adj_apply_of_isValid hτ]; exact Or.inr (Or.inr rfl)
  have hadj_13 : H.Adj (.inl x₁) (.inl x₃) := by
    rw [τ.adj_apply_of_isValid hτ]
    refine Or.inl ⟨hx31.symm, ?_, ?_⟩
    · rw [ne_eq, Sym2.eq_iff, ha, hb]; simp [hx32, hx12]
    · rw [ne_eq, Sym2.eq_iff, hc, hd]; simp
  have hadj_32 : H.Adj (.inl x₃) (.inl x₂) := by
    rw [τ.adj_apply_of_isValid hτ]
    refine Or.inl ⟨hx32, ?_, ?_⟩
    · rw [ne_eq, Sym2.eq_iff, ha, hb]; simp [hx31, hx12.symm]
    · rw [ne_eq, Sym2.eq_iff, hc, hd]; simp
  have hreach_r0 : H.Reachable (.inl x₁) (.inr r₀) := hadj_ac.reachable
  have hreach_x3 : H.Reachable (.inl x₁) (.inl x₃) := hadj_13.reachable
  have hreach_x2 : H.Reachable (.inl x₁) (.inl x₂) := hreach_x3.trans hadj_32.reachable
  have hreach_y1 : H.Reachable (.inl x₁) (.inr y₁) := hreach_x2.trans hadj_bd.reachable
  have hconn : H.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨.inl x₁, ?_⟩
    rintro (x | y)
    · have hx_cases : x = x₁ ∨ x = x₂ ∨ x = x₃ := by
        have := x.isLt; have := x₁.isLt; have := x₂.isLt
        have : x₁.val ≠ x₂.val := fun h ↦ hx12 (Fin.ext h)
        simp only [Fin.ext_iff, x₃]; omega
      rcases hx_cases with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact hreach_x2
      · exact hreach_x3
    · by_cases hy0 : y = r₀
      · exact hy0 ▸ hreach_r0
      · by_cases hy_eq : y = y₁
        · exact hy_eq ▸ hreach_y1
        · have hy_val : y.val ≠ 0 := fun h ↦ hy0 (Fin.ext (h.trans hr₀.symm))
          have hadj_ry : H.Adj (.inr r₀) (.inr y) := by
            rw [τ.adj_apply_of_isValid hτ]
            refine Or.inl ⟨Or.inl ⟨hr₀, hy_val⟩, ?_, ?_⟩
            · rw [ne_eq, Sym2.eq_iff, ha, hb]; simp
            · rw [ne_eq, Sym2.eq_iff, hc, hd]
              have hr0_ne_y1 : r₀ ≠ y₁ := fun h ↦ hy₁ (h ▸ hr₀)
              simp [hy_eq, hr0_ne_y1]
          exact hreach_r0.trans hadj_ry.reachable
  have hdeg : ∀ v, H.degree v = nonBipartiteCounterexampleDegSeq k v :=
    (hasDegreeSeq_iff_degree _ H).mp
      (τ.hasDegreeSeq_apply (hasDegreeSeq_nonBipartiteCounterexampleA hk))
  have hsum : ∑ v : Fin 3 ⊕ Fin k, H.degree v = 2 * (k + 2) := by
    simp_rw [hdeg]; rw [Fintype.sum_sum_type]
    have hsumL : (∑ i : Fin 3, nonBipartiteCounterexampleDegSeq k (.inl i)) = 6 := by simp
    have hsumR : (∑ j : Fin k, nonBipartiteCounterexampleDegSeq k (.inr j)) = 2 * k - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have h0 : nonBipartiteCounterexampleDegSeq k (.inr r₀) = k - 1 := by simp [hr₀]
      have hrest : ∀ j ∈ (Finset.univ : Finset (Fin k)).erase r₀,
          nonBipartiteCounterexampleDegSeq k (.inr j) = 1 := by
        intro j hj
        have hjv : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (h.trans hr₀.symm))
        simp [hjv]
      rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hsumL, hsumR]; omega
  have hedges : 2 * H.edgeFinset.card = 2 * (k + 2) := by
    rw [← H.sum_degrees_eq_twice_card_edges, hsum]
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- One-step 2-switch lemma on `nonBipartiteCounterexampleA k` ($N_k$) for `k ≥ 4`: every valid
2-switch on $N_k$ switches one edge of $K_3$ with one edge of $S_k$ and produces a tree. -/
theorem nonBipartiteCounterexampleA_twoSwitch_isTree {k : ℕ} (hk : 4 ≤ k)
    {τ : TwoSwitch (Fin 3 ⊕ Fin k)}
    (hτ : τ.IsValid (nonBipartiteCounterexampleA k)) :
    (τ.apply (nonBipartiteCounterexampleA k)).IsTree := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, eab, ecd, _, _⟩ := (τ.isValid_iff _).mp hτ
  rcases ha : τ.a with (x₁ | y₁) <;> rcases hb : τ.b with (x₂ | y₂)
  · rcases hc : τ.c with (x₃ | y₃) <;> rcases hd : τ.d with (x₄ | y₄)
    · exfalso
      rw [ha, hb] at hab; rw [ha, hc] at hac; rw [ha, hd] at had
      rw [hb, hc] at hbc; rw [hb, hd] at hbd; rw [hc, hd] at hcd
      simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff] at hab hac had hbc hbd hcd
      have := x₁.isLt; have := x₂.isLt; have := x₃.isLt; have := x₄.isLt; omega
    · rw [hc, hd] at ecd; cases ecd
    · rw [hc, hd] at ecd; cases ecd
    · rw [hc, hd, nonBipartiteCounterexampleA_adj_inr_inr] at ecd
      rcases ecd with ⟨hy3, hy4⟩ | ⟨hy3, hy4⟩
      · exact canonical_twoSwitch_isTree hk hy3 hy4 hτ ha hb hc hd
      · rw [← flipRows_apply hτ]
        exact canonical_twoSwitch_isTree hk hy4 hy3 (flipRows_isValid hτ) hb ha hd hc
  · rw [ha, hb] at eab; cases eab
  · rw [ha, hb] at eab; cases eab
  · rcases hc : τ.c with (x₃ | y₃) <;> rcases hd : τ.d with (x₄ | y₄)
    · rw [ha, hb, nonBipartiteCounterexampleA_adj_inr_inr] at eab
      rw [← swapRows_apply hτ]
      have hτ' := swapRows_isValid hτ
      rcases eab with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · exact canonical_twoSwitch_isTree hk hy1 hy2 hτ' hc hd ha hb
      · rw [← flipRows_apply hτ']
        exact canonical_twoSwitch_isTree hk hy2 hy1 (flipRows_isValid hτ') hd hc hb ha
    · rw [hc, hd] at ecd; cases ecd
    · rw [hc, hd] at ecd; cases ecd
    · exfalso
      rw [ha, hb, nonBipartiteCounterexampleA_adj_inr_inr] at eab
      rw [hc, hd, nonBipartiteCounterexampleA_adj_inr_inr] at ecd
      rw [ha, hc] at hac; rw [ha, hd] at had; rw [hb, hc] at hbc; rw [hb, hd] at hbd
      simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hac had hbc hbd
      rcases eab with ⟨h1, _⟩ | ⟨_, h1⟩ <;> rcases ecd with ⟨h2, _⟩ | ⟨_, h2⟩ <;> omega

/-- Isomorphism-invariant one-step 2-switch lemma for $N_k$ (`k ≥ 4`): for any graph `G`
isomorphic to `nonBipartiteCounterexampleA k` and any valid 2-switch `τ` on `G`, `τ(G)` is a tree
and hence bipartite. -/
theorem nonBipartiteCounterexampleA_twoSwitch_of_iso {V : Type*} {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph V} (φ : G ≃g nonBipartiteCounterexampleA k)
    {τ : TwoSwitch V} (hτ : τ.IsValid G) :
    (τ.apply G).IsTree ∧ (τ.apply G).IsBipartite := by
  let ψ := applyTwoSwitchIso φ hτ
  have htree : (τ.apply G).IsTree :=
    ψ.isTree_iff.mpr (nonBipartiteCounterexampleA_twoSwitch_isTree hk (mapTwoSwitch_isValid φ hτ))
  exact ⟨htree, htree.isBipartite⟩

/-- Path-obstruction theorem for $N_k$ (`k ≥ 4`): no valid 2-switch sequence from
`nonBipartiteCounterexampleA k` to any distinct graph `N ≠ nonBipartiteCounterexampleA k` can
remain entirely within the class of non-bipartite graphs. -/
theorem not_isConstrainedSwitchSeq_nonBipartite_of_ne {k : ℕ} (hk : 4 ≤ k)
    {N : SimpleGraph (Fin 3 ⊕ Fin k)} (hne : N ≠ nonBipartiteCounterexampleA k)
    (θ : List (TwoSwitch (Fin 3 ⊕ Fin k))) :
    ¬ IsConstrainedSwitchSeq (fun G ↦ ¬ G.IsBipartite) (nonBipartiteCounterexampleA k) N θ := by
  cases θ with
  | nil => exact fun hseq ↦ hne ((isConstrainedSwitchSeq_nil _ _ _).mp hseq).2.symm
  | cons τ θ =>
    intro hseq
    obtain ⟨_, hτ, hrest⟩ := (isConstrainedSwitchSeq_cons _ _ _ τ θ).mp hseq
    exact hrest.left (nonBipartiteCounterexampleA_twoSwitch_isTree hk hτ).isBipartite

/-- Path-obstruction theorem for $N_k$ (`k ≥ 4`, non-isomorphic form): no valid 2-switch sequence
from `nonBipartiteCounterexampleA k` to a graph `N` with
`¬ Nonempty (N ≃g nonBipartiteCounterexampleA k)` stays within non-bipartite graphs. -/
theorem not_isConstrainedSwitchSeq_nonBipartite_of_not_iso {k : ℕ} (hk : 4 ≤ k)
    {N : SimpleGraph (Fin 3 ⊕ Fin k)}
    (hnotIso : ¬ Nonempty (N ≃g nonBipartiteCounterexampleA k))
    (θ : List (TwoSwitch (Fin 3 ⊕ Fin k))) :
    ¬ IsConstrainedSwitchSeq (fun G ↦ ¬ G.IsBipartite) (nonBipartiteCounterexampleA k) N θ :=
  not_isConstrainedSwitchSeq_nonBipartite_of_ne hk (fun h ↦ hnotIso ⟨h ▸ Iso.refl⟩) θ

/-- Explicit intermediate-witness form of the path-obstruction theorem for $N_k$ (`k ≥ 4`): every
valid 2-switch sequence transforming `nonBipartiteCounterexampleA k` into a distinct graph `N`
passes through a bipartite graph (in fact already after the first step). -/
theorem exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_ne {k : ℕ} (hk : 4 ≤ k)
    {N : SimpleGraph (Fin 3 ⊕ Fin k)} (hne : N ≠ nonBipartiteCounterexampleA k)
    {θ : List (TwoSwitch (Fin 3 ⊕ Fin k))}
    (hseq : IsSwitchSeq (nonBipartiteCounterexampleA k) N θ) :
    ∃ θ₁ θ₂, θ = θ₁ ++ θ₂ ∧ (applySwitchSeq (nonBipartiteCounterexampleA k) θ₁).IsBipartite := by
  obtain ⟨θ₁, θ₂, hsplit, hnn⟩ := exists_prefix_not_of_isSwitchSeq_not_constrained hseq
    (not_isConstrainedSwitchSeq_nonBipartite_of_ne hk hne θ)
  exact ⟨θ₁, θ₂, hsplit, not_not.mp hnn⟩

/-- Explicit intermediate-witness form of the path-obstruction theorem for $N_k$ (`k ≥ 4`,
non-isomorphic form): every valid 2-switch sequence transforming `nonBipartiteCounterexampleA k`
into a graph `N` not isomorphic to $N_k$ passes through a bipartite graph. -/
theorem exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_not_iso {k : ℕ} (hk : 4 ≤ k)
    {N : SimpleGraph (Fin 3 ⊕ Fin k)}
    (hnotIso : ¬ Nonempty (N ≃g nonBipartiteCounterexampleA k))
    {θ : List (TwoSwitch (Fin 3 ⊕ Fin k))}
    (hseq : IsSwitchSeq (nonBipartiteCounterexampleA k) N θ) :
    ∃ θ₁ θ₂, θ = θ₁ ++ θ₂ ∧ (applySwitchSeq (nonBipartiteCounterexampleA k) θ₁).IsBipartite :=
  exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_ne hk
    (fun h ↦ hnotIso ⟨h ▸ Iso.refl⟩) hseq

/-- For every `k ≥ 4`, the non-bipartite realization subgraph
`nonBipartiteRealizationGraph (nonBipartiteCounterexampleDegSeq k)` is not preconnected: $N_k$ and
$N'_k$ lie in distinct connected components. -/
theorem not_preconnected_nonBipartiteRealizationGraph {k : ℕ} (hk : 4 ≤ k) :
    ¬ (nonBipartiteRealizationGraph (nonBipartiteCounterexampleDegSeq k)).Preconnected := by
  intro hpre
  let xA :
      ConstrainedRealization (nonBipartiteCounterexampleDegSeq k) (fun G ↦ ¬ G.IsBipartite) :=
    ⟨⟨nonBipartiteCounterexampleA k, hasDegreeSeq_nonBipartiteCounterexampleA hk⟩,
      not_isBipartite_nonBipartiteCounterexampleA k⟩
  let xB :
      ConstrainedRealization (nonBipartiteCounterexampleDegSeq k) (fun G ↦ ¬ G.IsBipartite) :=
    ⟨⟨nonBipartiteCounterexampleB k, hasDegreeSeq_nonBipartiteCounterexampleB hk⟩,
      not_isBipartite_nonBipartiteCounterexampleB hk⟩
  obtain ⟨θ, hθ⟩ := exists_isConstrainedSwitchSeq_of_reachable (hpre xA xB)
  exact not_isConstrainedSwitchSeq_nonBipartite_of_not_iso hk
    (fun ⟨φ⟩ ↦ not_iso_nonBipartiteCounterexample hk ⟨φ.symm⟩) θ hθ

/-- For every `k ≥ 4`, the subgraph of $\mathcal{G}(d)$ induced by non-bipartite realizations of
`nonBipartiteCounterexampleDegSeq k` is disconnected. -/
theorem not_connected_nonBipartiteRealizationGraph {k : ℕ} (hk : 4 ≤ k) :
    ¬ (nonBipartiteRealizationGraph (nonBipartiteCounterexampleDegSeq k)).Connected :=
  fun hc ↦ not_preconnected_nonBipartiteRealizationGraph hk hc.preconnected

/-- Seven-vertex specialization ($k = 4$): no valid 2-switch sequence from $N_4$ to $N'_4$ stays
within non-bipartite graphs. -/
theorem not_isConstrainedSwitchSeq_nonBipartiteCounterexample_four
    (θ : List (TwoSwitch (Fin 3 ⊕ Fin 4))) :
    ¬ IsConstrainedSwitchSeq (fun G ↦ ¬ G.IsBipartite)
        (nonBipartiteCounterexampleA 4) (nonBipartiteCounterexampleB 4) θ :=
  not_isConstrainedSwitchSeq_nonBipartite_of_not_iso (le_refl 4)
    (fun ⟨φ⟩ ↦ not_iso_nonBipartiteCounterexample (le_refl 4) ⟨φ.symm⟩) θ

/-- Seven-vertex specialization ($k = 4$): every valid 2-switch sequence transforming $N_4$ into
$N'_4$ passes through a bipartite graph. -/
theorem exists_bipartite_on_switchSeq_nonBipartiteCounterexample_four
    {θ : List (TwoSwitch (Fin 3 ⊕ Fin 4))}
    (hseq : IsSwitchSeq (nonBipartiteCounterexampleA 4) (nonBipartiteCounterexampleB 4) θ) :
    ∃ θ₁ θ₂, θ = θ₁ ++ θ₂ ∧ (applySwitchSeq (nonBipartiteCounterexampleA 4) θ₁).IsBipartite :=
  exists_bipartite_on_switchSeq_nonBipartiteCounterexampleA_of_not_iso (le_refl 4)
    (fun ⟨φ⟩ ↦ not_iso_nonBipartiteCounterexample (le_refl 4) ⟨φ.symm⟩) hseq

/-- Seven-vertex specialization ($k = 4$): the non-bipartite realization subgraph for
`nonBipartiteCounterexampleDegSeq 4` is not preconnected. -/
theorem not_preconnected_nonBipartiteRealizationGraph_four :
    ¬ (nonBipartiteRealizationGraph (nonBipartiteCounterexampleDegSeq 4)).Preconnected :=
  not_preconnected_nonBipartiteRealizationGraph (le_refl 4)

/-- Seven-vertex specialization ($k = 4$): the non-bipartite realization subgraph for
`nonBipartiteCounterexampleDegSeq 4` is disconnected. -/
theorem not_connected_nonBipartiteRealizationGraph_four :
    ¬ (nonBipartiteRealizationGraph (nonBipartiteCounterexampleDegSeq 4)).Connected :=
  not_connected_nonBipartiteRealizationGraph (le_refl 4)

end NonBipartiteFamily

end Papers.arxiv_2603_07439
