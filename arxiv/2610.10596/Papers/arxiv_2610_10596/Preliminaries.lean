module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shengbao Wang,
"Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness",
arXiv:2610.10596 (v2), https://arxiv.org/abs/2610.10596.
Original paper copyright (c) 2026 Shengbao Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Optimization.Combinatorial.Dijkstra

import Mathlib.Data.Fintype.EquivFin

/-!
# Preliminaries: Positive-Weight Walks, Three-Set Vertex Partition, and First-Step Optimality

Formalization of Section 2 (Preliminaries, Subsections 2.1–2.2, and Figure 1) of Shengbao Wang,
*Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness*
(`main.tex`, `arXiv:2610.10596v2`):

1. Strict positivity and monotonicity of additive path weights along proper extensions, prefix
   simplicity of vertex-simple walks, and strictly length- and weight-reducing cycle removal on
   walks with repeated vertices under strictly positive edge weights (plus nonnegative extension
   monotonicity).
2. The three-way vertex partition relative to a solved set `S : Finset V`: the unsolved set
   `unsolvedSet S`, frontier `frontierSet S`, and invisible set `invisibleSet S`, together with
   disjoint-partition identities and the first-entry frontier decomposition
   `path_exists_first_frontier_entry`.
3. Motivating first-step global optimality (`first_step_le_addWeight_of_ne`,
   `first_step_lt_addWeight_of_two_le_length`, `first_step_shortestPathDist_eq`, and
   `exists_first_step_min_of_reachable`): a minimum-weight outgoing edge from `s` to `vstar ≠ s`
   is shortest not only to `vstar`, but among all walks from `s` to vertices other than `s`.

## Main declarations
- `path_addWeight_pos_of_length_pos`, `path_addWeight_pos_iff_length_pos`,
  `path_addWeight_lt_addWeight_comp_of_length_pos`,
  `path_addWeight_le_addWeight_comp_of_nonneg`, `path_nodup_vertices_left_of_comp`,
  `path_exists_nodup_vertices_addWeight_lt_of_not_nodup`,
  `path_exists_nodup_vertices_addWeight_le_of_pos`.
- `unsolvedSet`, `frontierSet`, `invisibleSet`, `unsolvedSet_def`, `frontierSet_def`,
  `invisibleSet_def`, `mem_unsolvedSet_iff`, `mem_frontierSet_iff`, `mem_invisibleSet_iff`,
  `frontierSet_subset_unsolvedSet`, `invisibleSet_subset_unsolvedSet`, `disjoint_unsolvedSet`,
  `union_unsolvedSet`, `disjoint_frontierSet_invisibleSet`, `frontierSet_union_invisibleSet`,
  `disjoint_solved_frontierSet`, `disjoint_solved_invisibleSet`,
  `path_exists_first_frontier_entry`, `ne_of_mem_frontierSet_of_mem_invisibleSet`,
  `path_first_frontier_entry_length_pos_of_mem_invisibleSet`,
  `path_addWeight_first_frontier_entry_lt_of_mem_invisibleSet`.
- `path_exists_first_outgoing_edge_of_ne`, `path_exists_first_outgoing_edge_of_nodup_of_ne`,
  `first_step_le_addWeight_of_ne`, `first_step_toPath_addWeight_le_of_ne`,
  `first_step_lt_addWeight_of_two_le_length`, `first_step_shortestPathDist_eq`,
  `exists_first_step_min_of_reachable`, `finThreeStepQuiver`, `finThreeStepWeight`,
  `finThreeStep_witness`.

## Source correspondence
In `main.tex` (`arXiv:2610.10596v2`):
- Section 2 (`\label{sec:prelim}`): `path_addWeight_pos_of_length_pos`,
  `path_addWeight_pos_iff_length_pos`, `path_addWeight_lt_addWeight_comp_of_length_pos`,
  `path_addWeight_le_addWeight_comp_of_nonneg`, `path_nodup_vertices_left_of_comp`,
  `path_exists_nodup_vertices_addWeight_lt_of_not_nodup`,
  `path_exists_nodup_vertices_addWeight_le_of_pos`.
- Subsection 2.1 and Figure 1 (`\label{fig:spatial}`): `unsolvedSet`, `frontierSet`,
  `invisibleSet`, partition identities (`union_unsolvedSet`, `frontierSet_union_invisibleSet`,
  `disjoint_unsolvedSet`, `disjoint_frontierSet_invisibleSet`, `disjoint_solved_frontierSet`,
  `disjoint_solved_invisibleSet`), `path_exists_first_frontier_entry`, and
  `path_first_frontier_entry_length_pos_of_mem_invisibleSet`.
- Subsection 2.2: `path_exists_first_outgoing_edge_of_ne`,
  `path_exists_first_outgoing_edge_of_nodup_of_ne`, `first_step_le_addWeight_of_ne`,
  `first_step_lt_addWeight_of_two_le_length`, `first_step_shortestPathDist_eq`, and
  `exists_first_step_min_of_reachable`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_10596

open Quiver

/-! ### Positive and nonnegative edge weights, proper extensions, and cycle removal -/

section WalkWeights

variable {V : Type*} [Quiver V]

/-- Every prefix of a vertex-simple walk is vertex-simple. -/
theorem path_nodup_vertices_left_of_comp {a b c : V} {p : Path a b} {q : Path b c}
    (hpq : (p.comp q).vertices.Nodup) : p.vertices.Nodup := by
  have hcomp : (p.comp q).vertices = p.vertices.dropLast ++ q.vertices := Path.vertices_comp p q
  rw [hcomp] at hpq
  have hq_cons : ∃ l : List V, q.vertices = b :: l := by
    cases q with
    | nil => exact ⟨[], by simp⟩
    | cons q' e =>
      have hne : (q'.cons e).vertices ≠ [] := by simp
      obtain ⟨hd, tl, heq⟩ := List.exists_cons_of_ne_nil hne
      have hhd : hd = b := by
        have h0 := Path.getElem_vertices_zero (q'.cons e)
        simp only [heq, List.getElem_cons_zero] at h0
        exact h0
      exact ⟨tl, hhd ▸ heq⟩
  obtain ⟨l, hl⟩ := hq_cons
  rw [hl] at hpq
  have hpend : p.vertices.dropLast ++ [b] = p.vertices := by
    cases p with
    | nil => simp
    | cons p' e => simp [Path.vertices_cons]
  have hsub : p.vertices.Sublist (p.vertices.dropLast ++ b :: l) := by
    rw [← hpend]
    simpa [List.append_assoc] using
      (List.Sublist.refl p.vertices.dropLast).append (List.Sublist.cons_cons b (List.nil_sublist l))
  exact hpq.sublist hsub

section OrderedAddMonoid

variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Under strictly positive arrow weights, every nonempty walk has strictly positive weight. -/
theorem path_addWeight_pos_of_length_pos {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 < w e) {a b : V} (p : Path a b) (hp : 0 < p.length) :
    0 < p.addWeight w := by
  cases p with
  | nil => simp at hp
  | cons p' e =>
    rw [Path.addWeight_cons]
    exact Right.add_pos_of_nonneg_of_pos (p'.addWeight_nonneg fun _ _ f ↦ (hw f).le) (hw e)

/-- Under strictly positive arrow weights, a walk has positive weight iff it has positive length. -/
theorem path_addWeight_pos_iff_length_pos {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 < w e) {a b : V} (p : Path a b) :
    0 < p.addWeight w ↔ 0 < p.length := by
  refine ⟨fun hwt ↦ ?_, path_addWeight_pos_of_length_pos hw p⟩
  cases p with
  | nil => simp at hwt
  | cons _ _ => simp

/-- Under nonnegative arrow weights, appending a walk cannot decrease the total weight. -/
theorem path_addWeight_le_addWeight_comp_of_nonneg {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 ≤ w e) {a b c : V} (p : Path a b) (q : Path b c) :
    p.addWeight w ≤ (p.comp q).addWeight w := by
  rw [Path.addWeight_comp]
  exact le_add_of_nonneg_right (q.addWeight_nonneg hw)

/-- Under strictly positive arrow weights, every walk reduces to a vertex-simple walk of no
greater length and no greater weight. -/
theorem path_exists_nodup_vertices_addWeight_le_of_pos {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 < w e) {a b : V} (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ q.length ≤ p.length ∧ q.addWeight w ≤ p.addWeight w :=
  (isConservativeWeight_of_nonneg fun _ _ e ↦ (hw e).le).exists_nodup_vertices_addWeight_le p

end OrderedAddMonoid

section StrictOrderedAddMonoid

variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]

/-- Under strictly positive arrow weights, extending a walk by a nonempty suffix strictly
increases its additive weight. -/
theorem path_addWeight_lt_addWeight_comp_of_length_pos {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 < w e) {a b c : V} (p : Path a b) (q : Path b c)
    (hq : 0 < q.length) : p.addWeight w < (p.comp q).addWeight w := by
  rw [Path.addWeight_comp]
  exact lt_add_of_pos_right _ (path_addWeight_pos_of_length_pos hw q hq)

private lemma exists_cycle_split_of_not_nodup {a b : V} (p : Path a b) (hnd : ¬ p.vertices.Nodup) :
    ∃ (w : V) (p₁ : Path a w) (c : Path w w) (p₂ : Path w b),
      p = (p₁.comp c).comp p₂ ∧ 0 < c.length := by
  rw [List.nodup_iff_injective_get] at hnd
  simp only [Function.Injective, not_forall] at hnd
  rcases hnd with ⟨i₀, j₀, hij_eq, hij_ne⟩
  obtain ⟨i, j, hi, hj, hij, hveq⟩ :
      ∃ (i j : ℕ) (_ : i < p.vertices.length) (_ : j < p.vertices.length),
        i < j ∧ p.vertices[i] = p.vertices[j] :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne)).elim
      (fun h ↦ ⟨i₀.1, j₀.1, i₀.2, j₀.2, h, hij_eq⟩)
      (fun h ↦ ⟨j₀.1, i₀.1, j₀.2, i₀.2, h, hij_eq.symm⟩)
  obtain ⟨w, p_j, p₂, hp_split, hp_j_len, hw⟩ := p.exists_eq_comp_and_length_eq_of_lt_length j hj
  have hi_pj : i < p_j.vertices.length := by rw [Path.vertices_length, hp_j_len]; omega
  obtain ⟨w', p₁, c, hpj_split, hp₁_len, hw'⟩ :=
    p_j.exists_eq_comp_and_length_eq_of_lt_length i hi_pj
  have hi_dl : i < p_j.vertices.dropLast.length := by
    rw [List.length_dropLast, Path.vertices_length, hp_j_len]; exact hij
  have hvi : p.vertices[i] = p_j.vertices[i] := by
    have hcomp_v : p.vertices = p_j.vertices.dropLast ++ p₂.vertices := by
      rw [hp_split, Path.vertices_comp]
    calc p.vertices[i] = (p_j.vertices.dropLast ++ p₂.vertices)[i]'(hcomp_v ▸ hi) := by congr 1
      _ = p_j.vertices[i] := by rw [List.getElem_append_left hi_dl, List.getElem_dropLast hi_dl]
  obtain rfl : w' = w := by rw [hw', ← hvi, hveq, ← hw]
  refine ⟨w', p₁, c, p₂, by rw [hp_split, hpj_split], ?_⟩
  have hlen_sum : j = i + c.length := by rw [← hp_j_len, hpj_split, Path.length_comp, hp₁_len]
  omega

/-- Under strictly positive arrow weights, removing cycles from any non-simple walk yields a
vertex-simple walk with strictly smaller length and strictly smaller weight. -/
theorem path_exists_nodup_vertices_addWeight_lt_of_not_nodup {w : ∀ {u v : V}, (u ⟶ v) → K}
    (hw : ∀ ⦃u v : V⦄ (e : u ⟶ v), 0 < w e) {a b : V} (p : Path a b) (hp : ¬ p.vertices.Nodup) :
    ∃ q : Path a b, q.vertices.Nodup ∧ q.length < p.length ∧ q.addWeight w < p.addWeight w := by
  induction hlen : p.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    obtain ⟨v, p₁, c, p₂, hp_eq, hc_pos⟩ := exists_cycle_split_of_not_nodup p hp
    let p' : Path a b := p₁.comp p₂
    have hp'_len : p'.length < p.length := by
      rw [hp_eq]; simp only [p', Path.length_comp]; omega
    have hp'_wt : p'.addWeight w < p.addWeight w := by
      rw [hp_eq, Path.addWeight_comp, Path.addWeight_comp]
      have h1 : p₁.addWeight w < (p₁.comp c).addWeight w := by
        rw [Path.addWeight_comp]
        exact lt_add_of_pos_right (p₁.addWeight w) (path_addWeight_pos_of_length_pos hw c hc_pos)
      exact add_lt_add_left h1 (p₂.addWeight w)
    have hp'_lt : p'.length < n := hlen ▸ hp'_len
    by_cases hp' : p'.vertices.Nodup
    · exact ⟨p', hp', hp'_lt, hp'_wt⟩
    · obtain ⟨q, hq_nd, hq_len, hq_wt⟩ := ih p'.length hp'_lt p' hp' rfl
      exact ⟨q, hq_nd, hq_len.trans hp'_lt, hq_wt.trans hp'_wt⟩

end StrictOrderedAddMonoid

end WalkWeights

/-! ### Three-way vertex partition and first-entry frontier decomposition -/

section VertexSets

variable {V : Type*}

/-- The unsolved set `V \ S` relative to the solved vertex set `S : Finset V`. -/
noncomputable def unsolvedSet [Fintype V] (S : Finset V) : Finset V := by
  classical exact Finset.univ \ S

/-- Definitional formula for `unsolvedSet`. -/
lemma unsolvedSet_def [Fintype V] (S : Finset V) :
    unsolvedSet S = (by classical exact Finset.univ \ S) := by rfl

/-- Membership characterization for `unsolvedSet`. -/
@[simp, grind =] lemma mem_unsolvedSet_iff [Fintype V] {S : Finset V} {v : V} :
    v ∈ unsolvedSet S ↔ v ∉ S := by
  classical simp [unsolvedSet_def]

/-- The solved set `S` and unsolved set `unsolvedSet S` are disjoint. -/
theorem disjoint_unsolvedSet [Fintype V] (S : Finset V) : Disjoint S (unsolvedSet S) :=
  Finset.disjoint_left.mpr fun _ hv hvu ↦ (mem_unsolvedSet_iff.mp hvu) hv

/-- The solved set `S` and unsolved set `unsolvedSet S` cover `Finset.univ`. -/
theorem union_unsolvedSet [Fintype V] [DecidableEq V] (S : Finset V) :
    S ∪ unsolvedSet S = Finset.univ := by
  ext v
  by_cases hv : v ∈ S <;> simp [hv]

section QuiverSets

variable [Quiver V]

/-- The frontier `frontierSet S`: unsolved vertices receiving at least one arrow from `S`. -/
noncomputable def frontierSet [Fintype V] (S : Finset V) : Finset V := by
  classical exact (unsolvedSet S).filter fun f ↦ ∃ x ∈ S, Nonempty (x ⟶ f)

/-- Definitional formula for `frontierSet`. -/
lemma frontierSet_def [Fintype V] (S : Finset V) :
    frontierSet S =
      (by classical exact (unsolvedSet S).filter fun f ↦ ∃ x ∈ S, Nonempty (x ⟶ f)) := by rfl

/-- Membership characterization for `frontierSet`. -/
@[simp, grind =] lemma mem_frontierSet_iff [Fintype V] {S : Finset V} {f : V} :
    f ∈ frontierSet S ↔ f ∉ S ∧ ∃ x ∈ S, Nonempty (x ⟶ f) := by
  classical simp [frontierSet_def, mem_unsolvedSet_iff]

/-- The invisible set `invisibleSet S`: unsolved vertices with no incoming arrow from `S`. -/
noncomputable def invisibleSet [Fintype V] (S : Finset V) : Finset V := by
  classical exact unsolvedSet S \ frontierSet S

/-- Definitional formula for `invisibleSet`. -/
lemma invisibleSet_def [Fintype V] (S : Finset V) :
    invisibleSet S = (by classical exact unsolvedSet S \ frontierSet S) := by rfl

/-- Membership characterization for `invisibleSet`. -/
@[simp, grind =] lemma mem_invisibleSet_iff [Fintype V] {S : Finset V} {u : V} :
    u ∈ invisibleSet S ↔ u ∉ S ∧ ∀ x ∈ S, IsEmpty (x ⟶ u) := by
  classical
  simp only [invisibleSet_def, Finset.mem_sdiff, mem_unsolvedSet_iff, mem_frontierSet_iff,
    not_and, not_exists, not_nonempty_iff]
  exact ⟨fun ⟨hu, hno⟩ ↦ ⟨hu, hno hu⟩, fun ⟨hu, hno⟩ ↦ ⟨hu, fun _ ↦ hno⟩⟩

/-- The frontier is contained in the unsolved set. -/
theorem frontierSet_subset_unsolvedSet [Fintype V] (S : Finset V) :
    frontierSet S ⊆ unsolvedSet S := fun _ hf ↦
  mem_unsolvedSet_iff.mpr (mem_frontierSet_iff.mp hf).1

/-- The invisible set is contained in the unsolved set. -/
theorem invisibleSet_subset_unsolvedSet [Fintype V] (S : Finset V) :
    invisibleSet S ⊆ unsolvedSet S := fun _ hu ↦
  mem_unsolvedSet_iff.mpr (mem_invisibleSet_iff.mp hu).1

/-- The frontier and invisible sets are disjoint. -/
theorem disjoint_frontierSet_invisibleSet [Fintype V] (S : Finset V) :
    Disjoint (frontierSet S) (invisibleSet S) :=
  Finset.disjoint_left.mpr fun _ hf hi ↦ by
    obtain ⟨-, x, hx, ⟨e⟩⟩ := mem_frontierSet_iff.mp hf
    exact ((mem_invisibleSet_iff.mp hi).2 x hx).false e

/-- The frontier and invisible sets partition the unsolved set. -/
theorem frontierSet_union_invisibleSet [Fintype V] [DecidableEq V] (S : Finset V) :
    frontierSet S ∪ invisibleSet S = unsolvedSet S := by
  ext u
  rw [Finset.mem_union, mem_frontierSet_iff, mem_invisibleSet_iff, mem_unsolvedSet_iff]
  by_cases hu : u ∈ S
  · simp [hu]
  · by_cases hex : ∃ x ∈ S, Nonempty (x ⟶ u)
    · simp [hu, hex]
    · simp only [hu, not_false_eq_true, hex, and_false, true_and, false_or, iff_true]
      exact fun x hx ↦ not_nonempty_iff.mp fun hne ↦ hex ⟨x, hx, hne⟩

/-- The solved set `S` and frontier `frontierSet S` are disjoint. -/
theorem disjoint_solved_frontierSet [Fintype V] (S : Finset V) : Disjoint S (frontierSet S) :=
  (disjoint_unsolvedSet S).mono_right (frontierSet_subset_unsolvedSet S)

/-- The solved set `S` and invisible set `invisibleSet S` are disjoint. -/
theorem disjoint_solved_invisibleSet [Fintype V] (S : Finset V) : Disjoint S (invisibleSet S) :=
  (disjoint_unsolvedSet S).mono_right (invisibleSet_subset_unsolvedSet S)

/-- First-entry frontier decomposition: every walk from `s ∈ S` to `u ∈ unsolvedSet S` splits at
its first unsolved vertex `f ∈ frontierSet S` as `(q.cons e).comp r`, where `q` stays entirely
inside `S`. -/
theorem path_exists_first_frontier_entry [Fintype V] {S : Finset V} {s u : V}
    (hs : s ∈ S) (hu : u ∈ unsolvedSet S) (p : Path s u) :
    ∃ (x f : V) (q : Path s x) (e : x ⟶ f) (r : Path f u),
      x ∈ S ∧ f ∈ frontierSet S ∧ (∀ v ∈ q.vertices, v ∈ S) ∧ p = (q.cons e).comp r := by
  rcases p.forall_mem_or_exists_exit hs with hall | ⟨x, f, q, e, r, hx, hf, hq, hp⟩
  · exact absurd (hall u p.end_mem_vertices) (mem_unsolvedSet_iff.mp hu)
  · exact ⟨x, f, q, e, r, hx, mem_frontierSet_iff.mpr ⟨hf, x, hx, ⟨e⟩⟩, hq, hp⟩

/-- Every frontier vertex is distinct from every invisible vertex. -/
theorem ne_of_mem_frontierSet_of_mem_invisibleSet [Fintype V] {S : Finset V} {f u : V}
    (hf : f ∈ frontierSet S) (hu : u ∈ invisibleSet S) : f ≠ u :=
  fun heq ↦ Finset.disjoint_left.mp (disjoint_frontierSet_invisibleSet S) hf (heq ▸ hu)

/-- Any suffix walk from a frontier vertex `f ∈ frontierSet S` to an invisible vertex
`u ∈ invisibleSet S` has strictly positive length. -/
theorem path_first_frontier_entry_length_pos_of_mem_invisibleSet [Fintype V] {S : Finset V}
    {f u : V} (hf : f ∈ frontierSet S) (hu : u ∈ invisibleSet S) (r : Path f u) :
    0 < r.length := by
  have hne : f ≠ u := ne_of_mem_frontierSet_of_mem_invisibleSet hf hu
  exact Nat.pos_of_ne_zero fun hzero ↦ hne (Path.eq_of_length_zero r hzero)

/-- Under strictly positive edge weights, continuing beyond the first frontier entry `f` to an
invisible vertex `u` strictly increases the walk weight. -/
theorem path_addWeight_first_frontier_entry_lt_of_mem_invisibleSet [Fintype V] {K : Type*}
    [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e)
    {S : Finset V} {s x f u : V} (hf : f ∈ frontierSet S) (hu : u ∈ invisibleSet S)
    (q : Path s x) (e : x ⟶ f) (r : Path f u) :
    (q.cons e).addWeight w < ((q.cons e).comp r).addWeight w :=
  path_addWeight_lt_addWeight_comp_of_length_pos hw (q.cons e) r
    (path_first_frontier_entry_length_pos_of_mem_invisibleSet hf hu r)

end QuiverSets

end VertexSets

/-! ### Motivating first step from a single solved source -/

section FirstStep

variable {V : Type*} [Quiver V]

/-- Any walk `p : Path s u` to `u ≠ s` decomposes at its first arrow leaving `s` as
`(p₀.cons e₁).comp r` with `p₀ : Path s s`, `e₁ : s ⟶ v₁`, and `v₁ ≠ s`. -/
theorem path_exists_first_outgoing_edge_of_ne {s u : V} (p : Path s u) (hu : u ≠ s) :
    ∃ (v₁ : V) (p₀ : Path s s) (e₁ : s ⟶ v₁) (r : Path v₁ u),
      v₁ ≠ s ∧ p = (p₀.cons e₁).comp r := by
  rcases p.forall_mem_or_exists_exit (S := ({s} : Finset V)) (Finset.mem_singleton_self s) with
      hall | ⟨x, v₁, p₀, e₁, r, hx, hv₁, -, hp⟩
  · exact absurd (Finset.mem_singleton.mp (hall u p.end_mem_vertices)) hu
  · obtain rfl : x = s := Finset.mem_singleton.mp hx
    exact ⟨v₁, p₀, e₁, r, fun h ↦ hv₁ (Finset.mem_singleton.mpr h), hp⟩

/-- Any vertex-simple walk `p : Path s u` to `u ≠ s` starts with an arrow `e₁ : s ⟶ v₁` with
`v₁ ≠ s` followed by `r : Path v₁ u` satisfying `p = e₁.toPath.comp r` and
`p.length = r.length + 1`. -/
theorem path_exists_first_outgoing_edge_of_nodup_of_ne {s u : V} (p : Path s u)
    (hp : p.vertices.Nodup) (hu : u ≠ s) :
    ∃ (v₁ : V) (e₁ : s ⟶ v₁) (r : Path v₁ u),
      v₁ ≠ s ∧ p = e₁.toPath.comp r ∧ p.length = r.length + 1 := by
  have hne : p.length ≠ 0 := fun hzero ↦ hu (Path.eq_of_length_zero p hzero).symm
  obtain ⟨v₁, e₁, r, hp_eq, hlen⟩ := (Path.length_ne_zero_iff_eq_comp p).mp hne
  refine ⟨v₁, e₁, r, fun hv₁ ↦ ?_, hp_eq, hlen⟩
  subst hv₁
  have hverts : p.vertices = v₁ :: r.vertices := by
    simp [hp_eq, Path.vertices_comp, Path.vertices_toPath]
  rw [hverts, List.nodup_cons] at hp
  exact hp.1 r.start_mem_vertices

section WeightFirstStep

variable {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]

/-- Under nonnegative weights, a minimum-weight outgoing arrow `estar : s ⟶ vstar` bounds from
below the weight of every walk `p : Path s u` to any vertex `u ≠ s`. -/
theorem first_step_le_addWeight_of_ne {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {s vstar : V} (estar : s ⟶ vstar)
    (hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e)
    {u : V} (hu : u ≠ s) (p : Path s u) : w estar ≤ p.addWeight w := by
  obtain ⟨v₁, p₀, e₁, r, hv₁, rfl⟩ := path_exists_first_outgoing_edge_of_ne p hu
  rw [Path.addWeight_comp, Path.addWeight_cons]
  calc w estar ≤ w e₁ := hmin hv₁ e₁
    _ ≤ p₀.addWeight w + w e₁ := le_add_of_nonneg_left (p₀.addWeight_nonneg hw)
    _ ≤ p₀.addWeight w + w e₁ + r.addWeight w := le_add_of_nonneg_right (r.addWeight_nonneg hw)

/-- Under nonnegative weights, the one-edge walk `estar.toPath` of a minimum-weight outgoing arrow
`estar : s ⟶ vstar` has weight at most `p.addWeight w` for any `u ≠ s` and `p : Path s u`. -/
theorem first_step_toPath_addWeight_le_of_ne {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {s vstar : V} (estar : s ⟶ vstar)
    (hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e)
    {u : V} (hu : u ≠ s) (p : Path s u) : estar.toPath.addWeight w ≤ p.addWeight w := by
  simpa [Hom.toPath] using first_step_le_addWeight_of_ne hw estar hmin hu p

/-- Under strictly positive weights, a minimum-weight outgoing arrow `estar : s ⟶ vstar` is
strictly lighter than every vertex-simple walk `p : Path s u` of length `≥ 2`. -/
theorem first_step_lt_addWeight_of_two_le_length [AddLeftStrictMono K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e)
    {s vstar : V} (estar : s ⟶ vstar)
    (hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e)
    {u : V} (p : Path s u) (hp : p.vertices.Nodup) (hlen : 2 ≤ p.length) :
    w estar < p.addWeight w := by
  obtain ⟨v₁, e₁, r, hp_eq, hlen_r⟩ := (Path.length_ne_zero_iff_eq_comp p).mp (by omega)
  have hverts : p.vertices = s :: r.vertices := by
    simp [hp_eq, Path.vertices_comp, Path.vertices_toPath]
  rw [hverts, List.nodup_cons] at hp
  have hv₁ : v₁ ≠ s := fun h ↦ hp.1 (h ▸ r.start_mem_vertices)
  have hr_pos : 0 < r.length := by omega
  calc w estar ≤ w e₁ := hmin hv₁ e₁
    _ < w e₁ + r.addWeight w :=
      lt_add_of_pos_right _ (path_addWeight_pos_of_length_pos hw r hr_pos)
    _ = p.addWeight w := by simp [hp_eq, Hom.toPath]

/-- On any quiver under nonnegative weights, if `estar : s ⟶ vstar` (`vstar ≠ s`) minimizes the
weight among all arrows out of `s` to vertices `v ≠ s`, then
`shortestPathDist w s vstar = ((w estar : K) : WithTop K)`. -/
theorem first_step_shortestPathDist_eq {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {s vstar : V} (hvstar : vstar ≠ s)
    (estar : s ⟶ vstar) (hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e) :
    shortestPathDist w s vstar = ((w estar : K) : WithTop K) := by
  refine shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨estar.toPath, by simp [Hom.toPath]⟩, ?_⟩)
  rintro _ ⟨p, rfl⟩
  exact WithTop.coe_le_coe.mpr (first_step_le_addWeight_of_ne hw estar hmin hvstar p)

end WeightFirstStep

/-- On a finite quiver with linearly ordered nonnegative weights, if at least one vertex `u ≠ s`
is reachable from `s`, then there exist `vstar ≠ s` and `estar : s ⟶ vstar` attaining the minimum
weight among all outgoing arrows from `s` to vertices `v ≠ s`, attaining the global minimum over
all walks from `s` to vertices `u ≠ s`, and satisfying
`shortestPathDist w s vstar = ((w estar : K) : WithTop K)`. -/
theorem exists_first_step_min_of_reachable [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e)
    {s : V} (hreach : ∃ u : V, u ≠ s ∧ Nonempty (Path s u)) :
    ∃ (vstar : V) (estar : s ⟶ vstar), vstar ≠ s ∧
      (∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e) ∧
      (∀ ⦃u : V⦄, u ≠ s → ∀ (p : Path s u), estar.toPath.addWeight w ≤ p.addWeight w) ∧
      shortestPathDist w s vstar = ((w estar : K) : WithTop K) := by
  classical
  have := Fintype.ofFinite V
  have : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ Fintype.ofFinite (a ⟶ b)
  obtain ⟨u₀, hu₀, ⟨p₀⟩⟩ := hreach
  obtain ⟨v₀, -, e₀, -, hv₀, -⟩ := path_exists_first_outgoing_edge_of_ne p₀ hu₀
  let targets : Finset V := Finset.univ.filter fun v ↦ v ≠ s ∧ Nonempty (s ⟶ v)
  have hne : targets.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀, ⟨e₀⟩⟩⟩
  let g : V → WithTop K := fun v ↦ Finset.univ.inf fun e : s ⟶ v ↦ (w e : WithTop K)
  obtain ⟨vstar, hvstar_mem, hvstar_min⟩ := Finset.exists_min_image targets g hne
  obtain ⟨-, hvstar, ⟨e_any⟩⟩ := Finset.mem_filter.mp hvstar_mem
  obtain ⟨estar, -, hestar_eq⟩ :=
    Finset.exists_mem_eq_inf (Finset.univ : Finset (s ⟶ vstar)) ⟨e_any, Finset.mem_univ _⟩
      fun e : s ⟶ vstar ↦ (w e : WithTop K)
  have hmin : ∀ ⦃v : V⦄, v ≠ s → ∀ (e : s ⟶ v), w estar ≤ w e := fun v hv e ↦ by
    have hv_mem : v ∈ targets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, ⟨e⟩⟩
    have hle : (w estar : WithTop K) ≤ (w e : WithTop K) := by
      calc (w estar : WithTop K) = g vstar := hestar_eq.symm
        _ ≤ g v := hvstar_min v hv_mem
        _ ≤ (w e : WithTop K) := Finset.inf_le (Finset.mem_univ e)
    exact WithTop.coe_le_coe.mp hle
  exact ⟨vstar, estar, hvstar, hmin,
    fun _ hu p ↦ first_step_toPath_addWeight_le_of_ne hw estar hmin hu p,
    first_step_shortestPathDist_eq hw hvstar estar hmin⟩

end FirstStep

/-! ### Non-vacuity and sharpness witness on `Fin 3` -/

section Witnesses

/-- Concrete 3-vertex quiver on `Fin 3` with a self-loop `0 ⟶ 0` and chain `0 ⟶ 1 ⟶ 2`. -/
@[expose, instance_reducible] def finThreeStepQuiver : Quiver (Fin 3) where
  Hom u v := PLift ((u.1 = 0 ∧ v.1 = 0) ∨ u.1 + 1 = v.1)

/-- Definitional formula for `finThreeStepQuiver`. -/
lemma finThreeStepQuiver_def :
    finThreeStepQuiver = ⟨fun u v : Fin 3 ↦ PLift ((u.1 = 0 ∧ v.1 = 0) ∨ u.1 + 1 = v.1)⟩ := rfl

section FinThreeStepWitness

attribute [local instance] finThreeStepQuiver

/-- Equivalence identifying arrows in `finThreeStepQuiver` with their defining proposition. -/
def finThreeStepHomEquiv (a b : Fin 3) :
    (a ⟶ b) ≃ PLift ((a.1 = 0 ∧ b.1 = 0) ∨ a.1 + 1 = b.1) := Equiv.refl _

/-- Fintype instance on arrows of `finThreeStepQuiver` (activated locally when needed). -/
@[instance_reducible] def instFintypeFinThreeStepHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  Fintype.ofEquiv _ (finThreeStepHomEquiv a b).symm

/-- Canonical arrow `0 ⟶ 1` in `finThreeStepQuiver`. -/
def finThreeStepEdge01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩

/-- Canonical arrow `1 ⟶ 2` in `finThreeStepQuiver`. -/
def finThreeStepEdge12 : (1 : Fin 3) ⟶ 2 := ⟨by decide⟩

/-- Characterization of arrows in `finThreeStepQuiver`. -/
theorem finThreeStepHom_down {a b : Fin 3} (e : a ⟶ b) :
    (a.1 = 0 ∧ b.1 = 0) ∨ a.1 + 1 = b.1 := e.down

/-- Positive `ℕ`-weights on `finThreeStepQuiver`: `1` on `0 ⟶ 0`, `2` on `0 ⟶ 1`, `5` on `1 ⟶ 2`. -/
def finThreeStepWeight {u v : Fin 3} (_ : u ⟶ v) : ℕ :=
  if u.1 = 0 ∧ v.1 = 0 then 1 else if u.1 = 0 then 2 else 5

/-- Pointwise evaluation of `finThreeStepWeight`. -/
@[simp, grind =] lemma finThreeStepWeight_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeStepWeight e = if u.1 = 0 ∧ v.1 = 0 then 1 else if u.1 = 0 then 2 else 5 := by rfl

/-- Non-vacuity and sharpness witness on `Fin 3`: relative to `S = {0}`, vertex `1` lies in
`frontierSet S`, vertex `2` lies in `invisibleSet S`, the minimum outgoing edge `0 ⟶ 1` of weight
`2` determines `shortestPathDist finThreeStepWeight 0 1 = 2` despite the lighter loop `0 ⟶ 0` of
weight `1`, while `shortestPathDist finThreeStepWeight 0 0 = 0 ≠ 1` and the simple length-2 path
`0 ⟶ 1 ⟶ 2` has weight `7 > 2`. -/
theorem finThreeStep_witness :
    Nontrivial (Fin 3) ∧
      (1 : Fin 3) ∈ frontierSet ({0} : Finset (Fin 3)) ∧
      (2 : Fin 3) ∈ invisibleSet ({0} : Finset (Fin 3)) ∧
      shortestPathDist finThreeStepWeight 0 1 = ((2 : ℕ) : WithTop ℕ) ∧
      shortestPathDist finThreeStepWeight 0 0 = ((0 : ℕ) : WithTop ℕ) ∧
      2 < (((Path.nil.cons finThreeStepEdge01).cons finThreeStepEdge12).addWeight
        finThreeStepWeight) := by
  have hw_pos : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 < finThreeStepWeight e := fun a b e ↦ by
    rw [finThreeStepWeight_apply]; split_ifs <;> omega
  have hw_nonneg : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 ≤ finThreeStepWeight e :=
    fun _ _ e ↦ (hw_pos e).le
  have hv1 : (1 : Fin 3) ≠ 0 := by decide
  have hmin : ∀ ⦃v : Fin 3⦄, v ≠ 0 → ∀ (e : (0 : Fin 3) ⟶ v),
      finThreeStepWeight finThreeStepEdge01 ≤ finThreeStepWeight e := by
    intro v hv e
    rcases finThreeStepHom_down e with ⟨-, h0⟩ | hstep
    · exact absurd (Fin.ext h0) hv
    · have hv1' : v = 1 := Fin.ext (by omega)
      subst hv1'
      simp [finThreeStepWeight_apply]
  have hf1 : (1 : Fin 3) ∈ frontierSet ({0} : Finset (Fin 3)) :=
    mem_frontierSet_iff.mpr ⟨by decide, 0, Finset.mem_singleton_self 0, ⟨finThreeStepEdge01⟩⟩
  have hi2 : (2 : Fin 3) ∈ invisibleSet ({0} : Finset (Fin 3)) :=
    mem_invisibleSet_iff.mpr ⟨by decide, fun x hx ↦ by
      obtain rfl : x = 0 := Finset.mem_singleton.mp hx
      exact ⟨fun e ↦ by rcases finThreeStepHom_down e with ⟨_, h⟩ | h <;> omega⟩⟩
  have hdist01 : shortestPathDist finThreeStepWeight 0 1 = ((2 : ℕ) : WithTop ℕ) := by
    rw [first_step_shortestPathDist_eq hw_nonneg hv1 finThreeStepEdge01 hmin]
    simp [finThreeStepWeight_apply]
    rfl
  have hdist00 : shortestPathDist finThreeStepWeight 0 0 = ((0 : ℕ) : WithTop ℕ) :=
    (isConservativeWeight_of_nonneg hw_nonneg).shortestPathDist_self 0
  have hlt2 : 2 < ((Path.nil.cons finThreeStepEdge01).cons finThreeStepEdge12).addWeight
      finThreeStepWeight := by
    have hnd : ((Path.nil.cons finThreeStepEdge01).cons finThreeStepEdge12).vertices.Nodup := by
      simp [Path.vertices_cons, Path.vertices_nil]
    have hstep := first_step_lt_addWeight_of_two_le_length hw_pos finThreeStepEdge01 hmin
      ((Path.nil.cons finThreeStepEdge01).cons finThreeStepEdge12) hnd (by simp)
    have he01 : finThreeStepWeight finThreeStepEdge01 = 2 := by simp [finThreeStepWeight_apply]
    exact he01.symm.trans_lt hstep
  exact ⟨inferInstance, hf1, hi2, hdist01, hdist00, hlt2⟩

end FinThreeStepWitness

end Witnesses

end Papers.arxiv_2610_10596
