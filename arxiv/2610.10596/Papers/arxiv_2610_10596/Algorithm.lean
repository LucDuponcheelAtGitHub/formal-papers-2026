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

public import Papers.arxiv_2610_10596.ExclusionProof

import Mathlib.Data.Fintype.EquivFin

/-!
# Correspondence with Standard Dijkstra and Full Algorithm Execution

Formalization of Subsection 3.3 (`\label{sec:correspondence}`, Table `\label{tab:correspondence}`,
and Algorithm 1 `\label{alg:standard}`) of Shengbao Wang,
*Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness*
(`main.tex`, `arXiv:2610.10596v2`):

1. **Initialization after settling `s`** (`dijkstraInitDist`, `dijkstraInitDist_eq_frontierDist`,
   `dijkstraInitDist_eq_top_of_mem_invisibleSet`, `dijkstraInitDist_ne_top_of_mem_frontierSet`).
2. **Outgoing-edge relaxation sweep** (`dijkstraRelaxStep`, `dijkstraRelaxStep_eq_dijkstraRelax`,
   `frontierDist_insert`, `dijkstraRelaxStep_eq_frontierDist_insert`).
3. **Extract-Min, early termination, and one-step invariant**
   (`extractMin_unsolved_iff_frontierMin`, `unreachable_of_extractMin_eq_top`,
   `dijkstra_step_preserves_invariant`).
4. **Full iterative execution of Algorithm 1 and end-to-end correctness** (`dijkstraAlgExtract`,
   `dijkstraAlgStep`, `dijkstraAlgRun`, `dijkstraAlgRun_invariant`,
   `dijkstraAlgRun_isDijkstraInvariant`, `dijkstraAlgRun_dist_eq_of_mem`,
   `dijkstraAlgRun_frontier_empty_of_card_sub_one`, `dijkstraAlgRun_correct`, and
   `dijkstraAlgRun_eq_dijkstraDist`).

## Main declarations
- `dijkstraInitDist`, `dijkstraInitDist_def`, `dijkstraInitDist_self`, `dijkstraInitDist_of_ne`,
  `dijkstraInitDist_eq_frontierDist`, `dijkstraInitDist_eq_top_of_mem_invisibleSet`,
  `dijkstraInitDist_ne_top_of_mem_frontierSet`.
- `dijkstraRelaxStep`, `dijkstraRelaxStep_def`, `dijkstraRelaxStep_of_mem`,
  `dijkstraRelaxStep_of_notMem`, `dijkstraRelaxStep_le`, `dijkstraRelaxStep_eq_dijkstraRelax`,
  `frontierDist_insert`, `frontierDist_congr_on`, `dijkstraRelaxStep_eq_frontierDist_insert`.
- `extractMin_unsolved_iff_frontierMin`, `unreachable_of_extractMin_eq_top`,
  `dijkstra_step_preserves_invariant`.
- `dijkstraAlgExtract`, `dijkstraAlgExtract_def`, `dijkstraAlgExtract_mem_unsolvedSet`,
  `dijkstraAlgExtract_le`, `dijkstraAlgStep`, `dijkstraAlgStep_def`, `dijkstraAlgRun`,
  `dijkstraAlgRun_zero`, `dijkstraAlgRun_succ`, `dijkstraAlgRun_settled_subset_succ`,
  `dijkstraAlgRun_settled_mono`, `dijkstraAlgRun_dist_succ_le`, `dijkstraAlgRun_dist_antitone`,
  `dijkstraAlgRun_dist_eq_of_mem`, `dijkstraAlgRun_invariant`,
  `dijkstraAlgRun_isDijkstraInvariant`, `dijkstraAlgRun_frontier_empty_of_card_sub_one`,
  `dijkstraAlgRun_correct`, `dijkstraAlgRun_eq_dijkstraDist`.

## Source correspondence
In `main.tex` (`arXiv:2610.10596v2`):
- Subsection 3.3 (`\label{sec:correspondence}`, Table `\label{tab:correspondence}`,
  Algorithm 1 `\label{alg:standard}`):
  - Initialization (lines 1–5): `dijkstraInitDist`, `dijkstraInitDist_eq_frontierDist`,
    `dijkstraInitDist_eq_top_of_mem_invisibleSet`, `dijkstraInitDist_ne_top_of_mem_frontierSet`.
  - Relaxation (lines 9–14): `dijkstraRelaxStep`, `dijkstraRelaxStep_eq_dijkstraRelax`,
    `dijkstraRelaxStep_eq_frontierDist_insert`.
  - Extract-Min and early `break` (lines 7–8): `extractMin_unsolved_iff_frontierMin`,
    `unreachable_of_extractMin_eq_top`, `dijkstra_step_preserves_invariant`.
  - Full `while Q ≠ ∅` execution, finality of settled distances, termination, and convergence
    (lines 6–15 and accompanying discussion): `dijkstraAlgStep`, `dijkstraAlgRun`,
    `dijkstraAlgRun_invariant`, `dijkstraAlgRun_isDijkstraInvariant`,
    `dijkstraAlgRun_dist_eq_of_mem`, `dijkstraAlgRun_frontier_empty_of_card_sub_one`,
    `dijkstraAlgRun_correct`, `dijkstraAlgRun_eq_dijkstraDist`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_10596

open Quiver

/-! ### Initialization and Outgoing-Edge Relaxation -/

section AlgorithmCorrespondence

variable {V : Type*} [Quiver V] {K : Type*}

section InitState

variable [∀ a b : V, Fintype (a ⟶ b)]

/-- Initial tentative distance array after settling `s` with `0` and relaxing all outgoing arrows
from `s` to vertices `v ≠ s`. -/
noncomputable def dijkstraInitDist [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s v : V) : WithTop K := by
  classical exact if v = s then 0 else Finset.univ.inf fun e : s ⟶ v ↦ (w e : WithTop K)

/-- Definitional formula for `dijkstraInitDist`. -/
lemma dijkstraInitDist_def [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s v : V) :
    dijkstraInitDist w s v = (by
      classical exact if v = s then 0 else Finset.univ.inf fun e : s ⟶ v ↦ (w e : WithTop K)) := by
  rfl

/-- At the source vertex `s`, `dijkstraInitDist w s s = 0`. -/
@[simp, grind =] lemma dijkstraInitDist_self [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) : dijkstraInitDist w s s = 0 := by
  classical simp [dijkstraInitDist_def]

/-- Off the source vertex (`v ≠ s`), `dijkstraInitDist w s v` is the infimum over arrows
`e : s ⟶ v`. -/
theorem dijkstraInitDist_of_ne [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {s v : V} (hv : v ≠ s) :
    dijkstraInitDist w s v = Finset.univ.inf fun e : s ⟶ v ↦ (w e : WithTop K) := by
  classical simp [dijkstraInitDist_def, hv]

/-- For `d s = 0` and `v ≠ s`, `dijkstraInitDist w s v` coincides with `frontierDist w d {s} v`. -/
theorem dijkstraInitDist_eq_frontierDist [AddMonoid K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {d : V → K} {s v : V} (hds : d s = 0) (hv : v ≠ s) :
    dijkstraInitDist w s v = frontierDist w d ({s} : Finset V) v := by
  rw [dijkstraInitDist_of_ne w hv, frontierDist_def, Finset.inf_singleton]
  simp [hds]

/-- Every vertex in `invisibleSet {s}` receives initial label `⊤`. -/
theorem dijkstraInitDist_eq_top_of_mem_invisibleSet [Fintype V] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {s u : V} (hu : u ∈ invisibleSet ({s} : Finset V)) :
    dijkstraInitDist w s u = ⊤ := by
  obtain ⟨hu_ns, hno⟩ := mem_invisibleSet_iff.mp hu
  have hne : u ≠ s := fun heq ↦ hu_ns (Finset.mem_singleton.mpr heq)
  have hemp : (Finset.univ : Finset (s ⟶ u)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr (hno s (Finset.mem_singleton_self s))
  rw [dijkstraInitDist_of_ne w hne, hemp, Finset.inf_empty]

/-- Every vertex in `frontierSet {s}` receives a finite (`≠ ⊤`) initial label. -/
theorem dijkstraInitDist_ne_top_of_mem_frontierSet [Fintype V] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {s f : V} (hf : f ∈ frontierSet ({s} : Finset V)) :
    dijkstraInitDist w s f ≠ ⊤ := by
  obtain ⟨hf_ns, x, hx, ⟨e⟩⟩ := mem_frontierSet_iff.mp hf
  obtain rfl : x = s := Finset.mem_singleton.mp hx
  have hne : f ≠ x := fun heq ↦ hf_ns (Finset.mem_singleton.mpr heq)
  rw [dijkstraInitDist_of_ne w hne]
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (Finset.inf_le (Finset.mem_univ e))

end InitState

section RelaxStep

variable [∀ a b : V, Fintype (a ⟶ b)]

/-- One outgoing relaxation sweep from a newly extracted vertex `u`: vertices already in
`insert u S` retain `dist v`, while every remaining vertex `v` is updated to
`dist v ⊓ inf_{e : u ⟶ v} (dist u + w e)`. -/
noncomputable def dijkstraRelaxStep [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V) (dist : V → WithTop K)
    (v : V) : WithTop K := by
  classical
  exact if v ∈ insert u S then dist v else
    dist v ⊓ Finset.univ.inf fun e : u ⟶ v ↦ dist u + (w e : WithTop K)

/-- Definitional formula for `dijkstraRelaxStep`. -/
lemma dijkstraRelaxStep_def [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V) (dist : V → WithTop K) (v : V) :
    dijkstraRelaxStep w S u dist v = (by
      classical
      exact if v ∈ insert u S then dist v else
        dist v ⊓ Finset.univ.inf fun e : u ⟶ v ↦ dist u + (w e : WithTop K)) := by rfl

/-- Vertices in `{u} ∪ S` keep their tentative distance under `dijkstraRelaxStep`. -/
theorem dijkstraRelaxStep_of_mem [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V) (dist : V → WithTop K)
    {v : V} (hv : v = u ∨ v ∈ S) : dijkstraRelaxStep w S u dist v = dist v := by
  classical
  rw [dijkstraRelaxStep_def]
  split_ifs with h
  · rfl
  · exact absurd (Finset.mem_insert.mpr hv) h

/-- Vertices outside `{u} ∪ S` are relaxed using all arrows `e : u ⟶ v`. -/
theorem dijkstraRelaxStep_of_notMem [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V) (dist : V → WithTop K)
    {v : V} (hvu : v ≠ u) (hvS : v ∉ S) :
    dijkstraRelaxStep w S u dist v =
      dist v ⊓ Finset.univ.inf fun e : u ⟶ v ↦ dist u + (w e : WithTop K) := by
  classical
  rw [dijkstraRelaxStep_def]
  split_ifs with h
  · exact absurd (Finset.mem_insert.mp h) (not_or.mpr ⟨hvu, hvS⟩)
  · rfl

/-- Relaxation never increases any tentative distance. -/
theorem dijkstraRelaxStep_le [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V) (dist : V → WithTop K) (v : V) :
    dijkstraRelaxStep w S u dist v ≤ dist v := by
  classical
  rw [dijkstraRelaxStep_def]
  split_ifs
  · exact le_rfl
  · exact inf_le_left

/-- On unsettled vertices `v ∉ insert u S`, `dijkstraRelaxStep` agrees with the canonical
`Quiver.dijkstraRelax` update. -/
theorem dijkstraRelaxStep_eq_dijkstraRelax [AddCommMonoid K] [LinearOrder K]
    [IsOrderedAddMonoid K] (w : ∀ {a b : V}, (a ⟶ b) → K) (S : Finset V) (u : V)
    (dist : V → WithTop K) {v : V} (hvu : v ≠ u) (hvS : v ∉ S) :
    dijkstraRelaxStep w S u dist v = dijkstraRelax w dist u v := by
  rw [dijkstraRelaxStep_of_notMem w S u dist hvu hvS, dijkstraRelax_apply, dijkstraEdgeCost_def]
  congr 1
  by_cases hne : (Finset.univ : Finset (u ⟶ v)).Nonempty
  · obtain ⟨e₀, -, he₀⟩ :=
      Finset.exists_mem_eq_inf (Finset.univ : Finset (u ⟶ v)) hne fun e ↦ (w e : WithTop K)
    refine le_antisymm ?_ ?_
    · rw [he₀]
      exact Finset.inf_le (Finset.mem_univ e₀)
    · rw [Finset.le_inf_iff]
      intro e _
      exact add_le_add_right (Finset.inf_le (Finset.mem_univ e)) (dist u)
  · have hemp : (Finset.univ : Finset (u ⟶ v)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Inserting `u` into `S` relaxes `frontierDist` by taking the infimum with outgoing arrows
`u ⟶ f`. -/
theorem frontierDist_insert [Add K] [LinearOrder K] [DecidableEq V]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (d : V → K) (S : Finset V) (u f : V) :
    frontierDist w d (insert u S) f =
      frontierDist w d S f ⊓ Finset.univ.inf fun e : u ⟶ f ↦ ((d u + w e : K) : WithTop K) := by
  rw [frontierDist_def, frontierDist_def, Finset.inf_insert, inf_comm]

/-- `frontierDist w d S f` depends only on the values of `d` on `S`. -/
theorem frontierDist_congr_on [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {d₁ d₂ : V → K} {S : Finset V} (f : V)
    (h : ∀ x ∈ S, d₁ x = d₂ x) : frontierDist w d₁ S f = frontierDist w d₂ S f := by
  rw [frontierDist_def, frontierDist_def]
  exact Finset.inf_congr rfl fun x hx ↦ by simp only [h x hx]

/-- Relaxation correspondence: if `dist` matches `d` on `S` and `frontierDist w d S` off `S`, and
`dist u = du`, then `dijkstraRelaxStep w S u dist` matches `Function.update d u du` on `insert u S`
and `frontierDist w (Function.update d u du) (insert u S)` outside `insert u S`. -/
theorem dijkstraRelaxStep_eq_frontierDist_insert [Add K] [LinearOrder K] [DecidableEq V]
    (w : ∀ {a b : V}, (a ⟶ b) → K) {d : V → K} {S : Finset V} {u : V} {du : K}
    {dist : V → WithTop K} (hu : u ∉ S) (hdu : dist u = ((du : K) : WithTop K))
    (huns : ∀ v, v ∉ S → dist v = frontierDist w d S v) :
    (∀ v, v ∉ insert u S →
      dijkstraRelaxStep w S u dist v = frontierDist w (Function.update d u du) (insert u S) v) ∧
    ((∀ x ∈ S, dist x = ((d x : K) : WithTop K)) →
      ∀ x ∈ insert u S,
        dijkstraRelaxStep w S u dist x = ((Function.update d u du x : K) : WithTop K)) := by
  refine ⟨fun v hv ↦ ?_, fun hsol x hx ↦ ?_⟩
  · have hvu : v ≠ u := fun heq ↦ hv (heq ▸ Finset.mem_insert_self u S)
    have hvS : v ∉ S := fun hv_mem ↦ hv (Finset.mem_insert_of_mem hv_mem)
    have hcongr : frontierDist w (Function.update d u du) S v = frontierDist w d S v :=
      frontierDist_congr_on w v fun x hxS ↦
        Function.update_of_ne (fun heq ↦ by subst heq; exact hu hxS) du d
    rw [dijkstraRelaxStep_of_notMem w S u dist hvu hvS, frontierDist_insert, hcongr, huns v hvS]
    simp only [Function.update_self, WithTop.coe_add, hdu]
  · rcases Finset.mem_insert.mp hx with hxu | hxS
    · rw [hxu, dijkstraRelaxStep_of_mem w S u dist (Or.inl rfl), Function.update_self, hdu]
    · have hxne : x ≠ u := fun heq ↦ by subst heq; exact hu hxS
      rw [dijkstraRelaxStep_of_mem w S u dist (Or.inr hxS), Function.update_of_ne hxne, hsol x hxS]

end RelaxStep

/-! ### Extract-Min, Early Termination, and One-Step Invariant -/

section ExtractMinAndInvariant

variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Extract-Min correspondence: when `dist` agrees with `frontierDist w d S` on `unsolvedSet S`,
minimizing `dist` over `unsolvedSet S` at `fstar ∈ frontierSet S` is equivalent to minimizing
`frontierDist w d S` over `frontierSet S`. -/
theorem extractMin_unsolved_iff_frontierMin [Add K] [LinearOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {d : V → K} {S : Finset V} {dist : V → WithTop K}
    {fstar : V} (huns : ∀ v ∈ unsolvedSet S, dist v = frontierDist w d S v)
    (hfstar : fstar ∈ frontierSet S) :
    (∀ v ∈ unsolvedSet S, dist fstar ≤ dist v) ↔
      (∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f) := by
  refine ⟨fun h f hf ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← huns fstar (frontierSet_subset_unsolvedSet S hfstar),
      ← huns f (frontierSet_subset_unsolvedSet S hf)]
    exact h f (frontierSet_subset_unsolvedSet S hf)
  · by_cases hvf : v ∈ frontierSet S
    · rw [huns fstar (frontierSet_subset_unsolvedSet S hfstar), huns v hv]
      exact h v hvf
    · have hvi : v ∈ invisibleSet S :=
        mem_invisibleSet_iff.mpr ⟨mem_unsolvedSet_iff.mp hv, fun x hx ↦
          not_nonempty_iff.mp fun hne ↦
            hvf (mem_frontierSet_iff.mpr ⟨mem_unsolvedSet_iff.mp hv, x, hx, hne⟩)⟩
      rw [huns v hv, frontierDist_eq_top_of_mem_invisibleSet w d hvi]
      exact le_top

/-- Early termination criterion: if the minimum tentative distance over `unsolvedSet S` is `⊤`,
then `frontierSet S = ∅` and every unsolved vertex is unreachable (`⊤` tentative and shortest-path
distance). -/
theorem unreachable_of_extractMin_eq_top [AddMonoid K] [LinearOrder K]
    {w : ∀ {a b : V}, (a ⟶ b) → K} {d : V → K} {S : Finset V} {s u : V}
    {dist : V → WithTop K} (hs : s ∈ S)
    (huns : ∀ v ∈ unsolvedSet S, dist v = frontierDist w d S v)
    (hmin : ∀ v ∈ unsolvedSet S, dist u ≤ dist v) (htop : dist u = ⊤) :
    frontierSet S = ∅ ∧ ∀ v ∈ unsolvedSet S, dist v = ⊤ ∧ shortestPathDist w s v = ⊤ := by
  have hdist_top : ∀ v ∈ unsolvedSet S, dist v = ⊤ := fun v hv ↦
    top_le_iff.mp (htop ▸ hmin v hv)
  have hf_empty : frontierSet S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hfd_top : frontierDist w d S f = ⊤ := by
      rw [← huns f (frontierSet_subset_unsolvedSet S hf)]
      exact hdist_top f (frontierSet_subset_unsolvedSet S hf)
    exact frontierDist_ne_top_of_mem_frontierSet w d hf hfd_top
  refine ⟨hf_empty, fun v hv ↦ ⟨hdist_top v hv, ?_⟩⟩
  refine shortestPathDist_eq_top_of_isEmpty w ⟨fun p ↦ ?_⟩
  obtain ⟨-, f, -, -, -, -, hf, -, -⟩ := path_exists_first_frontier_entry hs hv p
  rw [hf_empty] at hf
  exact Finset.notMem_empty f hf

/-- One-step invariant preservation: extracting a finite-distance minimum `u ∈ unsolvedSet S`,
inserting `u` into `S`, and applying `dijkstraRelaxStep` ensures `u ∈ frontierSet S`, settles
`du = shortestPathDist w s u`, and preserves the exact tentative-distance invariant on
`insert u S` and `unsolvedSet (insert u S)`. -/
theorem dijkstra_step_preserves_invariant [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    [DecidableEq V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s u : V} {du : K}
    {dist : V → WithTop K} (hs : s ∈ S)
    (hsol_dist : ∀ x ∈ S, dist x = ((d x : K) : WithTop K))
    (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (huns : ∀ v ∈ unsolvedSet S, dist v = frontierDist w d S v)
    (hu : u ∈ unsolvedSet S) (hmin : ∀ v ∈ unsolvedSet S, dist u ≤ dist v)
    (hdu : dist u = ((du : K) : WithTop K)) :
    u ∈ frontierSet S ∧
      ((du : K) : WithTop K) = shortestPathDist w s u ∧
      (∀ x ∈ insert u S,
        ((Function.update d u du x : K) : WithTop K) = shortestPathDist w s x) ∧
      (∀ x ∈ insert u S,
        dijkstraRelaxStep w S u dist x = ((Function.update d u du x : K) : WithTop K)) ∧
      (∀ v ∈ unsolvedSet (insert u S),
        dijkstraRelaxStep w S u dist v =
          frontierDist w (Function.update d u du) (insert u S) v) := by
  have hu_ns : u ∉ S := mem_unsolvedSet_iff.mp hu
  have hu_frontier : u ∈ frontierSet S := by
    by_contra hnf
    have hui : u ∈ invisibleSet S :=
      mem_invisibleSet_iff.mpr ⟨hu_ns, fun x hx ↦
        not_nonempty_iff.mp fun hne ↦ hnf (mem_frontierSet_iff.mpr ⟨hu_ns, x, hx, hne⟩)⟩
    have htop : dist u = ⊤ := (huns u hu).trans (frontierDist_eq_top_of_mem_invisibleSet w d hui)
    exact WithTop.coe_ne_top (hdu.symm.trans htop)
  have hmin_frontier : ∀ f ∈ frontierSet S, frontierDist w d S u ≤ frontierDist w d S f :=
    (extractMin_unsolved_iff_frontierMin huns hu_frontier).mp hmin
  have hdu_fd : ((du : K) : WithTop K) = frontierDist w d S u := hdu.symm.trans (huns u hu)
  have hdu_sp : ((du : K) : WithTop K) = shortestPathDist w s u :=
    hdu_fd.trans (frontierDist_eq_shortestPathDist_of_nonneg hw hs hd hu_frontier hmin_frontier)
  have hinv_d := (solved_invariant_insert hw hs hd hu_frontier hmin_frontier hdu_fd).1
  have hrelax := dijkstraRelaxStep_eq_frontierDist_insert w hu_ns hdu
    fun v hv ↦ huns v (mem_unsolvedSet_iff.mpr hv)
  exact ⟨hu_frontier, hdu_sp, hinv_d, hrelax.2 hsol_dist,
    fun v hv ↦ hrelax.1 v (mem_unsolvedSet_iff.mp hv)⟩

end ExtractMinAndInvariant

end AlgorithmCorrespondence

/-! ### Full Iterative Execution and End-to-End Correctness -/

section ExtractOnly

variable {V : Type*} [Fintype V] {K : Type*}

/-- Minimum-label vertex chosen by `ExtractMin` from the nonempty unsolved set `unsolvedSet S`. -/
noncomputable def dijkstraAlgExtract [LinearOrder K] (S : Finset V) (dist : V → WithTop K)
    (hne : (unsolvedSet S).Nonempty) : V :=
  (Finset.exists_min_image (unsolvedSet S) dist hne).choose

/-- Definitional formula for `dijkstraAlgExtract`. -/
lemma dijkstraAlgExtract_def [LinearOrder K] (S : Finset V) (dist : V → WithTop K)
    (hne : (unsolvedSet S).Nonempty) :
    dijkstraAlgExtract S dist hne = (Finset.exists_min_image (unsolvedSet S) dist hne).choose := by
  rfl

/-- The extracted vertex belongs to `unsolvedSet S`. -/
theorem dijkstraAlgExtract_mem_unsolvedSet [LinearOrder K] (S : Finset V) (dist : V → WithTop K)
    (hne : (unsolvedSet S).Nonempty) : dijkstraAlgExtract S dist hne ∈ unsolvedSet S :=
  (Finset.exists_min_image (unsolvedSet S) dist hne).choose_spec.1

/-- The extracted vertex minimizes `dist` over `unsolvedSet S`. -/
theorem dijkstraAlgExtract_le [LinearOrder K] (S : Finset V) (dist : V → WithTop K)
    (hne : (unsolvedSet S).Nonempty) {v : V} (hv : v ∈ unsolvedSet S) :
    dist (dijkstraAlgExtract S dist hne) ≤ dist v :=
  (Finset.exists_min_image (unsolvedSet S) dist hne).choose_spec.2 v hv

end ExtractOnly

section FullAlgorithm

variable {V : Type*} [Quiver V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] {K : Type*}

/-- One iteration of the source-settled Dijkstra `while Q ≠ ∅` loop with early break on `⊤`:
extract a minimum-label unsolved vertex `u`, terminate if `dist u = ⊤`, and otherwise settle `u`
and relax all outgoing arrows `(u, v)` to unsettled vertices `v`. -/
noncomputable def dijkstraAlgStep [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (state : Finset V × (V → WithTop K)) :
    Finset V × (V → WithTop K) := by
  classical
  exact if hne : (unsolvedSet state.1).Nonempty then
    if state.2 (dijkstraAlgExtract state.1 state.2 hne) = ⊤ then state
    else
      (insert (dijkstraAlgExtract state.1 state.2 hne) state.1,
        dijkstraRelaxStep w state.1 (dijkstraAlgExtract state.1 state.2 hne) state.2)
  else state

/-- Definitional formula for `dijkstraAlgStep`. -/
lemma dijkstraAlgStep_def [Add K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (state : Finset V × (V → WithTop K)) :
    dijkstraAlgStep w state = (by
      classical
      exact if hne : (unsolvedSet state.1).Nonempty then
        if state.2 (dijkstraAlgExtract state.1 state.2 hne) = ⊤ then state
        else
          (insert (dijkstraAlgExtract state.1 state.2 hne) state.1,
            dijkstraRelaxStep w state.1 (dijkstraAlgExtract state.1 state.2 hne) state.2)
      else state) := by rfl

/-- Iterative execution of source-settled Dijkstra for `t` loop iterations starting from
`({s}, dijkstraInitDist w s)`. -/
noncomputable def dijkstraAlgRun [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) : ℕ → Finset V × (V → WithTop K)
  | 0 => ({s}, dijkstraInitDist w s)
  | t + 1 => dijkstraAlgStep w (dijkstraAlgRun w s t)

/-- Base case of `dijkstraAlgRun`. -/
@[simp, grind =] lemma dijkstraAlgRun_zero [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) :
    dijkstraAlgRun w s 0 = ({s}, dijkstraInitDist w s) := by rfl

/-- Inductive step of `dijkstraAlgRun`. -/
@[simp, grind =] lemma dijkstraAlgRun_succ [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (t : ℕ) :
    dijkstraAlgRun w s (t + 1) = dijkstraAlgStep w (dijkstraAlgRun w s t) := by rfl

/-- The solved set grows monotonically at each iteration of `dijkstraAlgRun`. -/
theorem dijkstraAlgRun_settled_subset_succ [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (t : ℕ) :
    (dijkstraAlgRun w s t).1 ⊆ (dijkstraAlgRun w s (t + 1)).1 := by
  classical
  rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
  split_ifs with hne htop
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- The solved sets `(dijkstraAlgRun w s t).1` form a monotone sequence in `t`. -/
theorem dijkstraAlgRun_settled_mono [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) :
    Monotone fun t ↦ (dijkstraAlgRun w s t).1 :=
  monotone_nat_of_le_succ fun t ↦ dijkstraAlgRun_settled_subset_succ w s t

/-- Tentative labels never increase in one step of `dijkstraAlgRun`. -/
theorem dijkstraAlgRun_dist_succ_le [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (t : ℕ) (v : V) :
    (dijkstraAlgRun w s (t + 1)).2 v ≤ (dijkstraAlgRun w s t).2 v := by
  classical
  rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
  split_ifs with hne htop
  · exact le_rfl
  · exact dijkstraRelaxStep_le w _ _ _ v
  · exact le_rfl

/-- Tentative labels are antitone in the iteration counter `t`. -/
theorem dijkstraAlgRun_dist_antitone [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) (v : V) :
    Antitone fun t ↦ (dijkstraAlgRun w s t).2 v :=
  antitone_nat_of_succ_le fun t ↦ dijkstraAlgRun_dist_succ_le w s t v

/-- Once a vertex `x` enters the solved set at iteration `t`, its label remains permanently fixed
at every subsequent iteration `t' ≥ t`. -/
theorem dijkstraAlgRun_dist_eq_of_mem [Add K] [Zero K] [LinearOrder K]
    (w : ∀ {a b : V}, (a ⟶ b) → K) (s : V) {t t' : ℕ} (htt' : t ≤ t')
    {x : V} (hx : x ∈ (dijkstraAlgRun w s t).1) :
    (dijkstraAlgRun w s t').2 x = (dijkstraAlgRun w s t).2 x := by
  induction htt' with
  | refl => rfl
  | @step m hm ih =>
    have hxm : x ∈ (dijkstraAlgRun w s m).1 := dijkstraAlgRun_settled_mono w s hm hx
    have hstep : (dijkstraAlgRun w s (m + 1)).2 x = (dijkstraAlgRun w s m).2 x := by
      classical
      rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
      split_ifs with hne htop
      · rfl
      · exact dijkstraRelaxStep_of_mem w _ _ _ (Or.inr hxm)
      · rfl
    exact hstep.trans ih

section FullCorrectness

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Loop invariant of `dijkstraAlgRun`: at every iteration `t`, `s ∈ S_t`, there exists a finite
finalized map `d : V → K` matching `dist_t` and `shortestPathDist w s` on `S_t`, every solved
vertex admits an `S_t`-internal vertex-simple walk of weight `d x`, `dist_t` agrees with
`frontierDist w d S_t` on `unsolvedSet S_t`, and settled labels never exceed unsettled labels. -/
theorem dijkstraAlgRun_invariant {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) (t : ℕ) :
    let S := (dijkstraAlgRun w s t).1
    let dist := (dijkstraAlgRun w s t).2
    s ∈ S ∧
      (∀ x ∈ S, ∀ v ∈ unsolvedSet S, dist x ≤ dist v) ∧
      ∃ d : V → K,
        (∀ x ∈ S, dist x = ((d x : K) : WithTop K)) ∧
        (∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x) ∧
        (∀ x ∈ S, ∃ qx : Path s x,
          qx.vertices.Nodup ∧ (∀ v ∈ qx.vertices, v ∈ S) ∧ qx.addWeight w = d x) ∧
        (∀ v ∈ unsolvedSet S, dist v = frontierDist w d S v) := by
  classical
  induction t with
  | zero =>
    refine ⟨Finset.mem_singleton_self s, ?_, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
    · intro x hx v hv
      have hxs : x = s := Finset.mem_singleton.mp hx
      have hvs : v ≠ s := fun heq ↦ (mem_unsolvedSet_iff.mp hv) (Finset.mem_singleton.mpr heq)
      subst hxs
      rw [dijkstraAlgRun_zero]
      dsimp only
      rw [dijkstraInitDist_self, dijkstraInitDist_of_ne w hvs, Finset.le_inf_iff]
      intro e _
      exact WithTop.coe_le_coe.mpr (hw e)
    · intro x hx
      have hxs : x = s := Finset.mem_singleton.mp hx
      subst hxs
      simp
    · intro x hx
      have hxs : x = s := Finset.mem_singleton.mp hx
      subst hxs
      exact ((isConservativeWeight_of_nonneg hw).shortestPathDist_self x).symm
    · intro x hx
      have hxs : x = s := Finset.mem_singleton.mp hx
      subst hxs
      refine ⟨Path.nil, by simp, fun v hv ↦ ?_, by simp⟩
      simp only [Path.vertices_nil, List.mem_singleton] at hv
      exact Finset.mem_singleton.mpr hv
    · intro v hv
      have hne : v ≠ s := fun heq ↦ (mem_unsolvedSet_iff.mp hv) (Finset.mem_singleton.mpr heq)
      exact dijkstraInitDist_eq_frontierDist w rfl hne
  | succ t ih =>
    obtain ⟨hs, hmono, d, hsol, hd, hpaths, huns⟩ := ih
    dsimp only
    rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
    split_ifs with hne htop
    · exact ⟨hs, hmono, d, hsol, hd, hpaths, huns⟩
    · set S := (dijkstraAlgRun w s t).1
      set dist := (dijkstraAlgRun w s t).2
      set u := dijkstraAlgExtract S dist hne
      have hu : u ∈ unsolvedSet S := dijkstraAlgExtract_mem_unsolvedSet S dist hne
      have hmin : ∀ v ∈ unsolvedSet S, dist u ≤ dist v := fun v hv ↦
        dijkstraAlgExtract_le S dist hne hv
      obtain ⟨du, hdu⟩ : ∃ du : K, dist u = ((du : K) : WithTop K) := by
        cases hval : dist u with
        | top => exact absurd hval htop
        | coe k => exact ⟨k, rfl⟩
      have hstep := dijkstra_step_preserves_invariant hw hs hsol hd huns hu hmin hdu
      have hmin_f : ∀ f ∈ frontierSet S, frontierDist w d S u ≤ frontierDist w d S f :=
        (extractMin_unsolved_iff_frontierMin huns hstep.1).mp hmin
      have hdu_fd : ((du : K) : WithTop K) = frontierDist w d S u := hdu.symm.trans (huns u hu)
      have hpaths' := (solved_invariant_insert hw hs hd hstep.1 hmin_f hdu_fd).2 hpaths
      refine ⟨Finset.mem_insert_of_mem hs, ?_, Function.update d u du,
        hstep.2.2.2.1, hstep.2.2.1, hpaths', hstep.2.2.2.2⟩
      intro x hx v hv
      have hv_not : v ∉ insert u S := mem_unsolvedSet_iff.mp hv
      have hvu : v ≠ u := fun heq ↦ hv_not (heq ▸ Finset.mem_insert_self u S)
      have hvS : v ∉ S := fun hv_mem ↦ hv_not (Finset.mem_insert_of_mem hv_mem)
      have hv_uns : v ∈ unsolvedSet S := mem_unsolvedSet_iff.mpr hvS
      dsimp only
      rw [dijkstraRelaxStep_of_notMem w S u dist hvu hvS, le_inf_iff]
      have hx_le_u : dist x ≤ dist u := by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact le_rfl
        · exact hmono x hxS u hu
      have hrelax_x : dijkstraRelaxStep w S u dist x = dist x :=
        dijkstraRelaxStep_of_mem w S u dist (Finset.mem_insert.mp hx)
      rw [hrelax_x]
      refine ⟨hx_le_u.trans (hmin v hv_uns), ?_⟩
      rw [Finset.le_inf_iff]
      intro e _
      calc dist x ≤ dist u := hx_le_u
        _ = ((du : K) : WithTop K) := hdu
        _ ≤ ((du + w e : K) : WithTop K) :=
            WithTop.coe_le_coe.mpr (le_add_of_nonneg_right (hw e))
        _ = dist u + (w e : WithTop K) := by rw [WithTop.coe_add, hdu]
    · exact ⟨hs, hmono, d, hsol, hd, hpaths, huns⟩

/-- Every state of `dijkstraAlgRun` satisfies the canonical `Quiver.IsDijkstraInvariant`. -/
theorem dijkstraAlgRun_isDijkstraInvariant {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) (t : ℕ) :
    IsDijkstraInvariant w s (dijkstraAlgRun w s t).1 (dijkstraAlgRun w s t).2 := by
  have : Finite V := Finite.of_fintype V
  have : ∀ u v : V, Finite (u ⟶ v) := fun u v ↦ Finite.of_fintype (u ⟶ v)
  obtain ⟨hs, hmono, d, hsol, hd, hpaths, huns⟩ := dijkstraAlgRun_invariant hw s t
  set S := (dijkstraAlgRun w s t).1
  set dist := (dijkstraAlgRun w s t).2
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsol s hs, hd s hs, hc.shortestPathDist_self s]
  · intro v hv
    by_cases hvS : v ∈ S
    · obtain ⟨qx, -, hqx_S, hqx_wt⟩ := hpaths v hvS
      refine ⟨qx, fun z hz ↦ hqx_S z (List.mem_of_mem_dropLast hz), ?_⟩
      rw [hqx_wt, ← hsol v hvS]
    · have hv_uns : v ∈ unsolvedSet S := mem_unsolvedSet_iff.mpr hvS
      have hfd_ne : frontierDist w d S v ≠ ⊤ := huns v hv_uns ▸ hv
      have hv_f : v ∈ frontierSet S := by
        by_contra hnf
        have hvi : v ∈ invisibleSet S := mem_invisibleSet_iff.mpr ⟨hvS, fun x hx ↦
          not_nonempty_iff.mp fun hne ↦ hnf (mem_frontierSet_iff.mpr ⟨hvS, x, hx, hne⟩)⟩
        exact hfd_ne (frontierDist_eq_top_of_mem_invisibleSet w d hvi)
      obtain ⟨x, hx, e, hfd⟩ := exists_mem_add_eq_frontierDist w d S hv_f
      obtain ⟨qx, -, hqx_S, hqx_wt⟩ := hpaths x hx
      refine ⟨qx.cons e, fun z hz ↦ ?_, ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.dropLast_append_of_ne_nil (by simp),
          List.dropLast_singleton, List.append_nil] at hz
        exact hqx_S z hz
      · rw [Path.addWeight_cons, hqx_wt, ← hfd, ← huns v hv_uns]
  · intro u hu p
    rw [hsol u hu, hd u hu]
    exact hc.shortestPathDist_le_addWeight p
  · intro u hu v e
    by_cases hvS : v ∈ S
    · rw [hsol v hvS, hd v hvS, hsol u hu, hd u hu]
      exact hc.shortestPathDist_le_add s e
    · rw [huns v (mem_unsolvedSet_iff.mpr hvS), hsol u hu, ← WithTop.coe_add]
      exact frontierDist_le_add w d S hu e
  · intro u hu v hv
    exact hmono u hu v (mem_unsolvedSet_iff.mpr hv)

/-- At each iteration `t`, either `dijkstraAlgRun` has already reached an empty frontier and stays
fixed, or the solved set strictly gains one vertex (`card` increases by `1`). -/
theorem dijkstraAlgRun_step_fixed_or_card_succ {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) (t : ℕ) :
    (dijkstraAlgRun w s (t + 1) = dijkstraAlgRun w s t ∧
      frontierSet (dijkstraAlgRun w s t).1 = ∅) ∨
    (dijkstraAlgRun w s (t + 1)).1.card = (dijkstraAlgRun w s t).1.card + 1 := by
  classical
  obtain ⟨hs, -, d, -, -, -, huns⟩ := dijkstraAlgRun_invariant hw s t
  rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
  split_ifs with hne htop
  · left
    refine ⟨rfl, ?_⟩
    exact (unreachable_of_extractMin_eq_top hs huns
      (fun v hv ↦ dijkstraAlgExtract_le _ _ hne hv) htop).1
  · right
    have hu_ns : dijkstraAlgExtract (dijkstraAlgRun w s t).1 (dijkstraAlgRun w s t).2 hne ∉
        (dijkstraAlgRun w s t).1 :=
      mem_unsolvedSet_iff.mp (dijkstraAlgExtract_mem_unsolvedSet _ _ hne)
    exact Finset.card_insert_of_notMem hu_ns
  · left
    refine ⟨rfl, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro f hf
    exact hne ⟨f, frontierSet_subset_unsolvedSet _ hf⟩

/-- Once `frontierSet` is empty, `dijkstraAlgRun` stabilizes permanently. -/
theorem dijkstraAlgRun_step_eq_of_frontier_empty {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) {t : ℕ}
    (hf : frontierSet (dijkstraAlgRun w s t).1 = ∅) :
    dijkstraAlgRun w s (t + 1) = dijkstraAlgRun w s t := by
  classical
  obtain ⟨-, -, d, -, -, -, huns⟩ := dijkstraAlgRun_invariant hw s t
  rw [dijkstraAlgRun_succ, dijkstraAlgStep_def]
  split_ifs with hne htop
  · rfl
  · exfalso
    set S := (dijkstraAlgRun w s t).1
    set u := dijkstraAlgExtract S (dijkstraAlgRun w s t).2 hne
    have hu : u ∈ unsolvedSet S := dijkstraAlgExtract_mem_unsolvedSet S _ hne
    have hvi : u ∈ invisibleSet S := by
      have hu_ns : u ∉ S := mem_unsolvedSet_iff.mp hu
      refine mem_invisibleSet_iff.mpr ⟨hu_ns, fun x hx ↦ not_nonempty_iff.mp fun hex ↦ ?_⟩
      have huf : u ∈ frontierSet S := mem_frontierSet_iff.mpr ⟨hu_ns, x, hx, hex⟩
      rw [hf] at huf
      exact Finset.notMem_empty u huf
    exact htop ((huns u hu).trans (frontierDist_eq_top_of_mem_invisibleSet w d hvi))
  · rfl

/-- After at most `Fintype.card V - 1` iterations, `dijkstraAlgRun` has an empty frontier and
stabilizes. -/
theorem dijkstraAlgRun_frontier_empty_of_card_sub_one {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) {t : ℕ}
    (ht : Fintype.card V - 1 ≤ t) :
    frontierSet (dijkstraAlgRun w s t).1 = ∅ ∧
      dijkstraAlgRun w s (t + 1) = dijkstraAlgRun w s t := by
  have hcard_or : ∀ k : ℕ,
      frontierSet (dijkstraAlgRun w s k).1 = ∅ ∨
        k + 1 ≤ (dijkstraAlgRun w s k).1.card := by
    intro k
    induction k with
    | zero =>
      right
      simp
    | succ k ih =>
      rcases ih with hf | hcard
      · left
        rw [dijkstraAlgRun_step_eq_of_frontier_empty hw s hf]
        exact hf
      · rcases dijkstraAlgRun_step_fixed_or_card_succ hw s k with ⟨heq, hf⟩ | hsucc
        · left
          rw [heq]
          exact hf
        · right
          omega
  have hf : frontierSet (dijkstraAlgRun w s t).1 = ∅ := by
    rcases hcard_or t with hf | hcard
    · exact hf
    · have hle : (dijkstraAlgRun w s t).1.card ≤ Fintype.card V :=
        Finset.card_le_univ _
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
      have heq : (dijkstraAlgRun w s t).1.card = Fintype.card V := by omega
      have huniv : (dijkstraAlgRun w s t).1 = Finset.univ := Finset.eq_univ_of_card _ heq
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf_mem
      exact (mem_frontierSet_iff.mp hf_mem).1 (huniv ▸ Finset.mem_univ f)
  exact ⟨hf, dijkstraAlgRun_step_eq_of_frontier_empty hw s hf⟩

/-- End-to-end correctness of source-settled Dijkstra: for every `t ≥ Fintype.card V - 1`,
`(dijkstraAlgRun w s t).2` equals `shortestPathDist w s` at every vertex `v : V`, and the final
solved set `(dijkstraAlgRun w s t).1` consists precisely of the vertices reachable from `s`. -/
theorem dijkstraAlgRun_correct {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) {t : ℕ}
    (ht : Fintype.card V - 1 ≤ t) (v : V) :
    (dijkstraAlgRun w s t).2 v = shortestPathDist w s v ∧
      (v ∈ (dijkstraAlgRun w s t).1 ↔ Nonempty (Path s v)) := by
  obtain ⟨hs, -, d, hsol, hd, hpaths, huns⟩ := dijkstraAlgRun_invariant hw s t
  have hf_empty : frontierSet (dijkstraAlgRun w s t).1 = ∅ :=
    (dijkstraAlgRun_frontier_empty_of_card_sub_one hw s ht).1
  set S := (dijkstraAlgRun w s t).1
  by_cases hvS : v ∈ S
  · obtain ⟨qx, -, -, -⟩ := hpaths v hvS
    exact ⟨(hsol v hvS).trans (hd v hvS), ⟨fun _ ↦ ⟨qx⟩, fun _ ↦ hvS⟩⟩
  · have hv_uns : v ∈ unsolvedSet S := mem_unsolvedSet_iff.mpr hvS
    have hno_path : IsEmpty (Path s v) := ⟨fun p ↦ by
      obtain ⟨-, f, -, -, -, -, hf, -, -⟩ := path_exists_first_frontier_entry hs hv_uns p
      rw [hf_empty] at hf
      exact Finset.notMem_empty f hf⟩
    have hvi : v ∈ invisibleSet S := by
      refine mem_invisibleSet_iff.mpr ⟨hvS, fun x hx ↦ not_nonempty_iff.mp fun hex ↦ ?_⟩
      have hvf : v ∈ frontierSet S := mem_frontierSet_iff.mpr ⟨hvS, x, hx, hex⟩
      rw [hf_empty] at hvf
      exact Finset.notMem_empty v hvf
    have hdist_top : (dijkstraAlgRun w s t).2 v = ⊤ :=
      (huns v hv_uns).trans (frontierDist_eq_top_of_mem_invisibleSet w d hvi)
    have hsp_top : shortestPathDist w s v = ⊤ := shortestPathDist_eq_top_of_isEmpty w hno_path
    exact ⟨hdist_top.trans hsp_top.symm, ⟨fun h ↦ absurd h hvS, fun ⟨p⟩ ↦ (hno_path.false p).elim⟩⟩

/-- Agreement with canonical `Quiver.dijkstraDist`: after `t ≥ Fintype.card V - 1` iterations,
`(dijkstraAlgRun w s t).2 v` coincides with `Quiver.dijkstraDist w s v`. -/
theorem dijkstraAlgRun_eq_dijkstraDist [DecidableEq V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) {t : ℕ}
    (ht : Fintype.card V - 1 ≤ t) (v : V) :
    (dijkstraAlgRun w s t).2 v = dijkstraDist w s v :=
  (dijkstraAlgRun_correct hw s ht v).1.trans (dijkstraDist_eq_shortestPathDist hw s v).symm

end FullCorrectness

end FullAlgorithm

end Papers.arxiv_2610_10596
