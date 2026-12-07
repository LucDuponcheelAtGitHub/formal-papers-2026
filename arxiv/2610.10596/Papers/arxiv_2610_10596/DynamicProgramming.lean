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

public import Papers.arxiv_2610_10596.Algorithm

import Mathlib.Data.Fintype.EquivFin

/-!
# Dynamic-Programming Recurrence, Monotonicity, Prefix Settlement, and Benchmarks

Formalization of Section 4 (`\label{sec:discussion}`, Subsections 4.1–4.2), Section 5, and the
Section 2 zero-weight tie remark of Shengbao Wang,
*Dijkstra Is NOT Greedy: A Global-to-Local Proof of Correctness*
(`main.tex`, `arXiv:2610.10596v2`):

1. **Shrinking unsolved path spaces and monotone global minima**:
   `unsolvedPathWeights_subset_of_subset`, `unsolvedPathWeights_insert_subset`,
   `global_min_monotone_of_subset`, `shortestPathDist_le_of_frontier_min`,
   `frontierDist_settled_monotone`, and multi-step monotonicity along `dijkstraAlgRun`
   (`dijkstraAlgRun_settled_le_unsolved`).
2. **Optimal substructure and strict earlier prefix settlement under positive weights**:
   `shortestPath_prefix_optimal_and_lt`, `proper_prefix_mem_solved_of_frontier_min`, and
   `dijkstraAlgRun_proper_prefix_settled_earlier`.
3. **Zero-weight equal-distance tie witness**: `finThreeZeroEdgeQuiver`,
   `finThreeZeroEdgeWeight`, `finThreeZeroEdge_prefix_tie_witness`.
4. **4-vertex discovery-vs.-settlement benchmark**: `finFourQuiver`, `finFourWeight`,
   `finFour_discovery_vs_settlement_witness` (verifying all three exclusion steps, DP
   monotonicity, discovery-vs.-settlement divergence, and end-to-end `dijkstraAlgRun` output).

## Main declarations
- `unsolvedPathWeights_subset_of_subset`, `unsolvedPathWeights_insert_subset`,
  `global_min_monotone_of_subset`, `shortestPathDist_le_of_frontier_min`,
  `frontierDist_settled_monotone`, `dijkstraAlgRun_settled_le_unsolved`.
- `shortestPath_prefix_optimal_and_lt`, `proper_prefix_mem_solved_of_frontier_min`,
  `dijkstraAlgRun_proper_prefix_settled_earlier`.
- `finThreeZeroEdgeQuiver`, `finThreeZeroEdgeWeight`, `finThreeZeroEdge_prefix_tie_witness`.
- `finFourQuiver`, `finFourQuiver_def`, `finFourWeight`, `finFourWeight_apply`,
  `instFintypeFinFourHom`, `finFour_discovery_vs_settlement_witness`.

## Source correspondence
In `main.tex` (`arXiv:2610.10596v2`):
- Section 2 (`\label{sec:prelim}`), zero-weight tie remark:
  `finThreeZeroEdge_prefix_tie_witness`.
- Section 4 (`\label{sec:discussion}`), Subsections 4.1–4.2, and Section 5:
  `unsolvedPathWeights_subset_of_subset`, `unsolvedPathWeights_insert_subset`,
  `global_min_monotone_of_subset`, `shortestPathDist_le_of_frontier_min`,
  `frontierDist_settled_monotone`, `dijkstraAlgRun_settled_le_unsolved`,
  `shortestPath_prefix_optimal_and_lt`, `proper_prefix_mem_solved_of_frontier_min`,
  `dijkstraAlgRun_proper_prefix_settled_earlier`, and
  `finFour_discovery_vs_settlement_witness`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_10596

open Quiver

/-! ### Dynamic-Programming Recurrence, Monotonicity, and Prefix Settlement -/

section DynamicProgramming

variable {V : Type*} [Quiver V] {K : Type*}

section PathSpaceMonotonicity

variable [Fintype V] [AddMonoid K]

/-- Growing the solved set shrinks the unsolved path-weight search space:
`S ⊆ S' → unsolvedPathWeights w s S' ⊆ unsolvedPathWeights w s S`. -/
theorem unsolvedPathWeights_subset_of_subset {w : ∀ {a b : V}, (a ⟶ b) → K} {s : V}
    {S S' : Finset V} (hS : S ⊆ S') :
    unsolvedPathWeights w s S' ⊆ unsolvedPathWeights w s S := by
  intro L hL
  obtain ⟨u, hu, p, rfl⟩ := mem_unsolvedPathWeights_iff.mp hL
  exact mem_unsolvedPathWeights_iff.mpr
    ⟨u, mem_unsolvedSet_iff.mpr fun huS ↦ (mem_unsolvedSet_iff.mp hu) (hS huS), p, rfl⟩

/-- Inserting `fstar` into `S` shrinks the unsolved path-weight search space. -/
theorem unsolvedPathWeights_insert_subset [DecidableEq V] (w : ∀ {a b : V}, (a ⟶ b) → K)
    (s fstar : V) (S : Finset V) :
    unsolvedPathWeights w s (insert fstar S) ⊆ unsolvedPathWeights w s S :=
  unsolvedPathWeights_subset_of_subset (Finset.subset_insert fstar S)

/-- Monotonicity of global path-space minima: if `S ⊆ S'`, the minimum over
`unsolvedPathWeights w s S` cannot exceed the minimum over `unsolvedPathWeights w s S'`. -/
theorem global_min_monotone_of_subset [Preorder K] {w : ∀ {a b : V}, (a ⟶ b) → K} {s : V}
    {S S' : Finset V} {L L' : K} (hS : S ⊆ S')
    (hL : IsLeast (unsolvedPathWeights w s S) L)
    (hL' : IsLeast (unsolvedPathWeights w s S') L') : L ≤ L' :=
  hL.2 (unsolvedPathWeights_subset_of_subset hS hL'.1)

end PathSpaceMonotonicity

section SettledDistanceMonotonicity

variable [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Every vertex `u ∈ unsolvedSet S` (in particular, any vertex settled at a later iteration) has
shortest-path distance at least `shortestPathDist w s fstar`, where `fstar` minimizes
`frontierDist w d S`. -/
theorem shortestPathDist_le_of_frontier_min {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f)
    {u : V} (hu : u ∈ unsolvedSet S) :
    shortestPathDist w s fstar ≤ shortestPathDist w s u := by
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg hw
  rw [← frontierDist_eq_shortestPathDist_of_nonneg hw hs hd hfstar hmin, hc.le_shortestPathDist_iff]
  intro p
  exact step3_global_lower_bound hw hs hd hmin hu p

/-- After settling `fstar` with `dstar = frontierDist w d S fstar`, every frontier candidate at
the next iteration is at least `frontierDist w d S fstar`. -/
theorem frontierDist_settled_monotone [DecidableEq V] {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) {d : V → K} {S : Finset V} {s fstar : V}
    (hs : s ∈ S) (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hfstar : fstar ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S fstar ≤ frontierDist w d S f)
    {dstar : K} (hdstar : ((dstar : K) : WithTop K) = frontierDist w d S fstar)
    {f' : V} (hf' : f' ∈ frontierSet (insert fstar S)) :
    frontierDist w d S fstar ≤
      frontierDist w (Function.update d fstar dstar) (insert fstar S) f' := by
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg hw
  have hf'_uns : f' ∈ unsolvedSet S := by
    rw [mem_unsolvedSet_iff]
    intro hf'S
    exact (mem_frontierSet_iff.mp hf').1 (Finset.mem_insert_of_mem hf'S)
  obtain ⟨x, hx, e, hfd'⟩ :=
    exists_mem_add_eq_frontierDist w (Function.update d fstar dstar) (insert fstar S) hf'
  have hsp_f' :
      shortestPathDist w s f' ≤ ((Function.update d fstar dstar x + w e : K) : WithTop K) := by
    have htri := hc.shortestPathDist_le_add s e
    rw [← (solved_invariant_insert hw hs hd hfstar hmin hdstar).1 x hx, ← WithTop.coe_add] at htri
    exact htri
  calc frontierDist w d S fstar = shortestPathDist w s fstar :=
      frontierDist_eq_shortestPathDist_of_nonneg hw hs hd hfstar hmin
    _ ≤ shortestPathDist w s f' :=
      shortestPathDist_le_of_frontier_min hw hs hd hfstar hmin hf'_uns
    _ ≤ ((Function.update d fstar dstar x + w e : K) : WithTop K) := hsp_f'
    _ = frontierDist w (Function.update d fstar dstar) (insert fstar S) f' := hfd'.symm

/-- Nondecreasing settlement order along `dijkstraAlgRun`: at every iteration `t`, every vertex
already settled in `(dijkstraAlgRun w s t).1` has shortest-path distance at most that of every
vertex still in `unsolvedSet (dijkstraAlgRun w s t).1`. -/
theorem dijkstraAlgRun_settled_le_unsolved {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e) (s : V) (t : ℕ) {x v : V}
    (hx : x ∈ (dijkstraAlgRun w s t).1) (hv : v ∈ unsolvedSet (dijkstraAlgRun w s t).1) :
    shortestPathDist w s x ≤ shortestPathDist w s v := by
  have hc : IsConservativeWeight w := isConservativeWeight_of_nonneg hw
  obtain ⟨hs, hmono, d, hsol, hd, -, huns⟩ := dijkstraAlgRun_invariant hw s t
  rw [← hd x hx, ← hsol x hx, hc.le_shortestPathDist_iff]
  intro p
  obtain ⟨y, f, q, e, r, hy, hf, -, rfl⟩ := path_exists_first_frontier_entry hs hv p
  have hf_uns : f ∈ unsolvedSet (dijkstraAlgRun w s t).1 := frontierSet_subset_unsolvedSet _ hf
  calc (dijkstraAlgRun w s t).2 x ≤ (dijkstraAlgRun w s t).2 f := hmono x hx f hf_uns
    _ = frontierDist w d (dijkstraAlgRun w s t).1 f := huns f hf_uns
    _ ≤ ((d y + w e : K) : WithTop K) := frontierDist_le_add w d _ hy e
    _ ≤ (((q.cons e).addWeight w : K) : WithTop K) :=
        WithTop.coe_le_coe.mpr (step2_optimal_prefix_le (hd y hy) q e).2
    _ ≤ ((((q.cons e).comp r).addWeight w : K) : WithTop K) :=
        WithTop.coe_le_coe.mpr (path_addWeight_le_addWeight_comp_of_nonneg hw (q.cons e) r)

end SettledDistanceMonotonicity

section PrefixSettlement

variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]

/-- Optimal substructure and strict prefix bound under positive weights: if `p₁ : Path s u`
followed by a nonempty suffix `p₂ : Path u v` attains `shortestPathDist w s v`, then `p₁` attains
`shortestPathDist w s u`, `p₁` is strictly lighter than `p₁.comp p₂`, and
`shortestPathDist w s u < shortestPathDist w s v`. -/
theorem shortestPath_prefix_optimal_and_lt {w : ∀ {a b : V}, (a ⟶ b) → K}
    (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e) {s u v : V} (p₁ : Path s u) (p₂ : Path u v)
    (hp₂ : 0 < p₂.length)
    (hopt : (((p₁.comp p₂).addWeight w : K) : WithTop K) = shortestPathDist w s v) :
    ((p₁.addWeight w : K) : WithTop K) = shortestPathDist w s u ∧
      p₁.addWeight w < (p₁.comp p₂).addWeight w ∧
      shortestPathDist w s u < shortestPathDist w s v := by
  have hlt : p₁.addWeight w < (p₁.comp p₂).addWeight w :=
    path_addWeight_lt_addWeight_comp_of_length_pos hw p₁ p₂ hp₂
  have hne : shortestPathDist w s v ≠ ⊤ := hopt ▸ WithTop.coe_ne_top
  have hcomp_le : ∀ q : Path s u, (p₁.comp p₂).addWeight w ≤ (q.comp p₂).addWeight w := by
    intro q
    have hne' := hne
    rw [shortestPathDist_def] at hne'
    classical
    split_ifs at hne' with hex
    · exact WithTop.coe_le_coe.mp
        (hopt.trans_le ((isGLB_shortestPathDist_of_exists hex).1 ⟨q.comp p₂, rfl⟩))
    · exact absurd rfl hne'
  have hprefix_min : ∀ q : Path s u, p₁.addWeight w ≤ q.addWeight w := by
    intro q
    have hle_sum := hcomp_le q
    rw [Path.addWeight_comp, Path.addWeight_comp] at hle_sum
    by_contra hnot
    exact not_le_of_gt (add_lt_add_left (lt_of_not_ge hnot) (p₂.addWeight w)) hle_sum
  have hsp_u : ((p₁.addWeight w : K) : WithTop K) = shortestPathDist w s u := by
    refine (shortestPathDist_eq_of_isGLB (IsLeast.isGLB ⟨⟨p₁, rfl⟩, ?_⟩)).symm
    rintro _ ⟨q, rfl⟩
    exact WithTop.coe_le_coe.mpr (hprefix_min q)
  refine ⟨hsp_u, hlt, ?_⟩
  rw [← hsp_u, ← hopt]
  exact WithTop.coe_lt_coe.mpr hlt

/-- Proper source-prefixes are settled earlier: under strictly positive edge weights, if
`v ∈ frontierSet S` minimizes `frontierDist w d S` over `frontierSet S` and `p₁.comp p₂ : Path s v`
is a shortest path with `0 < p₂.length`, then the intermediate vertex `u` already lies in `S`. -/
theorem proper_prefix_mem_solved_of_frontier_min [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e)
    {d : V → K} {S : Finset V} {s u v : V} (hs : s ∈ S)
    (hd : ∀ x ∈ S, ((d x : K) : WithTop K) = shortestPathDist w s x)
    (hv : v ∈ frontierSet S)
    (hmin : ∀ f ∈ frontierSet S, frontierDist w d S v ≤ frontierDist w d S f)
    (p₁ : Path s u) (p₂ : Path u v) (hp₂ : 0 < p₂.length)
    (hopt : (((p₁.comp p₂).addWeight w : K) : WithTop K) = shortestPathDist w s v) :
    u ∈ S := by
  by_contra hu
  have hlt := (shortestPath_prefix_optimal_and_lt hw p₁ p₂ hp₂ hopt).2.2
  have hle := shortestPathDist_le_of_frontier_min (fun _ _ e ↦ (hw e).le) hs hd hv hmin
    (mem_unsolvedSet_iff.mpr hu)
  exact not_le_of_gt hlt hle

/-- Strict earlier settlement along `dijkstraAlgRun`: under strictly positive edge weights, if
vertex `v` is settled at step `t + 1` (`v ∉ S_t` and `v ∈ S_{t+1}`), then every proper
source-prefix endpoint `u` of any shortest path `p₁.comp p₂ : Path s v` (`0 < p₂.length`) is
already settled in `S_t`. -/
theorem dijkstraAlgRun_proper_prefix_settled_earlier [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    {w : ∀ {a b : V}, (a ⟶ b) → K} (hw : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 < w e)
    (s : V) (t : ℕ) {u v : V}
    (hv_not : v ∉ (dijkstraAlgRun w s t).1) (hv_next : v ∈ (dijkstraAlgRun w s (t + 1)).1)
    (p₁ : Path s u) (p₂ : Path u v) (hp₂ : 0 < p₂.length)
    (hopt : (((p₁.comp p₂).addWeight w : K) : WithTop K) = shortestPathDist w s v) :
    u ∈ (dijkstraAlgRun w s t).1 := by
  classical
  have hw_nn : ∀ ⦃a b : V⦄ (e : a ⟶ b), 0 ≤ w e := fun _ _ e ↦ (hw e).le
  obtain ⟨hs, -, d, -, hd, -, huns⟩ := dijkstraAlgRun_invariant hw_nn s t
  rw [dijkstraAlgRun_succ, dijkstraAlgStep_def] at hv_next
  split_ifs at hv_next with hne htop
  · exact absurd hv_next hv_not
  · set S := (dijkstraAlgRun w s t).1
    set dist := (dijkstraAlgRun w s t).2
    have hv_eq : v = dijkstraAlgExtract S dist hne := by
      rcases Finset.mem_insert.mp hv_next with h | h
      · exact h
      · exact absurd h hv_not
    have hmin_uns : ∀ y ∈ unsolvedSet S, dist v ≤ dist y := by
      rw [hv_eq]
      exact fun y hy ↦ dijkstraAlgExtract_le S dist hne hy
    have hv_f : v ∈ frontierSet S := by
      by_contra hnf
      have hvi : v ∈ invisibleSet S := mem_invisibleSet_iff.mpr ⟨hv_not, fun x hx ↦
        not_nonempty_iff.mp fun hex ↦ hnf (mem_frontierSet_iff.mpr ⟨hv_not, x, hx, hex⟩)⟩
      have htop_v : dist v = ⊤ :=
        (huns v (mem_unsolvedSet_iff.mpr hv_not)).trans
          (frontierDist_eq_top_of_mem_invisibleSet w d hvi)
      exact htop (hv_eq ▸ htop_v)
    have hmin_f : ∀ f ∈ frontierSet S, frontierDist w d S v ≤ frontierDist w d S f :=
      (extractMin_unsolved_iff_frontierMin huns hv_f).mp hmin_uns
    exact proper_prefix_mem_solved_of_frontier_min hw hs hd hv_f hmin_f p₁ p₂ hp₂ hopt
  · exact absurd hv_next hv_not

end PrefixSettlement

end DynamicProgramming

/-! ### Zero-Weight Equal-Distance Tie Witness on `Fin 3` -/

section ZeroWeightTie

/-- Concrete 3-vertex quiver on `Fin 3` with arrows `0 ⟶ 1`, `0 ⟶ 2`, and `1 ⟶ 2`. -/
@[expose, instance_reducible] def finThreeZeroEdgeQuiver : Quiver (Fin 3) where
  Hom u v := PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 1 ∧ v.1 = 2))

section ZeroWeightWitness

attribute [local instance] finThreeZeroEdgeQuiver

/-- Fintype instance on arrows of `finThreeZeroEdgeQuiver` (local to this section). -/
@[instance_reducible] def instFintypeFinThreeZeroEdgeHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨
    (a.1 = 1 ∧ b.1 = 2))))

attribute [local instance] instFintypeFinThreeZeroEdgeHom

/-- Nonnegative `ℕ`-weights with a zero-weight edge: `w(0, 1) = 1`, `w(0, 2) = 1`, `w(1, 2) = 0`. -/
def finThreeZeroEdgeWeight {u v : Fin 3} (_ : u ⟶ v) : ℕ :=
  if u.1 = 0 ∧ v.1 = 1 then 1 else if u.1 = 0 ∧ v.1 = 2 then 1 else 0

/-- Pointwise evaluation of `finThreeZeroEdgeWeight`. -/
@[simp, grind =] lemma finThreeZeroEdgeWeight_apply {u v : Fin 3} (e : u ⟶ v) :
    finThreeZeroEdgeWeight e =
      if u.1 = 0 ∧ v.1 = 1 then 1 else if u.1 = 0 ∧ v.1 = 2 then 1 else 0 := by rfl

/-- Zero-weight sharpness witness for strict prefix settlement: with `w(0, 1) = 1`, `w(0, 2) = 1`,
and `w(1, 2) = 0`, at `S = {0}` vertex `2` minimizes `frontierDist` over `frontierSet S` with
`frontierDist = 1 = shortestPathDist 0 2 = shortestPathDist 0 1`, even though the two-edge path
`0 ⟶ 1 ⟶ 2` is a shortest path whose proper prefix endpoint `1` does not yet lie in `S`. -/
theorem finThreeZeroEdge_prefix_tie_witness :
    let S : Finset (Fin 3) := {0}
    let d : Fin 3 → ℕ := fun _ ↦ 0
    (∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 ≤ finThreeZeroEdgeWeight e) ∧
      (2 : Fin 3) ∈ frontierSet S ∧
      (∀ f ∈ frontierSet S,
        frontierDist finThreeZeroEdgeWeight d S 2 ≤ frontierDist finThreeZeroEdgeWeight d S f) ∧
      frontierDist finThreeZeroEdgeWeight d S 2 = shortestPathDist finThreeZeroEdgeWeight 0 2 ∧
      shortestPathDist finThreeZeroEdgeWeight 0 1 = shortestPathDist finThreeZeroEdgeWeight 0 2 ∧
      ((((Path.nil.cons (⟨by decide⟩ : (0 : Fin 3) ⟶ 1)).comp
        (Hom.toPath (⟨by decide⟩ : (1 : Fin 3) ⟶ 2))).addWeight finThreeZeroEdgeWeight : ℕ) :
        WithTop ℕ) = shortestPathDist finThreeZeroEdgeWeight 0 2 ∧
      (1 : Fin 3) ∉ S := by
  intro S d
  have hw_nn : ∀ ⦃a b : Fin 3⦄ (e : a ⟶ b), 0 ≤ finThreeZeroEdgeWeight e :=
    fun _ _ _ ↦ Nat.zero_le _
  let e01 : (0 : Fin 3) ⟶ 1 := ⟨by decide⟩
  let e02 : (0 : Fin 3) ⟶ 2 := ⟨by decide⟩
  let e12 : (1 : Fin 3) ⟶ 2 := ⟨by decide⟩
  have hs : (0 : Fin 3) ∈ S := Finset.mem_singleton_self 0
  have hd : ∀ x ∈ S, ((d x : ℕ) : WithTop ℕ) = shortestPathDist finThreeZeroEdgeWeight 0 x := by
    intro x hx
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    exact ((isConservativeWeight_of_nonneg hw_nn).shortestPathDist_self 0).symm
  have hf1 : (1 : Fin 3) ∈ frontierSet S := mem_frontierSet_iff.mpr ⟨by decide, 0, hs, ⟨e01⟩⟩
  have hf2 : (2 : Fin 3) ∈ frontierSet S := mem_frontierSet_iff.mpr ⟨by decide, 0, hs, ⟨e02⟩⟩
  have hfd1 : frontierDist finThreeZeroEdgeWeight d S 1 = ((1 : ℕ) : WithTop ℕ) := by
    refine le_antisymm
      ((frontierDist_le_add finThreeZeroEdgeWeight d S hs e01).trans
        (by rw [finThreeZeroEdgeWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finThreeZeroEdgeWeight_apply]; rfl
  have hfd2 : frontierDist finThreeZeroEdgeWeight d S 2 = ((1 : ℕ) : WithTop ℕ) := by
    refine le_antisymm
      ((frontierDist_le_add finThreeZeroEdgeWeight d S hs e02).trans
        (by rw [finThreeZeroEdgeWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finThreeZeroEdgeWeight_apply]; rfl
  have hmin2 : ∀ f ∈ frontierSet S,
      frontierDist finThreeZeroEdgeWeight d S 2 ≤ frontierDist finThreeZeroEdgeWeight d S f := by
    intro f hf
    obtain ⟨hf0, -⟩ := mem_frontierSet_iff.mp hf
    have hne0 : f ≠ 0 := fun h ↦ hf0 (Finset.mem_singleton.mpr h)
    have hcases : f = 1 ∨ f = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [hfd2, hfd1]
    · exact le_rfl
  have hmin1 : ∀ f ∈ frontierSet S,
      frontierDist finThreeZeroEdgeWeight d S 1 ≤ frontierDist finThreeZeroEdgeWeight d S f := by
    intro f hf
    rw [hfd1, ← hfd2]
    exact hmin2 f hf
  have hsp2 := frontierDist_eq_shortestPathDist_of_nonneg (d := d) hw_nn hs hd hf2 hmin2
  have hsp1 := frontierDist_eq_shortestPathDist_of_nonneg (d := d) hw_nn hs hd hf1 hmin1
  have hwt : ((((Path.nil.cons e01).comp (Hom.toPath e12)).addWeight finThreeZeroEdgeWeight : ℕ) :
      WithTop ℕ) = shortestPathDist finThreeZeroEdgeWeight 0 2 := by
    rw [← hsp2, hfd2]
    simp [Path.addWeight_cons, Hom.toPath, finThreeZeroEdgeWeight_apply]
  exact ⟨hw_nn, hf2, hmin2, hsp2, by rw [← hsp1, ← hsp2, hfd1, hfd2], hwt, by decide⟩

end ZeroWeightWitness

end ZeroWeightTie

/-! ### Benchmark Witness on `Fin 4`: Discovery Order vs. Settlement Order -/

section FinFourBenchmark

/-- Concrete 4-vertex quiver on `Fin 4` with edges `0 ⟶ 1`, `0 ⟶ 2`, `1 ⟶ 3`, and `3 ⟶ 2`. -/
@[expose, instance_reducible] def finFourQuiver : Quiver (Fin 4) where
  Hom u v := PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 0 ∧ v.1 = 2) ∨
    (u.1 = 1 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))

/-- Definitional formula for `finFourQuiver`. -/
lemma finFourQuiver_def :
    finFourQuiver = ⟨fun u v : Fin 4 ↦
      PLift ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 0 ∧ v.1 = 2) ∨
        (u.1 = 1 ∧ v.1 = 3) ∨ (u.1 = 3 ∧ v.1 = 2))⟩ := rfl

section FinFourWitness

attribute [local instance] finFourQuiver

/-- Strictly positive `ℕ`-weights on `finFourQuiver`: `w(0, 1) = 2`, `w(0, 2) = 10`,
`w(1, 3) = 4`, and `w(3, 2) = 1`. -/
def finFourWeight {u v : Fin 4} (_ : u ⟶ v) : ℕ :=
  if u.1 = 0 ∧ v.1 = 1 then 2
  else if u.1 = 0 ∧ v.1 = 2 then 10
  else if u.1 = 1 ∧ v.1 = 3 then 4
  else 1

/-- Pointwise evaluation of `finFourWeight`. -/
@[simp, grind =] lemma finFourWeight_apply {u v : Fin 4} (e : u ⟶ v) :
    finFourWeight e =
      if u.1 = 0 ∧ v.1 = 1 then 2
      else if u.1 = 0 ∧ v.1 = 2 then 10
      else if u.1 = 1 ∧ v.1 = 3 then 4
      else 1 := by rfl

/-- Fintype instance on arrows of `finFourQuiver` (local to `FinFourWitness`). -/
@[instance_reducible] def instFintypeFinFourHom (a b : Fin 4) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2) ∨
    (a.1 = 1 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2))))

attribute [local instance] instFintypeFinFourHom

private lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega

/-- Intended-domain 4-vertex benchmark verifying all three exclusion steps, dynamic-programming
monotonicity, discovery-vs.-settlement divergence, and end-to-end `dijkstraAlgRun` convergence:
vertex `2` enters `frontierSet {0}` at iteration 0 while `3 ∈ invisibleSet {0}`, yet `3` minimizes
`frontierDist` at iteration 1 and is settled at distance `6` before `2` is relaxed from `10` to
`7` and settled at distance `7`. -/
theorem finFour_discovery_vs_settlement_witness :
    let S₀ : Finset (Fin 4) := {0}
    let S₁ : Finset (Fin 4) := insert 1 S₀
    let S₂ : Finset (Fin 4) := insert 3 S₁
    let d₀ : Fin 4 → ℕ := fun _ ↦ 0
    let d₁ : Fin 4 → ℕ := Function.update d₀ 1 2
    let d₂ : Fin 4 → ℕ := Function.update d₁ 3 6
    (∀ ⦃a b : Fin 4⦄ (e : a ⟶ b), 0 < finFourWeight e) ∧
      ((1 : Fin 4) ∈ frontierSet S₀ ∧ (2 : Fin 4) ∈ frontierSet S₀ ∧
        (3 : Fin 4) ∈ invisibleSet S₀ ∧ frontierSet S₀ = ({1, 2} : Finset (Fin 4))) ∧
      (shortestPathDist finFourWeight 0 1 = ((2 : ℕ) : WithTop ℕ) ∧
        frontierSet S₁ = ({2, 3} : Finset (Fin 4)) ∧
        frontierDist finFourWeight d₁ S₁ 3 = ((6 : ℕ) : WithTop ℕ) ∧
        frontierDist finFourWeight d₁ S₁ 2 = ((10 : ℕ) : WithTop ℕ) ∧
        (∀ f ∈ frontierSet S₁,
          frontierDist finFourWeight d₁ S₁ 3 ≤ frontierDist finFourWeight d₁ S₁ f) ∧
        shortestPathDist finFourWeight 0 3 = ((6 : ℕ) : WithTop ℕ)) ∧
      (frontierDist finFourWeight d₂ S₂ 2 = ((7 : ℕ) : WithTop ℕ) ∧
        shortestPathDist finFourWeight 0 2 = ((7 : ℕ) : WithTop ℕ) ∧
        (dijkstraAlgRun finFourWeight 0 3).2 2 = ((7 : ℕ) : WithTop ℕ) ∧
        shortestPathDist finFourWeight 0 2 < ((10 : ℕ) : WithTop ℕ) ∧
        shortestPathDist finFourWeight 0 0 ≤ shortestPathDist finFourWeight 0 1 ∧
        shortestPathDist finFourWeight 0 1 ≤ shortestPathDist finFourWeight 0 3 ∧
        shortestPathDist finFourWeight 0 3 ≤ shortestPathDist finFourWeight 0 2) := by
  intro S₀ S₁ S₂ d₀ d₁ d₂
  have hw_pos : ∀ ⦃a b : Fin 4⦄ (e : a ⟶ b), 0 < finFourWeight e := fun a b e ↦ by
    rw [finFourWeight_apply]; split_ifs <;> omega
  have hw_nonneg : ∀ ⦃a b : Fin 4⦄ (e : a ⟶ b), 0 ≤ finFourWeight e :=
    fun _ _ e ↦ (hw_pos e).le
  let e01 : (0 : Fin 4) ⟶ 1 := ⟨by decide⟩
  let e02 : (0 : Fin 4) ⟶ 2 := ⟨by decide⟩
  let e13 : (1 : Fin 4) ⟶ 3 := ⟨by decide⟩
  let e32 : (3 : Fin 4) ⟶ 2 := ⟨by decide⟩
  have hs0 : (0 : Fin 4) ∈ S₀ := Finset.mem_singleton_self 0
  have hd0 : ∀ x ∈ S₀, ((d₀ x : ℕ) : WithTop ℕ) = shortestPathDist finFourWeight 0 x := by
    intro x hx
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    exact ((isConservativeWeight_of_nonneg hw_nonneg).shortestPathDist_self 0).symm
  have hf01 : (1 : Fin 4) ∈ frontierSet S₀ :=
    mem_frontierSet_iff.mpr ⟨by decide, 0, hs0, ⟨e01⟩⟩
  have hf02 : (2 : Fin 4) ∈ frontierSet S₀ :=
    mem_frontierSet_iff.mpr ⟨by decide, 0, hs0, ⟨e02⟩⟩
  have hi03 : (3 : Fin 4) ∈ invisibleSet S₀ :=
    mem_invisibleSet_iff.mpr ⟨by decide, fun x hx ↦ by
      obtain rfl : x = 0 := Finset.mem_singleton.mp hx
      exact ⟨fun e ↦ by rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩⟩
  have hF0 : frontierSet S₀ = ({1, 2} : Finset (Fin 4)) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_frontierSet_iff]
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · simp [S₀]
    · simpa [S₀] using ⟨e01⟩
    · simpa [S₀] using ⟨e02⟩
    · simp only [S₀, Finset.mem_singleton]
      refine ⟨fun ⟨_, x, hx, ⟨e⟩⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
      subst hx
      rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hfd0_1 : frontierDist finFourWeight d₀ S₀ 1 = ((2 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ((frontierDist_le_add finFourWeight d₀ S₀ hs0 e01).trans
      (by rw [finFourWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finFourWeight_apply]; rfl
  have hfd0_2 : frontierDist finFourWeight d₀ S₀ 2 = ((10 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ((frontierDist_le_add finFourWeight d₀ S₀ hs0 e02).trans
      (by rw [finFourWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    obtain rfl : x = 0 := Finset.mem_singleton.mp hx
    rw [finFourWeight_apply]; rfl
  have hmin0 : ∀ f ∈ frontierSet S₀,
      frontierDist finFourWeight d₀ S₀ 1 ≤ frontierDist finFourWeight d₀ S₀ f := by
    intro f hf
    rw [hF0] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf2
    · exact le_rfl
    · obtain rfl : f = 2 := Finset.mem_singleton.mp hf2
      rw [hfd0_1, hfd0_2]
      decide
  have hsp1 : shortestPathDist finFourWeight 0 1 = ((2 : ℕ) : WithTop ℕ) :=
    (frontierDist_eq_shortestPathDist_of_pos hw_pos hs0 hd0 hf01 hmin0).symm.trans hfd0_1
  have hs1 : (0 : Fin 4) ∈ S₁ := Finset.mem_insert_of_mem hs0
  have hd1 : ∀ x ∈ S₁, ((d₁ x : ℕ) : WithTop ℕ) = shortestPathDist finFourWeight 0 x :=
    (solved_invariant_insert hw_nonneg hs0 hd0 hf01 hmin0 hfd0_1.symm).1
  have hF1 : frontierSet S₁ = ({2, 3} : Finset (Fin 4)) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_frontierSet_iff]
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · simp [S₁, S₀]
    · simp [S₁, S₀]
    · simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ ⟨by decide, 0, Or.inr rfl, ⟨e02⟩⟩⟩
    · simp only [S₁, S₀, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr trivial, fun _ ↦ ⟨by decide, 1, Or.inl rfl, ⟨e13⟩⟩⟩
  have hfd1_3 : frontierDist finFourWeight d₁ S₁ 3 = ((6 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ((frontierDist_le_add finFourWeight d₁ S₁
      (Finset.mem_insert_self 1 S₀) e13).trans
      (by simp [d₁, finFourWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    rcases Finset.mem_insert.mp hx with rfl | hx0
    · simp [d₁, finFourWeight_apply]; rfl
    · obtain rfl : x = 0 := Finset.mem_singleton.mp hx0
      rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hfd1_2 : frontierDist finFourWeight d₁ S₁ 2 = ((10 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ((frontierDist_le_add finFourWeight d₁ S₁
      (Finset.mem_insert_of_mem hs0) e02).trans
      (by simp [d₁, d₀, finFourWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    rcases Finset.mem_insert.mp hx with rfl | hx0
    · rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    · obtain rfl : x = 0 := Finset.mem_singleton.mp hx0
      simp [d₁, d₀, finFourWeight_apply]; rfl
  have hf13 : (3 : Fin 4) ∈ frontierSet S₁ := by rw [hF1]; decide
  have hmin1 : ∀ f ∈ frontierSet S₁,
      frontierDist finFourWeight d₁ S₁ 3 ≤ frontierDist finFourWeight d₁ S₁ f := by
    intro f hf
    rw [hF1] at hf
    rcases Finset.mem_insert.mp hf with rfl | hf3
    · rw [hfd1_3, hfd1_2]; decide
    · obtain rfl : f = 3 := Finset.mem_singleton.mp hf3
      exact le_rfl
  have hsp3 : shortestPathDist finFourWeight 0 3 = ((6 : ℕ) : WithTop ℕ) :=
    (frontierDist_eq_shortestPathDist_of_pos hw_pos hs1 hd1 hf13 hmin1).symm.trans hfd1_3
  have hs2 : (0 : Fin 4) ∈ S₂ := Finset.mem_insert_of_mem hs1
  have hd2 : ∀ x ∈ S₂, ((d₂ x : ℕ) : WithTop ℕ) = shortestPathDist finFourWeight 0 x :=
    (solved_invariant_insert hw_nonneg hs1 hd1 hf13 hmin1 hfd1_3.symm).1
  have hF2 : frontierSet S₂ = ({2} : Finset (Fin 4)) := by
    ext v
    simp only [Finset.mem_singleton, mem_frontierSet_iff]
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · simp [S₂, S₁, S₀]
    · simp [S₂, S₁, S₀]
    · simp only [S₂, S₁, S₀, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by decide, 3, Or.inl rfl, ⟨e32⟩⟩⟩
    · simp [S₂, S₁, S₀]
  have hf22 : (2 : Fin 4) ∈ frontierSet S₂ := by rw [hF2]; exact Finset.mem_singleton_self 2
  have hfd2_2 : frontierDist finFourWeight d₂ S₂ 2 = ((7 : ℕ) : WithTop ℕ) := by
    refine le_antisymm ((frontierDist_le_add finFourWeight d₂ S₂
      (Finset.mem_insert_self 3 S₁) e32).trans
      (by simp [d₂, finFourWeight_apply]; rfl)) ?_
    rw [le_frontierDist_iff]
    intro x hx e
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · simp [d₂, finFourWeight_apply]; rfl
    · rcases Finset.mem_insert.mp hx1 with rfl | hx0
      · rcases e.down with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      · obtain rfl : x = 0 := Finset.mem_singleton.mp hx0
        simp only [d₂, d₁, d₀, finFourWeight_apply, Function.update_apply, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, Nat.zero_add, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
          Nat.reduceMod, Nat.succ_ne_self, and_false, and_self]
        decide
  have hmin2 : ∀ f ∈ frontierSet S₂,
      frontierDist finFourWeight d₂ S₂ 2 ≤ frontierDist finFourWeight d₂ S₂ f := by
    intro f hf
    rw [hF2] at hf
    obtain rfl : f = 2 := Finset.mem_singleton.mp hf
    exact le_rfl
  have hsp2 : shortestPathDist finFourWeight 0 2 = ((7 : ℕ) : WithTop ℕ) :=
    (frontierDist_eq_shortestPathDist_of_pos hw_pos hs2 hd2 hf22 hmin2).symm.trans hfd2_2
  have hsp0 : shortestPathDist finFourWeight 0 0 = ((0 : ℕ) : WithTop ℕ) :=
    (isConservativeWeight_of_nonneg hw_nonneg).shortestPathDist_self 0
  have halg2 : (dijkstraAlgRun finFourWeight 0 3).2 2 = ((7 : ℕ) : WithTop ℕ) :=
    (dijkstraAlgRun_correct hw_nonneg 0 (by simp) 2).1.trans hsp2
  refine ⟨hw_pos, ⟨hf01, hf02, hi03, hF0⟩,
    ⟨hsp1, hF1, hfd1_3, hfd1_2, hmin1, hsp3⟩,
    ⟨hfd2_2, hsp2, halg2, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsp2]; decide
  · rw [hsp0, hsp1]; decide
  · rw [hsp1, hsp3]; decide
  · rw [hsp3, hsp2]; decide

end FinFourWitness

end FinFourBenchmark

end Papers.arxiv_2610_10596
