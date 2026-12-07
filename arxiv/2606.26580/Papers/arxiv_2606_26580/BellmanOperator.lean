module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjun Yoo, "Graph-Based ECG Synthesis
   with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation",
   arXiv:2606.26580, https://arxiv.org/abs/2606.26580v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Real

/-!
# Graph Eikonal Activation Time, Bellman Operator, and Fixed-Point Characterization

This module formalizes the graph Eikonal activation-time problem, the dynamic-programming Bellman
operator on extended real activation fields, the Bellman residual in extended `ℓ^∞` distance and
real supremum norm, and the existence, uniqueness, and positive-scaling homogeneity of the Bellman
fixed point under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_26580.travelTimeWeight`, `Papers.arxiv_2606_26580.euclideanEdgeLength`,
  `Papers.arxiv_2606_26580.isPosEdgeWeight_travelTimeWeight`,
  `Papers.arxiv_2606_26580.isPosEdgeWeight_euclideanTravelTime`: symmetric travel-time edge
  weights induced by geometric edge lengths and node-wise conduction speeds.
- `Papers.arxiv_2606_26580.IsActivationField`, `Papers.arxiv_2606_26580.IsRealActivationField`:
  extended (`V → WithTop ℝ`) and real (`V → ℝ`) activation fields vanishing on `S`.
- `Papers.arxiv_2606_26580.eikonalTime`, `Papers.arxiv_2606_26580.eikonalTimeReal`,
  `Papers.arxiv_2606_26580.exists_isPath_weight_eq_eikonalTime`: multi-source shortest-path
  activation time and geodesic simple-path attainment on finite graphs.
- `Papers.arxiv_2606_26580.bellmanOp`, `Papers.arxiv_2606_26580.bellmanOpReal`,
  `Papers.arxiv_2606_26580.extPointDist`, `Papers.arxiv_2606_26580.extSupDist`,
  `Papers.arxiv_2606_26580.bellmanResidual`, `Papers.arxiv_2606_26580.bellmanResidualReal`:
  Bellman operator, extended `ℓ^∞` distance, and Bellman fixed-point residuals.
- `Papers.arxiv_2606_26580.bellmanOp_mono`, `Papers.arxiv_2606_26580.extSupDist_bellmanOp_le`,
  `Papers.arxiv_2606_26580.norm_bellmanOpReal_sub_le`,
  `Papers.arxiv_2606_26580.le_walk_weight_add_length_mul_of_le_bellmanOp_add`: monotonicity,
  `ℓ^∞`-nonexpansiveness, and path-cost upper bounds under approximate dynamic programming.
- `Papers.arxiv_2606_26580.bellmanOp_eikonalTime`,
  `Papers.arxiv_2606_26580.eq_eikonalTime_of_bellmanOp_eq`,
  `Papers.arxiv_2606_26580.eikonalTime_unique_fixedPoint`: exact Bellman fixed-point
  characterization of the Eikonal activation time on finite weighted graphs.
- `Papers.arxiv_2606_26580.scaleWeight`, `Papers.arxiv_2606_26580.scaleActivationField`,
  `Papers.arxiv_2606_26580.bellmanOp_scaleWeight`,
  `Papers.arxiv_2606_26580.eikonalTime_scaleWeight`,
  `Papers.arxiv_2606_26580.affineBellmanResidual`,
  `Papers.arxiv_2606_26580.affineBellmanResidualReal`: positive-scale homogeneity of the
  Bellman operator and affine-calibrated Bellman residuals.

## Source correspondence

Corresponds to `sections/02_methods.tex` (`\label{sec:theory}`: `\label{eq:weight}`) and
`sections/s1_proofs.tex`
(`\label{sec:supp_proofs}`: `\label{lem:supp_mono}`, proof of `\label{thm:bellman_fp}`, and
`\label{lem:supp_scaled_homogeneity}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2606_26580

variable {V : Type*}

/-! ### Travel-time edge weights -/

/-- Symmetric travel-time edge weight `d i j / max (v i) (v j)` induced by edge lengths `d` and
node-wise conduction speeds `v`. -/
noncomputable def travelTimeWeight (d : V → V → ℝ) (v : V → ℝ) (i j : V) : ℝ :=
  d i j / max (v i) (v j)
lemma travelTimeWeight_def (d : V → V → ℝ) (v : V → ℝ) :
    travelTimeWeight d v = fun i j ↦ d i j / max (v i) (v j) := rfl
@[simp, grind =] lemma travelTimeWeight_apply (d : V → V → ℝ) (v : V → ℝ) (i j : V) :
    travelTimeWeight d v i j = d i j / max (v i) (v j) := rfl

/-- `travelTimeWeight d v` is symmetric whenever the length function `d` is symmetric. -/
theorem travelTimeWeight_symm {d : V → V → ℝ} (hd : ∀ i j, d i j = d j i) (v : V → ℝ)
    (i j : V) : travelTimeWeight d v i j = travelTimeWeight d v j i := by
  simp only [travelTimeWeight_apply, hd i j, max_comm (v i) (v j)]

/-- `travelTimeWeight d v i j` is strictly positive when `0 < d i j` and at least one endpoint has
strictly positive conduction speed. -/
theorem travelTimeWeight_pos {d : V → V → ℝ} {v : V → ℝ} {i j : V}
    (hd : 0 < d i j) (hv : 0 < v i ∨ 0 < v j) : 0 < travelTimeWeight d v i j :=
  div_pos hd (lt_max_iff.mpr hv)

/-- Positive symmetric edge lengths and positive node conduction speeds induce a positive symmetric
edge weight `G.IsPosEdgeWeight (travelTimeWeight d v)`. -/
theorem isPosEdgeWeight_travelTimeWeight {G : SimpleGraph V} {d : V → V → ℝ} {v : V → ℝ}
    (hd_pos : ∀ i j, G.Adj i j → 0 < d i j) (hd_symm : ∀ i j, d i j = d j i)
    (hv_pos : ∀ i, 0 < v i) : G.IsPosEdgeWeight (travelTimeWeight d v) :=
  ⟨fun i j hadj ↦ travelTimeWeight_pos (hd_pos i j hadj) (Or.inl (hv_pos i)),
    travelTimeWeight_symm hd_symm v⟩

/-- Euclidean edge length `‖p i - p j‖` induced by a spatial node embedding
`p : V → EuclideanSpace ℝ (Fin dim)`. -/
noncomputable def euclideanEdgeLength {dim : ℕ} (p : V → EuclideanSpace ℝ (Fin dim))
    (i j : V) : ℝ := ‖p i - p j‖
lemma euclideanEdgeLength_def {dim : ℕ} (p : V → EuclideanSpace ℝ (Fin dim)) :
    euclideanEdgeLength p = fun i j ↦ ‖p i - p j‖ := rfl
@[simp, grind =] lemma euclideanEdgeLength_apply {dim : ℕ} (p : V → EuclideanSpace ℝ (Fin dim))
    (i j : V) : euclideanEdgeLength p i j = ‖p i - p j‖ := rfl

/-- Symmetry of Euclidean edge length. -/
theorem euclideanEdgeLength_symm {dim : ℕ} (p : V → EuclideanSpace ℝ (Fin dim)) (i j : V) :
    euclideanEdgeLength p i j = euclideanEdgeLength p j i := norm_sub_rev (p i) (p j)

/-- Euclidean travel-time weights form a positive symmetric edge weight whenever adjacent nodes are
mapped to distinct spatial points and every node has positive conduction speed. -/
theorem isPosEdgeWeight_euclideanTravelTime {dim : ℕ} {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin dim)} {v : V → ℝ}
    (hp : ∀ i j, G.Adj i j → p i ≠ p j) (hv : ∀ i, 0 < v i) :
    G.IsPosEdgeWeight (travelTimeWeight (euclideanEdgeLength p) v) :=
  isPosEdgeWeight_travelTimeWeight (fun i j hadj ↦ norm_sub_pos_iff.mpr (hp i j hadj))
    (euclideanEdgeLength_symm p) hv

/-! ### Activation field spaces -/

/-- Predicate characterizing the space of extended activation fields `x : V → WithTop ℝ` that
vanish on the source set `S`. -/
def IsActivationField (S : Set V) (x : V → WithTop ℝ) : Prop := ∀ s ∈ S, x s = 0
lemma isActivationField_def (S : Set V) (x : V → WithTop ℝ) :
    IsActivationField S x = ∀ s ∈ S, x s = 0 := rfl
@[simp, grind =] lemma isActivationField_iff (S : Set V) (x : V → WithTop ℝ) :
    IsActivationField S x ↔ ∀ s ∈ S, x s = 0 := Iff.rfl

/-- Predicate characterizing real-valued activation fields `x : V → ℝ` vanishing on `S`. -/
def IsRealActivationField (S : Set V) (x : V → ℝ) : Prop := ∀ s ∈ S, x s = 0
lemma isRealActivationField_def (S : Set V) (x : V → ℝ) :
    IsRealActivationField S x = ∀ s ∈ S, x s = 0 := rfl
@[simp, grind =] lemma isRealActivationField_iff (S : Set V) (x : V → ℝ) :
    IsRealActivationField S x ↔ ∀ s ∈ S, x s = 0 := Iff.rfl

/-- Coercing a real field `V → ℝ` into `V → WithTop ℝ` preserves the source-vanishing condition. -/
theorem isActivationField_coe_iff (S : Set V) (x : V → ℝ) :
    IsActivationField S (fun i ↦ (x i : WithTop ℝ)) ↔ IsRealActivationField S x := by
  simp [IsActivationField, IsRealActivationField]

/-! ### Multi-source shortest-path Eikonal activation time -/

private lemma walk_support_eq_cons {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by cases p <;> rfl

private lemma walk_reverse_induct {G : SimpleGraph V} {s : V}
    {motive : ∀ {i : V}, G.Walk s i → Prop} (hnil : motive SimpleGraph.Walk.nil)
    (hconcat : ∀ {u i : V} (p : G.Walk s u) (h : G.Adj u i), motive p → motive (p.concat h)) :
    ∀ {j : V} (r : G.Walk j s), motive r.reverse
  | _, .nil => hnil
  | _, .cons hadj r' => by
    rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
    exact hconcat r'.reverse hadj.symm (walk_reverse_induct hnil hconcat r')

private lemma walk_concat_induct {G : SimpleGraph V} {s : V}
    {motive : ∀ {i : V}, G.Walk s i → Prop} (hnil : motive SimpleGraph.Walk.nil)
    (hconcat : ∀ {u i : V} (p : G.Walk s u) (h : G.Adj u i), motive p → motive (p.concat h))
    {i : V} (p : G.Walk s i) : motive p := by
  simpa [SimpleGraph.Walk.reverse_reverse] using walk_reverse_induct hnil hconcat p.reverse

private lemma exists_source_avoiding_suffix {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s i : V} (hs : s ∈ S) (p : G.Walk s i) :
    ∃ s' ∈ S, ∃ q : G.Walk s' i,
      (∀ k ∈ q.support.tail, k ∉ S) ∧ q.length ≤ p.length ∧ q.weight w ≤ p.weight w := by
  induction p using walk_concat_induct with
  | hnil => exact ⟨s, hs, SimpleGraph.Walk.nil, by simp, le_rfl, le_rfl⟩
  | @hconcat u v p hadj ih =>
    by_cases hv : v ∈ S
    · exact ⟨v, hv, SimpleGraph.Walk.nil, by simp, Nat.zero_le _,
        by simpa using (p.concat hadj).weight_nonneg fun _ _ h ↦ hw.nonneg h⟩
    · obtain ⟨s', hs', q, hq_tail, hq_len, hq_wt⟩ := ih
      refine ⟨s', hs', q.concat hadj, fun k hk ↦ ?_, by simp; omega, by simp; linarith⟩
      have hsup : (q.concat hadj).support.tail = q.support.tail ++ [v] := by
        rw [SimpleGraph.Walk.support_concat, walk_support_eq_cons q]; rfl
      rcases List.mem_append.mp (hsup ▸ hk) with hk' | hk'
      · exact hq_tail k hk'
      · exact List.mem_singleton.mp hk' ▸ hv

/-- Multi-source shortest-path Eikonal activation time from source set `S` on graph `G` with edge
weights `w`, taking value `⊤` at vertices unreachable from `S`. -/
noncomputable def eikonalTime (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) :
    WithTop ℝ :=
  @ite _ (∃ s ∈ S, G.Reachable s i) (Classical.propDecidable _)
    (↑(sInf {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s i, p.weight w = r})) ⊤

lemma eikonalTime_def (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) :
    eikonalTime G S w i =
      @ite _ (∃ s ∈ S, G.Reachable s i) (Classical.propDecidable _)
        (↑(sInf {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s i, p.weight w = r})) ⊤ := rfl

/-- Formula for `eikonalTime G S w i` when `i` is reachable from `S`. -/
theorem eikonalTime_of_reachable {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} {i : V}
    (h : ∃ s ∈ S, G.Reachable s i) :
    eikonalTime G S w i = ↑(sInf {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s i, p.weight w = r}) := by
  simp [eikonalTime_def, h]

/-- Formula for `eikonalTime G S w i` when `i` is not reachable from `S`. -/
theorem eikonalTime_of_not_reachable {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} {i : V}
    (h : ¬ ∃ s ∈ S, G.Reachable s i) : eikonalTime G S w i = ⊤ := by simp [eikonalTime_def, h]

/-- `eikonalTime G S w i` equals `⊤` if and only if `i` is unreachable from `S`. -/
@[simp, grind =] theorem eikonalTime_eq_top_iff (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (i : V) : eikonalTime G S w i = ⊤ ↔ ¬ ∃ s ∈ S, G.Reachable s i := by
  rw [eikonalTime_def]; split_ifs with hr <;> simp [hr]

/-- `eikonalTime G S w i` is finite (`≠ ⊤`) if and only if `i` is reachable from `S`. -/
theorem eikonalTime_ne_top_iff (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) :
    eikonalTime G S w i ≠ ⊤ ↔ ∃ s ∈ S, G.Reachable s i := by
  rw [Ne, eikonalTime_eq_top_iff, not_not]

private lemma bddBelow_sourceWalkWeight {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (i : V) :
    BddBelow {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s i, p.weight w = r} :=
  ⟨0, by rintro _ ⟨_, _, p, rfl⟩; exact p.weight_nonneg fun _ _ h ↦ hw.nonneg h⟩

/-- The Eikonal activation time is bounded above by the weight of any walk starting in `S`. -/
theorem eikonalTime_le_walk_weight {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s i : V} (hs : s ∈ S) (p : G.Walk s i) :
    eikonalTime G S w i ≤ (p.weight w : WithTop ℝ) := by
  rw [eikonalTime_of_reachable ⟨s, hs, p.reachable⟩, WithTop.coe_le_coe]
  exact csInf_le (bddBelow_sourceWalkWeight hw i) ⟨s, hs, p, rfl⟩

/-- The Eikonal activation time is nonnegative everywhere under positive edge weights. -/
theorem eikonalTime_nonneg {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (i : V) : 0 ≤ eikonalTime G S w i := by
  by_cases hr : ∃ s ∈ S, G.Reachable s i
  · rw [eikonalTime_of_reachable hr, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact Real.sInf_nonneg fun _ ⟨_, _, p, hp⟩ ↦ hp ▸ p.weight_nonneg fun _ _ h ↦ hw.nonneg h
  · simp [eikonalTime_of_not_reachable hr]

/-- Every source vertex `s ∈ S` has zero Eikonal activation time. -/
theorem eikonalTime_mem_source {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} (hs : s ∈ S) : eikonalTime G S w s = 0 :=
  le_antisymm (by simpa using eikonalTime_le_walk_weight hw hs (.nil : G.Walk s s))
    (eikonalTime_nonneg hw s)

/-- `eikonalTime G S w` belongs to the activation field space `IsActivationField S`. -/
theorem isActivationField_eikonalTime {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : IsActivationField S (eikonalTime G S w) :=
  fun _ hs ↦ eikonalTime_mem_source hw hs

/-- Triangle-type single-edge inequality for `eikonalTime`: along any edge `G.Adj j i`,
`eikonalTime G S w i ≤ eikonalTime G S w j + w j i`. -/
theorem eikonalTime_le_add_weight_of_adj {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {j i : V} (hadj : G.Adj j i) :
    eikonalTime G S w i ≤ eikonalTime G S w j + (w j i : WithTop ℝ) := by
  by_cases hr : ∃ s ∈ S, G.Reachable s j
  · rcases hr with ⟨s₀, hs₀, ⟨p₀⟩⟩
    rw [eikonalTime_of_reachable ⟨s₀, hs₀, p₀.reachable.trans hadj.reachable⟩,
      eikonalTime_of_reachable ⟨s₀, hs₀, ⟨p₀⟩⟩, ← WithTop.coe_add, WithTop.coe_le_coe]
    have hbound : sInf {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s i, p.weight w = r} - w j i ≤
        sInf {r : ℝ | ∃ s ∈ S, ∃ p : G.Walk s j, p.weight w = r} := by
      refine le_csInf ⟨p₀.weight w, s₀, hs₀, p₀, rfl⟩ ?_
      rintro _ ⟨s, hs, p, rfl⟩
      have hcat := csInf_le (bddBelow_sourceWalkWeight hw i) ⟨s, hs, p.concat hadj, rfl⟩
      rw [SimpleGraph.Walk.weight_concat] at hcat; linarith
    linarith
  · simp [eikonalTime_of_not_reachable hr]

private lemma finite_nodup_lists [Finite V] : {l : List V | l.Nodup}.Finite := by
  let _ := Fintype.ofFinite V
  refine (Set.finite_range fun (⟨_, g⟩ : Σ n : Fin (Fintype.card V + 1), Fin n.1 → V) ↦
    List.ofFn g).subset fun l hl ↦
      ⟨⟨⟨l.length, Nat.lt_succ_of_le hl.length_le_card⟩, l.get⟩, List.ofFn_get l⟩

/-- On a finite graph with positive symmetric edge weights, if `i` is reachable from `S`, then
`eikonalTime G S w i` is attained by a simple path `p : G.Walk s i` from some `s ∈ S` of length
strictly less than `Fintype.card V` whose non-initial vertices avoid `S`. -/
theorem exists_isPath_weight_eq_eikonalTime [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {i : V} (hr : ∃ s ∈ S, G.Reachable s i) :
    ∃ s ∈ S, ∃ p : G.Walk s i,
      p.IsPath ∧ p.length < Fintype.card V ∧ (∀ k ∈ p.support.tail, k ∉ S) ∧
        (p.weight w : WithTop ℝ) = eikonalTime G S w i := by
  classical
  let P : Set (Σ s : V, G.Walk s i) := {sp | sp.1 ∈ S ∧ sp.2.IsPath}
  have hP_ne : P.Nonempty := let ⟨s, hs, ⟨q⟩⟩ := hr; ⟨⟨s, q.bypass⟩, hs, q.bypass_isPath⟩
  have hP_fin : P.Finite := by
    have hinj : Set.InjOn (fun sp : Σ s : V, G.Walk s i ↦ sp.2.support) P := by
      rintro ⟨s₁, p₁⟩ _ ⟨s₂, p₂⟩ _ hsup; dsimp only at hsup
      have hs_eq : s₁ = s₂ := by
        have hsup' := hsup
        rw [walk_support_eq_cons p₁, walk_support_eq_cons p₂] at hsup'
        exact (List.cons.inj hsup').1
      subst hs_eq
      exact Sigma.ext rfl (heq_of_eq (SimpleGraph.Walk.support_injective hsup))
    refine (finite_nodup_lists.subset ?_).of_finite_image hinj
    rintro _ ⟨sp, hsp, rfl⟩; exact hsp.2.support_nodup
  let W_fin : Finset ℝ := (hP_fin.image fun sp ↦ sp.2.weight w).toFinset
  have hW_ne : W_fin.Nonempty :=
    let ⟨sp₀, hsp₀⟩ := hP_ne; ⟨sp₀.2.weight w, (hP_fin.image _).mem_toFinset.mpr ⟨sp₀, hsp₀, rfl⟩⟩
  obtain ⟨⟨s₀, p₀⟩, hp₀_mem, hp₀_eq⟩ :=
    (hP_fin.image fun sp ↦ sp.2.weight w).mem_toFinset.mp (W_fin.min'_mem hW_ne)
  dsimp only at hp₀_eq
  obtain ⟨s, hs, q, hq_tail, _, hq_wt⟩ := exists_source_avoiding_suffix hw hp₀_mem.1 p₀
  let p : G.Walk s i := q.bypass
  have hp_path : p.IsPath := q.bypass_isPath
  have hp_len : p.length < Fintype.card V := by
    have hcard := hp_path.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hcard; omega
  have hp_tail : ∀ k ∈ p.support.tail, k ∉ S := fun k hk ↦ by
    have hnd : p.support.Nodup := hp_path.support_nodup
    rw [walk_support_eq_cons p, List.nodup_cons] at hnd
    have hk_p : k ∈ p.support := (walk_support_eq_cons p).symm ▸ List.mem_cons_of_mem s hk
    have hk_q := walk_support_eq_cons q ▸ SimpleGraph.Walk.support_bypass_subset_support q hk_p
    exact hq_tail k ((List.mem_cons.mp hk_q).resolve_left fun h_eq ↦ hnd.1 (h_eq ▸ hk))
  refine ⟨s, hs, p, hp_path, hp_len, hp_tail, le_antisymm ?_ (eikonalTime_le_walk_weight hw hs p)⟩
  rw [eikonalTime_of_reachable hr, WithTop.coe_le_coe]
  have hp_le_p₀ : p.weight w ≤ p₀.weight w :=
    (q.weight_bypass_le fun _ _ h ↦ hw.nonneg h).trans hq_wt
  refine le_csInf ⟨p₀.weight w, s₀, hp₀_mem.1, p₀, rfl⟩ ?_
  rintro _ ⟨s', hs', r', rfl⟩
  have hmem : r'.bypass.weight w ∈ W_fin :=
    (hP_fin.image _).mem_toFinset.mpr ⟨⟨s', r'.bypass⟩, ⟨hs', r'.bypass_isPath⟩, rfl⟩
  exact (hp_le_p₀.trans (by rw [hp₀_eq]; exact W_fin.min'_le _ hmem)).trans
    (r'.weight_bypass_le fun _ _ h ↦ hw.nonneg h)

/-- Real-valued extraction of `eikonalTime G S w`, defaulting to `0` at unreachable vertices. -/
noncomputable def eikonalTimeReal (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) : ℝ :=
  (eikonalTime G S w i).untopD 0
lemma eikonalTimeReal_def (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) :
    eikonalTimeReal G S w i = (eikonalTime G S w i).untopD 0 := rfl

/-- When `i` is reachable from `S`, coercing `eikonalTimeReal G S w i` back to `WithTop ℝ`
recovers `eikonalTime G S w i`. -/
theorem coe_eikonalTimeReal_of_reachable {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} {i : V}
    (hr : ∃ s ∈ S, G.Reachable s i) :
    (eikonalTimeReal G S w i : WithTop ℝ) = eikonalTime G S w i := by
  rw [eikonalTimeReal_def]
  have hne := (eikonalTime_ne_top_iff G S w i).mpr hr
  induction hT : eikonalTime G S w i using WithTop.recTopCoe with
  | top => exact absurd hT hne
  | coe _ => rfl

/-- `eikonalTimeReal G S w` vanishes on the source set `S`. -/
theorem eikonalTimeReal_mem_source {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} (hs : s ∈ S) : eikonalTimeReal G S w s = 0 := by
  rw [eikonalTimeReal_def, eikonalTime_mem_source hw hs]; rfl

/-- `eikonalTimeReal G S w` satisfies `IsRealActivationField S`. -/
theorem isRealActivationField_eikonalTimeReal {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : IsRealActivationField S (eikonalTimeReal G S w) :=
  fun _ hs ↦ eikonalTimeReal_mem_source hw hs

/-- `eikonalTimeReal G S w` is nonnegative at every vertex under positive edge weights. -/
theorem eikonalTimeReal_nonneg {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (i : V) : 0 ≤ eikonalTimeReal G S w i := by
  rw [eikonalTimeReal_def]
  have h0 : 0 ≤ eikonalTime G S w i := eikonalTime_nonneg hw i
  induction hT : eikonalTime G S w i using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe r => rw [hT, ← WithTop.coe_zero, WithTop.coe_le_coe] at h0; exact h0

/-! ### Bellman operator, extended `ℓ^∞` distance, and Bellman residuals -/

/-- Bellman dynamic-programming operator on extended activation fields `V → WithTop ℝ`: fixes
source vertices `i ∈ S` at `0` and takes `inf_{j ~ i} (x j + w j i)` outside `S`. -/
noncomputable def bellmanOp [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (i : V) : WithTop ℝ :=
  @ite _ (i ∈ S) (Classical.propDecidable _) 0
    ((G.neighborSet i).toFinite.toFinset.inf fun j ↦ x j + (w j i : WithTop ℝ))
lemma bellmanOp_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (i : V) :
    bellmanOp G S w x i =
      @ite _ (i ∈ S) (Classical.propDecidable _) 0
        ((G.neighborSet i).toFinite.toFinset.inf fun j ↦ x j + (w j i : WithTop ℝ)) := rfl

/-- At every source node `i ∈ S`, `bellmanOp G S w x i = 0`. -/
theorem bellmanOp_of_mem [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) {i : V} (hi : i ∈ S) : bellmanOp G S w x i = 0 := by
  simp [bellmanOp_def, hi]

/-- Outside `S`, `bellmanOp G S w x i` equals the infimum of `x j + w j i` over neighbors of `i`. -/
theorem bellmanOp_of_notMem [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) {i : V} (hi : i ∉ S) :
    bellmanOp G S w x i =
      (G.neighborSet i).toFinite.toFinset.inf fun j ↦ x j + (w j i : WithTop ℝ) := by
  simp [bellmanOp_def, hi]

/-- The Bellman operator maps into the activation field space `IsActivationField S`. -/
theorem isActivationField_bellmanOp [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) : IsActivationField S (bellmanOp G S w x) :=
  fun _ hs ↦ bellmanOp_of_mem G S w x hs

/-- For `i ∉ S` and any neighbor `j` with `G.Adj j i`, `bellmanOp G S w x i ≤ x j + w j i`. -/
theorem bellmanOp_le_add_of_adj [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → WithTop ℝ) {j i : V} (hi : i ∉ S) (hadj : G.Adj j i) :
    bellmanOp G S w x i ≤ x j + (w j i : WithTop ℝ) := by
  rw [bellmanOp_of_notMem G S w x hi]
  exact Finset.inf_le (f := fun k ↦ x k + (w k i : WithTop ℝ))
    (by simp [SimpleGraph.mem_neighborSet, hadj.symm])

/-- Lower-bound criterion for `bellmanOp G S w x i` at `i ∉ S`. -/
theorem le_bellmanOp_of_notMem [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → WithTop ℝ) {i : V} (hi : i ∉ S) {c : WithTop ℝ}
    (h : ∀ j, G.Adj j i → c ≤ x j + (w j i : WithTop ℝ)) :
    c ≤ bellmanOp G S w x i := by
  rw [bellmanOp_of_notMem G S w x hi]
  refine Finset.le_inf fun j hj ↦ ?_
  exact h j ((by simpa [SimpleGraph.mem_neighborSet] using hj : G.Adj i j).symm)

/-- When `i ∉ S` has at least one neighbor, `bellmanOp G S w x i` is attained at some adjacent
node `j` (`G.Adj j i`). -/
theorem exists_adj_bellmanOp_eq [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → WithTop ℝ) {i : V} (hi : i ∉ S) (hadj : ∃ j, G.Adj j i) :
    ∃ j, G.Adj j i ∧ bellmanOp G S w x i = x j + (w j i : WithTop ℝ) := by
  obtain ⟨j₀, hj₀⟩ := hadj
  have hne : (G.neighborSet i).toFinite.toFinset.Nonempty :=
    ⟨j₀, by simp [SimpleGraph.mem_neighborSet, hj₀.symm]⟩
  rw [bellmanOp_of_notMem G S w x hi]
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf _ hne (fun k ↦ x k + (w k i : WithTop ℝ))
  exact ⟨j, (by simpa [SimpleGraph.mem_neighborSet] using hj_mem : G.Adj i j).symm, hj_eq⟩

/-- Real-valued Bellman operator on `V → ℝ`, fixing `i ∈ S` at `0`, taking the minimum of
`x j + w j i` over neighbors when `i ∉ S` has neighbors, and defaulting to `0` at isolated
non-source vertices. -/
noncomputable def bellmanOpReal [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (i : V) : ℝ :=
  @ite _ (i ∈ S) (Classical.propDecidable _) 0
    (@dite _ (G.neighborSet i).toFinite.toFinset.Nonempty (Classical.propDecidable _)
      (fun h ↦ (G.neighborSet i).toFinite.toFinset.inf' h fun j ↦ x j + w j i) (fun _ ↦ 0))
lemma bellmanOpReal_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (i : V) :
    bellmanOpReal G S w x i =
      @ite _ (i ∈ S) (Classical.propDecidable _) 0
        (@dite _ (G.neighborSet i).toFinite.toFinset.Nonempty (Classical.propDecidable _)
          (fun h ↦ (G.neighborSet i).toFinite.toFinset.inf' h fun j ↦ x j + w j i)
          (fun _ ↦ 0)) := rfl

/-- At every source node `i ∈ S`, `bellmanOpReal G S w x i = 0`. -/
theorem bellmanOpReal_of_mem [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) {i : V} (hi : i ∈ S) : bellmanOpReal G S w x i = 0 := by
  simp [bellmanOpReal_def, hi]

/-- `bellmanOpReal G S w x` belongs to `IsRealActivationField S`. -/
theorem isRealActivationField_bellmanOpReal [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (x : V → ℝ) : IsRealActivationField S (bellmanOpReal G S w x) :=
  fun _ hs ↦ bellmanOpReal_of_mem G S w x hs

/-- For `i ∉ S` and `G.Adj j i`, `bellmanOpReal G S w x i ≤ x j + w j i`. -/
theorem bellmanOpReal_le_add_of_adj [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → ℝ) {j i : V} (hi : i ∉ S) (hadj : G.Adj j i) :
    bellmanOpReal G S w x i ≤ x j + w j i := by
  have hj_mem : j ∈ (G.neighborSet i).toFinite.toFinset := by
    simp [SimpleGraph.mem_neighborSet, hadj.symm]
  have hne : (G.neighborSet i).toFinite.toFinset.Nonempty := ⟨j, hj_mem⟩
  simp only [bellmanOpReal_def, hi, ↓reduceIte, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun k ↦ x k + w k i) hj_mem

/-- When `i ∉ S` has at least one neighbor, `bellmanOpReal G S w x i` is attained at an adjacent
node `j` (`G.Adj j i`). -/
theorem exists_adj_bellmanOpReal_eq [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → ℝ) {i : V} (hi : i ∉ S) (hadj : ∃ j, G.Adj j i) :
    ∃ j, G.Adj j i ∧ bellmanOpReal G S w x i = x j + w j i := by
  obtain ⟨j₀, hj₀⟩ := hadj
  have hne : (G.neighborSet i).toFinite.toFinset.Nonempty :=
    ⟨j₀, by simp [SimpleGraph.mem_neighborSet, hj₀.symm]⟩
  simp only [bellmanOpReal_def, hi, ↓reduceIte, hne, ↓reduceDIte]
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x k + w k i)
  exact ⟨j, (by simpa [SimpleGraph.mem_neighborSet] using hj_mem : G.Adj i j).symm, hj_eq⟩

/-- Coercion compatibility between `bellmanOpReal` and `bellmanOp` at every vertex that either
lies in `S` or has at least one neighbor in `G`. -/
theorem coe_bellmanOpReal [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → ℝ) {i : V} (hi : i ∈ S ∨ ∃ j, G.Adj j i) :
    (bellmanOpReal G S w x i : WithTop ℝ) = bellmanOp G S w (fun j ↦ (x j : WithTop ℝ)) i := by
  by_cases hs : i ∈ S
  · rw [bellmanOpReal_of_mem G S w x hs, bellmanOp_of_mem G S w _ hs, WithTop.coe_zero]
  · obtain ⟨j₀, hj₀⟩ := hi.resolve_left hs
    have hne : (G.neighborSet i).toFinite.toFinset.Nonempty :=
      ⟨j₀, by simp [SimpleGraph.mem_neighborSet, hj₀.symm]⟩
    rw [bellmanOp_of_notMem G S w _ hs]
    simp only [bellmanOpReal_def, hs, ↓reduceIte, hne, ↓reduceDIte]
    refine le_antisymm (Finset.le_inf fun j hj ↦ ?_) ?_
    · rw [← WithTop.coe_add, WithTop.coe_le_coe]
      exact Finset.inf'_le (fun k ↦ x k + w k i) hj
    · obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x k + w k i)
      rw [hj_eq, WithTop.coe_add]
      exact Finset.inf_le (f := fun k ↦ (x k : WithTop ℝ) + (w k i : WithTop ℝ)) hj_mem

/-- Extended pointwise distance on `WithTop ℝ`, equal to `0` on `(⊤, ⊤)`, `ENNReal.ofReal |a - b|`
on finite pairs `(↑a, ↑b)`, and `⊤` when exactly one argument is `⊤`. -/
noncomputable def extPointDist (x y : WithTop ℝ) : ℝ≥0∞ :=
  x.recTopCoe (y.recTopCoe 0 fun _ ↦ ⊤) fun a ↦ y.recTopCoe ⊤ fun b ↦ ENNReal.ofReal |a - b|

lemma extPointDist_top_top : extPointDist ⊤ ⊤ = 0 := rfl
@[simp, grind =] lemma extPointDist_top_coe (b : ℝ) : extPointDist ⊤ (b : WithTop ℝ) = ⊤ := rfl
@[simp, grind =] lemma extPointDist_coe_top (a : ℝ) : extPointDist (a : WithTop ℝ) ⊤ = ⊤ := rfl

@[simp, grind =] lemma extPointDist_coe_coe (a b : ℝ) :
    extPointDist (a : WithTop ℝ) (b : WithTop ℝ) = ENNReal.ofReal |a - b| := rfl

@[simp, grind =] theorem extPointDist_self (x : WithTop ℝ) : extPointDist x x = 0 := by
  induction x using WithTop.recTopCoe <;> [rfl; simp]

/-- `extPointDist x y = 0` if and only if `x = y`. -/
@[simp, grind =]
theorem extPointDist_eq_zero_iff (x y : WithTop ℝ) : extPointDist x y = 0 ↔ x = y := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
    [simp; simp; simp; skip]
  simp only [extPointDist_coe_coe, ENNReal.ofReal_eq_zero, WithTop.coe_inj]
  exact ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))),
    fun h ↦ by simp [h]⟩

/-- Symmetry of `extPointDist`. -/
theorem extPointDist_symm (x y : WithTop ℝ) : extPointDist x y = extPointDist y x := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
    [rfl; rfl; rfl; simp [abs_sub_comm]]

/-- Triangle inequality for `extPointDist`. -/
theorem extPointDist_triangle (x y z : WithTop ℝ) :
    extPointDist x z ≤ extPointDist x y + extPointDist y z := by
  induction x using WithTop.recTopCoe with
  | top => induction y using WithTop.recTopCoe <;> induction z using WithTop.recTopCoe <;> simp
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top => induction z using WithTop.recTopCoe <;> simp
    | coe b =>
      induction z using WithTop.recTopCoe with
      | top => simp
      | coe c =>
        simp only [extPointDist_coe_coe]
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le a b c)

/-- Translation invariance of `extPointDist` under adding a finite real constant. -/
theorem extPointDist_add_coe (x y : WithTop ℝ) (c : ℝ) :
    extPointDist (x + (c : WithTop ℝ)) (y + (c : WithTop ℝ)) = extPointDist x y := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe
  · simp
  · rw [WithTop.top_add, ← WithTop.coe_add, extPointDist_top_coe, extPointDist_top_coe]
  · rw [WithTop.top_add, ← WithTop.coe_add, extPointDist_coe_top, extPointDist_coe_top]
  · rw [← WithTop.coe_add, ← WithTop.coe_add, extPointDist_coe_coe, extPointDist_coe_coe,
      add_sub_add_right_eq_sub]

private lemma extPointDist_inf_le_of_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → WithTop ℝ) (hle : s.inf f ≤ s.inf g) :
    extPointDist (s.inf f) (s.inf g) ≤ s.sup fun j ↦ extPointDist (f j) (g j) := by
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_inf s hs f
  have hgj_le : s.inf g ≤ g j := Finset.inf_le hj
  induction h1 : s.inf f using WithTop.recTopCoe with
  | top =>
    have h2 : s.inf g = ⊤ := top_unique (h1 ▸ hle)
    simp [h2]
  | coe a =>
    induction h2 : s.inf g using WithTop.recTopCoe with
    | top =>
      have hgj : g j = ⊤ := top_unique (h2 ▸ hgj_le)
      have htop : extPointDist (f j) (g j) = ⊤ := by rw [← hfj, h1, hgj, extPointDist_coe_top]
      exact le_top.trans (htop ▸ Finset.le_sup (f := fun k ↦ extPointDist (f k) (g k)) hj)
    | coe b =>
      have hab : a ≤ b := WithTop.coe_le_coe.mp (h1 ▸ h2 ▸ hle)
      induction hgj : g j using WithTop.recTopCoe with
      | top =>
        have htop : extPointDist (f j) (g j) = ⊤ := by rw [← hfj, h1, hgj, extPointDist_coe_top]
        exact le_top.trans (htop ▸ Finset.le_sup (f := fun k ↦ extPointDist (f k) (g k)) hj)
      | coe b' =>
        have hbb' : b ≤ b' := WithTop.coe_le_coe.mp (h2 ▸ hgj ▸ hgj_le)
        have habs : |a - b| ≤ |a - b'| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr (hab.trans hbb'))]
          linarith
        have hpt : ENNReal.ofReal |a - b| ≤ extPointDist (f j) (g j) := by
          rw [← hfj, h1, hgj, extPointDist_coe_coe]; exact ENNReal.ofReal_le_ofReal habs
        simpa using hpt.trans (Finset.le_sup (f := fun k ↦ extPointDist (f k) (g k)) hj)

private lemma extPointDist_finset_inf_le {ι : Type*} (s : Finset ι) (f g : ι → WithTop ℝ) :
    extPointDist (s.inf f) (s.inf g) ≤ s.sup fun j ↦ extPointDist (f j) (g j) := by
  by_cases hs : s.Nonempty
  · rcases le_total (s.inf f) (s.inf g) with hfg | hgf
    · exact extPointDist_inf_le_of_le hs f g hfg
    · rw [extPointDist_symm]
      exact (extPointDist_inf_le_of_le hs g f hgf).trans_eq
        (Finset.sup_congr rfl fun j _ ↦ extPointDist_symm (g j) (f j))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Extended `ℓ^∞` distance `sup_{i ∈ V} extPointDist (x i) (y i)` on `V → WithTop ℝ`. -/
noncomputable def extSupDist [Fintype V] (x y : V → WithTop ℝ) : ℝ≥0∞ :=
  Finset.univ.sup fun i ↦ extPointDist (x i) (y i)

lemma extSupDist_def [Fintype V] (x y : V → WithTop ℝ) :
    extSupDist x y = Finset.univ.sup fun i ↦ extPointDist (x i) (y i) := rfl

/-- Pointwise bound `extPointDist (x i) (y i) ≤ extSupDist x y`. -/
theorem extPointDist_le_extSupDist [Fintype V] (x y : V → WithTop ℝ) (i : V) :
    extPointDist (x i) (y i) ≤ extSupDist x y :=
  Finset.le_sup (f := fun j ↦ extPointDist (x j) (y j)) (Finset.mem_univ i)

@[simp, grind =] theorem extSupDist_self [Fintype V] (x : V → WithTop ℝ) : extSupDist x x = 0 := by
  simp [extSupDist_def]

/-- `extSupDist x y = 0` if and only if `x = y`. -/
@[simp, grind =] theorem extSupDist_eq_zero_iff [Fintype V] (x y : V → WithTop ℝ) :
    extSupDist x y = 0 ↔ x = y := by
  rw [extSupDist_def, ← bot_eq_zero, Finset.sup_eq_bot_iff, funext_iff]; simp

/-- Symmetry of `extSupDist`. -/
theorem extSupDist_symm [Fintype V] (x y : V → WithTop ℝ) :
    extSupDist x y = extSupDist y x := by simp only [extSupDist_def, extPointDist_symm]

/-- Triangle inequality for `extSupDist`. -/
theorem extSupDist_triangle [Fintype V] (x y z : V → WithTop ℝ) :
    extSupDist x z ≤ extSupDist x y + extSupDist y z := by
  rw [extSupDist_def]
  refine Finset.sup_le fun i _ ↦ (extPointDist_triangle (x i) (y i) (z i)).trans ?_
  exact add_le_add (extPointDist_le_extSupDist x y i) (extPointDist_le_extSupDist y z i)

/-- On real-valued fields `x, y : V → ℝ`, `extSupDist` agrees with `ENNReal.ofReal ‖x - y‖`. -/
theorem extSupDist_coe_eq_ofReal_norm [Fintype V] (x y : V → ℝ) :
    extSupDist (fun i ↦ (x i : WithTop ℝ)) (fun i ↦ (y i : WithTop ℝ)) =
      ENNReal.ofReal ‖x - y‖ := by
  rw [extSupDist_def, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, Pi.nnNorm_def,
    ENNReal.coe_finset_sup]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [extPointDist_coe_coe, Pi.sub_apply, ← Real.norm_eq_abs, ← coe_nnNorm,
    ENNReal.ofReal_coe_nnreal]

/-- Extended Bellman residual `δ_Bell(x) = extSupDist x (bellmanOp G S w x)`. -/
noncomputable def bellmanResidual [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) : ℝ≥0∞ := extSupDist x (bellmanOp G S w x)

lemma bellmanResidual_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) : bellmanResidual G S w x = extSupDist x (bellmanOp G S w x) := rfl

/-- `bellmanResidual G S w x = 0` if and only if `x` is a fixed point of `bellmanOp G S w`. -/
@[simp, grind =] theorem bellmanResidual_eq_zero_iff [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (x : V → WithTop ℝ) : bellmanResidual G S w x = 0 ↔ bellmanOp G S w x = x := by
  rw [bellmanResidual_def, extSupDist_eq_zero_iff, eq_comm]

/-- Real Bellman residual `‖x - bellmanOpReal G S w x‖` in the supremum norm on `V → ℝ`. -/
noncomputable def bellmanResidualReal [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) : ℝ := ‖x - bellmanOpReal G S w x‖

lemma bellmanResidualReal_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) : bellmanResidualReal G S w x = ‖x - bellmanOpReal G S w x‖ := rfl

/-- Nonnegativity of `bellmanResidualReal`. -/
theorem bellmanResidualReal_nonneg [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) : 0 ≤ bellmanResidualReal G S w x := norm_nonneg _

/-- `bellmanResidualReal G S w x = 0` if and only if `x` is a fixed point of `bellmanOpReal`. -/
@[simp, grind =] theorem bellmanResidualReal_eq_zero_iff [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (x : V → ℝ) : bellmanResidualReal G S w x = 0 ↔ bellmanOpReal G S w x = x := by
  rw [bellmanResidualReal_def, norm_sub_eq_zero_iff, eq_comm]

/-- When every non-source node has at least one neighbor, the extended Bellman residual of a
coerced real field coincides with `ENNReal.ofReal` of `bellmanResidualReal`. -/
theorem bellmanResidual_coe_eq_ofReal_bellmanResidualReal [Fintype V] {G : SimpleGraph V}
    {S : Set V} (w : V → V → ℝ) (x : V → ℝ) (hadj : ∀ i, i ∉ S → ∃ j, G.Adj j i) :
    bellmanResidual G S w (fun i ↦ (x i : WithTop ℝ)) =
      ENNReal.ofReal (bellmanResidualReal G S w x) := by
  have hfun : bellmanOp G S w (fun j ↦ (x j : WithTop ℝ)) =
      fun i ↦ (bellmanOpReal G S w x i : WithTop ℝ) := by
    funext i; symm; refine coe_bellmanOpReal w x ?_
    by_cases hi : i ∈ S <;> [exact Or.inl hi; exact Or.inr (hadj i hi)]
  rw [bellmanResidual_def, hfun, extSupDist_coe_eq_ofReal_norm, bellmanResidualReal_def]

/-! ### Monotonicity, nonexpansiveness, approximate dynamic programming, and fixed point -/

/-- Pointwise monotonicity of the extended Bellman operator: `x ≤ y → bellmanOp x ≤ bellmanOp y`. -/
theorem bellmanOp_mono [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    {x y : V → WithTop ℝ} (hxy : x ≤ y) : bellmanOp G S w x ≤ bellmanOp G S w y := fun i ↦ by
  by_cases hi : i ∈ S
  · simp [bellmanOp_of_mem G S w _ hi]
  · exact le_bellmanOp_of_notMem w y hi fun j hadj ↦
      (bellmanOp_le_add_of_adj w x hi hadj).trans (add_le_add (hxy j) le_rfl)

/-- Pointwise monotonicity of the real Bellman operator. -/
theorem bellmanOpReal_mono [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    {x y : V → ℝ} (hxy : x ≤ y) : bellmanOpReal G S w x ≤ bellmanOpReal G S w y := fun i ↦ by
  rw [bellmanOpReal_def, bellmanOpReal_def]
  split_ifs with hs hne
  · exact le_rfl
  · exact Finset.le_inf' hne _ fun j hj ↦
      (Finset.inf'_le (fun k ↦ x k + w k i) hj).trans (add_le_add (hxy j) le_rfl)
  · exact le_rfl

/-- Nonexpansiveness of `bellmanOp` in the extended `ℓ^∞` distance `extSupDist`. -/
theorem extSupDist_bellmanOp_le [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x y : V → WithTop ℝ) :
    extSupDist (bellmanOp G S w x) (bellmanOp G S w y) ≤ extSupDist x y := by
  rw [extSupDist_def]; refine Finset.sup_le fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [bellmanOp_of_mem G S w _ hi]
  · rw [bellmanOp_of_notMem G S w x hi, bellmanOp_of_notMem G S w y hi]
    refine (extPointDist_finset_inf_le _ _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    rw [extPointDist_add_coe]; exact extPointDist_le_extSupDist x y j

/-- Nonexpansiveness of `bellmanOpReal` in the supremum norm on `V → ℝ`. -/
theorem norm_bellmanOpReal_sub_le [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x y : V → ℝ) : ‖bellmanOpReal G S w x - bellmanOpReal G S w y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, bellmanOpReal_def, bellmanOpReal_def]
  split_ifs with hs hne
  · simp [norm_nonneg]
  · have h_half : ∀ f g : V → ℝ,
        (G.neighborSet i).toFinite.toFinset.inf' hne (fun j ↦ f j + w j i) -
          (G.neighborSet i).toFinite.toFinset.inf' hne (fun j ↦ g j + w j i) ≤ ‖f - g‖ := by
      intro f g
      obtain ⟨j, hj, hgj⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ g k + w k i)
      have hfj := Finset.inf'_le (fun k ↦ f k + w k i) hj
      have hfg : f j - g j ≤ ‖f - g‖ :=
        (le_abs_self (f j - g j)).trans (Real.norm_eq_abs (f j - g j) ▸ norm_le_pi_norm (f - g) j)
      linarith
    exact abs_sub_le_iff.mpr ⟨h_half x y, norm_sub_rev x y ▸ h_half y x⟩
  · simp [norm_nonneg]

/-- Path-cost upper bound under an approximate dynamic-programming inequality: if `x` vanishes on
`S` and satisfies `x v ≤ bellmanOp G S w x v + δ` for `0 ≤ δ`, then for every walk `p` from
`s ∈ S` to `i`, `x i ≤ p.weight w + p.length * δ`. -/
theorem le_walk_weight_add_length_mul_of_le_bellmanOp_add [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → WithTop ℝ}
    (hx : IsActivationField S x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdpp : ∀ v, x v ≤ bellmanOp G S w x v + (δ : WithTop ℝ))
    {s i : V} (hs : s ∈ S) (p : G.Walk s i) :
    x i ≤ ↑(p.weight w + (p.length : ℝ) * δ) := by
  induction p using walk_concat_induct with
  | hnil => simp [hx s hs]
  | @hconcat u v p hadj ih =>
    by_cases hv : v ∈ S
    · rw [hx v hv, ← WithTop.coe_zero, WithTop.coe_le_coe]
      exact add_nonneg ((p.concat hadj).weight_nonneg fun _ _ h ↦ hw.nonneg h)
        (mul_nonneg (Nat.cast_nonneg _) hδ)
    · refine ((hdpp v).trans (add_le_add (bellmanOp_le_add_of_adj w x hv hadj) le_rfl)).trans ?_
      refine (add_le_add (add_le_add ih le_rfl) le_rfl).trans_eq ?_
      rw [← WithTop.coe_add, ← WithTop.coe_add, SimpleGraph.Walk.weight_concat,
        SimpleGraph.Walk.length_concat, Nat.cast_add, Nat.cast_one]
      congr 1; ring

/-- Real-valued path-cost upper bound under an approximate dynamic-programming inequality
`x v ≤ bellmanOpReal G S w x v + δ`. -/
theorem le_walk_weight_add_length_mul_of_le_bellmanOpReal_add [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ}
    (hx : IsRealActivationField S x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdpp : ∀ v, x v ≤ bellmanOpReal G S w x v + δ)
    {s i : V} (hs : s ∈ S) (p : G.Walk s i) :
    x i ≤ p.weight w + (p.length : ℝ) * δ := by
  induction p using walk_concat_induct with
  | hnil => simp [hx s hs]
  | @hconcat u v p hadj ih =>
    by_cases hv : v ∈ S
    · rw [hx v hv]
      exact add_nonneg ((p.concat hadj).weight_nonneg fun _ _ h ↦ hw.nonneg h)
        (mul_nonneg (Nat.cast_nonneg _) hδ)
    · have hbell := bellmanOpReal_le_add_of_adj w x hv hadj
      have hstep := hdpp v
      rw [SimpleGraph.Walk.weight_concat, SimpleGraph.Walk.length_concat, Nat.cast_add,
        Nat.cast_one]; linarith

/-- The Eikonal activation time `eikonalTime G S w` is a fixed point of `bellmanOp G S w`. -/
theorem bellmanOp_eikonalTime [Fintype V] {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) :
    bellmanOp G S w (eikonalTime G S w) = eikonalTime G S w := by
  funext i
  by_cases hi : i ∈ S
  · rw [bellmanOp_of_mem G S w _ hi, eikonalTime_mem_source hw hi]
  · refine le_antisymm ?_ (le_bellmanOp_of_notMem w (eikonalTime G S w) hi fun j hadj ↦
      eikonalTime_le_add_weight_of_adj hw hadj)
    by_cases hr : ∃ s ∈ S, G.Reachable s i
    · obtain ⟨s, hs, p, _, _, _, hp_wt⟩ := exists_isPath_weight_eq_eikonalTime hw hr
      suffices ∀ {u v : V} (q : G.Walk u v), u ∈ S → v ∉ S →
          bellmanOp G S w (eikonalTime G S w) v ≤ (q.weight w : WithTop ℝ) from
        (this p hs hi).trans_eq hp_wt
      intro u v q hu hv
      induction q using walk_concat_induct with
      | hnil => exact absurd hu hv
      | @hconcat j z q' hadj _ =>
        rw [SimpleGraph.Walk.weight_concat, WithTop.coe_add]
        exact (bellmanOp_le_add_of_adj w (eikonalTime G S w) hv hadj).trans
          (add_le_add (eikonalTime_le_walk_weight hw hu q') le_rfl)
    · simp [eikonalTime_of_not_reachable hr]

/-- Every activation field `x` satisfying `bellmanOp G S w x = x` coincides with
`eikonalTime G S w`. -/
theorem eq_eikonalTime_of_bellmanOp_eq [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → WithTop ℝ}
    (hx : IsActivationField S x) (hfp : bellmanOp G S w x = x) :
    x = eikonalTime G S w := by
  classical
  have hx_le : ∀ i, x i ≤ eikonalTime G S w i := fun i ↦ by
    by_cases hr : ∃ s ∈ S, G.Reachable s i
    · obtain ⟨s, hs, p, _, _, _, hp_wt⟩ := exists_isPath_weight_eq_eikonalTime hw hr
      have hdpp : ∀ v, x v ≤ bellmanOp G S w x v + ((0 : ℝ) : WithTop ℝ) := fun v ↦ by
        rw [hfp, WithTop.coe_zero, add_zero]
      simpa [hp_wt] using le_walk_weight_add_length_mul_of_le_bellmanOp_add hw hx le_rfl hdpp hs p
    · simp [eikonalTime_of_not_reachable hr]
  have hT_le : ∀ i, eikonalTime G S w i ≤ x i := by
    by_contra! hlt
    let Bad : Finset V := Finset.univ.filter fun i ↦ x i < eikonalTime G S w i
    have hBad_ne : Bad.Nonempty :=
      let ⟨i₀, hi₀⟩ := hlt; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨i, hi_mem, hi_min⟩ := Bad.exists_min_image x hBad_ne
    have hxi_lt : x i < eikonalTime G S w i := (Finset.mem_filter.mp hi_mem).2
    have hi_notMem : i ∉ S := fun hiS ↦
      lt_irrefl _ (hx i hiS ▸ eikonalTime_mem_source hw hiS ▸ hxi_lt)
    have hxi_ne_top : x i ≠ ⊤ := ne_top_of_lt hxi_lt
    have hadj_ex : ∃ j, G.Adj j i := by
      by_contra hno
      have hemp : (G.neighborSet i).toFinite.toFinset = ∅ := by
        ext j; simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet,
          Finset.notMem_empty, iff_false]; exact fun hadj ↦ hno ⟨j, hadj.symm⟩
      refine hxi_ne_top ?_
      rw [← hfp, bellmanOp_of_notMem G S w x hi_notMem, hemp, Finset.inf_empty]
    obtain ⟨j, hadj, hj_eq⟩ := exists_adj_bellmanOp_eq w x hi_notMem hadj_ex
    rw [hfp] at hj_eq
    induction hxi_coe : x i using WithTop.recTopCoe with
    | top => exact hxi_ne_top hxi_coe
    | coe ri =>
      induction hxj_coe : x j using WithTop.recTopCoe with
      | top => rw [hxi_coe, hxj_coe, WithTop.top_add] at hj_eq; exact WithTop.coe_ne_top hj_eq
      | coe rj =>
        rw [hxi_coe, hxj_coe, ← WithTop.coe_add, WithTop.coe_inj] at hj_eq
        have hrj_lt : x j < x i := by
          rw [hxi_coe, hxj_coe, WithTop.coe_lt_coe]; linarith [hw.pos hadj]
        have hTj_le : eikonalTime G S w j ≤ x j := by
          by_contra hlt_j
          exact not_le_of_gt hrj_lt
            (hi_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hlt_j⟩))
        have hxj_add : x j + (w j i : WithTop ℝ) = x i := by
          rw [hxi_coe, hxj_coe, ← WithTop.coe_add, hj_eq]
        exact not_le_of_gt hxi_lt ((eikonalTime_le_add_weight_of_adj hw hadj).trans
          ((add_le_add hTj_le le_rfl).trans_eq hxj_add))
  funext i; exact le_antisymm (hx_le i) (hT_le i)

/-- Equivalence characterizing `eikonalTime G S w` as the unique Bellman fixed point in
`IsActivationField S`. -/
theorem isActivationField_and_bellmanOp_eq_iff [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (x : V → WithTop ℝ) :
    (IsActivationField S x ∧ bellmanOp G S w x = x) ↔ x = eikonalTime G S w :=
  ⟨fun ⟨hx, hfp⟩ ↦ eq_eikonalTime_of_bellmanOp_eq hw hx hfp,
    fun h ↦ h ▸ ⟨isActivationField_eikonalTime hw, bellmanOp_eikonalTime hw⟩⟩

/-- Existence and uniqueness of a Bellman fixed point in the space of activation fields on a
finite weighted graph: `eikonalTime G S w` is the unique element `x` satisfying
`IsActivationField S x` and `bellmanOp G S w x = x`. -/
theorem eikonalTime_unique_fixedPoint [Fintype V] {G : SimpleGraph V} (S : Set V)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    ∃! x : V → WithTop ℝ, IsActivationField S x ∧ bellmanOp G S w x = x :=
  ⟨eikonalTime G S w, ⟨isActivationField_eikonalTime hw, bellmanOp_eikonalTime hw⟩,
    fun _ ⟨hx, hfp⟩ ↦ eq_eikonalTime_of_bellmanOp_eq hw hx hfp⟩

/-! ### Positive weight scaling and affine-calibrated Bellman residual -/

/-- Edge weight scaled by a scalar factor `α`: `scaleWeight α w i j = α * w i j`. -/
def scaleWeight (α : ℝ) (w : V → V → ℝ) (i j : V) : ℝ := α * w i j
lemma scaleWeight_def (α : ℝ) (w : V → V → ℝ) : scaleWeight α w = fun i j ↦ α * w i j := rfl
@[simp, grind =] lemma scaleWeight_apply (α : ℝ) (w : V → V → ℝ) (i j : V) :
    scaleWeight α w i j = α * w i j := rfl

/-- Scaling a positive symmetric edge weight by `α > 0` preserves `G.IsPosEdgeWeight`. -/
theorem isPosEdgeWeight_scaleWeight {G : SimpleGraph V} {α : ℝ} {w : V → V → ℝ}
    (hα : 0 < α) (hw : G.IsPosEdgeWeight w) : G.IsPosEdgeWeight (scaleWeight α w) :=
  ⟨fun _ _ hadj ↦ mul_pos hα (hw.pos hadj), fun i j ↦ by simp [hw.symm i j]⟩

/-- Walk weight scales linearly with `scaleWeight α w`. -/
@[simp, grind =] theorem weight_scaleWeight {G : SimpleGraph V} (α : ℝ) (w : V → V → ℝ) {u v : V}
    (p : G.Walk u v) : p.weight (scaleWeight α w) = α * p.weight w := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons, scaleWeight_apply, ih, mul_add]

/-- Pointwise scaling of an extended activation field `y : V → WithTop ℝ` by `α : ℝ`, preserving
`⊤` and multiplying finite values by `α`. -/
def scaleActivationField (α : ℝ) (y : V → WithTop ℝ) (i : V) : WithTop ℝ := (y i).map (α * ·)
lemma scaleActivationField_def (α : ℝ) (y : V → WithTop ℝ) :
    scaleActivationField α y = fun i ↦ (y i).map (α * ·) := rfl
@[simp, grind =] lemma scaleActivationField_apply (α : ℝ) (y : V → WithTop ℝ) (i : V) :
    scaleActivationField α y i = (y i).map (α * ·) := rfl

/-- Scaling preserves the source-vanishing condition `IsActivationField S`. -/
theorem isActivationField_scaleActivationField (α : ℝ) {S : Set V} {y : V → WithTop ℝ}
    (hy : IsActivationField S y) : IsActivationField S (scaleActivationField α y) := fun s hs ↦ by
  rw [scaleActivationField_apply, hy s hs, ← WithTop.coe_zero, WithTop.map_coe, mul_zero]

private lemma map_mul_finset_inf {ι : Type*} {α : ℝ} (hα : 0 < α) (s : Finset ι)
    (g : ι → WithTop ℝ) : (s.inf g).map (α * ·) = s.inf fun j ↦ (g j).map (α * ·) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ← ih]
    have hmono : Monotone fun z : WithTop ℝ ↦ z.map (α * ·) := fun z₁ z₂ hz ↦ by
      induction z₁ using WithTop.recTopCoe <;> induction z₂ using WithTop.recTopCoe <;>
        [exact le_rfl; exact absurd hz (not_le_of_gt (WithTop.coe_lt_top _)); exact le_top; skip]
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at hz ⊢
      exact mul_le_mul_of_nonneg_left hz hα.le
    exact hmono.map_min

/-- Positive homogeneity of the scaled Bellman operator: for `0 < α` and any `y : V → WithTop ℝ`,
`bellmanOp G S (scaleWeight α w) (scaleActivationField α y) =
scaleActivationField α (bellmanOp G S w y)`. -/
theorem bellmanOp_scaleWeight [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    {α : ℝ} (hα : 0 < α) (y : V → WithTop ℝ) :
    bellmanOp G S (scaleWeight α w) (scaleActivationField α y) =
      scaleActivationField α (bellmanOp G S w y) := by
  funext i
  by_cases hi : i ∈ S
  · rw [bellmanOp_of_mem G S _ _ hi, scaleActivationField_apply, bellmanOp_of_mem G S w y hi,
      ← WithTop.coe_zero, WithTop.map_coe, mul_zero]
  · rw [bellmanOp_of_notMem G S _ _ hi, scaleActivationField_apply,
      bellmanOp_of_notMem G S w y hi, map_mul_finset_inf hα]
    refine Finset.inf_congr rfl fun j _ ↦ ?_
    rw [scaleActivationField_apply, scaleWeight_apply]
    induction y j using WithTop.recTopCoe with
    | top => simp
    | coe r =>
      rw [WithTop.map_coe, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.map_coe, mul_add]

/-- Positive homogeneity of the real Bellman operator: for `0 < α` and any `y : V → ℝ`,
`bellmanOpReal G S (scaleWeight α w) (α • y) = α • bellmanOpReal G S w y`. -/
theorem bellmanOpReal_scaleWeight [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    {α : ℝ} (hα : 0 < α) (y : V → ℝ) :
    bellmanOpReal G S (scaleWeight α w) (α • y) = α • bellmanOpReal G S w y := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, bellmanOpReal_def, bellmanOpReal_def]
  split_ifs with hs hne
  · simp
  · refine le_antisymm ?_ (Finset.le_inf' hne _ fun j hj ↦ ?_)
    · obtain ⟨j, hj, hgj⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ y k + w k i)
      refine (Finset.inf'_le (fun k ↦ (α • y) k + scaleWeight α w k i) hj).trans_eq ?_
      rw [hgj]; simp [Pi.smul_apply, mul_add]
    · have hle := Finset.inf'_le (fun k ↦ y k + w k i) hj
      simp only [Pi.smul_apply, smul_eq_mul, scaleWeight_apply]; nlinarith
  · simp

/-- Positive scaling of the Eikonal activation time on a finite weighted graph, proved via the
uniqueness of the Bellman fixed point. -/
theorem eikonalTime_scaleWeight [Finite V] {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 0 < α) :
    eikonalTime G S (scaleWeight α w) = scaleActivationField α (eikonalTime G S w) := by
  let _ := Fintype.ofFinite V; symm
  refine eq_eikonalTime_of_bellmanOp_eq (isPosEdgeWeight_scaleWeight hα hw)
    (isActivationField_scaleActivationField α (isActivationField_eikonalTime hw)) ?_
  rw [bellmanOp_scaleWeight G S w hα, bellmanOp_eikonalTime hw]

/-- Positive scaling of the real-valued Eikonal activation time `eikonalTimeReal`. -/
theorem eikonalTimeReal_scaleWeight [Finite V] {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {α : ℝ} (hα : 0 < α) :
    eikonalTimeReal G S (scaleWeight α w) = α • eikonalTimeReal G S w := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, eikonalTimeReal_def, eikonalTimeReal_def,
    eikonalTime_scaleWeight hw hα, scaleActivationField_apply]
  induction eikonalTime G S w i using WithTop.recTopCoe <;> simp

/-- Extended affine-calibrated Bellman residual
`bellmanResidual G S (scaleWeight α w) (fun i ↦ ↑(τ i - β))`. -/
noncomputable def affineBellmanResidual [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (τ : V → ℝ) (α β : ℝ) : ℝ≥0∞ :=
  bellmanResidual G S (scaleWeight α w) (fun i ↦ ((τ i - β : ℝ) : WithTop ℝ))

lemma affineBellmanResidual_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (τ : V → ℝ) (α β : ℝ) : affineBellmanResidual G S w τ α β =
      bellmanResidual G S (scaleWeight α w) (fun i ↦ ((τ i - β : ℝ) : WithTop ℝ)) := rfl

/-- Real affine-calibrated Bellman residual
`‖(τ - β) - bellmanOpReal G S (scaleWeight α w) (τ - β)‖`. -/
noncomputable def affineBellmanResidualReal [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (τ : V → ℝ) (α β : ℝ) : ℝ :=
  bellmanResidualReal G S (scaleWeight α w) (fun i ↦ τ i - β)

lemma affineBellmanResidualReal_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (τ : V → ℝ) (α β : ℝ) : affineBellmanResidualReal G S w τ α β =
      bellmanResidualReal G S (scaleWeight α w) (fun i ↦ τ i - β) := rfl

/-- Nonnegativity of `affineBellmanResidualReal`. -/
theorem affineBellmanResidualReal_nonneg [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (τ : V → ℝ) (α β : ℝ) : 0 ≤ affineBellmanResidualReal G S w τ α β :=
  bellmanResidualReal_nonneg _ _ _ _

/-- Coercion bridge between `affineBellmanResidual` and `affineBellmanResidualReal` when every
non-source vertex has at least one neighbor. -/
theorem affineBellmanResidual_eq_ofReal_affineBellmanResidualReal [Fintype V]
    {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ) (τ : V → ℝ) (α β : ℝ)
    (hadj : ∀ i, i ∉ S → ∃ j, G.Adj j i) :
    affineBellmanResidual G S w τ α β =
      ENNReal.ofReal (affineBellmanResidualReal G S w τ α β) :=
  bellmanResidual_coe_eq_ofReal_bellmanResidualReal (scaleWeight α w) (fun i ↦ τ i - β) hadj

/-- Zero affine Bellman residual characterizes exact affine agreement `τ = α • T + β` on a finite
weighted graph when `τ` takes value `β` on `S` and `0 < α`. -/
theorem affineBellmanResidual_eq_zero_iff_eq_scale_eikonalTime [Fintype V]
    {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {τ : V → ℝ} {α β : ℝ} (hα : 0 < α) (hτS : ∀ s ∈ S, τ s = β) :
    affineBellmanResidual G S w τ α β = 0 ↔
      (fun i ↦ ((τ i - β : ℝ) : WithTop ℝ)) = scaleActivationField α (eikonalTime G S w) := by
  have hx : IsActivationField S (fun i ↦ ((τ i - β : ℝ) : WithTop ℝ)) := fun s hs ↦ by
    simp [hτS s hs]
  rw [affineBellmanResidual_def, bellmanResidual_eq_zero_iff, ← eikonalTime_scaleWeight hw hα]
  exact ⟨fun hfp ↦ eq_eikonalTime_of_bellmanOp_eq (isPosEdgeWeight_scaleWeight hα hw) hx hfp,
    fun h ↦ h ▸ bellmanOp_eikonalTime (isPosEdgeWeight_scaleWeight hα hw)⟩

/-! ### Concrete Euclidean graph benchmark -/

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private noncomputable def pathThreeCoords : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1, 2]

private lemma pathThreeCoords_ne_of_adj (i j : Fin 3) (h : pathThreeGraph.Adj i j) :
    pathThreeCoords i ≠ pathThreeCoords j := by
  fin_cases i <;> fin_cases j <;> simp [pathThreeGraph] at h <;> intro heq
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [pathThreeCoords] at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num [pathThreeCoords] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    norm_num [pathThreeCoords] at h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    norm_num [pathThreeCoords] at h1

/-- Joint intended-domain non-vacuity witness: a non-degenerate 3-node 2D Euclidean graph with
positive node conduction speeds satisfies `IsPosEdgeWeight`, admits a unique Eikonal Bellman fixed
point with zero Bellman residual, and satisfies positive scale homogeneity. -/
theorem exists_euclidean_heart_pathway_benchmark :
    ∃ (G : SimpleGraph (Fin 3)) (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (v : Fin 3 → ℝ)
      (S : Set (Fin 3)),
      S.Nonempty ∧ G.IsPosEdgeWeight (travelTimeWeight (euclideanEdgeLength p) v) ∧
      bellmanResidual G S (travelTimeWeight (euclideanEdgeLength p) v)
        (eikonalTime G S (travelTimeWeight (euclideanEdgeLength p) v)) = 0 ∧
      eikonalTimeReal G S (scaleWeight 2 (travelTimeWeight (euclideanEdgeLength p) v)) =
        (2 : ℝ) • eikonalTimeReal G S (travelTimeWeight (euclideanEdgeLength p) v) := by
  let v : Fin 3 → ℝ := ![1, 2, 2]
  have hv : ∀ i : Fin 3, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hw := isPosEdgeWeight_euclideanTravelTime pathThreeCoords_ne_of_adj hv
  exact ⟨pathThreeGraph, pathThreeCoords, v, {0}, ⟨0, rfl⟩, hw,
    (bellmanResidual_eq_zero_iff _ _ _ _).mpr (bellmanOp_eikonalTime hw),
    eikonalTimeReal_scaleWeight hw two_pos⟩

end Papers.arxiv_2606_26580
