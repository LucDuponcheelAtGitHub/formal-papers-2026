module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vidya S, Prasanna Poojary, Bilal Ahmad
   Rather, Vadiraja Bhatta G R, "Metric Bases of Barycentric and Matching Subdivisions of
   Zero-Divisor Graphs", arXiv:2609.09896 (v1), https://arxiv.org/abs/2609.09896v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09896.Basic

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Logic.Equiv.Fintype

/-!
# Edge-Subdivision Partitions, Twin Classes, and Isolation Setup on $\Gamma(\mathbb{Z}_{pq})$

Develops the row-partition, twin-class, and invisible-vertex setup for Section 3 of *Metric Bases
of Barycentric and Matching Subdivisions of Zero-Divisor Graphs* (`arXiv:2609.09896v1`) under
standard Lean axioms:
1. Bipartite row-partition counts (`rowEdges`, `rowSubdivCount`, `nullRowCount`, `uniqueRowCount`,
   `goodRowCount`), original/free vertex finsets (`leftVerts`, `rightVerts`, `freeLeftVerts`,
   `freeRightVerts`), false-twin lemmas, and `invisibleRightVerts` ($S_1$) on `(K_{a, b})_M`.
2. Zero-divisor graph subdivision isomorphism `zdgSubdivIso`, vertex constructors `mQVert`,
   `mPVert`, `mSubdivVert` ($m_{ij}$), prime-class sets `mSq`, `mSp`, partition sets `subdivPartM`
   ($M_i$), counts `subdivPartCount` ($c_i$), `IsNullPartition`, `IsUniquePartition`,
   `IsGoodPartition`, `nullCount` ($e_1$), `uniqueCount` ($o$), `goodCount` ($g$), and
   `zdgInvisibleSet` ($S_1$).

## Source correspondence
* `zero_divisor_subdivision_metric_dimension_v3.tex`
  (`arXiv:2609.09896v1`, Section 3, L329–427).
-/

public section

namespace Papers.arxiv_2609_09896

open SimpleGraph

/-! ### 1. Row Partition, Twin Classes, and Isolation Bounds on `(K_{a, b})_M` -/

section BipartiteRowPartition

/-- The finset of right-part indices `j : Fin b` whose edge `s(.inl i, .inr j)` lies in `M`. -/
noncomputable def rowEdges (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) (i : Fin a) :
    Finset (Fin b) := by
  classical
  exact Finset.univ.filter fun j ↦ s(.inl i, .inr j) ∈ M
/-- Definitional expansion of `rowEdges`. -/
theorem rowEdges_def (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) (i : Fin a)
    [DecidablePred fun j : Fin b ↦ s(.inl i, .inr j) ∈ M] :
    rowEdges a b M i = Finset.univ.filter fun j ↦ s(.inl i, .inr j) ∈ M := by
  classical
  ext j; simp [rowEdges]
/-- Membership characterization for `rowEdges`. -/
@[simp, grind =] theorem mem_rowEdges {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {i : Fin a} {j : Fin b} :
    j ∈ rowEdges a b M i ↔ s(.inl i, .inr j) ∈ M := by
  classical
  simp [rowEdges]
/-- The number `c_i` of edges in `M` incident to left vertex `q_i`. -/
noncomputable def rowSubdivCount (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) (i : Fin a) : ℕ :=
  (rowEdges a b M i).card
/-- Definitional expansion of `rowSubdivCount`. -/
theorem rowSubdivCount_def (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) (i : Fin a) :
    rowSubdivCount a b M i = (rowEdges a b M i).card := by rfl
/-- The number `e₁` of null rows (`c_i = 0`). -/
noncomputable def nullRowCount (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 0).card
/-- Definitional expansion of `nullRowCount`. -/
theorem nullRowCount_def (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b)))
    [DecidablePred fun i : Fin a ↦ rowSubdivCount a b M i = 0] :
    nullRowCount a b M = (Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 0).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- The number `o` of unique rows (`c_i = 1`). -/
noncomputable def uniqueRowCount (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 1).card
/-- Definitional expansion of `uniqueRowCount`. -/
theorem uniqueRowCount_def (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b)))
    [DecidablePred fun i : Fin a ↦ rowSubdivCount a b M i = 1] :
    uniqueRowCount a b M =
      (Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 1).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- The number `g` of good rows (`c_i ≥ 2`). -/
noncomputable def goodRowCount (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin a ↦ 2 ≤ rowSubdivCount a b M i).card
/-- Definitional expansion of `goodRowCount`. -/
theorem goodRowCount_def (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b)))
    [DecidablePred fun i : Fin a ↦ 2 ≤ rowSubdivCount a b M i] :
    goodRowCount a b M =
      (Finset.univ.filter fun i : Fin a ↦ 2 ≤ rowSubdivCount a b M i).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- The row counts `e₁`, `o`, and `g` partition all `a` rows: `e₁ + o + g = a`. -/
theorem nullRowCount_add_uniqueRowCount_add_goodRowCount (a b : ℕ)
    (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    nullRowCount a b M + uniqueRowCount a b M + goodRowCount a b M = a := by
  classical
  let s0 := Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 0
  let s1 := Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 1
  let s2 := Finset.univ.filter fun i : Fin a ↦ 2 ≤ rowSubdivCount a b M i
  have hunion : s0 ∪ s1 ∪ s2 = Finset.univ := by
    ext i; simp only [s0, s1, s2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; omega
  change s0.card + s1.card + s2.card = a
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩),
    hunion, Finset.card_univ, Fintype.card_fin]
/-- When `M ⊆ E(K_{a, b})`, the row subdivision counts sum to `M.ncard`. -/
theorem sum_rowSubdivCount_eq_ncard {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    ∑ i : Fin a, rowSubdivCount a b M i = M.ncard := by
  classical
  let Mfin := (Set.toFinite M).toFinset
  have hMfin_coe : (Mfin : Set (Sym2 (Fin a ⊕ Fin b))) = M := Set.Finite.coe_toFinset _
  conv_rhs => rw [← hMfin_coe, Set.ncard_coe_finset]
  let f : (i : Fin a) → Fin b → Sym2 (Fin a ⊕ Fin b) := fun i j ↦ s(.inl i, .inr j)
  have heq : ((Finset.univ : Finset (Fin a)).sigma fun i ↦ rowEdges a b M i).image
      (fun p ↦ f p.1 p.2) = Mfin := by
    ext e; simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and, mem_rowEdges,
      Sigma.exists, Mfin, Set.Finite.mem_toFinset, f]; refine ⟨fun ⟨_, _, hij, h⟩ ↦ h ▸ hij, ?_⟩
    intro he; have heG := hM he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at heG; rcases u with i | j <;> rcases v with i' | j'
      exacts [(by simp at heG), ⟨i, j', he, rfl⟩,
        ⟨i', j, by simpa only [Sym2.eq_swap] using he, Sym2.eq_swap⟩, (by simp at heG)]
  have hinj : Set.InjOn (fun p : Σ _ : Fin a, Fin b ↦ f p.1 p.2)
      ((Finset.univ : Finset (Fin a)).sigma (fun i ↦ rowEdges a b M i) : Set _) := by
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hp
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, _⟩
    · cases Sum.inl.inj h1; cases Sum.inr.inj h2; rfl
    · exact False.elim (Sum.inl_ne_inr h1)
  rw [← heq, Finset.card_image_of_injOn hinj, Finset.card_sigma]; rfl
/-- The finset `S_q` of left-part original vertices in `(K_{a, b})_M`. -/
def leftVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) : Finset ((Fin a ⊕ Fin b) ⊕ M) :=
  Finset.univ.image fun i : Fin a ↦ .inl (.inl i)
/-- The finset `S_p` of right-part original vertices in `(K_{a, b})_M`. -/
def rightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) : Finset ((Fin a ⊕ Fin b) ⊕ M) :=
  Finset.univ.image fun j : Fin b ↦ .inl (.inr j)
/-- Membership characterization for `leftVerts`. -/
@[simp, grind =] theorem mem_leftVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {x : (Fin a ⊕ Fin b) ⊕ M} :
    x ∈ leftVerts a b M ↔ ∃ i : Fin a, x = .inl (.inl i) := by simp [leftVerts, eq_comm]
/-- Membership characterization for `rightVerts`. -/
@[simp, grind =] theorem mem_rightVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {x : (Fin a ⊕ Fin b) ⊕ M} :
    x ∈ rightVerts a b M ↔ ∃ j : Fin b, x = .inl (.inr j) := by simp [rightVerts, eq_comm]
/-- `leftVerts a b M` has cardinality `a`. -/
@[simp] theorem card_leftVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    (leftVerts a b M).card = a := by
  rw [leftVerts, Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)),
    Finset.card_univ, Fintype.card_fin]
/-- `rightVerts a b M` has cardinality `b`. -/
@[simp] theorem card_rightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    (rightVerts a b M).card = b := by
  rw [rightVerts, Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)),
    Finset.card_univ, Fintype.card_fin]
/-- `leftVerts` and `rightVerts` are disjoint. -/
theorem disjoint_leftVerts_rightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    Disjoint (leftVerts a b M) (rightVerts a b M) := by
  rw [Finset.disjoint_left]; rintro x hxL hxR
  obtain ⟨i, rfl⟩ := mem_leftVerts.mp hxL; obtain ⟨j, hj⟩ := mem_rightVerts.mp hxR
  exact Sum.inl_ne_inr (Sum.inl.inj hj)
/-- The finset `Q_free` of unsubdivided left vertices `q_i` (`c_i = 0`). -/
noncomputable def freeLeftVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    Finset ((Fin a ⊕ Fin b) ⊕ M) := by
  classical
  exact (Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 0).image fun i ↦ .inl (.inl i)
/-- The finset `P_free` of unsubdivided right vertices `p_j` (`∀ i, s(q_i, p_j) ∉ M`). -/
noncomputable def freeRightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    Finset ((Fin a ⊕ Fin b) ⊕ M) := by
  classical
  exact (Finset.univ.filter fun j : Fin b ↦ ∀ i : Fin a, s(.inl i, .inr j) ∉ M).image
    fun j ↦ .inl (.inr j)
/-- Membership characterization for `freeLeftVerts`. -/
@[simp, grind =] theorem mem_freeLeftVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {x : (Fin a ⊕ Fin b) ⊕ M} :
    x ∈ freeLeftVerts a b M ↔ ∃ i : Fin a, x = .inl (.inl i) ∧ rowSubdivCount a b M i = 0 := by
  classical
  simp only [freeLeftVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨i, hx.symm, hi⟩, fun ⟨i, hx, hj⟩ ↦ ⟨i, hj, hx.symm⟩⟩
/-- Membership characterization for `freeRightVerts`. -/
@[simp, grind =] theorem mem_freeRightVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {x : (Fin a ⊕ Fin b) ⊕ M} :
    x ∈ freeRightVerts a b M ↔
      ∃ j : Fin b, x = .inl (.inr j) ∧ ∀ i : Fin a, s(.inl i, .inr j) ∉ M := by
  classical
  simp only [freeRightVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hx.symm, hj⟩, fun ⟨j, hx, hj⟩ ↦ ⟨j, hj, hx.symm⟩⟩
/-- Every unsubdivided left vertex belongs to `leftVerts`. -/
theorem freeLeftVerts_subset_leftVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    freeLeftVerts a b M ⊆ leftVerts a b M := fun _ hx ↦ by
  obtain ⟨i, rfl, _⟩ := mem_freeLeftVerts.mp hx; exact mem_leftVerts.mpr ⟨i, rfl⟩
/-- Every unsubdivided right vertex belongs to `rightVerts`. -/
theorem freeRightVerts_subset_rightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    freeRightVerts a b M ⊆ rightVerts a b M := fun _ hx ↦ by
  obtain ⟨j, rfl, _⟩ := mem_freeRightVerts.mp hx; exact mem_rightVerts.mpr ⟨j, rfl⟩
/-- `freeLeftVerts a b M` has cardinality `nullRowCount a b M`. -/
@[simp] theorem card_freeLeftVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b))) :
    (freeLeftVerts a b M).card = nullRowCount a b M := by
  classical
  rw [freeLeftVerts, Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h))]
  rfl
/-- In any edge set `M ⊆ E(K_{a, b})`, `o + 2 * g ≤ M.ncard`. -/
theorem uniqueRowCount_add_two_mul_goodRowCount_le_ncard {a b : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))} (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    uniqueRowCount a b M + 2 * goodRowCount a b M ≤ M.ncard := by
  classical
  let s1 := Finset.univ.filter fun i : Fin a ↦ rowSubdivCount a b M i = 1
  let s2 := Finset.univ.filter fun i : Fin a ↦ 2 ≤ rowSubdivCount a b M i
  have hsum1 : s1.card = ∑ i ∈ s1, rowSubdivCount a b M i := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.symm
  have hsum2 : 2 * s2.card ≤ ∑ i ∈ s2, rowSubdivCount a b M i := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, mul_one]
    exact Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
  calc uniqueRowCount a b M + 2 * goodRowCount a b M = s1.card + 2 * s2.card := rfl
    _ ≤ ∑ i ∈ s1, rowSubdivCount a b M i + ∑ i ∈ s2, rowSubdivCount a b M i := by omega
    _ = ∑ i ∈ s1 ∪ s2, rowSubdivCount a b M i :=
        (Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)).symm
    _ ≤ ∑ i : Fin a, rowSubdivCount a b M i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = M.ncard := sum_rowSubdivCount_eq_ncard hM
/-- Row-partition bound `a + g ≤ e₁ + |M|`. -/
theorem add_goodRowCount_le_nullRowCount_add_ncard {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    a + goodRowCount a b M ≤ nullRowCount a b M + M.ncard := by
  have hpart := nullRowCount_add_uniqueRowCount_add_goodRowCount a b M
  have hineq := uniqueRowCount_add_two_mul_goodRowCount_le_ncard hM; omega
/-- Row-partition bound `g + a - |M| ≤ e₁`. -/
theorem goodRowCount_add_sub_ncard_le_nullRowCount {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    goodRowCount a b M + a - M.ncard ≤ nullRowCount a b M := by
  have h := add_goodRowCount_le_nullRowCount_add_ncard hM; omega
/-- Specialization at `|M| = a - 2` (`2 ≤ a`): `g + 2 ≤ e₁`. -/
theorem goodRowCount_add_two_le_nullRowCount_of_ncard_eq {a b : ℕ} (ha : 2 ≤ a)
    {M : Set (Sym2 (Fin a ⊕ Fin b))} (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
    (hcard : M.ncard = a - 2) : goodRowCount a b M + 2 ≤ nullRowCount a b M := by
  have h := add_goodRowCount_le_nullRowCount_add_ncard hM; omega
/-- Specialization at `|M| = a - 1` (`1 ≤ a`): `g + 1 ≤ e₁`. -/
theorem goodRowCount_add_one_le_nullRowCount_of_ncard_eq {a b : ℕ} (ha : 1 ≤ a)
    {M : Set (Sym2 (Fin a ⊕ Fin b))} (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet)
    (hcard : M.ncard = a - 1) : goodRowCount a b M + 1 ≤ nullRowCount a b M := by
  have h := add_goodRowCount_le_nullRowCount_add_ncard hM; omega
/-- Every `M`-subdivision of `K_{a, b}` with `a, b ≥ 1` and `M ⊆ E(K_{a, b})` is connected. -/
theorem connected_subdivideEdges_completeBipartiteGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {M : Set (Sym2 (Fin a ⊕ Fin b))} (hM : M ⊆ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Connected := by
  let _ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩; let _ : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  exact connected_completeBipartiteGraph.subdivideEdges hM
/-- Every edge of `K_{a, b}` has the form `s(.inl i, .inr j)`. -/
theorem eq_inl_inr_of_mem_completeBipartite_edgeSet {a b : ℕ} {s : Sym2 (Fin a ⊕ Fin b)}
    (hs : s ∈ (completeBipartiteGraph (Fin a) (Fin b)).edgeSet) :
    ∃ (i : Fin a) (j : Fin b), s = s(.inl i, .inr j) := by
  induction s using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at hs; rcases u with i | j <;> rcases v with i' | j'
    exacts [(by simp at hs), ⟨i, j', rfl⟩, ⟨i', j, Sym2.eq_swap⟩, (by simp at hs)]
/-- A null row (`rowSubdivCount a b M i = 0`) contains no subdivided edge `s(.inl i, .inr j)`. -/
theorem not_mem_row_of_rowSubdivCount_eq_zero {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {i : Fin a} (hi : rowSubdivCount a b M i = 0) (j : Fin b) : s(.inl i, .inr j) ∉ M :=
  fun hj ↦ by
    have hc := Finset.card_pos.mpr ⟨j, mem_rowEdges.mpr hj⟩
    rw [← rowSubdivCount_def, hi] at hc; omega
private lemma not_adj_inl_inr_of_not_mem_row {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {i : Fin a} (hi : ∀ j : Fin b, s(.inl i, .inr j) ∉ M) (e : M) :
    ¬ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj
      (.inl (.inl i)) (.inr e) := by
  rw [subdivideEdges_adj_inl_inr]; rintro ⟨heG, him⟩
  obtain ⟨i', j, heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet heG
  rw [heq, Sym2.mem_iff] at him
  exact him.elim (fun h ↦ by cases Sum.inl.inj h; exact hi j (heq ▸ e.2)) Sum.inl_ne_inr
private lemma not_adj_inr_inr_of_not_mem_col {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {j : Fin b} (hj : ∀ i : Fin a, s(.inl i, .inr j) ∉ M) (e : M) :
    ¬ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj
      (.inl (.inr j)) (.inr e) := by
  rw [subdivideEdges_adj_inl_inr]; rintro ⟨heG, hjm⟩
  obtain ⟨i, j', heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet heG
  rw [heq, Sym2.mem_iff] at hjm
  exact hjm.elim Sum.inr_ne_inl (fun h ↦ by cases Sum.inr.inj h; exact hj i (heq ▸ e.2))
/-- Any two distinct vertices of `Q_free` are false twins in `(K_{a, b})_M`. -/
theorem isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeLeftVerts {a b : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))} {x y : (Fin a ⊕ Fin b) ⊕ M} (hx : x ∈ freeLeftVerts a b M)
    (hy : y ∈ freeLeftVerts a b M) (hxy : x ≠ y) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).IsFalseTwin x y := by
  obtain ⟨i₁, rfl, hi₁⟩ := mem_freeLeftVerts.mp hx
  obtain ⟨i₂, rfl, hi₂⟩ := mem_freeLeftVerts.mp hy
  have h1 := not_mem_row_of_rowSubdivCount_eq_zero hi₁
  have h2 := not_mem_row_of_rowSubdivCount_eq_zero hi₂
  refine ⟨hxy, Set.ext fun w ↦ ?_⟩; rcases w with (i | j) | e
  · simp [mem_neighborSet]
  · simp [mem_neighborSet, h1 j, h2 j]
  · simp [mem_neighborSet, not_adj_inl_inr_of_not_mem_row h1 e,
      not_adj_inl_inr_of_not_mem_row h2 e]
/-- Any two distinct vertices of `P_free` are false twins in `(K_{a, b})_M`. -/
theorem isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeRightVerts {a b : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))} {x y : (Fin a ⊕ Fin b) ⊕ M}
    (hx : x ∈ freeRightVerts a b M) (hy : y ∈ freeRightVerts a b M) (hxy : x ≠ y) :
    ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).IsFalseTwin x y := by
  obtain ⟨j₁, rfl, hj₁⟩ := mem_freeRightVerts.mp hx
  obtain ⟨j₂, rfl, hj₂⟩ := mem_freeRightVerts.mp hy
  refine ⟨hxy, Set.ext fun w ↦ ?_⟩; rcases w with (i | j) | e
  · simp [mem_neighborSet, hj₁ i, hj₂ i, Sym2.eq_swap]
  · simp [mem_neighborSet]
  · simp [mem_neighborSet, not_adj_inr_inr_of_not_mem_col hj₁ e,
      not_adj_inr_inr_of_not_mem_col hj₂ e]
private lemma card_sdiff_le_one_of_isFalseTwin {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {W A : Finset V} (hW : G.IsMetricGenerator (W : Set V))
    (htw : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → x ≠ y → G.IsFalseTwin x y) :
    (A \ W).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
  rw [Finset.mem_sdiff] at hx hy
  obtain ⟨z, hzW, rfl | rfl⟩ := hW.inter_pair_nonempty_of_isTwin (Or.inl (htw hx.1 hy.1 hxy))
  exacts [hx.2 hzW, hy.2 hzW]
/-- A resolving finset `W` intersects any false-twin finset `A` in at least `A.card - 1`
vertices. -/
theorem card_sub_one_le_card_inter_of_isFalseTwin {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W A : Finset V} (hW : G.IsMetricGenerator (W : Set V))
    (htw : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → x ≠ y → G.IsFalseTwin x y) :
    A.card - 1 ≤ (W ∩ A).card := by
  have h1 := card_sdiff_le_one_of_isFalseTwin hW htw
  have hsub := Finset.card_inter_add_card_sdiff A W; rw [Finset.inter_comm] at hsub; omega
/-- Every resolving finset `W` of `(K_{a, b})_M` satisfies `e₁ - 1 ≤ (W ∩ S_q).card`. -/
theorem nullRowCount_sub_one_le_card_inter_leftVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {W : Finset ((Fin a ⊕ Fin b) ⊕ M)}
    (hW : ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).IsMetricGenerator
      (W : Set _)) :
    nullRowCount a b M - 1 ≤ (W ∩ leftVerts a b M).card := by
  classical
  have hfree : nullRowCount a b M - 1 ≤ (W ∩ freeLeftVerts a b M).card := by
    rw [← card_freeLeftVerts a b M]
    exact card_sub_one_le_card_inter_of_isFalseTwin hW fun _ _ hx hy hxy ↦
      isFalseTwin_subdivideEdges_completeBipartiteGraph_of_mem_freeLeftVerts hx hy hxy
  exact hfree.trans <| Finset.card_le_card <|
    Finset.inter_subset_inter_left (freeLeftVerts_subset_leftVerts a b M)
/-- The invisible set `S₁` of vertices `p_j ∈ S_p \ W` adjacent to no subdivision vertex in `W`. -/
noncomputable def invisibleRightVerts (a b : ℕ) (M : Set (Sym2 (Fin a ⊕ Fin b)))
    (W : Finset ((Fin a ⊕ Fin b) ⊕ M)) : Finset ((Fin a ⊕ Fin b) ⊕ M) := by
  classical
  exact (rightVerts a b M \ W).filter fun x ↦
    ∀ e : M, Sum.inr e ∈ W →
      ¬ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj (Sum.inr e) x
/-- Membership characterization for `invisibleRightVerts`. -/
@[simp, grind =] theorem mem_invisibleRightVerts {a b : ℕ} {M : Set (Sym2 (Fin a ⊕ Fin b))}
    {W : Finset ((Fin a ⊕ Fin b) ⊕ M)} {x : (Fin a ⊕ Fin b) ⊕ M} :
    x ∈ invisibleRightVerts a b M W ↔ x ∈ rightVerts a b M ∧ x ∉ W ∧
      ∀ e : M, Sum.inr e ∈ W →
        ¬ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj (.inr e) x := by
  classical
  simp [invisibleRightVerts, Finset.mem_sdiff, and_assoc]
private lemma card_excludedRight_le_one {a b : ℕ} (M : Set (Sym2 (Fin a ⊕ Fin b)))
    {w : (Fin a ⊕ Fin b) ⊕ M} (hw : w ∉ leftVerts a b M)
    [DecidablePred fun x ↦
      x = w ∨ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj w x] :
    ((rightVerts a b M).filter fun x ↦
      x = w ∨ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj w x).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
  simp only [Finset.mem_filter, mem_rightVerts] at hx hy
  obtain ⟨⟨j₁, rfl⟩, hx_cond⟩ := hx; obtain ⟨⟨j₂, rfl⟩, hy_cond⟩ := hy
  rcases w with (i | j₀) | e
  · exact False.elim (hw (mem_leftVerts.mpr ⟨i, rfl⟩))
  · rcases hx_cond with hx_eq | hx_adj <;> rcases hy_cond with hy_eq | hy_adj
    exacts [hx_eq.trans hy_eq.symm, (by simp at hy_adj), (by simp at hx_adj), (by simp at hx_adj)]
  · rcases hx_cond with hx_eq | hx_adj
    · exact False.elim (Sum.inr_ne_inl hx_eq.symm)
    · rcases hy_cond with hy_eq | hy_adj
      · exact False.elim (Sum.inr_ne_inl hy_eq.symm)
      · rw [subdivideEdges_adj_inr_inl] at hx_adj hy_adj
        obtain ⟨_, _, heq⟩ := eq_inl_inr_of_mem_completeBipartite_edgeSet hx_adj.1
        have hj₁ := hx_adj.2; have hj₂ := hy_adj.2; rw [heq, Sym2.mem_iff] at hj₁ hj₂
        rcases hj₁ with h1 | h1 <;> rcases hj₂ with h2 | h2
        exacts [(Sum.inr_ne_inl h1).elim, (Sum.inr_ne_inl h1).elim, (Sum.inr_ne_inl h2).elim,
          (by cases Sum.inr.inj h1; cases Sum.inr.inj h2; rfl)]
/-- Unconditional isolation-count inequality on `(K_{a, b})_M`:
`b + (W ∩ S_q).card ≤ S₁.card + W.card`. -/
theorem add_card_inter_leftVerts_le_card_invisibleRightVerts_add_card {a b : ℕ}
    (M : Set (Sym2 (Fin a ⊕ Fin b))) (W : Finset ((Fin a ⊕ Fin b) ⊕ M)) :
    b + (W ∩ leftVerts a b M).card ≤ (invisibleRightVerts a b M W).card + W.card := by
  classical
  let excl : (Fin a ⊕ Fin b) ⊕ M → Finset ((Fin a ⊕ Fin b) ⊕ M) := fun w ↦
    (rightVerts a b M).filter fun x ↦
      x = w ∨ ((completeBipartiteGraph (Fin a) (Fin b)).subdivideEdges M).Adj w x
  have hcover : rightVerts a b M ⊆
      invisibleRightVerts a b M W ∪ (W \ leftVerts a b M).biUnion excl := fun x hxR ↦ by
    by_cases hinv : x ∈ invisibleRightVerts a b M W
    · exact Finset.mem_union_left _ hinv
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      rw [mem_invisibleRightVerts] at hinv; push Not at hinv
      by_cases hxW : x ∈ W
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨hxW, fun hL ↦ Finset.disjoint_left.mp
          (disjoint_leftVerts_rightVerts a b M) hL hxR⟩, Finset.mem_filter.mpr ⟨hxR, Or.inl rfl⟩⟩
      · obtain ⟨e, heW, hadj⟩ := hinv hxR hxW
        exact ⟨.inr e, Finset.mem_sdiff.mpr ⟨heW, fun hL ↦ by
          obtain ⟨_, hi⟩ := mem_leftVerts.mp hL; exact Sum.inr_ne_inl hi⟩,
          Finset.mem_filter.mpr ⟨hxR, Or.inr hadj⟩⟩
  have hbi : ((W \ leftVerts a b M).biUnion excl).card ≤ (W \ leftVerts a b M).card :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun w hw ↦
      card_excludedRight_le_one M (Finset.mem_sdiff.mp hw).2).trans (by simp)
  have hcardR : (rightVerts a b M).card ≤
      (invisibleRightVerts a b M W).card + (W \ leftVerts a b M).card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _))
  rw [card_rightVerts] at hcardR
  have hpartW := Finset.card_inter_add_card_sdiff W (leftVerts a b M); omega
/-- Isolation-count inequality on `S₁` when `(W ∩ S_q).card = (e₁ - 1) + t`. -/
theorem add_card_inter_le_card_invisibleRightVerts_add_card {a b t : ℕ}
    {M : Set (Sym2 (Fin a ⊕ Fin b))} {W : Finset ((Fin a ⊕ Fin b) ⊕ M)}
    (ht : (W ∩ leftVerts a b M).card = (nullRowCount a b M - 1) + t) :
    b + (nullRowCount a b M - 1) + t ≤ (invisibleRightVerts a b M W).card + W.card := by
  have h := add_card_inter_leftVerts_le_card_invisibleRightVerts_add_card M W; omega

end BipartiteRowPartition

/-! ### 2. Subdivision Isomorphism, Vertices, and Row-Partition Counts on `Γ(ℤ/(pq)ℤ)` -/

section ZdgSubdivisionSetup

/-- Canonical graph isomorphism between the `M`-subdivision of `Γ(ℤ/(pq)ℤ)` and the
corresponding edge subdivision of `K_{p-1, q-1}`. -/
def zdgSubdivIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M ≃g
      (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).subdivideEdges
        (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) :=
  (zdgBipartiteIso hp hq hpq).subdivideEdges M
/-- Definitional expansion of `zdgSubdivIso`. -/
theorem zdgSubdivIso_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    zdgSubdivIso hp hq hpq M = (zdgBipartiteIso hp hq hpq).subdivideEdges M := by rfl
/-- The original vertex `q_{i+1} ∈ S_q` inside `(Γ(ℤ/(pq)ℤ)).subdivideEdges M`. -/
def mQVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M := .inl (qVert hp hq hpq i)
/-- The original vertex `p_{j+1} ∈ S_p` inside `(Γ(ℤ/(pq)ℤ)).subdivideEdges M`. -/
def mPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (j : Fin (q - 1)) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M := .inl (pVert hp hq hpq j)
/-- The inserted subdivision vertex `m_{i+1, j+1}` on `s(q_{i+1}, p_{j+1}) ∈ M`. -/
def mSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (i : Fin (p - 1)) (j : Fin (q - 1)) (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M) :
    Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M :=
  .inr ⟨s(qVert hp hq hpq i, pVert hp hq hpq j), hmem⟩
/-- Definitional expansion of `mQVert`. -/
theorem mQVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    mQVert hp hq hpq M i = .inl (qVert hp hq hpq i) := by rfl
/-- Definitional expansion of `mPVert`. -/
theorem mPVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (j : Fin (q - 1)) :
    mPVert hp hq hpq M j = .inl (pVert hp hq hpq j) := by rfl
/-- Definitional expansion of `mSubdivVert`. -/
theorem mSubdivVert_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (i : Fin (p - 1)) (j : Fin (q - 1)) (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M) :
    mSubdivVert hp hq hpq i j hmem = .inr ⟨s(qVert hp hq hpq i, pVert hp hq hpq j), hmem⟩ := by
  rfl
/-- `zdgSubdivIso` maps `mQVert i` to `.inl (.inl i)`. -/
@[simp] theorem zdgSubdivIso_mQVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    zdgSubdivIso hp hq hpq M (mQVert hp hq hpq M i) = .inl (.inl i) := by
  simp [zdgSubdivIso, mQVert]
/-- `zdgSubdivIso` maps `mPVert j` to `.inl (.inr j)`. -/
@[simp] theorem zdgSubdivIso_mPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (j : Fin (q - 1)) :
    zdgSubdivIso hp hq hpq M (mPVert hp hq hpq M j) = .inl (.inr j) := by
  simp [zdgSubdivIso, mPVert]
/-- `(zdgSubdivIso hp hq hpq M).symm` maps `.inl (.inl i)` to `mQVert i`. -/
@[simp] theorem zdgSubdivIso_symm_inl_inl {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    (zdgSubdivIso hp hq hpq M).symm (.inl (.inl i)) = mQVert hp hq hpq M i := by
  simp [zdgSubdivIso, mQVert]
/-- `(zdgSubdivIso hp hq hpq M).symm` maps `.inl (.inr j)` to `mPVert j`. -/
@[simp] theorem zdgSubdivIso_symm_inl_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (j : Fin (q - 1)) :
    (zdgSubdivIso hp hq hpq M).symm (.inl (.inr j)) = mPVert hp hq hpq M j := by
  simp [zdgSubdivIso, mPVert]
/-- `zdgSubdivIso` maps `mSubdivVert i j hmem` to `.inr ⟨s(.inl i, .inr j), _⟩`. -/
@[simp] theorem zdgSubdivIso_subdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (i : Fin (p - 1)) (j : Fin (q - 1))
    (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M) :
    zdgSubdivIso hp hq hpq M (mSubdivVert hp hq hpq i j hmem) =
      .inr ⟨s(.inl i, .inr j), ⟨s(qVert hp hq hpq i, pVert hp hq hpq j), hmem, by simp⟩⟩ := by
  simp [zdgSubdivIso, mSubdivVert]
/-- `mQVert` is injective on `Fin (p - 1)`. -/
@[simp] theorem mQVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    {i₁ i₂ : Fin (p - 1)} : mQVert hp hq hpq M i₁ = mQVert hp hq hpq M i₂ ↔ i₁ = i₂ := by
  simp [mQVert]
/-- `mPVert` is injective on `Fin (q - 1)`. -/
@[simp] theorem mPVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    {j₁ j₂ : Fin (q - 1)} : mPVert hp hq hpq M j₁ = mPVert hp hq hpq M j₂ ↔ j₁ = j₂ := by
  simp [mPVert]
/-- `mSubdivVert` is jointly injective in `(i, j)`. -/
@[simp] theorem mSubdivVert_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {i₁ i₂ : Fin (p - 1)} {j₁ j₂ : Fin (q - 1)}
    {h₁ : s(qVert hp hq hpq i₁, pVert hp hq hpq j₁) ∈ M}
    {h₂ : s(qVert hp hq hpq i₂, pVert hp hq hpq j₂) ∈ M} :
    mSubdivVert hp hq hpq i₁ j₁ h₁ = mSubdivVert hp hq hpq i₂ j₂ h₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
  rcases Sym2.eq_iff.mp (congrArg Subtype.val (Sum.inr.inj h)) with ⟨hq_eq, hp_eq⟩ | ⟨hqp, _⟩
  · exact ⟨(qVert_inj hp hq hpq).mp hq_eq, (pVert_inj hp hq hpq).mp hp_eq⟩
  · exact False.elim (qVert_ne_pVert hp hq hpq i₁ j₂ hqp)
/-- `mQVert` and `mPVert` are never equal. -/
@[simp] theorem mQVert_ne_mPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (i : Fin (p - 1)) (j : Fin (q - 1)) :
    mQVert hp hq hpq M i ≠ mPVert hp hq hpq M j := by simp [mQVert, mPVert]
/-- `mQVert` and `mSubdivVert` are never equal. -/
@[simp] theorem mQVert_ne_mSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (i k : Fin (p - 1)) (j : Fin (q - 1))
    (hmem : s(qVert hp hq hpq k, pVert hp hq hpq j) ∈ M) :
    mQVert hp hq hpq M i ≠ mSubdivVert hp hq hpq k j hmem := Sum.inl_ne_inr
/-- `mPVert` and `mSubdivVert` are never equal. -/
@[simp] theorem mPVert_ne_mSubdivVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (j : Fin (q - 1)) (i : Fin (p - 1)) (k : Fin (q - 1))
    (hmem : s(qVert hp hq hpq i, pVert hp hq hpq k) ∈ M) :
    mPVert hp hq hpq M j ≠ mSubdivVert hp hq hpq i k hmem := Sum.inl_ne_inr
/-- Mapping edges through `zdgBipartiteIso` preserves `Set.ncard`. -/
theorem ncard_sym2Map_zdgBipartiteIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (Sym2.map (zdgBipartiteIso hp hq hpq) '' M).ncard = M.ncard :=
  Set.ncard_image_of_injective M (Sym2.map.injective (zdgBipartiteIso hp hq hpq).injective)
/-- `zdgBipartiteIso` carries subsets of `E(Γ(ℤ/(pq)ℤ))` to subsets of `E(K_{p-1, q-1})`. -/
theorem sym2Map_zdgBipartiteIso_subset_edgeSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    Sym2.map (zdgBipartiteIso hp hq hpq) '' M ⊆
      (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).edgeSet := by
  rintro _ ⟨e, he, rfl⟩; exact (zdgBipartiteIso hp hq hpq).map_mem_edgeSet_iff.mpr (hM he)
/-- `zdgBipartiteIso` preserves matching sets between `Γ(ℤ/(pq)ℤ)` and `K_{p-1, q-1}`. -/
theorem isMatchingSet_sym2Map_zdgBipartiteIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (completeBipartiteGraph (Fin (p - 1)) (Fin (q - 1))).IsMatchingSet
        (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) ↔
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).IsMatchingSet M :=
  (zdgBipartiteIso hp hq hpq).isMatchingSet_image_iff M
/-- An edge `s(.inl i, .inr j)` lies in the mapped set `M'` iff `s(q_i, p_j) ∈ M`. -/
theorem mem_sym2Map_zdgBipartiteIso_inl_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (i : Fin (p - 1)) (j : Fin (q - 1)) :
    s(.inl i, .inr j) ∈ Sym2.map (zdgBipartiteIso hp hq hpq) '' M ↔
      s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M := by
  have heq : Sym2.map (zdgBipartiteIso hp hq hpq) s(qVert hp hq hpq i, pVert hp hq hpq j) =
      s(.inl i, .inr j) := by simp
  rw [← heq]; exact (Sym2.map.injective (zdgBipartiteIso hp hq hpq).injective).mem_set_image
/-- The image of `S_q` inside `(Γ(ℤ/(pq)ℤ)).subdivideEdges M`. -/
def mSq (p q : ℕ) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) := Sum.inl '' qSet p q
/-- The image of `S_p` inside `(Γ(ℤ/(pq)ℤ)).subdivideEdges M`. -/
def mSp (p q : ℕ) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) := Sum.inl '' pSet p q
/-- Definitional expansion of `mSq`. -/
theorem mSq_def (p q : ℕ) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    mSq p q M = Sum.inl '' qSet p q := by rfl
/-- Definitional expansion of `mSp`. -/
theorem mSp_def (p q : ℕ) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    mSp p q M = Sum.inl '' pSet p q := by rfl
/-- Every `mQVert` belongs to `mSq`. -/
@[simp] theorem mQVert_mem_mSq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    mQVert hp hq hpq M i ∈ mSq p q M :=
  Set.mem_image_of_mem _ (qVert_mem_qSet hp hq hpq i)
/-- Every `mPVert` belongs to `mSp`. -/
@[simp] theorem mPVert_mem_mSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (j : Fin (q - 1)) :
    mPVert hp hq hpq M j ∈ mSp p q M :=
  Set.mem_image_of_mem _ (pVert_mem_pSet hp hq hpq j)
/-- `mSq` coincides with `Set.range (mQVert hp hq hpq M)`. -/
theorem mSq_eq_range_mQVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    mSq p q M = Set.range (mQVert hp hq hpq M) := by
  rw [mSq_def, qSet_eq_range_qVert hp hq hpq, ← Set.range_comp]; rfl
/-- `mSp` coincides with `Set.range (mPVert hp hq hpq M)`. -/
theorem mSp_eq_range_mPVert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    mSp p q M = Set.range (mPVert hp hq hpq M) := by
  rw [mSp_def, pSet_eq_range_pVert hp hq hpq, ← Set.range_comp]; rfl
/-- `mSp` is finite for primes `p < q`. -/
theorem finite_mSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (mSp p q M).Finite := by rw [mSp_eq_range_mPVert hp hq hpq M]; exact Set.finite_range _
/-- `mSq` has cardinality `p - 1`. -/
theorem ncard_mSq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (mSq p q M).ncard = p - 1 := by
  rw [mSq_def, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_qSet hp hq hpq]
/-- `mSp` has cardinality `q - 1`. -/
theorem ncard_mSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    (mSp p q M).ncard = q - 1 := by
  rw [mSp_def, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_pSet hp hq hpq]
/-- `mSq` and `mSp` are disjoint when `p < q`. -/
theorem disjoint_mSq_mSp {p q : ℕ} (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    Disjoint (mSq p q M) (mSp p q M) := by
  rw [mSq_def, mSp_def, Set.disjoint_left]
  rintro _ ⟨_, hx, rfl⟩ ⟨_, hy, hyx⟩
  exact Set.disjoint_left.mp (disjoint_qSet_pSet hpq) hx (Sum.inl.inj hyx ▸ hy)
/-- `zdgSubdivIso` maps `mSq p q M` onto `leftVerts (p - 1) (q - 1) M'`. -/
@[simp] theorem image_mSq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    zdgSubdivIso hp hq hpq M '' mSq p q M =
      (leftVerts (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) : Set _) := by
  rw [mSq_eq_range_mQVert hp hq hpq M]
  ext x; simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, mem_leftVerts]; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, zdgSubdivIso_mQVert hp hq hpq M i⟩
  · rintro ⟨i, rfl⟩; exact ⟨mQVert hp hq hpq M i, ⟨i, rfl⟩, zdgSubdivIso_mQVert hp hq hpq M i⟩
/-- `zdgSubdivIso` maps `mSp p q M` onto `rightVerts (p - 1) (q - 1) M'`. -/
@[simp] theorem image_mSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    zdgSubdivIso hp hq hpq M '' mSp p q M =
      (rightVerts (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) : Set _) := by
  rw [mSp_eq_range_mPVert hp hq hpq M]
  ext x; simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, mem_rightVerts]; constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, zdgSubdivIso_mPVert hp hq hpq M j⟩
  · rintro ⟨j, rfl⟩; exact ⟨mPVert hp hq hpq M j, ⟨j, rfl⟩, zdgSubdivIso_mPVert hp hq hpq M j⟩
/-- The partition set `M_i = {m_{ij} : q_i p_j ∈ M}` of subdivision vertices incident to `q_i`. -/
def subdivPartM {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) :=
  {x | ∃ (j : Fin (q - 1)) (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M),
    x = mSubdivVert hp hq hpq i j hmem}
/-- Definitional expansion of `subdivPartM`. -/
theorem subdivPartM_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    subdivPartM hp hq hpq M i =
      {x | ∃ (j : Fin (q - 1)) (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M),
        x = mSubdivVert hp hq hpq i j hmem} := by rfl
/-- Membership characterization for `subdivPartM`. -/
@[simp, grind =] theorem mem_subdivPartM {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))} {i : Fin (p - 1)}
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M} :
    x ∈ subdivPartM hp hq hpq M i ↔
      ∃ (j : Fin (q - 1)) (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M),
        x = mSubdivVert hp hq hpq i j hmem := by rfl
/-- `mSubdivVert i j hmem` belongs to `subdivPartM hp hq hpq M i`. -/
theorem mSubdivVert_mem_subdivPartM {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (i : Fin (p - 1)) (j : Fin (q - 1))
    (hmem : s(qVert hp hq hpq i, pVert hp hq hpq j) ∈ M) :
    mSubdivVert hp hq hpq i j hmem ∈ subdivPartM hp hq hpq M i := ⟨j, hmem, rfl⟩
private lemma subdivPartM_eq_range_rowEdges {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    subdivPartM hp hq hpq M i =
      Set.range (fun j : rowEdges (p - 1) (q - 1)
          (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i ↦
        mSubdivVert hp hq hpq i j.1
          ((mem_sym2Map_zdgBipartiteIso_inl_inr hp hq hpq M i j.1).mp
            (mem_rowEdges.mp j.2))) := by
  ext x; simp only [mem_subdivPartM, Set.mem_range, Subtype.exists]; constructor
  · rintro ⟨j, hmem, rfl⟩
    exact ⟨j, mem_rowEdges.mpr ((mem_sym2Map_zdgBipartiteIso_inl_inr hp hq hpq M i j).mpr hmem),
      rfl⟩
  · rintro ⟨j, _, rfl⟩; exact ⟨j, _, rfl⟩
/-- Every partition set `subdivPartM hp hq hpq M i` is finite. -/
theorem finite_subdivPartM {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    (subdivPartM hp hq hpq M i).Finite := by
  rw [subdivPartM_eq_range_rowEdges]; exact Set.finite_range _
/-- The partition count `c_i = |M_i|` for `i : Fin (p - 1)`. -/
noncomputable def subdivPartCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) : ℕ :=
  (subdivPartM hp hq hpq M i).ncard
/-- Definitional expansion of `subdivPartCount`. -/
theorem subdivPartCount_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    subdivPartCount hp hq hpq M i = (subdivPartM hp hq hpq M i).ncard := by rfl
/-- `subdivPartCount` coincides with `rowSubdivCount` under `zdgBipartiteIso`. -/
@[simp] theorem subdivPartCount_eq_rowSubdivCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (i : Fin (p - 1)) :
    subdivPartCount hp hq hpq M i =
      rowSubdivCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i := by
  rw [subdivPartCount_def, subdivPartM_eq_range_rowEdges]
  have hinj : Function.Injective (fun j : rowEdges (p - 1) (q - 1)
      (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i ↦
      mSubdivVert hp hq hpq i j.1
        ((mem_sym2Map_zdgBipartiteIso_inl_inr hp hq hpq M i j.1).mp (mem_rowEdges.mp j.2))) :=
    fun j₁ j₂ h ↦ Subtype.ext ((mSubdivVert_inj hp hq hpq).mp h).2
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
    rowSubdivCount_def]
/-- Predicate asserting that `M_i` is a null partition (`c_i = 0`). -/
def IsNullPartition {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) : Prop :=
  subdivPartCount hp hq hpq M i = 0
/-- Predicate asserting that `M_i` is a unique partition (`c_i = 1`). -/
def IsUniquePartition {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) : Prop :=
  subdivPartCount hp hq hpq M i = 1
/-- Predicate asserting that `M_i` is a good partition (`2 ≤ c_i`). -/
def IsGoodPartition {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) : Prop :=
  2 ≤ subdivPartCount hp hq hpq M i
/-- Definitional expansion of `IsNullPartition`. -/
theorem isNullPartition_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    IsNullPartition hp hq hpq M i ↔ subdivPartCount hp hq hpq M i = 0 := by rfl
/-- Definitional expansion of `IsUniquePartition`. -/
theorem isUniquePartition_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    IsUniquePartition hp hq hpq M i ↔ subdivPartCount hp hq hpq M i = 1 := by rfl
/-- Definitional expansion of `IsGoodPartition`. -/
theorem isGoodPartition_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    IsGoodPartition hp hq hpq M i ↔ 2 ≤ subdivPartCount hp hq hpq M i := by rfl
/-- `IsNullPartition` in terms of `rowSubdivCount`. -/
@[simp, grind =] theorem isNullPartition_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    IsNullPartition hp hq hpq M i ↔
      rowSubdivCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i = 0 := by
  simp [isNullPartition_def]
/-- `IsUniquePartition` in terms of `rowSubdivCount`. -/
@[simp, grind =] theorem isUniquePartition_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (i : Fin (p - 1)) :
    IsUniquePartition hp hq hpq M i ↔
      rowSubdivCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i = 1 := by
  simp [isUniquePartition_def]
/-- `IsGoodPartition` in terms of `rowSubdivCount`. -/
@[simp, grind =] theorem isGoodPartition_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) (i : Fin (p - 1)) :
    IsGoodPartition hp hq hpq M i ↔
      2 ≤ rowSubdivCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) i := by
  simp [isGoodPartition_def]
/-- The number `e₁` of null partitions (`c_i = 0`). -/
noncomputable def nullCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (p - 1) ↦ IsNullPartition hp hq hpq M i).card
/-- The number `o` of unique partitions (`c_i = 1`). -/
noncomputable def uniqueCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (p - 1) ↦ IsUniquePartition hp hq hpq M i).card
/-- The number `g` of good partitions (`2 ≤ c_i`). -/
noncomputable def goodCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (p - 1) ↦ IsGoodPartition hp hq hpq M i).card
/-- Definitional expansion of `nullCount`. -/
theorem nullCount_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    [DecidablePred fun i : Fin (p - 1) ↦ IsNullPartition hp hq hpq M i] :
    nullCount hp hq hpq M =
      (Finset.univ.filter fun i : Fin (p - 1) ↦ IsNullPartition hp hq hpq M i).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- Definitional expansion of `uniqueCount`. -/
theorem uniqueCount_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    [DecidablePred fun i : Fin (p - 1) ↦ IsUniquePartition hp hq hpq M i] :
    uniqueCount hp hq hpq M =
      (Finset.univ.filter fun i : Fin (p - 1) ↦ IsUniquePartition hp hq hpq M i).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- Definitional expansion of `goodCount`. -/
theorem goodCount_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    [DecidablePred fun i : Fin (p - 1) ↦ IsGoodPartition hp hq hpq M i] :
    goodCount hp hq hpq M =
      (Finset.univ.filter fun i : Fin (p - 1) ↦ IsGoodPartition hp hq hpq M i).card := by
  classical
  exact congrArg Finset.card (by ext i; simp)
/-- `nullCount` equals `nullRowCount` under `zdgBipartiteIso`. -/
@[simp] theorem nullCount_eq_nullRowCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    nullCount hp hq hpq M =
      nullRowCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) := by
  classical
  rw [nullCount_def, nullRowCount_def]; exact congrArg Finset.card (by ext i; simp)
/-- `uniqueCount` equals `uniqueRowCount` under `zdgBipartiteIso`. -/
@[simp] theorem uniqueCount_eq_uniqueRowCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    uniqueCount hp hq hpq M =
      uniqueRowCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) := by
  classical
  rw [uniqueCount_def, uniqueRowCount_def]; exact congrArg Finset.card (by ext i; simp)
/-- `goodCount` equals `goodRowCount` under `zdgBipartiteIso`. -/
@[simp] theorem goodCount_eq_goodRowCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    goodCount hp hq hpq M =
      goodRowCount (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M) := by
  classical
  rw [goodCount_def, goodRowCount_def]; exact congrArg Finset.card (by ext i; simp)
/-- The null, unique, and good partition counts sum to `p - 1`: `e₁ + o + g = p - 1`. -/
theorem nullCount_add_uniqueCount_add_goodCount {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))) :
    nullCount hp hq hpq M + uniqueCount hp hq hpq M + goodCount hp hq hpq M = p - 1 := by
  simp [nullRowCount_add_uniqueRowCount_add_goodRowCount]
/-- When `M ⊆ E(Γ(ℤ/(pq)ℤ))`, the partition counts `c_i` sum to `M.ncard`. -/
theorem sum_subdivPartCount_eq_ncard {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    ∑ i : Fin (p - 1), subdivPartCount hp hq hpq M i = M.ncard := by
  simp only [subdivPartCount_eq_rowSubdivCount]
  rw [sum_rowSubdivCount_eq_ncard (sym2Map_zdgBipartiteIso_subset_edgeSet hp hq hpq hM),
    ncard_sym2Map_zdgBipartiteIso]
/-- Every edge subdivision `(Γ(ℤ/(pq)ℤ)).subdivideEdges M` with `M ⊆ E(Γ(ℤ/(pq)ℤ))` is
connected for distinct primes `p < q`. -/
theorem connected_subdivideEdges_zdg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    (hM : M ⊆ (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).edgeSet) :
    ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Connected :=
  (connected_zdg hp hq hpq).subdivideEdges hM
/-- The invisible set `S₁` of `S_p`-vertices outside `W_m` adjacent to no subdivision landmark
in `W_m`, mapped from `invisibleRightVerts`. -/
noncomputable def zdgInvisibleSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)) :
    Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M) := by
  classical
  exact (zdgSubdivIso hp hq hpq M).symm ''
    (invisibleRightVerts (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M)
      ((Set.toFinite (zdgSubdivIso hp hq hpq M '' W_m)).toFinset) : Set _)
/-- Cardinality of `zdgInvisibleSet` via `invisibleRightVerts`. -/
theorem ncard_zdgInvisibleSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)) :
    (zdgInvisibleSet hp hq hpq M W_m).ncard =
      (invisibleRightVerts (p - 1) (q - 1) (Sym2.map (zdgBipartiteIso hp hq hpq) '' M)
        ((Set.toFinite (zdgSubdivIso hp hq hpq M '' W_m)).toFinset)).card := by
  classical
  dsimp [zdgInvisibleSet]
  rw [Set.ncard_image_of_injective _ (zdgSubdivIso hp hq hpq M).symm.injective,
    Set.ncard_coe_finset]
/-- Explicit set comprehension for `zdgInvisibleSet`. -/
theorem zdgInvisibleSet_def {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)) :
    zdgInvisibleSet hp hq hpq M W_m =
      {x ∈ mSp p q M \ W_m |
        ∀ e : M, Sum.inr e ∈ W_m →
          ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj
              (.inr e) x} := by
  classical
  let φ := zdgSubdivIso hp hq hpq M
  let M' := Sym2.map (zdgBipartiteIso hp hq hpq) '' M
  let W' : Finset _ := (Set.toFinite (φ '' W_m)).toFinset
  have hW'_coe : (W' : Set _) = φ '' W_m := Set.Finite.coe_toFinset _
  ext x
  have him : x ∈ φ.symm '' (invisibleRightVerts (p - 1) (q - 1) M' W' : Set _) ↔
      φ x ∈ invisibleRightVerts (p - 1) (q - 1) M' W' :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, φ.apply_symm_apply]; exact hy,
     fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩⟩
  change x ∈ φ.symm '' (invisibleRightVerts (p - 1) (q - 1) M' W' : Set _) ↔ _
  rw [him, mem_invisibleRightVerts, Set.mem_sep_iff, Set.mem_sdiff, and_assoc]
  have hxR : φ x ∈ rightVerts (p - 1) (q - 1) M' ↔ x ∈ mSp p q M := by
    rw [← Finset.mem_coe, ← image_mSp hp hq hpq M, φ.injective.mem_set_image]
  have hxW : φ x ∈ W' ↔ x ∈ W_m := by
    rw [← Finset.mem_coe, hW'_coe, φ.injective.mem_set_image]
  rw [hxR, hxW]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h e heW hadj ↦ ?_, fun h e' he'W ↦ ?_⟩
  · exact h ⟨Sym2.map (zdgBipartiteIso hp hq hpq) e.1, ⟨e.1, e.2, rfl⟩⟩
      (by rw [← Finset.mem_coe, hW'_coe]; exact ⟨.inr e, heW, rfl⟩) (φ.map_adj_iff.mpr hadj)
  · intro hadj'; rw [← Finset.mem_coe, hW'_coe] at he'W
    obtain ⟨w | e, hwW, hweq⟩ := he'W
    exacts [Sum.inl_ne_inr hweq, h e hwW (φ.map_adj_iff.mp (hweq.symm ▸ hadj'))]
/-- Membership characterization for `zdgInvisibleSet`. -/
@[simp, grind =] theorem mem_zdgInvisibleSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M} :
    x ∈ zdgInvisibleSet hp hq hpq M W_m ↔ x ∈ mSp p q M ∧ x ∉ W_m ∧
      ∀ e : M, Sum.inr e ∈ W_m →
        ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj (.inr e) x := by
  rw [zdgInvisibleSet_def, Set.mem_sep_iff, Set.mem_sdiff, and_assoc]
/-- `zdgInvisibleSet` is a subset of `mSp`. -/
theorem zdgInvisibleSet_subset_mSp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)) :
    zdgInvisibleSet hp hq hpq M W_m ⊆ mSp p q M :=
  fun _ hx ↦ ((mem_zdgInvisibleSet hp hq hpq).mp hx).1
/-- `zdgInvisibleSet` is disjoint from `W_m`. -/
theorem disjoint_zdgInvisibleSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q)))))
    (W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)) :
    Disjoint (zdgInvisibleSet hp hq hpq M W_m) W_m :=
  Set.disjoint_left.mpr fun _ hx ↦ ((mem_zdgInvisibleSet hp hq hpq).mp hx).2.1
/-- No vertex of `zdgInvisibleSet` is adjacent to a subdivision landmark `.inr e ∈ W_m`. -/
theorem not_adj_of_mem_zdgInvisibleSet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {M : Set (Sym2 (Ring.nonZeroZeroDivisors (ZMod (p * q))))}
    {W_m : Set (Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M)}
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q)) ⊕ M}
    (hx : x ∈ zdgInvisibleSet hp hq hpq M W_m) :
    ∀ e : M, Sum.inr e ∈ W_m →
      ¬ ((SimpleGraph.zeroDivisorGraph (ZMod (p * q))).subdivideEdges M).Adj (.inr e) x :=
  ((mem_zdgInvisibleSet hp hq hpq).mp hx).2.2

end ZdgSubdivisionSetup

end Papers.arxiv_2609_09896
