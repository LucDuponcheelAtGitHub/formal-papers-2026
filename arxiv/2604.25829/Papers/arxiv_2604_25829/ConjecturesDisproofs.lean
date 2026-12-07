module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import Papers.arxiv_2604_25829.Triangulations
public import Papers.arxiv_2604_25829.BarK2Cycle
public import Mathlib.Data.Rat.Cast.Order

import Papers.arxiv_2604_25829.ConjecturesC52
import Papers.arxiv_2604_25829.EdgeAmalgam
import Papers.arxiv_2604_25829.SuffConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 1 and Section 5 Refutations: $3n - 6$ Converse and $C_{5,2}^{\mathrm{ind}}$ Conjectures

Formalizes under strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)
the refutations of both false prose conjectures from `arXiv:2604.25829`
(Section 1 `main.tex:257` and Section 5 `main.tex:1245`) and joint non-vacuity witnesses:

1. **`Papers.arxiv_2604_25829.InducedPlanarTuranThreeMulSubSixConjecture`**: $K_3 \sqcup K_1$
   (`k3UnionK1Graph`) is $K_4$-free, chordal, claw-free, and $2K_3$-free, yet $K_2 + P_{n-2}$
   avoids induced $K_3 \sqcup K_1$, so `inducedPlanarExtremalNumber n k3UnionK1Graph = 3 * n - 6`
   for `3 ≤ n`.
2. **`Papers.arxiv_2604_25829.TriangulatedPentagonPlanarTuranConjecture`**: the conjectured bound
   fails at `n = 5` ($K_5 - e$, `9` edges), `n = 6` (octahedron $\overline{K}_2 + C_4$, `12` edges),
   and `n = 8` (two copies of $K_5 - e$ glued along a degree-`4` edge, `twoK5SubEdgeGraph`,
   `17` edges).

## Main declarations

* `k3UnionK1Graph`, `k3UnionK1Graph_isChordal`, `k3UnionK1Graph_isClawFree`,
  `not_k4_contained_k3UnionK1Graph`, `not_twoTriangles_ind_k3UnionK1Graph`,
  `isInducedSubgraphFree_k3UnionK1Graph_joinK2Path`, `inducedPlanarExtremalNumber_k3UnionK1Graph`.
* `not_inducedPlanarTuranThreeMulSubSixConjecture`, `not_threeMulSubSixConjecture_converse`,
  `exists_nonvacuous_threeMulSubSix_forward`.
* `isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_three`,
  `not_triangulatedPentagon_bound_five`,
  `isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_four`,
  `not_triangulatedPentagon_bound_six`, `twoK5SubEdgeGraph`,
  `twoK5SubEdgeGraph_ncard_edgeSet`, `isTopologicallyPlanar_twoK5SubEdgeGraph`,
  `isInducedSubgraphFree_triangulatedPentagon_twoK5SubEdgeGraph`,
  `not_triangulatedPentagon_bound_eight`.
* `not_triangulatedPentagonPlanarTuranConjecture`, `not_triangulatedPentagonConjecture_rat`,
  `not_triangulatedPentagonConjecture_real`, `exists_nonvacuous_triangulatedPentagon_construction`.

## Formalization notes

Both conjectures discussed in prose in `main.tex:257, 1245` are irreparably false; this module
provides standard-Lean-axiom counterexamples and direct negations while `ConjecturesC52.lean`
retains the sound $\Theta_k$ ($k \ge 5$) and $68k + 36$ lower-bound results.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Refutation of the $3n - 6$ Converse Conjecture (`main.tex:257, 1245`) -/

section ThreeMulSubSixRefutation

/-- The $4$-vertex graph $K_3 \sqcup K_1$ on `Fin 4`, with triangle `{0, 1, 2}` and isolated
vertex `3`. -/
@[expose] def k3UnionK1Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelK3UnionK1GraphAdj : DecidableRel k3UnionK1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u ≠ 3 ∧ v ≠ 3))

@[simp]
theorem k3UnionK1Graph_adj (u v : Fin 4) :
    k3UnionK1Graph.Adj u v ↔ u ≠ v ∧ u ≠ 3 ∧ v ≠ 3 := Iff.rfl

/-- $K_3 \sqcup K_1$ is chordal: any embedded cycle `cycleGraph k` (`4 ≤ k`) cannot hit the
isolated vertex `3`, forcing `k ≤ 3`. -/
theorem k3UnionK1Graph_isChordal : k3UnionK1Graph.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro k hk
  refine ⟨fun f ↦ ?_⟩
  have : NeZero k := ⟨by omega⟩
  have h1val : (1 : Fin k).val = 1 := by
    change 1 % k = 1; exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ i : Fin k, (cycleGraph k).Adj i (i + 1) := fun i ↦ by
    rw [cycleGraph_adj']; right; rw [add_sub_cancel_left]; exact h1val
  have hne3 : ∀ i : Fin k, f i ≠ 3 := fun i hi ↦ by
    have h := f.map_rel_iff.mpr (hadj_succ i)
    rw [hi, k3UnionK1Graph_adj] at h; exact h.2.1 rfl
  let g : Fin k → Fin 3 := fun i ↦
    ⟨(f i).val, by have := (f i).isLt; have := Fin.val_ne_of_ne (hne3 i); omega⟩
  have hle := Fintype.card_le_of_injective g fun i j hij ↦ by
    have hv : (g i).val = (g j).val := congrArg Fin.val hij
    exact f.injective (Fin.ext hv)
  simp only [Fintype.card_fin] at hle; omega

/-- $K_3 \sqcup K_1$ is claw-free: every vertex neighborhood is a clique. -/
theorem k3UnionK1Graph_isClawFree : k3UnionK1Graph.IsClawFree := by
  intro v t ht hnt
  have hcard : 1 < t.card := by rw [hnt.2]; decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hva : k3UnionK1Graph.Adj v a := ht (Finset.mem_coe.mpr ha)
  have hvb : k3UnionK1Graph.Adj v b := ht (Finset.mem_coe.mpr hb)
  exact hnt.1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    ((k3UnionK1Graph_adj a b).mpr
      ⟨hab, ((k3UnionK1Graph_adj v a).mp hva).2.2, ((k3UnionK1Graph_adj v b).mp hvb).2.2⟩)

/-- $K_3 \sqcup K_1$ does not contain $K_4$ as a subgraph. -/
theorem not_k4_contained_k3UnionK1Graph : ¬ (⊤ : SimpleGraph (Fin 4)) ⊑ k3UnionK1Graph := by
  rintro ⟨f⟩
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp f.injective 3
  obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
    by_cases h0 : i = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  have hadj : k3UnionK1Graph.Adj (f i) (f j) := f.toHom.map_adj (by simp [hij])
  change f i = 3 at hi
  rw [hi, k3UnionK1Graph_adj] at hadj; exact hadj.2.1 rfl

/-- $K_3 \sqcup K_1$ does not contain an induced $2K_3$ (`6 > 4` vertices). -/
theorem not_twoTriangles_ind_k3UnionK1Graph : ¬ twoTrianglesGraph ⊴ k3UnionK1Graph := by
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega

/-- For every `m : ℕ`, the planar triangulation $K_2 + P_m$ (`joinK2Path m`) is induced
$(K_3 \sqcup K_1)$-free. -/
theorem isInducedSubgraphFree_k3UnionK1Graph_joinK2Path (m : ℕ) :
    (joinK2Path m).IsInducedSubgraphFree k3UnionK1Graph := by
  rintro ⟨f⟩
  have hinr : ∀ i : Fin 4, i ≠ 3 → ∃ x : Fin m, f i = .inr x := by
    intro i hi
    cases hfi : f i with
    | inl a =>
      exfalso
      cases hf3 : f 3 with
      | inl b =>
        have hab : a ≠ b := fun h ↦ hi (f.injective (by rw [hfi, hf3, h]))
        have hbad := (f.map_rel_iff (a := i) (b := 3)).mp
          (by rw [hfi, hf3]; exact joinK2Path_adj_inl.mpr hab)
        exact ((k3UnionK1Graph_adj i 3).mp hbad).2.2 rfl
      | inr x =>
        have hbad := (f.map_rel_iff (a := i) (b := 3)).mp
          (by rw [hfi, hf3]; exact joinK2Path_adj_inl_inr a x)
        exact ((k3UnionK1Graph_adj i 3).mp hbad).2.2 rfl
    | inr x => exact ⟨x, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hinr 0 (by decide)
  obtain ⟨x₁, hx₁⟩ := hinr 1 (by decide)
  obtain ⟨x₂, hx₂⟩ := hinr 2 (by decide)
  have h01 : (pathGraph m).Adj x₀ x₁ := by
    have h := f.map_rel_iff.mpr (by decide : k3UnionK1Graph.Adj 0 1)
    rwa [hx₀, hx₁, joinK2Path_adj_inr] at h
  have h02 : (pathGraph m).Adj x₀ x₂ := by
    have h := f.map_rel_iff.mpr (by decide : k3UnionK1Graph.Adj 0 2)
    rwa [hx₀, hx₂, joinK2Path_adj_inr] at h
  have h12 : (pathGraph m).Adj x₁ x₂ := by
    have h := f.map_rel_iff.mpr (by decide : k3UnionK1Graph.Adj 1 2)
    rwa [hx₁, hx₂, joinK2Path_adj_inr] at h
  rw [pathGraph_adj] at h01 h02 h12; omega

/-- For every `3 ≤ n`, $\mathrm{ex}_{\mathcal{P}}(n, (K_3 \sqcup K_1)^{\mathrm{ind}}) = 3n - 6$.
-/
theorem inducedPlanarExtremalNumber_k3UnionK1Graph {n : ℕ} (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n k3UnionK1Graph = 3 * n - 6 := by
  refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn k3UnionK1Graph) ?_
  refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
    (by simp; omega) (isTopologicallyPlanar_joinK2Path (n - 2))
    (isInducedSubgraphFree_k3UnionK1Graph_joinK2Path (n - 2)) ?_
  have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
  have hn2 : n - 2 + 2 = n := by omega
  rw [hn2] at h; exact h.ge

/-- Direct refutation of the converse direction of
`InducedPlanarTuranThreeMulSubSixConjecture` (`main.tex:257`), witnessed by
`k3UnionK1Graph`. -/
theorem not_threeMulSubSixConjecture_converse :
    ¬ (∀ (m : ℕ) (F : SimpleGraph (Fin m)),
      (∀ n : ℕ, 6 ≤ n → inducedPlanarExtremalNumber n F = 3 * n - 6) →
        ((⊤ : SimpleGraph (Fin 4)) ⊑ F ∨ ¬ F.IsChordal ∨ ¬ F.IsClawFree ∨
          ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ⊴ F)) := by
  intro h
  rcases h 4 k3UnionK1Graph (fun _ hn ↦ inducedPlanarExtremalNumber_k3UnionK1Graph (by omega)) with
    hK4 | hnch | hncf | h2k3
  · exact not_k4_contained_k3UnionK1Graph hK4
  · exact hnch k3UnionK1Graph_isChordal
  · exact hncf k3UnionK1Graph_isClawFree
  · exact not_twoTriangles_ind_k3UnionK1Graph h2k3

/-- Refutation of `InducedPlanarTuranThreeMulSubSixConjecture` (`main.tex:257`). -/
theorem not_inducedPlanarTuranThreeMulSubSixConjecture :
    ¬ InducedPlanarTuranThreeMulSubSixConjecture := by
  intro h
  rw [inducedPlanarTuranThreeMulSubSixConjecture_iff] at h
  exact not_threeMulSubSixConjecture_converse fun m F hF ↦ (h m F).mp hF

/-- Joint non-vacuity witness for `InducedPlanarTuranThreeMulSubSixConjecture`:
$K_4$ (`Nontrivial`) satisfies the forward hypothesis and attains `3 * n - 6` for `6 ≤ n`,
whereas `k3UnionK1Graph` (`Nontrivial`) also attains `3 * n - 6` for `6 ≤ n` while violating all
four sufficient conditions. -/
theorem exists_nonvacuous_threeMulSubSix_forward :
    ∃ (m₁ : ℕ) (F₁ : SimpleGraph (Fin m₁)) (m₂ : ℕ) (F₂ : SimpleGraph (Fin m₂)),
      Nontrivial (Fin m₁) ∧ Nontrivial (Fin m₂) ∧
      ((⊤ : SimpleGraph (Fin 4)) ⊑ F₁ ∨ ¬ F₁.IsChordal ∨ ¬ F₁.IsClawFree ∨
        twoTrianglesGraph ⊴ F₁) ∧
      (∀ n : ℕ, 6 ≤ n → inducedPlanarExtremalNumber n F₁ = 3 * n - 6) ∧
      (∀ n : ℕ, 6 ≤ n → inducedPlanarExtremalNumber n F₂ = 3 * n - 6) ∧
      ¬ ((⊤ : SimpleGraph (Fin 4)) ⊑ F₂ ∨ ¬ F₂.IsChordal ∨ ¬ F₂.IsClawFree ∨
        twoTrianglesGraph ⊴ F₂) := by
  refine ⟨4, (⊤ : SimpleGraph (Fin 4)), 4, k3UnionK1Graph, inferInstance, inferInstance,
    Or.inl ⟨(Iso.refl : (⊤ : SimpleGraph (Fin 4)) ≃g ⊤).toCopy⟩,
    fun _ hn ↦ (inducedPlanarExtremalNumber_eq_three_mul_sub_six hn).2.2.1,
    fun _ hn ↦ inducedPlanarExtremalNumber_k3UnionK1Graph (by omega), ?_⟩
  rintro (hK4 | hnch | hncf | h2k3)
  · exact not_k4_contained_k3UnionK1Graph hK4
  · exact hnch k3UnionK1Graph_isChordal
  · exact hncf k3UnionK1Graph_isClawFree
  · exact not_twoTriangles_ind_k3UnionK1Graph h2k3

end ThreeMulSubSixRefutation

/-! ### 2. Refutation of the $C_{5,2}^{\mathrm{ind}}$ Conjecture (`main.tex:1245`) -/

section TriangulatedPentagonRefutation

/-- `joinBarK2Cycle 3` ($K_5 - e$, `9` edges) is $C_{5,2}^{\mathrm{ind}}$-free (`7` edges). -/
theorem isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_three :
    (joinBarK2Cycle 3).IsInducedSubgraphFree triangulatedPentagonGraph := by
  rintro ⟨f⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
  let iso : triangulatedPentagonGraph ≃g joinBarK2Cycle 3 :=
    ⟨Equiv.ofBijective f hbij, f.map_rel_iff⟩
  have hcard : triangulatedPentagonGraph.edgeSet.ncard = (joinBarK2Cycle 3).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr iso.mapEdgeSet
  rw [triangulatedPentagonGraph_ncard_edgeSet, joinBarK2Cycle_ncard_edgeSet le_rfl] at hcard; omega

/-- Counterexample at `n = 5` to `TriangulatedPentagonPlanarTuranConjecture`:
`48 * (5 - 2) = 144 < 153 ≤ 17 * ex_P(5, C_{5,2}^{ind})`. -/
theorem not_triangulatedPentagon_bound_five :
    48 * (5 - 2) < 17 * inducedPlanarExtremalNumber 5 triangulatedPentagonGraph := by
  have hle : 9 ≤ inducedPlanarExtremalNumber 5 triangulatedPentagonGraph :=
    le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin 3) (by simp)
      (isTopologicallyPlanar_joinBarK2Cycle le_rfl)
      isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_three
      (joinBarK2Cycle_ncard_edgeSet le_rfl).ge
  omega

/-- `joinBarK2Cycle 4` (the `4`-regular octahedron, `12` edges) is
$C_{5,2}^{\mathrm{ind}}$-free: every `5`-vertex induced subgraph has `8` edges (`16` directed
adjacencies) rather than `7` (`14` directed adjacencies). -/
theorem isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_four :
    (joinBarK2Cycle 4).IsInducedSubgraphFree triangulatedPentagonGraph := by
  classical
  rintro ⟨f⟩
  have hne : (Finset.univ \ Finset.univ.image f).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ f.injective]; simp
  obtain ⟨w, hw⟩ := hne
  have hw_not : w ∉ Finset.univ.image f := (Finset.mem_sdiff.mp hw).2
  have himg_eq : Finset.univ.image f = Finset.univ.erase w := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxw ↦ hw_not (hxw ▸ hx), Finset.mem_univ x⟩) ?_
    rw [Finset.card_image_of_injective _ f.injective,
      Finset.card_erase_of_mem (Finset.mem_univ w)]; simp
  have hcard_c52 : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
      triangulatedPentagonGraph.Adj p.1 p.2).card = 14 := by decide
  have hcard_oct : (Finset.univ.filter fun p : (Fin 2 ⊕ Fin 4) × (Fin 2 ⊕ Fin 4) ↦
      p.1 ≠ w ∧ p.2 ≠ w ∧ (joinBarK2Cycle 4).Adj p.1 p.2).card = 16 := by
    rcases w with a | k
    · fin_cases a <;> decide
    · fin_cases k <;> decide
  have hbij : (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
      triangulatedPentagonGraph.Adj p.1 p.2).card =
      (Finset.univ.filter fun p : (Fin 2 ⊕ Fin 4) × (Fin 2 ⊕ Fin 4) ↦
        p.1 ≠ w ∧ p.2 ≠ w ∧ (joinBarK2Cycle 4).Adj p.1 p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _,
        fun h1 ↦ hw_not (h1 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)),
        fun h2 ↦ hw_not (h2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)),
        f.map_rel_iff.mpr hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
    · rintro ⟨x, y⟩ hxy
      rw [Finset.mem_filter] at hxy
      have hx : x ∈ Finset.univ.image f :=
        himg_eq ▸ Finset.mem_erase.mpr ⟨hxy.2.1, Finset.mem_univ _⟩
      have hy : y ∈ Finset.univ.image f :=
        himg_eq ▸ Finset.mem_erase.mpr ⟨hxy.2.2.1, Finset.mem_univ _⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_rel_iff.mp hxy.2.2.2⟩, rfl⟩
  omega

/-- Counterexample at `n = 6` to `TriangulatedPentagonPlanarTuranConjecture`:
`48 * (6 - 2) = 192 < 204 ≤ 17 * ex_P(6, C_{5,2}^{ind})`. -/
theorem not_triangulatedPentagon_bound_six :
    48 * (6 - 2) < 17 * inducedPlanarExtremalNumber 6 triangulatedPentagonGraph := by
  have hle : 12 ≤ inducedPlanarExtremalNumber 6 triangulatedPentagonGraph :=
    le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin 4) (by simp)
      (isTopologicallyPlanar_joinBarK2Cycle (m := 4) (by decide))
      isInducedSubgraphFree_triangulatedPentagon_joinBarK2Cycle_four
      (joinBarK2Cycle_ncard_edgeSet (m := 4) (by decide)).ge
  omega

/-- Two copies of $K_5 - e$ glued along the degree-`4`–degree-`4` edge `{0, 1}` on `Fin 8`:
copy 1 on `{0, 1, 2, 3, 4}` missing `{3, 4}` and copy 2 on `{0, 1, 5, 6, 7}` missing `{6, 7}`
(`17` edges). -/
@[expose] def twoK5SubEdgeGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    ((u.1 ≤ 4 ∧ v.1 ≤ 4 ∧ s(u, v) ≠ s(3, 4)) ∨
     ((u.1 ≤ 1 ∨ 5 ≤ u.1) ∧ (v.1 ≤ 1 ∨ 5 ≤ v.1) ∧ s(u, v) ≠ s(6, 7)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim
    (fun ⟨hu, hv, h34⟩ ↦ Or.inl ⟨hv, hu, by rwa [Sym2.eq_swap]⟩)
    (fun ⟨hu, hv, h67⟩ ↦ Or.inr ⟨hv, hu, by rwa [Sym2.eq_swap]⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelTwoK5SubEdgeGraphAdj : DecidableRel twoK5SubEdgeGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.1 ≤ 4 ∧ v.1 ≤ 4 ∧ s(u, v) ≠ s(3, 4)) ∨
     ((u.1 ≤ 1 ∨ 5 ≤ u.1) ∧ (v.1 ≤ 1 ∨ 5 ≤ v.1) ∧ s(u, v) ≠ s(6, 7)))))

@[simp]
theorem twoK5SubEdgeGraph_adj (u v : Fin 8) :
    twoK5SubEdgeGraph.Adj u v ↔ u ≠ v ∧
      ((u.1 ≤ 4 ∧ v.1 ≤ 4 ∧ s(u, v) ≠ s(3, 4)) ∨
       ((u.1 ≤ 1 ∨ 5 ≤ u.1) ∧ (v.1 ≤ 1 ∨ 5 ≤ v.1) ∧ s(u, v) ≠ s(6, 7))) := Iff.rfl

/-- `twoK5SubEdgeGraph` has `17` edges (`main.tex:1245` counterexample at `n = 8`). -/
theorem twoK5SubEdgeGraph_ncard_edgeSet : twoK5SubEdgeGraph.edgeSet.ncard = 17 := by
  have hcard : twoK5SubEdgeGraph.edgeFinset.card = 17 := by decide
  rw [← twoK5SubEdgeGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]

/-- `twoK5SubEdgeGraph` is topologically planar, by binary edge amalgamation of two copies of
`joinBarK2Cycle 3` ($K_5 - e$) along the edge `{0, 1}`. -/
theorem isTopologicallyPlanar_twoK5SubEdgeGraph : twoK5SubEdgeGraph.IsTopologicallyPlanar := by
  let S₁ : Set (Fin 8) := {u | u.1 ≤ 4}
  let S₂ : Set (Fin 8) := {u | u.1 ≤ 1 ∨ 5 ≤ u.1}
  have hab : twoK5SubEdgeGraph.Adj 0 1 := by decide
  have huniv : ∀ v : Fin 8, v ∈ S₁ ∨ v ∈ S₂ := fun v ↦ by
    change v.1 ≤ 4 ∨ (v.1 ≤ 1 ∨ 5 ≤ v.1); omega
  have hinter : S₁ ∩ S₂ = {(0 : Fin 8), 1} := by
    ext v
    simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases v <;> decide
  have hno_cross : ∀ ⦃x y : Fin 8⦄, x ∉ S₂ → y ∉ S₁ → ¬ twoK5SubEdgeGraph.Adj x y := by
    intro x y hx2 hy1 hadj
    change ¬ (x.1 ≤ 1 ∨ 5 ≤ x.1) at hx2; change ¬ (y.1 ≤ 4) at hy1
    rcases (twoK5SubEdgeGraph_adj x y).mp hadj with ⟨_, ⟨_, hy4, _⟩ | ⟨hx, _, _⟩⟩
    · exact hy1 hy4
    · exact hx2 hx
  let iso₁ : joinBarK2Cycle 3 ≃g twoK5SubEdgeGraph.induce S₁ :=
    { toFun := fun
        | .inl 0 => ⟨3, by decide⟩ | .inl 1 => ⟨4, by decide⟩
        | .inr 0 => ⟨0, by decide⟩ | .inr 1 => ⟨1, by decide⟩ | .inr 2 => ⟨2, by decide⟩
      invFun := fun ⟨u, _⟩ ↦ match u.1 with
        | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inl 0 | _ => .inl 1
      left_inv := by rintro (a | k) <;> (try fin_cases a) <;> (try fin_cases k) <;> rfl
      right_inv := by rintro ⟨u, hu⟩; fin_cases u <;> first | exact absurd hu (by decide) | rfl
      map_rel_iff' := by
        rintro (a | k) (b | l) <;> rw [induce_adj] <;> (try fin_cases a) <;> (try fin_cases k) <;>
          (try fin_cases b) <;> (try fin_cases l) <;> decide }
  let iso₂ : joinBarK2Cycle 3 ≃g twoK5SubEdgeGraph.induce S₂ :=
    { toFun := fun
        | .inl 0 => ⟨6, by decide⟩ | .inl 1 => ⟨7, by decide⟩
        | .inr 0 => ⟨0, by decide⟩ | .inr 1 => ⟨1, by decide⟩ | .inr 2 => ⟨5, by decide⟩
      invFun := fun ⟨u, _⟩ ↦ match u.1 with
        | 0 => .inr 0 | 1 => .inr 1 | 5 => .inr 2 | 6 => .inl 0 | _ => .inl 1
      left_inv := by rintro (a | k) <;> (try fin_cases a) <;> (try fin_cases k) <;> rfl
      right_inv := by rintro ⟨u, hu⟩; fin_cases u <;> first | exact absurd hu (by decide) | rfl
      map_rel_iff' := by
        rintro (a | k) (b | l) <;> rw [induce_adj] <;> (try fin_cases a) <;> (try fin_cases k) <;>
          (try fin_cases b) <;> (try fin_cases l) <;> decide }
  exact isTopologicallyPlanar_of_binary_edge_cover hab huniv hinter hno_cross
    (iso₁.isTopologicallyPlanar_iff.mp (isTopologicallyPlanar_joinBarK2Cycle le_rfl))
    (iso₂.isTopologicallyPlanar_iff.mp (isTopologicallyPlanar_joinBarK2Cycle le_rfl))

private def twoK5AdjB (u v : Fin 8) : Bool :=
  u != v &&
    ((u.1 ≤ 4 && v.1 ≤ 4 && ((u.1 != 3 || v.1 != 4) && (u.1 != 4 || v.1 != 3))) ||
     ((u.1 ≤ 1 || 5 ≤ u.1) && (v.1 ≤ 1 || 5 ≤ v.1) &&
       ((u.1 != 6 || v.1 != 7) && (u.1 != 7 || v.1 != 6))))

private lemma twoK5AdjB_eq_true_iff (u v : Fin 8) :
    twoK5AdjB u v = true ↔ twoK5SubEdgeGraph.Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

private def twoK5NoC52From (a b c d e : Fin 8) : Bool :=
  let L := [a, b, c, d, e]
  !(L.countP (fun u ↦ L.countP (fun v ↦ twoK5AdjB u v) == 4) == 1 &&
    (L.flatMap fun u ↦ L.filter (twoK5AdjB u)).length == 14)

private lemma twoK5_no_c52_check :
    ((List.finRange 8).all fun a ↦
      (List.finRange 8).all fun b ↦ !decide (a < b) ||
        (List.finRange 8).all fun c ↦ !decide (b < c) ||
          (List.finRange 8).all fun d ↦ !decide (c < d) ||
            (List.finRange 8).all fun e ↦ !decide (d < e) ||
              twoK5NoC52From a b c d e) = true := by
  decide

private lemma twoK5_no_c52_of_lt {v₀ v₁ v₂ v₃ v₄ : Fin 8}
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h34 : v₃ < v₄) :
    twoK5NoC52From v₀ v₁ v₂ v₃ v₄ = true := by
  have h0 := (List.all_eq_true.mp twoK5_no_c52_check) v₀ (List.mem_finRange v₀)
  have h1 := (List.all_eq_true.mp h0) v₁ (List.mem_finRange v₁)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  have h2 := (List.all_eq_true.mp (h1.resolve_left (not_not.mpr h01))) v₂ (List.mem_finRange v₂)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
  have h3 := (List.all_eq_true.mp (h2.resolve_left (not_not.mpr h12))) v₃ (List.mem_finRange v₃)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h3
  have h4 := (List.all_eq_true.mp (h3.resolve_left (not_not.mpr h23))) v₄ (List.mem_finRange v₄)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h4
  exact h4.resolve_left (not_not.mpr h34)

private lemma list_finRange_countP {n : ℕ} (q : Fin n → Bool) :
    (List.finRange n).countP q = (Finset.univ.filter fun j : Fin n ↦ q j = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext x; simp

private lemma sum_fin_eq_list_sum {n : ℕ} (f : Fin n → ℕ) :
    ∑ u : Fin n, f u = ((List.finRange n).map f).sum := by
  rw [show (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset by ext x; simp,
    List.sum_toFinset _ (List.nodup_finRange n)]

/-- `twoK5SubEdgeGraph` is $C_{5,2}^{\mathrm{ind}}$-free: none of the `56` induced `5`-vertex
subgraphs has `7` edges and a unique vertex of induced degree `4`. -/
theorem isInducedSubgraphFree_triangulatedPentagon_twoK5SubEdgeGraph :
    twoK5SubEdgeGraph.IsInducedSubgraphFree triangulatedPentagonGraph := by
  classical
  rintro ⟨f⟩
  let S : Finset (Fin 8) := Finset.univ.image f
  have hS : S.card = 5 := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  let e : Fin 5 ≃o S := S.orderIsoOfFin hS
  let g : Fin 5 → Fin 8 := fun j ↦ (e j).1
  let L : List (Fin 8) := [g 0, g 1, g 2, g 3, g 4]
  have hL_eq : L = (List.finRange 5).map g := rfl
  have hchk := twoK5_no_c52_of_lt (e.strictMono (by decide : (0 : Fin 5) < 1))
    (e.strictMono (by decide : (1 : Fin 5) < 2))
    (e.strictMono (by decide : (2 : Fin 5) < 3))
    (e.strictMono (by decide : (3 : Fin 5) < 4))
  let toIdx : Fin 5 → Fin 5 := fun i ↦ e.symm ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective toIdx
    ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨fun _ _ h ↦ by
      have := congrArg (fun j ↦ (e j).1) h
      dsimp only [toIdx] at this
      rw [e.apply_symm_apply, e.apply_symm_apply] at this; exact f.injective this, rfl⟩)
  have hgσ : ∀ i : Fin 5, g (σ i) = f i := fun i ↦ by
    change (e (e.symm ⟨f i, _⟩)).1 = f i; rw [e.apply_symm_apply]
  have hcount_p : ∀ p : Fin 8 → Bool,
      L.countP p = (Finset.univ.filter fun i : Fin 5 ↦ p (f i) = true).card := fun p ↦ by
    rw [hL_eq, List.countP_map, list_finRange_countP]
    refine Finset.card_equiv σ.symm fun j ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rw [← hgσ (σ.symm j), σ.apply_symm_apply]
  have hdeg_i : ∀ i : Fin 5, L.countP (fun v ↦ twoK5AdjB (f i) v) =
      (Finset.univ.filter fun k : Fin 5 ↦
        decide (triangulatedPentagonGraph.Adj i k) = true).card := fun i ↦ by
    rw [hcount_p]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoK5AdjB_eq_true_iff,
      decide_eq_true_eq]
    exact f.map_rel_iff
  have hdeg4 : L.countP (fun u ↦ L.countP (fun v ↦ twoK5AdjB u v) == 4) = 1 := by
    rw [hcount_p]
    have heq : (Finset.univ.filter fun i : Fin 5 ↦
        (L.countP (fun v ↦ twoK5AdjB (f i) v) == 4) = true) =
        (Finset.univ.filter fun i : Fin 5 ↦ (i == 0) = true) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg_i i]
      fin_cases i <;> decide
    rw [heq]; decide
  have hdir14 : (L.flatMap fun u ↦ L.filter (twoK5AdjB u)).length = 14 := by
    rw [List.length_flatMap]; simp_rw [← List.countP_eq_length_filter]
    change (List.map (fun u ↦ L.countP (twoK5AdjB u)) ((List.finRange 5).map g)).sum = 14
    rw [List.map_map, ← sum_fin_eq_list_sum]
    have hcomp : (∑ j : Fin 5, ((fun u ↦ L.countP (twoK5AdjB u)) ∘ g) j) =
        ∑ i : Fin 5, L.countP (fun v ↦ twoK5AdjB (f i) v) := by
      rw [← Equiv.sum_comp σ fun j ↦ ((fun u ↦ L.countP (twoK5AdjB u)) ∘ g) j]
      simp_rw [Function.comp_apply, hgσ]
    rw [hcomp]
    simp_rw [hdeg_i]; decide
  change !(L.countP (fun u ↦ L.countP (fun v ↦ twoK5AdjB u v) == 4) == 1 &&
    (L.flatMap fun u ↦ L.filter (twoK5AdjB u)).length == 14) = true at hchk
  rw [hdeg4, hdir14] at hchk; revert hchk; decide

/-- Counterexample at `n = 8` to `TriangulatedPentagonPlanarTuranConjecture`:
`48 * (8 - 2) = 288 < 289 ≤ 17 * ex_P(8, C_{5,2}^{ind})`. -/
theorem not_triangulatedPentagon_bound_eight :
    48 * (8 - 2) < 17 * inducedPlanarExtremalNumber 8 triangulatedPentagonGraph := by
  have hle : 17 ≤ inducedPlanarExtremalNumber 8 triangulatedPentagonGraph :=
    le_inducedPlanarExtremalNumber_of_exists (V := Fin 8) (Nat.card_fin 8)
      isTopologicallyPlanar_twoK5SubEdgeGraph
      isInducedSubgraphFree_triangulatedPentagon_twoK5SubEdgeGraph
      twoK5SubEdgeGraph_ncard_edgeSet.ge
  omega

/-- Refutation of `TriangulatedPentagonPlanarTuranConjecture` (`main.tex:1245`). -/
theorem not_triangulatedPentagonPlanarTuranConjecture :
    ¬ TriangulatedPentagonPlanarTuranConjecture := by
  intro h; rw [triangulatedPentagonPlanarTuranConjecture_iff] at h
  exact absurd (h 5 le_rfl) (not_le_of_gt not_triangulatedPentagon_bound_five)

/-- Direct refutation of the rational-fraction form of the $C_{5,2}^{\mathrm{ind}}$ conjecture
(`main.tex:1245`). -/
theorem not_triangulatedPentagonConjecture_rat :
    ¬ (∀ n : ℕ, 5 ≤ n →
      (inducedPlanarExtremalNumber n triangulatedPentagonGraph : ℚ) ≤
        (48 / 17 : ℚ) * ((n : ℚ) - 2)) := by
  intro h
  have h5 := h 5 le_rfl
  have hlt : (144 : ℚ) < 17 * (inducedPlanarExtremalNumber 5 triangulatedPentagonGraph : ℚ) := by
    exact_mod_cast (by simpa using not_triangulatedPentagon_bound_five :
      144 < 17 * inducedPlanarExtremalNumber 5 triangulatedPentagonGraph)
  linarith

/-- Direct refutation of the real-division form of the $C_{5,2}^{\mathrm{ind}}$ conjecture
(`main.tex:1245`). -/
theorem not_triangulatedPentagonConjecture_real :
    ¬ (∀ n : ℕ, 5 ≤ n →
      (inducedPlanarExtremalNumber n triangulatedPentagonGraph : ℝ) ≤
        (48 : ℝ) / 17 * ((n : ℝ) - 2)) := by
  intro h
  have h5 := h 5 le_rfl
  have hlt : (144 : ℝ) < 17 * (inducedPlanarExtremalNumber 5 triangulatedPentagonGraph : ℝ) := by
    exact_mod_cast (by simpa using not_triangulatedPentagon_bound_five :
      144 < 17 * inducedPlanarExtremalNumber 5 triangulatedPentagonGraph)
  linarith

/-- Joint witness for the $C_{5,2}^{\mathrm{ind}}$ bounds (`main.tex:1245`): `n = 36` lies in
the residue class `n % 68 = 36` and satisfies the lower bound `48 * (36 - 2) ≤ 17 * ex_P(36,
C_{5,2}^{ind})` via `c52ExtremalGraph 0`, while `n = 5` strictly exceeds `48 * (5 - 2)`. -/
theorem exists_nonvacuous_triangulatedPentagon_construction :
    ∃ n₁ n₂ : ℕ, 5 ≤ n₁ ∧ n₁ % 68 = 36 ∧
      48 * (n₁ - 2) ≤ 17 * inducedPlanarExtremalNumber n₁ triangulatedPentagonGraph ∧
      5 ≤ n₂ ∧ 48 * (n₂ - 2) < 17 * inducedPlanarExtremalNumber n₂ triangulatedPentagonGraph := by
  refine ⟨36, 5, by decide, by decide, ?_, by decide, not_triangulatedPentagon_bound_five⟩
  have h36 := le_inducedPlanarExtremalNumber_of_exists (natCard_c52Vert 0)
    (isTopologicallyPlanar_c52ExtremalGraph 0)
    (isInducedSubgraphFree_triangulatedPentagon_c52ExtremalGraph 0)
    (c52ExtremalGraph_ncard_edgeSet 0).ge
  change 96 ≤ inducedPlanarExtremalNumber 36 triangulatedPentagonGraph at h36
  omega

end TriangulatedPentagonRefutation

end Papers.arxiv_2604_25829
