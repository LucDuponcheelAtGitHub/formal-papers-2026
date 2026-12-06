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
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Star

import Papers.arxiv_2604_25829.BarK2Cycle
import Papers.arxiv_2604_25829.ThirdPowerPath
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sufficient Conditions for $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$

Formalizes the triangle case $\mathrm{ex}_{\mathcal{P}}(n, K_3^{\mathrm{ind}}) = 2n - 4$
(`main.tex:231`) and Propositions `\ref{3n-6}` and `\ref{suffconditions}` from Section 1 of
`arXiv:2604.25829`, together with the complete-bipartite (`main.tex:261`) and higher-theta
(`main.tex:272`) corollaries, building on the three planar triangulation families formalized in
`Triangulations.lean` ($K_2 + P_{n-2}$), `BarK2Cycle.lean` ($\overline{K}_2 + C_{n-2}$), and
`ThirdPowerPath.lean` ($P_n^3$).

## Main declarations

* `inducedPlanarExtremalNumber_completeThree` (`main.tex:231`): exact value `2 * n - 4` for
  $K_3^{\mathrm{ind}}$ (`3 ≤ n`).
* `inducedPlanarExtremalNumber_eq_three_mul_sub_six` (`Prop \ref{3n-6}`): exact $3n - 6$ value for
  $C_k$ ($k \ge 4$), $S_3$, $K_4$, and $2K_3$ whenever `6 ≤ n`.
* `inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient` (`Prop \ref{suffconditions}`):
  repaired general sufficient conditions (`(n = 3 ∨ 6 ≤ n)` in part (i); `3 ≤ n` in parts
  (ii)–(iv)).
* `not_suffconditions_four_complete_four`, `not_suffconditions_five_complete_four`,
  `not_suffconditions_five_complete_five_sub_edge`: compiling counterexamples at `n = 4, 5` for the
  unrestricted `3 ≤ n` claim in part (i) of `Prop \ref{suffconditions}`.
* `inducedPlanarExtremalNumber_completeBipartiteGraph` (`main.tex:261`) and
  `inducedPlanarExtremalNumber_thetaGraph_ge_five` (`main.tex:272`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 1):
* Lines 231–235: `inducedPlanarExtremalNumber_completeThree`, `joinK2Path`, `joinBarK2Cycle`,
  `thirdPowerPathGraph` (imported).
* Lines 239–243 (`\label{3n-6}`): `inducedPlanarExtremalNumber_eq_three_mul_sub_six`.
* Lines 247–255 (`\label{suffconditions}`):
  `inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient`.
* Line 261 (complete bipartite graphs):
  `inducedPlanarExtremalNumber_completeBipartiteGraph`.
* Line 272 (higher theta graphs $\Theta_k$, `5 ≤ k`):
  `inducedPlanarExtremalNumber_thetaGraph_ge_five`.

## Formalization notes

* `Prop \ref{suffconditions}` (`main.tex:247-255`) asserts `every n ≥ 3` uniformly across (i)–(iv),
  but part (i) (`K_4 ⊑ F`) fails at `n = 4` (for `F = K_4`, max edges `5 < 6`) and at `n = 5` (for
  `F = K_4` and `F = K_5 - e`, max edges `8 < 9`). Formalized faithfully with `(n = 3 ∨ 6 ≤ n)`
  for part (i) and `3 ≤ n` for (ii)–(iv), accompanied by compiling counterexamples.
* `main.tex:231` also mentions in prose using $K_2 + P_{n-2}$ as a $K_4$-free triangulation, which
  contains $K_4$ whenever `n ≥ 4`; we prove $K_4$-freeness on $\overline{K}_2 + C_{n-2}$ (`n ≥ 6`),
  which the paper itself uses later at lines 603 and 1205.
-/

public section

open Equiv SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section Helpers

private lemma ncard_edgeSet_completeGraph_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma isInducedSubgraphFree_top_fin_of_has_nonadj {n : ℕ} {W : Type*}
    {H : SimpleGraph W} (hna : ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) :
    (⊤ : SimpleGraph (Fin n)).IsInducedSubgraphFree H := by
  intro ⟨f⟩
  rcases hna with ⟨u, v, huv, hadj⟩
  exact hadj (f.map_rel_iff.mp (by simp [f.injective.ne huv]))

end Helpers

/-! ### Section 1 Propositions, Counterexamples, and Bipartite/Theta Corollaries -/

section MainPropositions

/-- Triangle-free induced planar Turán number (`main.tex:231`): since any $K_3$ subgraph is
induced, $\mathrm{ex}_{\mathcal{P}}(n, K_3^{\mathrm{ind}}) = 2n - 4$ for every `3 ≤ n`. -/
theorem inducedPlanarExtremalNumber_completeThree {n : ℕ} (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (⊤ : SimpleGraph (Fin 3)) = 2 * n - 4 := by
  refine le_antisymm ?_ ?_
  · rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree
    have hcf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
      let toFun : Fin 3 → Fin n
        | 0 => a
        | 1 => b
        | 2 => c
      have hinj : Function.Injective toFun := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [toFun] at hij <;>
          first | rfl | exact (hab hij).elim | exact (hac hij).elim |
            exact (hab hij.symm).elim | exact (hbc hij).elim |
            exact (hac hij.symm).elim | exact (hbc hij.symm).elim
      refine hfree ⟨⟨⟨toFun, hinj⟩, fun {i j} ↦ ?_⟩⟩
      simp only [top_adj]
      fin_cases i <;> fin_cases j <;> simp only [toFun] <;>
        first
          | exact iff_of_false (G.loopless.irrefl _) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hab) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hab.symm) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hac) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hac.symm) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hbc) (by decide)
          | exact iff_of_true (hs.1 (by simp) (by simp) hbc.symm) (by decide)
    have hEuler := hpl.ncard_edgeSet_add_four_le_of_cliqueFree (by simpa using hn) hcf
    rw [Nat.card_fin] at hEuler
    omega
  · by_cases hn3 : n = 3
    · subst hn3
      refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 3) (G := pathGraph 3) (by simp)
        (isTopologicallyPlanar_of_card_le_four (pathGraph 3) (by simp)) ?_ ?_
      · intro ⟨f⟩
        have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
        obtain ⟨i, hi⟩ := hsurj 0
        obtain ⟨j, hj⟩ := hsurj 2
        have hij : i ≠ j := fun h ↦ by
          subst h; exact (by decide : (0 : Fin 3) ≠ 2) (hi.symm.trans hj)
        have hadj : (pathGraph 3).Adj 0 2 := hi ▸ hj ▸ f.map_rel_iff.mpr (by simp [hij])
        exact (by decide : ¬ (pathGraph 3).Adj 0 2) hadj
      · classical
        rw [← (pathGraph 3).coe_edgeFinset, Set.ncard_coe_finset]
        decide
    · have hn4 : 4 ≤ n := by omega
      have hiso : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) :=
        { toEquiv := Equiv.refl (Fin 3)
          map_rel_iff' := by
            intro a b
            fin_cases a <;> fin_cases b <;> decide }
      calc 2 * n - 4 = planarExtremalNumber n (cycleGraph 3) :=
            (planarExtremalNumber_cycleGraph_three hn4).symm
        _ ≤ inducedPlanarExtremalNumber n (cycleGraph 3) :=
            planarExtremalNumber_le_inducedPlanarExtremalNumber n (cycleGraph 3)
        _ = inducedPlanarExtremalNumber n (⊤ : SimpleGraph (Fin 3)) :=
            inducedPlanarExtremalNumber_congr rfl hiso

/-- **Proposition 1.1 (`\label{3n-6}`)** of `arXiv:2604.25829`:
For every `6 ≤ n`, $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$ when $F$ is
$C_k$ (`4 ≤ k`), $S_3$, $K_4$, or $2K_3$. -/
theorem inducedPlanarExtremalNumber_eq_three_mul_sub_six {n : ℕ} (hn : 6 ≤ n) :
    (∀ k : ℕ, 4 ≤ k → inducedPlanarExtremalNumber n (cycleGraph k) = 3 * n - 6) ∧
    inducedPlanarExtremalNumber n (starGraph (0 : Fin 4)) = 3 * n - 6 ∧
    inducedPlanarExtremalNumber n (⊤ : SimpleGraph (Fin 4)) = 3 * n - 6 ∧
    inducedPlanarExtremalNumber n twoTrianglesGraph = 3 * n - 6 := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) _) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
      (by simp; omega) (isTopologicallyPlanar_joinK2Path (n - 2)) ?_ ?_
    · exact fun ⟨f⟩ ↦ (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp
        (isChordal_joinK2Path (n - 2)) k hk).false f
    · have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
      have hn2 : n - 2 + 2 = n := by omega
      rw [hn2] at h
      exact h.ge
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) _) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin n) (by simp)
      (isTopologicallyPlanar_thirdPowerPathGraph (by omega))
      (isClawFree_iff_isInducedSubgraphFree_starThree.mp (isClawFree_thirdPowerPathGraph n))
      (thirdPowerPathGraph_ncard_edgeSet (by omega)).ge
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) _) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
      (by simp; omega) (isTopologicallyPlanar_joinBarK2Cycle (m := n - 2) (by omega)) ?_ ?_
    · intro ⟨f⟩
      refine cliqueFree_four_joinBarK2Cycle (m := n - 2) (by omega)
        (Finset.univ.image f) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
        exact f.map_rel_iff.mpr (by simp [hij])
      · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    · have h := joinBarK2Cycle_ncard_edgeSet (m := n - 2) (by omega)
      have hn2 : n - 2 + 2 = n := by omega
      rw [hn2] at h
      exact h.ge
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) _) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
      (by simp; omega) (isTopologicallyPlanar_joinK2Path (n - 2))
      (twoTrianglesGraph_free_joinK2Path (n - 2)) ?_
    have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
    have hn2 : n - 2 + 2 = n := by omega
    rw [hn2] at h
    exact h.ge

/-- **Proposition 1.2 (`\label{suffconditions}`)** of `arXiv:2604.25829` (with exact sharp domain
`(n = 3 ∨ 6 ≤ n)` in part (i) and `3 ≤ n` in parts (ii)–(iv)):
1. If $K_4 \sqsubseteq F$ and `n = 3 ∨ 6 ≤ n`, then
   $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$.
2. If $F$ is not chordal and `3 ≤ n`, then
   $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$.
3. If $F$ is not claw-free and `3 ≤ n`, then
   $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$.
4. If $2K_3 \sqsubseteq_{\mathrm{ind}} F$ and `3 ≤ n`, then
   $\mathrm{ex}_{\mathcal{P}}(n, F^{\mathrm{ind}}) = 3n - 6$. -/
theorem inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient
    {W : Type*} {F : SimpleGraph W} :
    ((⊤ : SimpleGraph (Fin 4)) ⊑ F → ∀ n : ℕ, n = 3 ∨ 6 ≤ n →
      inducedPlanarExtremalNumber n F = 3 * n - 6) ∧
    (¬ F.IsChordal → ∀ n : ℕ, 3 ≤ n →
      inducedPlanarExtremalNumber n F = 3 * n - 6) ∧
    (¬ F.IsClawFree → ∀ n : ℕ, 3 ≤ n →
      inducedPlanarExtremalNumber n F = 3 * n - 6) ∧
    (twoTrianglesGraph ⊴ F → ∀ n : ℕ, 3 ≤ n →
      inducedPlanarExtremalNumber n F = 3 * n - 6) := by
  refine ⟨fun hK4 n hn ↦ ?_, fun hnch n hn ↦ ?_, fun hncf n hn ↦ ?_, fun h2k3 n hn ↦ ?_⟩
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six (by omega) F) ?_
    rcases hn with rfl | hn6
    · refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 3)
        (G := (⊤ : SimpleGraph (Fin 3))) (by simp)
        (isTopologicallyPlanar_of_card_le_four (⊤ : SimpleGraph (Fin 3)) (by simp)) ?_ ?_
      · intro ⟨f⟩
        obtain ⟨c⟩ := hK4
        have hle := Fintype.card_le_of_injective (fun i ↦ f (c i))
          (f.injective.comp c.injective)
        simp at hle
      · rw [ncard_edgeSet_completeGraph_fin 3]
        decide
    · have hind : (⊤ : SimpleGraph (Fin 4)) ⊴ F := by
        obtain ⟨c⟩ := hK4
        refine ⟨⟨c.toEmbedding, fun {a b} ↦ ?_⟩⟩
        refine ⟨fun h ↦ by
          by_contra hab
          simp only [top_adj, not_not] at hab
          subst hab
          exact F.loopless.irrefl _ h, fun h ↦ c.toHom.map_adj h⟩
      calc 3 * n - 6 = inducedPlanarExtremalNumber n (⊤ : SimpleGraph (Fin 4)) :=
            ((inducedPlanarExtremalNumber_eq_three_mul_sub_six hn6).2.2.1).symm
        _ ≤ inducedPlanarExtremalNumber n F := inducedPlanarExtremalNumber_mono hind
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn F) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
      (by simp; omega) (isTopologicallyPlanar_joinK2Path (n - 2)) ?_ ?_
    · exact fun ⟨e⟩ ↦ hnch (e.isChordal (isChordal_joinK2Path (n - 2)))
    · have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
      have hn2 : n - 2 + 2 = n := by omega
      rw [hn2] at h
      exact h.ge
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn F) ?_
    refine le_inducedPlanarExtremalNumber_of_exists (V := Fin n) (by simp)
      (isTopologicallyPlanar_thirdPowerPathGraph hn) ?_
      (thirdPowerPathGraph_ncard_edgeSet hn).ge
    intro ⟨f⟩
    apply hncf
    intro v t ht hnt
    exact isClawFree_thirdPowerPathGraph n (f v) (t := t.image f)
      (fun _ hx ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact f.map_rel_iff.mpr (ht hu))
      ⟨fun _ hx _ hy hxy hadj ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hnt.1 ha hb (fun h ↦ hxy (h ▸ rfl)) (f.map_rel_iff.mp hadj),
        by rw [Finset.card_image_of_injective _ f.injective]; exact hnt.2⟩
  · refine le_antisymm (inducedPlanarExtremalNumber_le_three_mul_sub_six hn F) ?_
    calc 3 * n - 6 = (joinK2Path (n - 2)).edgeSet.ncard := by
          have h := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
          have hn2 : n - 2 + 2 = n := by omega
          rw [hn2] at h
          exact h.symm
      _ ≤ inducedPlanarExtremalNumber n twoTrianglesGraph :=
          le_inducedPlanarExtremalNumber_of_exists (V := Fin 2 ⊕ Fin (n - 2))
            (by simp; omega) (isTopologicallyPlanar_joinK2Path (n - 2))
            (twoTrianglesGraph_free_joinK2Path (n - 2)) le_rfl
      _ ≤ inducedPlanarExtremalNumber n F := inducedPlanarExtremalNumber_mono h2k3

/-! #### Counterexamples at `n = 4, 5` to unrestricted `3 ≤ n` in Proposition 1.2(i) -/

/-- Counterexample at `n = 4` to the unrestricted `3 ≤ n` claim in Proposition 1.2(i):
for `F = K_4`, `inducedPlanarExtremalNumber 4 K_4 = 5 < 6 = 3 * 4 - 6`. -/
theorem not_suffconditions_four_complete_four :
    inducedPlanarExtremalNumber 4 (⊤ : SimpleGraph (Fin 4)) = 5 ∧
      inducedPlanarExtremalNumber 4 (⊤ : SimpleGraph (Fin 4)) ≠ 3 * 4 - 6 := by
  have hle : inducedPlanarExtremalNumber 4 (⊤ : SimpleGraph (Fin 4)) ≤ 5 := by
    rw [inducedPlanarExtremalNumber_le_iff]
    intro G _ hfree
    classical
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    by_contra hgt
    have h6 : 6 ≤ G.edgeFinset.card := by omega
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      exact mem_edgeFinset.mpr ((mem_edgeFinset.mp he).ne)
    have htop_card : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
    have heq : G.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have htop : G = ⊤ := by
      ext u v
      simp only [top_adj]
      refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
      have hm : s(u, v) ∈ G.edgeFinset := heq ▸ mem_edgeFinset.mpr huv
      exact mem_edgeFinset.mp hm
    subst htop
    exact hfree ⟨(Iso.refl : (⊤ : SimpleGraph (Fin 4)) ≃g ⊤).toEmbedding⟩
  have hge : 5 ≤ inducedPlanarExtremalNumber 4 (⊤ : SimpleGraph (Fin 4)) :=
    le_inducedPlanarExtremalNumber_of_exists (V := Fin 4) (G := thetaFourGraph) (by simp)
      (isTopologicallyPlanar_of_card_le_four thetaFourGraph (by simp))
      (fun ⟨f⟩ ↦ by
        have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
        obtain ⟨i, hi⟩ := hsurj 1
        obtain ⟨j, hj⟩ := hsurj 3
        have hij : i ≠ j := fun h ↦ by
          subst h; exact (by decide : (1 : Fin 4) ≠ 3) (hi.symm.trans hj)
        have hadj : thetaFourGraph.Adj 1 3 := hi ▸ hj ▸ f.map_rel_iff.mpr (by simp [hij])
        exact (by decide : ¬ thetaFourGraph.Adj 1 3) hadj)
      (by rw [← thetaFourGraph.coe_edgeFinset, Set.ncard_coe_finset,
        thetaFourGraph_card_edgeFinset])
  omega

/-- Counterexample at `n = 5` to the unrestricted `3 ≤ n` claim in Proposition 1.2(i):
for `F = K_4`, `inducedPlanarExtremalNumber 5 K_4 ≤ 8 < 9 = 3 * 5 - 6`. -/
theorem not_suffconditions_five_complete_four :
    inducedPlanarExtremalNumber 5 (⊤ : SimpleGraph (Fin 4)) ≤ 8 ∧
      inducedPlanarExtremalNumber 5 (⊤ : SimpleGraph (Fin 4)) ≠ 3 * 5 - 6 := by
  have hle : inducedPlanarExtremalNumber 5 (⊤ : SimpleGraph (Fin 4)) ≤ 8 := by
    rw [inducedPlanarExtremalNumber_le_iff]
    intro G _ hfree
    classical
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    by_contra hgt
    have h9 : 9 ≤ G.edgeFinset.card := by omega
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      exact mem_edgeFinset.mpr ((mem_edgeFinset.mp he).ne)
    have htop_card : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
    have hcompl_le : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htop_card]
      omega
    obtain ⟨u, v, huv, hall⟩ : ∃ u v : Fin 5, u ≠ v ∧
        ∀ x y : Fin 5, x ≠ y → x ≠ u → y ≠ u → G.Adj x y := by
      by_cases hemp : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset).Nonempty
      · obtain ⟨e, he⟩ := hemp
        induction e using Sym2.ind with | _ a b =>
        have hab : a ≠ b := by
          simpa [mem_edgeFinset] using (Finset.mem_sdiff.mp he).1
        refine ⟨a, b, hab, fun x y hxy hxa hya ↦ ?_⟩
        by_contra hna
        have hmem : s(x, y) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, fun hm ↦ hna (mem_edgeFinset.mp hm)⟩
        have heq := Finset.card_le_one.mp hcompl_le _ hmem _ he
        rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
        · exact hxa hx_eq
        · exact hya hy_eq
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine ⟨0, 1, by decide, fun x y hxy _ _ ↦ ?_⟩
        by_contra hna
        have hmem : s(x, y) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr hxy, fun hm ↦ hna (mem_edgeFinset.mp hm)⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
    let emb : Fin 4 ↪ Fin 5 :=
      ⟨fun i ↦ u.succAbove i, u.succAbove_right_injective⟩
    refine hfree ⟨⟨emb, fun {i j} ↦ ?_⟩⟩
    simp only [top_adj]
    refine ⟨fun hadj h ↦ hadj.ne (congrArg emb h), fun hij ↦ ?_⟩
    exact hall (emb i) (emb j) (emb.injective.ne hij)
      (u.succAbove_ne i) (u.succAbove_ne j)
  omega

/-- Every `5`-vertex graph with `9` edges (`K_5 - e`) contains an induced copy of itself
(`K_5 - e`), giving a second counterexample at `n = 5` to unrestricted `3 ≤ n` in
Proposition 1.2(i). -/
theorem not_suffconditions_five_complete_five_sub_edge :
    let K5SubE : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun a b : Fin 5 ↦ s(a, b) ≠ s(0, 1))
    (⊤ : SimpleGraph (Fin 4)) ⊑ K5SubE ∧
      inducedPlanarExtremalNumber 5 K5SubE ≤ 8 ∧
      inducedPlanarExtremalNumber 5 K5SubE ≠ 3 * 5 - 6 := by
  intro K5SubE
  have hle : inducedPlanarExtremalNumber 5 K5SubE ≤ 8 := by
    rw [inducedPlanarExtremalNumber_le_iff]
    intro G hpl hfree
    classical
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    by_contra hgt
    have h9 : 9 ≤ G.edgeFinset.card := by omega
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset := fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      exact mem_edgeFinset.mpr ((mem_edgeFinset.mp he).ne)
    have htop_card : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
    have hcompl_le : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htop_card]
      omega
    by_cases hemp : ((⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset).Nonempty
    · obtain ⟨e, he⟩ := hemp
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by
        simpa [mem_edgeFinset] using (Finset.mem_sdiff.mp he).1
      have hnot_ab : ¬ G.Adj a b := fun h ↦
        (Finset.mem_sdiff.mp he).2 (mem_edgeFinset.mpr h)
      let σ : Fin 5 ≃ Fin 5 :=
        (Equiv.swap 1 (Equiv.swap 0 a b)).trans (Equiv.swap 0 a)
      have hc0 : Equiv.swap 0 a b ≠ 0 := by
        intro h
        rw [Equiv.swap_apply_def] at h
        split_ifs at h with h1 h2
        · exact hab (h.trans h1.symm)
        · exact hab h2.symm
        · exact h1 h
      have hσ0 : σ 0 = a := by
        dsimp only [σ]
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hc0.symm,
          Equiv.swap_apply_left]
      have hσ1 : σ 1 = b := by
        dsimp only [σ]
        rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
      refine hfree ⟨⟨σ.toEmbedding, fun {i j} ↦ ?_⟩⟩
      simp only [Equiv.coe_toEmbedding, K5SubE, SimpleGraph.fromRel_adj, ne_eq]
      constructor
      · intro hadj
        refine ⟨fun h ↦ hadj.ne (congrArg σ h), Or.inl fun hpair ↦ ?_⟩
        rcases Sym2.eq_iff.mp hpair with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
        · rw [hi0, hj1, hσ0, hσ1] at hadj
          exact hnot_ab hadj
        · rw [hi1, hj0, hσ0, hσ1] at hadj
          exact hnot_ab hadj.symm
      · rintro ⟨hij, hne_pair | hne_pair⟩
        · by_contra hna
          have hmem : s(σ i, σ j) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset :=
            Finset.mem_sdiff.mpr
              ⟨mem_edgeFinset.mpr (σ.injective.ne hij), fun hm ↦ hna (mem_edgeFinset.mp hm)⟩
          have heq := Finset.card_le_one.mp hcompl_le _ hmem _ he
          apply hne_pair
          rw [← hσ0, ← hσ1] at heq
          exact Sym2.map.injective σ.injective heq
        · by_contra hna
          have hmem : s(σ i, σ j) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset :=
            Finset.mem_sdiff.mpr
              ⟨mem_edgeFinset.mpr (σ.injective.ne hij), fun hm ↦ hna (mem_edgeFinset.mp hm)⟩
          have heq := Finset.card_le_one.mp hcompl_le _ hmem _ he
          apply hne_pair
          rw [← hσ0, ← hσ1, Sym2.eq_swap] at heq
          exact Sym2.map.injective σ.injective heq
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htop : G = ⊤ := by
        ext u v
        simp only [top_adj]
        refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
        by_contra hna
        have hmem : s(u, v) ∈ (⊤ : SimpleGraph (Fin 5)).edgeFinset \ G.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr huv, fun hm ↦ hna (mem_edgeFinset.mp hm)⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      subst htop
      exact not_isTopologicallyPlanar_completeGraph_fin5 hpl
  refine ⟨?_, hle, by omega⟩
  let emb : Fin 4 ↪ Fin 5 :=
    ⟨fun i : Fin 4 ↦ ⟨i.val + 1, by omega⟩,
      fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  refine ⟨⟨⟨emb, fun {i j} hij ↦ ?_⟩, emb.injective⟩⟩
  simp only [top_adj] at hij
  rw [show K5SubE = SimpleGraph.fromRel (fun a b : Fin 5 ↦ s(a, b) ≠ s(0, 1)) from rfl,
    SimpleGraph.fromRel_adj]
  refine ⟨emb.injective.ne hij, Or.inl fun h ↦ ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨_, h0⟩
  · have := congrArg Fin.val h0
    change i.val + 1 = 0 at this
    omega
  · have := congrArg Fin.val h0
    change j.val + 1 = 0 at this
    omega

/-- Refutation of the unrestricted `3 ≤ n` quantifier in **Proposition 1.2(i)**
(`\label{suffconditions}`, `main.tex:248-250`): it is false that every graph `F` containing $K_4$
satisfies `inducedPlanarExtremalNumber n F = 3 * n - 6` for all `3 ≤ n`. -/
theorem not_proposition_suffconditions_part_i_unrestricted :
    ¬ (∀ (W : Type) (F : SimpleGraph W) (n : ℕ),
      3 ≤ n → (⊤ : SimpleGraph (Fin 4)) ⊑ F →
        inducedPlanarExtremalNumber n F = 3 * n - 6) := by
  intro hall
  exact not_suffconditions_four_complete_four.2
    (hall (Fin 4) (⊤ : SimpleGraph (Fin 4)) 4 (by decide)
      ⟨(Iso.refl : (⊤ : SimpleGraph (Fin 4)) ≃g ⊤).toCopy⟩)

/-- Non-vacuity witness for **Proposition 1.2(i)** (`\label{suffconditions}`, `main.tex:248-250`):
the standing hypotheses (`3 ≤ n` and $K_4 \sqsubseteq F$) are jointly inhabited on `F = K_4`,
refuting `n = 4` while satisfying the repaired bound at `n = 6`. -/
theorem exists_nonvacuous_suffconditions_part_i :
    ∃ (W : Type) (F : SimpleGraph W), Nontrivial W ∧ (⊤ : SimpleGraph (Fin 4)) ⊑ F ∧
      (3 ≤ 4 ∧ inducedPlanarExtremalNumber 4 F ≠ 3 * 4 - 6) ∧
      (6 ≤ 6 ∧ inducedPlanarExtremalNumber 6 F = 3 * 6 - 6) := by
  refine ⟨Fin 4, (⊤ : SimpleGraph (Fin 4)), inferInstance,
    ⟨(Iso.refl : (⊤ : SimpleGraph (Fin 4)) ≃g ⊤).toCopy⟩,
    ⟨by decide, not_suffconditions_four_complete_four.2⟩,
    ⟨le_rfl, (inducedPlanarExtremalNumber_eq_three_mul_sub_six le_rfl).2.2.1⟩⟩

/-! #### Complete bipartite graphs (`main.tex:261`) and $\Theta_k$ for `k ≥ 5` (`main.tex:272`) -/

/-- Every complete bipartite graph $K_{a,b}$ with $a, b \ge 1$ and $a + b \ge 4$ contains either an
induced $S_3$ (when $a \ge 3$ or $b \ge 3$) or an induced $C_4$ (when $a, b \ge 2$), hence
$\mathrm{ex}_{\mathcal{P}}(n, K_{a,b}^{\mathrm{ind}}) = 3n - 6$ (`main.tex:261`, `3 ≤ n`). -/
theorem inducedPlanarExtremalNumber_completeBipartiteGraph {a b n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 ≤ a + b) (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (completeBipartiteGraph (Fin a) (Fin b)) = 3 * n - 6 := by
  by_cases ha3 : 3 ≤ a
  · refine inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient.2.2.1 (fun hcf ↦ ?_) n hn
    let s : Finset (Fin a ⊕ Fin b) := Finset.univ.image (fun i : Fin 3 ↦ Sum.inl ⟨i.val, by omega⟩)
    refine hcf (.inr ⟨0, by omega⟩) (t := s) ?_ ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      simp
    · intro x hx y hy hxy hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      simp at hadj
    · rw [Finset.card_image_of_injective _ (fun i j h ↦ by
        have := congrArg Fin.val (Sum.inl.inj h); exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin]
  · by_cases hb3 : 3 ≤ b
    · refine inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient.2.2.1
        (fun hcf ↦ ?_) n hn
      let s : Finset (Fin a ⊕ Fin b) :=
        Finset.univ.image (fun j : Fin 3 ↦ Sum.inr ⟨j.val, by omega⟩)
      refine hcf (.inl ⟨0, by omega⟩) (t := s) ?_ ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        simp
      · intro x hx y hy hxy hadj
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        simp at hadj
      · rw [Finset.card_image_of_injective _ (fun i j h ↦ by
          have := congrArg Fin.val (Sum.inr.inj h); exact Fin.ext (by omega)),
          Finset.card_univ, Fintype.card_fin]
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      refine inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient.2.1 (fun hch ↦ ?_) n hn
      let toFun : Fin 4 → Fin a ⊕ Fin b
        | 0 => .inl ⟨0, by omega⟩
        | 1 => .inr ⟨0, by omega⟩
        | 2 => .inl ⟨1, by omega⟩
        | 3 => .inr ⟨1, by omega⟩
      have hinj : Function.Injective toFun := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp only [toFun] at h <;>
          first | rfl | exact (by simp at h)
      have hmap : ∀ i j : Fin 4,
          (completeBipartiteGraph (Fin a) (Fin b)).Adj (toFun i) (toFun j) ↔
            (cycleGraph 4).Adj i j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp only [toFun, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr,
            Sum.isRight_inl, Sum.isRight_inr, and_true, true_and, or_self] <;> decide
      exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch 4 le_rfl).false
        ⟨⟨toFun, hinj⟩, fun {i j} ↦ hmap i j⟩

private lemma cycleGraph_adj_of_lt_pred {k : ℕ} (hk : 3 ≤ k) {p q : Fin k}
    (hp : p.val < k - 1) (hq : q.val < k - 1) :
    (cycleGraph k).Adj p q ↔ p.val = q.val + 1 ∨ q.val = p.val + 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [cycleGraph_adj']
  have hsub_iff : ∀ a b : Fin k, a.val < k - 1 → b.val < k - 1 →
      ((a - b).val = 1 ↔ a.val = b.val + 1) := by
    intro a b ha hb
    by_cases hle : b ≤ a
    · rw [Fin.sub_val_of_le hle]
      have hba : b.val ≤ a.val := Fin.le_def.mp hle
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hle)]
      have hlt : a.val < b.val := Fin.lt_def.mp (lt_of_not_ge hle)
      omega
  rw [hsub_iff p q hp hq, hsub_iff q p hq hp]

private lemma cycleGraph_adj_of_val_lt {m : ℕ} (hm : 3 ≤ m) {a b : Fin m}
    (hlt : a.val < b.val) :
    (cycleGraph m).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = m - 1) := by
  have : NeZero m := ⟨by omega⟩
  have ha : a.val < m := a.isLt
  have hb : b.val < m := b.isLt
  have h1 : (b - a).val = b.val - a.val := Fin.sub_val_of_le (Fin.le_def.mpr hlt.le)
  have h2 : (a - b).val = m + a.val - b.val := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
  rw [cycleGraph_adj', h1, h2]
  omega

private lemma cycleGraph_adj_embedding_arc {k m : ℕ} (hk : 4 ≤ k) (hm1 : 3 ≤ m) (hm2 : m ≤ k - 1)
    (x y : Fin k) (hm_end : x + ⟨m - 1, by omega⟩ = y)
    (hsub_adj : ∀ {a b : Fin m}, (cycleGraph k).Adj (x + ⟨a.val, by omega⟩)
        (x + ⟨b.val, by omega⟩) ↔ a.val = b.val + 1 ∨ b.val = a.val + 1) :
    Nonempty (cycleGraph m ↪g thetaGraph k x y) := by
  have : NeZero k := ⟨by omega⟩
  have hm_le : m ≤ k := by omega
  let emb : Fin m ↪ Fin k :=
    ⟨fun t ↦ x + Fin.castLE hm_le t, fun t₁ t₂ h ↦
      Fin.castLE_injective hm_le (add_left_cancel h)⟩
  refine ⟨⟨emb, fun {t₁ t₂} ↦ ?_⟩⟩
  rw [show (thetaGraph k x y).Adj (emb t₁) (emb t₂) ↔
      (t₁.val = t₂.val + 1 ∨ t₂.val = t₁.val + 1) ∨
        (t₁ ≠ t₂ ∧ ((t₁.val = 0 ∧ t₂.val = m - 1) ∨ (t₂.val = 0 ∧ t₁.val = m - 1))) by
    rw [thetaGraph_adj]
    change (cycleGraph k).Adj (x + ⟨t₁.val, by omega⟩) (x + ⟨t₂.val, by omega⟩) ∨
        (emb t₁ ≠ emb t₂ ∧ ((emb t₁ = x ∧ emb t₂ = y) ∨ (emb t₂ = x ∧ emb t₁ = y))) ↔
      (t₁.val = t₂.val + 1 ∨ t₂.val = t₁.val + 1) ∨
        (t₁ ≠ t₂ ∧ ((t₁.val = 0 ∧ t₂.val = m - 1) ∨ (t₂.val = 0 ∧ t₁.val = m - 1)))
    rw [hsub_adj]
    refine or_congr Iff.rfl (and_congr emb.injective.ne_iff (or_congr ?_ ?_)) <;>
    · constructor
      · rintro ⟨h1, h2⟩
        have h1' : x + Fin.castLE hm_le _ = x + 0 := h1.trans (add_zero x).symm
        have h2' : x + Fin.castLE hm_le _ = x + ⟨m - 1, by omega⟩ := h2.trans hm_end.symm
        exact ⟨by simpa using congrArg Fin.val (add_left_cancel h1'),
          by simpa using congrArg Fin.val (add_left_cancel h2')⟩
      · rintro ⟨h1, h2⟩
        constructor
        · change x + Fin.castLE hm_le _ = x
          rw [show Fin.castLE hm_le _ = (0 : Fin k) from Fin.ext (by simpa using h1), add_zero]
        · change x + Fin.castLE hm_le _ = y
          rw [show Fin.castLE hm_le _ = (⟨m - 1, by omega⟩ : Fin k) from Fin.ext h2, hm_end]]
  by_cases heq : t₁ = t₂
  · subst heq
    refine iff_of_false ?_ ((cycleGraph m).loopless.irrefl _)
    rintro ((h | h) | ⟨hne, _⟩)
    · omega
    · omega
    · exact hne rfl
  · wlog hlt : t₁.val < t₂.val generalizing t₁ t₂
    · have hgt : t₂.val < t₁.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (fun h ↦ heq (Fin.ext h.symm))
      have hw := this (Ne.symm heq) hgt
      simpa only [or_comm, and_comm, ne_comm, SimpleGraph.adj_comm] using hw
    · rw [cycleGraph_adj_of_val_lt hm1 hlt]
      have ht2 : t₂.val < m := t₂.isLt
      constructor
      · rintro ((h | h) | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨heq, Or.inl ⟨h1, h2⟩⟩

private lemma not_isChordal_of_isThetaGraph {k : ℕ} (hk : 5 ≤ k) {W : Type*}
    {H : SimpleGraph W} (hH : IsThetaGraph k H) : ¬ H.IsChordal := by
  obtain ⟨_, i, j, hij, hno_adj, ⟨e⟩⟩ := hH
  intro hch
  have hch_theta : (thetaGraph k i j).IsChordal := e.isChordal_iff.mp hch
  have : NeZero k := ⟨by omega⟩
  let d : ℕ := (j - i).val
  have hd_bounds : 2 ≤ d ∧ d ≤ k - 2 := by
    have hne1 : d ≠ 1 := fun h1 ↦ hno_adj (cycleGraph_adj'.mpr (Or.inr h1))
    have hnek1 : d ≠ k - 1 := fun hk1 ↦ by
      apply hno_adj
      rw [cycleGraph_adj']
      left
      have hneg : i - j = -(j - i) := (neg_sub j i).symm
      rw [hneg, Fin.val_neg]
      split_ifs with h0
      · exfalso; exact hij (sub_eq_zero.mp h0).symm
      · omega
    have hd0 : d ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (Fin.ext h0)).symm
    have hdlt : d < k := (j - i).isLt
    omega
  have harc_adj : ∀ (x : Fin k) (m : ℕ) (_ : m ≤ k - 1) (a b : Fin m),
      (cycleGraph k).Adj (x + ⟨a.val, by omega⟩) (x + ⟨b.val, by omega⟩) ↔
        a.val = b.val + 1 ∨ b.val = a.val + 1 := by
    intro x m _ a b
    have hx_sub : ∀ {u v : Fin k},
        (cycleGraph k).Adj (x + u) (x + v) ↔ (cycleGraph k).Adj u v := by
      intro u v
      rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
    rw [hx_sub]
    exact cycleGraph_adj_of_lt_pred (by omega) (p := ⟨a.val, by omega⟩) (q := ⟨b.val, by omega⟩)
      (by dsimp only; omega) (by dsimp only; omega)
  by_cases hd3 : 3 ≤ d
  · have hji : i + ⟨(d + 1) - 1, by omega⟩ = j := by
      rw [show (⟨(d + 1) - 1, by omega⟩ : Fin k) = j - i from Fin.ext (by dsimp only; omega),
        add_sub_cancel]
    obtain ⟨emb⟩ := cycleGraph_adj_embedding_arc (by omega) (by omega) (by omega) i j hji
      (fun {a b} ↦ harc_adj i (d + 1) (by omega) a b)
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch_theta (d + 1) (by omega)).false
      emb
  · have hd2 : d = 2 := by omega
    have hij_end : j + ⟨(k - 1) - 1, by omega⟩ = i := by
      have hji2 : j - i = (2 : Fin k) := by
        apply Fin.ext
        change d = 2 % k
        rw [Nat.mod_eq_of_lt (by omega)]
        exact hd2
      have h1 : i + (2 : Fin k) = j := by rw [← hji2, add_sub_cancel]
      have h2 : j + ⟨(k - 1) - 1, by omega⟩ = i + ((2 : Fin k) + ⟨(k - 1) - 1, by omega⟩) := by
        rw [← h1, add_assoc]
      have h0 : (2 : Fin k) + ⟨(k - 1) - 1, by omega⟩ = 0 := by
        apply Fin.ext
        rw [Fin.val_add, show (2 : Fin k).val = 2 from by
          change 2 % k = 2; exact Nat.mod_eq_of_lt (by omega), Fin.val_zero]
        dsimp only
        rw [show 2 + ((k - 1) - 1) = k by omega, Nat.mod_self]
      rw [h2, h0, add_zero]
    have hsym_emb : Nonempty (cycleGraph (k - 1) ↪g thetaGraph k j i) :=
      cycleGraph_adj_embedding_arc (by omega) (by omega) le_rfl j i hij_end
        (fun {a b} ↦ harc_adj j (k - 1) le_rfl a b)
    obtain ⟨emb⟩ := hsym_emb
    have heq_theta : thetaGraph k j i = thetaGraph k i j := by
      ext u v
      simp only [thetaGraph_adj]
      tauto
    refine (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch_theta (k - 1)
      (by omega)).false ?_
    exact heq_theta ▸ emb

/-- For every `5 ≤ k` and every graph `H` in $\Theta_k$, `H` contains an induced cycle of length
at least `4`, so $\mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}}) = 3n - 6$ for all `3 ≤ n`
(`main.tex:272`). -/
theorem inducedPlanarExtremalNumber_thetaGraph_ge_five {k n : ℕ} (hk : 5 ≤ k) (hn : 3 ≤ n)
    {W : Type*} {H : SimpleGraph W} (hH : IsThetaGraph k H) :
    inducedPlanarExtremalNumber n H = 3 * n - 6 :=
  inducedPlanarExtremalNumber_eq_three_mul_sub_six_of_sufficient.2.1
    (not_isChordal_of_isThetaGraph hk hH) n hn

/-- For every `5 ≤ k` and `3 ≤ n`, forbidding the entire family $\Theta_k$ of chorded `k`-cycles
simultaneously still yields induced planar extremal number `3 * n - 6` (`main.tex:272`). -/
theorem inducedPlanarExtremalNumber_thetaGraph_family_ge_five {k n : ℕ} (hk : 5 ≤ k)
    (hn : 3 ≤ n) :
    sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧
      (∀ H : SimpleGraph (Fin k), IsThetaGraph k H → G.IsInducedSubgraphFree H) ∧
      G.edgeSet.ncard = m} = 3 * n - 6 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le' ?_
    rintro _ ⟨G, hpl, _, rfl⟩
    have hEuler := hpl.ncard_edgeSet_add_six_le (by simpa only [Nat.card_fin] using hn)
    rw [Nat.card_fin] at hEuler
    omega
  · classical
    let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
      Fintype.equivFinOfCardEq (by simp; omega)
    let G : SimpleGraph (Fin n) := (joinK2Path (n - 2)).map e.toEmbedding
    let iso : joinK2Path (n - 2) ≃g G := Iso.map e (joinK2Path (n - 2))
    refine le_csSup ⟨Fintype.card (Sym2 (Fin n)), ?_⟩ ⟨G, ?_, ?_, ?_⟩
    · rintro _ ⟨G', _, _, rfl⟩
      rw [← G'.coe_edgeFinset, Set.ncard_coe_finset]
      exact Finset.card_le_univ _
    · exact iso.isTopologicallyPlanar_iff.mp (isTopologicallyPlanar_joinK2Path (n - 2))
    · intro H hH
      rw [← iso.isInducedSubgraphFree_iff_left H]
      intro ⟨f⟩
      exact not_isChordal_of_isThetaGraph hk hH (f.isChordal (isChordal_joinK2Path (n - 2)))
    · have h1 : G.edgeSet.ncard = (joinK2Path (n - 2)).edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr iso.symm.mapEdgeSet
      have h2 := joinK2Path_ncard_edgeSet (m := n - 2) (by omega)
      have hn2 : n - 2 + 2 = n := by omega
      rw [hn2] at h2
      rw [h1, h2]

end MainPropositions

end Papers.arxiv_2604_25829
