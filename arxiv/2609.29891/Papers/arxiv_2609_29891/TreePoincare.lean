module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/


public import Papers.arxiv_2609_29891.SpanningTrees

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tree Expectation Identities and Discrete Poincaré Inequality

This module formalizes the spanning-tree expectation identities, discrete Hardy-type path and
subtree estimates, discrete Fubini identity, and two-dimensional discrete Poincaré inequality on
$G_N$ (§2.2.1) from Jens Scholten, *Long Time Behaviour of the Two-Component Becker--Döring
System*, `arXiv:2609.29891v2`.

## Main declarations

* `treeExpect_incomingEdgeVal`, `treeExpect_incomingEdgeVal_eq_diff`,
  `treeExpect_pathEdgeSum_eq_pathVertexSum`,
  `subtreeVertexSum_expect_step`, `subtreeVertexSum_expect_telescope`:
  expectation identities for incoming edges, root-to-vertex paths, and subtrees.
* `treeN`, `treeM`, `treeEstimates`,
  `treeExpect_fubini`: discrete Hardy-type path/subtree quantities and bounds, and
  path--subtree Fubini identity.
* `hardyInequality`: weighted discrete Poincaré inequality on $\Omega_{\le N}$.

## Source correspondence

* Expectation identities (`treeExpressions`, Lemma 2.5): `LogSobolevInequality.tex` §2.2.1,
  `lemmas/treeExpressions.tex`, `proofs/treeExpressions.tex`.
* Path/subtree estimates and Fubini (`treeEstimates`, `fubini`, Lemmas 2.6--2.7):
  `lemmas/treeEstimates.tex`, `proofs/treeEstimates.tex`, `lemmas/fubini.tex`.
* Discrete Poincaré inequality (`hardyInequality`, Theorem 2.8): `theorems/hardyInequality.tex`,
  `proofs/hardyInequality.tex`.
-/

public section

namespace Papers.arxiv_2609_29891

/-! ### Expectation Identities, Path/Subtree Estimates, Fubini, and Poincaré Inequality -/

/-- Expected value of $h_{\delta^-(r,s)}$ equals the normalized $(e_{r,s}, \dot{e}_{r,s})$-weighted
average of $h_{r,s}$ and $\dot{h}_{r,s}$. -/
theorem treeExpect_incomingEdgeVal {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (h : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    treeExpect e (incomingEdgeVal h p) = eer e p * edgeValR h p + ees e p * edgeValS h p := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · have hEq : incomingEdgeVal h p = fun T ↦ h (T.inEdge hp.1 hp.2) := by
      ext T; simp only [incomingEdgeVal_def, hp.1, hp.2, and_self, ↓reduceDIte]
    rw [hEq, treeExpect_incoming_decomp he hp.1 hp.2 (fun f _ ↦ h f) (fun _ _ _ _ _ ↦ rfl)]
    congr 1
    · by_cases hr : 1 ≤ p.1 <;> simp [hr, treeExpect_const he, edgeValR_def, er_def, hp.1, hp.2]
    · by_cases hs : 1 ≤ p.2 <;> simp [hs, treeExpect_const he, edgeValS_def, es_def, hp.1, hp.2]
  · have her0 : er e p = 0 := by
      rw [er_def]; split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hp
      all_goals rfl
    have hes0 : es e p = 0 := by
      rw [es_def]; split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hp
      all_goals rfl
    have hin0 : incomingEdgeVal h p = fun _ ↦ 0 :=
      funext fun T ↦ dite_eq_right_iff.mpr fun h' ↦ absurd h' hp
    rw [hin0, treeExpect_const he, eer_def, ees_def, her0, hes0]; simp

/-- Expected value of $h_{\delta^-(r,s)}$ equals the $(e_{r,s}, \dot{e}_{r,s})$-directional
backward difference of $q \mapsto \mathbb{E}[P^q h]$ at $p = (r, s)$. -/
theorem treeExpect_incomingEdgeVal_eq_diff {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (h : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    treeExpect e (incomingEdgeVal h p) =
      eer e p * delr (fun q ↦ treeExpect e (pathEdgeSum h q)) p +
        ees e p * dels (fun q ↦ treeExpect e (pathEdgeSum h q)) p := by
  by_cases hp : p ∈ omegaLe N ∧ 2 ≤ p.1 + p.2
  · have hpoint : ∀ T : SpanningTree N, pathEdgeSum h p T =
        incomingEdgeVal h p T + pathEdgeSum h (T.inEdge hp.1 hp.2).1 T := by
      intro T
      have hin : incomingEdgeVal h p T = h (T.inEdge hp.1 hp.2) := by
        simp only [incomingEdgeVal_def, hp.1, hp.2, and_self, ↓reduceDIte]
      rw [pathEdgeSum_def, treePath_of_two_le T hp.1 hp.2,
        Finset.sum_insert (inEdge_notMem_treePath_fst T hp.1 hp.2), hin, pathEdgeSum_def]
    have hexp := congrArg (treeExpect e) (funext hpoint)
    rw [treeExpect_add, treeExpect_incoming_decomp he hp.1 hp.2
      (fun f T ↦ pathEdgeSum h f.1 T) (fun f hf T₁ T₂ hT ↦ congrArg (fun s ↦ ∑ g ∈ s, h g)
        (treePath_congr_of_lt (m := p.1 + p.2) (by have := f.snd_sum; rw [hf] at this; omega)
          fun g hg ↦ hT g (by intro hgp; rw [hgp] at hg; omega)))] at hexp
    have hr_part : (if hr : 1 ≤ p.1 then
          eer e p * treeExpect e (pathEdgeSum h (inHorizEdge p hp.1 hp.2 hr).1) else 0) =
        eer e p * (treeExpect e (pathEdgeSum h p) -
          delr (fun q ↦ treeExpect e (pathEdgeSum h q)) p) := by
      by_cases hr : 1 ≤ p.1
      · have hdelr : delr (fun q ↦ treeExpect e (pathEdgeSum h q)) p =
            treeExpect e (pathEdgeSum h p) - treeExpect e (pathEdgeSum h (p.1 - 1, p.2)) := by
          simpa [Nat.sub_add_cancel hr] using
            delr_succ_fst (fun q ↦ treeExpect e (pathEdgeSum h q))
              (r := p.1 - 1) (s := p.2) (by omega)
        simp only [hr, ↓reduceDIte, inHorizEdge_def, hdelr]; ring
      · have heer0 : eer e p = 0 := by
          rcases p with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
        simp [hr, heer0]
    have hs_part : (if hs : 1 ≤ p.2 then
          ees e p * treeExpect e (pathEdgeSum h (inVertEdge p hp.1 hp.2 hs).1) else 0) =
        ees e p * (treeExpect e (pathEdgeSum h p) -
          dels (fun q ↦ treeExpect e (pathEdgeSum h q)) p) := by
      by_cases hs : 1 ≤ p.2
      · have hdels : dels (fun q ↦ treeExpect e (pathEdgeSum h q)) p =
            treeExpect e (pathEdgeSum h p) - treeExpect e (pathEdgeSum h (p.1, p.2 - 1)) := by
          simpa [Nat.sub_add_cancel hs] using
            dels_succ_snd (fun q ↦ treeExpect e (pathEdgeSum h q))
              (r := p.1) (s := p.2 - 1) (by omega)
        simp only [hs, ↓reduceDIte, inVertEdge_def, hdels]; ring
      · have hees0 : ees e p = 0 := by
          rcases p with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
        simp [hs, hees0]
    rw [hr_part, hs_part] at hexp
    have hsum_ee : (eer e p + ees e p) * treeExpect e (pathEdgeSum h p) =
        treeExpect e (pathEdgeSum h p) := by rw [eer_add_ees he hp.1 hp.2, one_mul]
    linarith
  · have her0 : er e p = 0 := by
      rw [er_def]; split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hp
      all_goals rfl
    have hes0 : es e p = 0 := by
      rw [es_def]; split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hp
      all_goals rfl
    have hin0 : incomingEdgeVal h p = fun _ ↦ 0 :=
      funext fun T ↦ dite_eq_right_iff.mpr fun h' ↦ absurd h' hp
    rw [hin0, treeExpect_const he, eer_def, ees_def, her0, hes0]; simp

/-- Expected path edge sum $\mathbb{E}[P^{r,s} h]$ equals the expected path target-vertex sum of
the normalized incoming average $\frac{e_{k,l}}{e_{k,l}+\dot{e}_{k,l}} h_{k,l} +
\frac{\dot{e}_{k,l}}{e_{k,l}+\dot{e}_{k,l}} \dot{h}_{k,l}$. -/
theorem treeExpect_pathEdgeSum_eq_pathVertexSum {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (h : TreeEdge N → ℝ) (p : ℕ × ℕ) :
    treeExpect e (pathEdgeSum h p) =
      treeExpect e (pathVertexSum (fun q ↦ eer e q * edgeValR h q + ees e q * edgeValS h q) p) := by
  let g : ℕ × ℕ → ℝ := fun q ↦ eer e q * edgeValR h q + ees e q * edgeValS h q
  let h' : TreeEdge N → ℝ := fun f ↦ g f.2
  suffices ∀ n : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = n →
      treeExpect e (pathEdgeSum h q) = treeExpect e (pathEdgeSum h' q) by
    exact this (p.1 + p.2) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hqn
    by_cases hq : q ∈ omegaLe N ∧ 2 ≤ q.1 + q.2
    · have hin_eq : treeExpect e (incomingEdgeVal h q) = treeExpect e (incomingEdgeVal h' q) := by
        rw [treeExpect_incomingEdgeVal he h q, treeExpect_incomingEdgeVal he h' q]
        have hr_eq : eer e q * edgeValR h' q = eer e q * g q := by
          by_cases hr : 1 ≤ q.1
          · simp [edgeValR_def, er_def, hq.1, hq.2, hr, h', inHorizEdge_def]
          · have : eer e q = 0 := by
              rcases q with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
            simp [this]
        have hs_eq : ees e q * edgeValS h' q = ees e q * g q := by
          by_cases hs : 1 ≤ q.2
          · simp [edgeValS_def, es_def, hq.1, hq.2, hs, h', inVertEdge_def]
          · have : ees e q = 0 := by
              rcases q with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
            simp [this]
        rw [hr_eq, hs_eq, ← add_mul, eer_add_ees he hq.1 hq.2, one_mul]
      have hdiff1 := treeExpect_incomingEdgeVal_eq_diff he h q
      have hdiff2 := treeExpect_incomingEdgeVal_eq_diff he h' q
      have hsum_ee := eer_add_ees he hq.1 hq.2
      have hprev_r : eer e q * delr (fun u ↦ treeExpect e (pathEdgeSum h u)) q -
          eer e q * treeExpect e (pathEdgeSum h q) =
          eer e q * delr (fun u ↦ treeExpect e (pathEdgeSum h' u)) q -
            eer e q * treeExpect e (pathEdgeSum h' q) := by
        by_cases hr : 1 ≤ q.1
        · have hd1 : delr (fun u ↦ treeExpect e (pathEdgeSum h u)) q =
              treeExpect e (pathEdgeSum h q) - treeExpect e (pathEdgeSum h (q.1 - 1, q.2)) := by
            simpa [Nat.sub_add_cancel hr] using
              delr_succ_fst (fun u ↦ treeExpect e (pathEdgeSum h u))
                (r := q.1 - 1) (s := q.2) (by omega)
          have hd2 : delr (fun u ↦ treeExpect e (pathEdgeSum h' u)) q =
              treeExpect e (pathEdgeSum h' q) - treeExpect e (pathEdgeSum h' (q.1 - 1, q.2)) := by
            simpa [Nat.sub_add_cancel hr] using
              delr_succ_fst (fun u ↦ treeExpect e (pathEdgeSum h' u))
                (r := q.1 - 1) (s := q.2) (by omega)
          have ih_r := ih (q.1 - 1 + q.2) (by omega) (q.1 - 1, q.2) rfl
          rw [hd1, hd2, ih_r]; ring
        · have : eer e q = 0 := by
            rcases q with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
          simp [this]
      have hprev_s : ees e q * dels (fun u ↦ treeExpect e (pathEdgeSum h u)) q -
          ees e q * treeExpect e (pathEdgeSum h q) =
          ees e q * dels (fun u ↦ treeExpect e (pathEdgeSum h' u)) q -
            ees e q * treeExpect e (pathEdgeSum h' q) := by
        by_cases hs : 1 ≤ q.2
        · have hd1 : dels (fun u ↦ treeExpect e (pathEdgeSum h u)) q =
              treeExpect e (pathEdgeSum h q) - treeExpect e (pathEdgeSum h (q.1, q.2 - 1)) := by
            simpa [Nat.sub_add_cancel hs] using
              dels_succ_snd (fun u ↦ treeExpect e (pathEdgeSum h u))
                (r := q.1) (s := q.2 - 1) (by omega)
          have hd2 : dels (fun u ↦ treeExpect e (pathEdgeSum h' u)) q =
              treeExpect e (pathEdgeSum h' q) - treeExpect e (pathEdgeSum h' (q.1, q.2 - 1)) := by
            simpa [Nat.sub_add_cancel hs] using
              dels_succ_snd (fun u ↦ treeExpect e (pathEdgeSum h' u))
                (r := q.1) (s := q.2 - 1) (by omega)
          have ih_s := ih (q.1 + (q.2 - 1)) (by omega) (q.1, q.2 - 1) rfl
          rw [hd1, hd2, ih_s]; ring
        · have : ees e q = 0 := by
            rcases q with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
          simp [this]
      have hcomb1 : (eer e q + ees e q) * treeExpect e (pathEdgeSum h q) =
          eer e q * treeExpect e (pathEdgeSum h q) +
            ees e q * treeExpect e (pathEdgeSum h q) := by ring
      have hcomb2 : (eer e q + ees e q) * treeExpect e (pathEdgeSum h' q) =
          eer e q * treeExpect e (pathEdgeSum h' q) +
            ees e q * treeExpect e (pathEdgeSum h' q) := by ring
      rw [hsum_ee, one_mul] at hcomb1 hcomb2
      linarith
    · have hp1 : pathEdgeSum h q = fun _ ↦ 0 :=
        funext fun T ↦ by simp [pathEdgeSum_def, treePath_of_not_two_le T hq]
      have hp2 : pathEdgeSum h' q = fun _ ↦ 0 :=
        funext fun T ↦ by simp [pathEdgeSum_def, treePath_of_not_two_le T hq]
      rw [hp1, hp2]

/-- Forward step identity for expected subtree sums:
$g_{r,s} = \mathbb{E}[T_{r,s} g] -
\frac{e_{r+1,s}}{e_{r+1,s}+\dot{e}_{r+1,s}} \mathbb{E}[T_{r+1,s} g] -
\frac{\dot{e}_{r,s+1}}{e_{r,s+1}+\dot{e}_{r,s+1}} \mathbb{E}[T_{r,s+1} g]$ on $\Omega_{\le N}$. -/
theorem subtreeVertexSum_expect_step {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (g : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    g p = treeExpect e (subtreeVertexSum g p) -
      eer e (p.1 + 1, p.2) * treeExpect e (subtreeVertexSum g (p.1 + 1, p.2)) -
      ees e (p.1, p.2 + 1) * treeExpect e (subtreeVertexSum g (p.1, p.2 + 1)) := by
  classical
  have hp_ge1 := (mem_omegaLe_iff.mp hp).1
  by_cases hlt : p.1 + p.2 < N
  · have hp1 : (p.1 + 1, p.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have hp2 : (p.1, p.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    let fh := inHorizEdge (p.1 + 1, p.2) hp1 (by omega) (by omega)
    let fv := inVertEdge (p.1, p.2 + 1) hp2 (by omega) (by omega)
    have hfh_fst : fh.1 = p := by simp [fh, inHorizEdge_def]
    have hfv_fst : fv.1 = p := by simp [fv, inVertEdge_def]
    have hpoint : ∀ T : SpanningTree N, subtreeVertexSum g p T =
        g p + (if fh ∈ T.edges then subtreeVertexSum g (p.1 + 1, p.2) T else 0) +
          (if fv ∈ T.edges then subtreeVertexSum g (p.1, p.2 + 1) T else 0) := by
      intro T
      let A := if fh ∈ T.edges then treeSubtree T (p.1 + 1, p.2) else ∅
      let B := if fv ∈ T.edges then treeSubtree T (p.1, p.2 + 1) else ∅
      have hset : treeSubtree T p = insert p (A ∪ B) := by
        ext q
        simp only [mem_treeSubtree_iff, hp, true_and, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hq_om, rfl | ⟨f, hf, hfp⟩⟩
          · exact Or.inl rfl
          · right
            have hf_in : f ∈ T.edges := treePath_subset_edges T q hf
            rcases f.snd_eq with hsnd | hsnd
            · have hf_eq : f = fh := by ext <;> simp [fh, inHorizEdge_def, hsnd, hfp]
              have hfh_in : fh ∈ T.edges := hf_eq ▸ hf_in
              have hq_sub : q ∈ treeSubtree T (p.1 + 1, p.2) :=
                (mem_treePath_iff_mem_treeSubtree T hfh_in hq_om).mp (hf_eq ▸ hf)
              exact Or.inl (by simp [A, hfh_in, hq_sub])
            · have hf_eq : f = fv := by ext <;> simp [fv, inVertEdge_def, hsnd, hfp]
              have hfv_in : fv ∈ T.edges := hf_eq ▸ hf_in
              have hq_sub : q ∈ treeSubtree T (p.1, p.2 + 1) :=
                (mem_treePath_iff_mem_treeSubtree T hfv_in hq_om).mp (hf_eq ▸ hf)
              exact Or.inr (by simp [B, hfv_in, hq_sub])
        · rintro (rfl | hA | hB)
          · exact ⟨hp, Or.inl rfl⟩
          · by_cases hh : fh ∈ T.edges
            · simp only [A, hh, ↓reduceIte] at hA
              have hq_om := (mem_treeSubtree_iff.mp hA).2.1
              exact ⟨hq_om, Or.inr ⟨fh,
                (mem_treePath_iff_mem_treeSubtree T hh hq_om).mpr hA, hfh_fst⟩⟩
            · simp [A, hh] at hA
          · by_cases hv : fv ∈ T.edges
            · simp only [B, hv, ↓reduceIte] at hB
              have hq_om := (mem_treeSubtree_iff.mp hB).2.1
              exact ⟨hq_om, Or.inr ⟨fv,
                (mem_treePath_iff_mem_treeSubtree T hv hq_om).mpr hB, hfv_fst⟩⟩
            · simp [B, hv] at hB
      have hp_notMem : p ∉ A ∪ B := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hA | hB
        · by_cases hh : fh ∈ T.edges
          · simp only [A, hh, ↓reduceIte] at hA
            have := sum_ge_of_mem_treeSubtree T hA; omega
          · simp [A, hh] at hA
        · by_cases hv : fv ∈ T.edges
          · simp only [B, hv, ↓reduceIte] at hB
            have := sum_ge_of_mem_treeSubtree T hB; omega
          · simp [B, hv] at hB
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro q hA hB
        by_cases hh : fh ∈ T.edges <;> by_cases hv : fv ∈ T.edges
        · simp only [A, B, hh, hv, ↓reduceIte] at hA hB
          have hq_om := (mem_treeSubtree_iff.mp hA).2.1
          have h1 := (mem_treePath_iff_mem_treeSubtree T hh hq_om).mpr hA
          have h2 := (mem_treePath_iff_mem_treeSubtree T hv hq_om).mpr hB
          have heq := eq_of_mem_treePath_same_sum T h1 h2
            (by simp [fh, fv, inHorizEdge_def, inVertEdge_def]; omega)
          have hsnd := congrArg (fun x ↦ x.2.1) heq
          simp [fh, fv, inHorizEdge_def, inVertEdge_def] at hsnd
        all_goals simp [A, B, hh, hv] at hA hB
      rw [subtreeVertexSum_def, hset, Finset.sum_insert hp_notMem, Finset.sum_union hdisj]
      have hsumA : ∑ q ∈ A, g q =
          if fh ∈ T.edges then subtreeVertexSum g (p.1 + 1, p.2) T else 0 := by
        dsimp [A]; split_ifs <;> simp [subtreeVertexSum_def]
      have hsumB : ∑ q ∈ B, g q =
          if fv ∈ T.edges then subtreeVertexSum g (p.1, p.2 + 1) T else 0 := by
        dsimp [B]; split_ifs <;> simp [subtreeVertexSum_def]
      rw [hsumA, hsumB]; ring
    have hexp := congrArg (treeExpect e) (funext hpoint)
    rw [treeExpect_add, treeExpect_add, treeExpect_const he,
      treeExpect_ite_mem_eq he (f₀ := fh) (F := subtreeVertexSum g (p.1 + 1, p.2))
        (fun T₁ T₂ hT ↦ congrArg (fun s ↦ ∑ q ∈ s, g q)
          (treeSubtree_congr_of_ge (m := p.1 + 1 + p.2) le_rfl
            fun f hf ↦ hT f (by intro hfp; rw [hfp, inHorizEdge_snd] at hf; omega))),
      treeExpect_ite_mem_eq he (f₀ := fv) (F := subtreeVertexSum g (p.1, p.2 + 1))
        (fun T₁ T₂ hT ↦ congrArg (fun s ↦ ∑ q ∈ s, g q)
          (treeSubtree_congr_of_ge (m := p.1 + (p.2 + 1)) le_rfl
            fun f hf ↦ hT f (by intro hfp; rw [hfp, inVertEdge_snd] at hf; omega)))]
      at hexp
    have heer : e fh / (er e fh.2 + es e fh.2) = eer e (p.1 + 1, p.2) :=
      eer_of_inHorizEdge he fh (by simp [fh, inHorizEdge_def])
    have hees : e fv / (er e fv.2 + es e fv.2) = ees e (p.1, p.2 + 1) :=
      ees_of_inVertEdge he fv (by simp [fv, inVertEdge_def])
    rw [heer, hees] at hexp
    linarith
  · have hN : p.1 + p.2 = N := by have := (mem_omegaLe_iff.mp hp).2; omega
    have hsub : ∀ T : SpanningTree N, subtreeVertexSum g p T = g p :=
      fun T ↦ by simp [subtreeVertexSum_def, treeSubtree_of_sum_eq T hp hN]
    have hp1_not : (p.1 + 1, p.2) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
    have hp2_not : (p.1, p.2 + 1) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
    have heer0 : eer e (p.1 + 1, p.2) = 0 := by simp [eer_def, er_def, es_def, hp1_not]
    have hees0 : ees e (p.1, p.2 + 1) = 0 := by simp [ees_def, er_def, es_def, hp2_not]
    rw [show subtreeVertexSum g p = fun _ ↦ g p from funext hsub, treeExpect_const he,
      heer0, hees0]
    ring

/-- Telescoping representation $g_{r,s} = \mathbb{E}[T_{r,s}(g_{k,l} -
\frac{e_{k+1,l}}{e_{k+1,l}+\dot{e}_{k+1,l}} g_{k+1,l} -
\frac{\dot{e}_{k,l+1}}{e_{k,l+1}+\dot{e}_{k,l+1}} g_{k,l+1})]$ on $\Omega_{\le N}$. -/
theorem subtreeVertexSum_expect_telescope {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (g : ℕ × ℕ → ℝ) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    g p = treeExpect e (subtreeVertexSum
      (fun q ↦ g q - eer e (q.1 + 1, q.2) * g (q.1 + 1, q.2) -
        ees e (q.1, q.2 + 1) * g (q.1, q.2 + 1)) p) := by
  let g' : ℕ × ℕ → ℝ :=
    fun q ↦ g q - eer e (q.1 + 1, q.2) * g (q.1 + 1, q.2) -
      ees e (q.1, q.2 + 1) * g (q.1, q.2 + 1)
  suffices ∀ m : ℕ, ∀ q ∈ omegaLe N, N - (q.1 + q.2) = m →
      g q = treeExpect e (subtreeVertexSum g' q) by
    exact this (N - (p.1 + p.2)) p hp rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro q hq hqm
    have hstep := subtreeVertexSum_expect_step he g' hq
    by_cases hlt : q.1 + q.2 < N
    · have hq1 : (q.1 + 1, q.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      have hq2 : (q.1, q.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
      have ih1 := ih (N - (q.1 + 1 + q.2)) (by omega) (q.1 + 1, q.2) hq1 rfl
      have ih2 := ih (N - (q.1 + (q.2 + 1))) (by omega) (q.1, q.2 + 1) hq2 rfl
      rw [← ih1, ← ih2] at hstep
      dsimp [g'] at hstep
      linarith
    · have hN : q.1 + q.2 = N := by have := (mem_omegaLe_iff.mp hq).2; omega
      have hq1_not : (q.1 + 1, q.2) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
      have hq2_not : (q.1, q.2 + 1) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
      have heer0 : eer e (q.1 + 1, q.2) = 0 := by simp [eer_def, er_def, es_def, hq1_not]
      have hees0 : ees e (q.1, q.2 + 1) = 0 := by simp [ees_def, er_def, es_def, hq2_not]
      dsimp [g'] at hstep
      rw [heer0, hees0] at hstep
      linarith

private lemma pathEdgeSum_edgeDiff_eq {N : ℕ} (T : SpanningTree N) {g : ℕ × ℕ → ℝ}
    (hg10 : g (1, 0) = 0) (hg01 : g (0, 1) = 0) {p : ℕ × ℕ} (hp : p ∈ omegaLe N) :
    pathEdgeSum (edgeDiff g) p T = g p := by
  suffices ∀ n : ℕ, ∀ q : ℕ × ℕ, q.1 + q.2 = n → q ∈ omegaLe N →
      pathEdgeSum (edgeDiff g) q T = g q by
    exact this (p.1 + p.2) p rfl hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hqn hq
    by_cases hq2 : 2 ≤ q.1 + q.2
    · let eq := T.inEdge hq hq2
      have hs : eq.1.1 + eq.1.2 + 1 = q.1 + q.2 := by
        have := eq.snd_sum; rw [T.inEdge_snd hq hq2] at this; omega
      rw [pathEdgeSum_def, treePath_of_two_le T hq hq2,
        Finset.sum_insert (inEdge_notMem_treePath_fst T hq hq2), ← pathEdgeSum_def,
        ih (eq.1.1 + eq.1.2) (by omega) eq.1 rfl eq.fst_mem, edgeDiff_apply, T.inEdge_snd hq hq2]
      ring
    · have hq1 := (mem_omegaLe_iff.mp hq).1
      rcases q with ⟨r, s⟩
      rcases (by omega : r = 1 ∧ s = 0 ∨ r = 0 ∧ s = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hg10, hg01]

/-- Equivalence between the discrete divergence equation for $1 / f$ on $1 < r + s \le N$ and the
two-branch convex-combination identity $1 / f_{r,s} = \frac{e_{r+1,s}}{e_{r+1,s}+\dot{e}_{r+1,s}}
\frac{1}{f_{r+1,s}} + \frac{\dot{e}_{r,s+1}}{e_{r,s+1}+\dot{e}_{r,s+1}} \frac{1}{f_{r,s+1}}$. -/
theorem div_eer_ees_eq_zero_iff {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {f : ℕ × ℕ → ℝ} {p : ℕ × ℕ} (hp : p ∈ omegaLe N) (h2 : 1 < p.1 + p.2) :
    delr (fun q ↦ eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) p +
        dels (fun q ↦ ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) p = 0 ↔
      1 / f p = eer e (p.1 + 1, p.2) / f (p.1 + 1, p.2) +
        ees e (p.1, p.2 + 1) / f (p.1, p.2 + 1) := by
  let A : ℕ × ℕ → ℝ := fun q ↦ eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)
  let B : ℕ × ℕ → ℝ := fun q ↦ ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)
  have hA : delr A p = A p - eer e p / f p := by
    by_cases hr : 1 ≤ p.1
    · simpa [A, Nat.sub_add_cancel hr] using
        delr_succ_fst A (r := p.1 - 1) (s := p.2) (by omega)
    · rcases p with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega)
      rw [delr_zero_fst_of_pos A (by omega)]; simp
  have hB : dels B p = B p - ees e p / f p := by
    by_cases hs : 1 ≤ p.2
    · simpa [B, Nat.sub_add_cancel hs] using
        dels_succ_snd B (r := p.1) (s := p.2 - 1) (by omega)
    · rcases p with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega)
      rw [dels_zero_snd_of_pos B (by omega)]; simp
  have hsum : eer e p / f p + ees e p / f p = 1 / f p := by
    rw [← add_div, eer_add_ees he hp (by omega)]
  change delr A p + dels B p = 0 ↔ 1 / f p = A p + B p
  rw [hA, hB]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Root-to-vertex weight $N_{r,s} = \sqrt{\mathbb{E}[P^{r,s} g_{k,l}]}$. -/
@[expose]
noncomputable def treeN {N : ℕ} (e : TreeEdge N → ℝ) (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt (treeExpect e (pathVertexSum g p))

lemma treeN_def {N : ℕ} (e : TreeEdge N → ℝ) (g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    treeN e g p = Real.sqrt (treeExpect e (pathVertexSum g p)) := rfl

/-- Subtree weight $M_{r,s} = \sqrt{f_{r,s} \mathbb{E}[T_{r,s} g_{k,l}]}$. -/
@[expose]
noncomputable def treeM {N : ℕ} (e : TreeEdge N → ℝ) (f g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt (f p * treeExpect e (subtreeVertexSum g p))

lemma treeM_def {N : ℕ} (e : TreeEdge N → ℝ) (f g : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    treeM e f g p = Real.sqrt (f p * treeExpect e (subtreeVertexSum g p)) := rfl

private lemma treeN_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {g : ℕ × ℕ → ℝ} (hg : ∀ q ∈ omegaLe N, 0 < g q) {p : ℕ × ℕ}
    (hp : p ∈ omegaLe N) (h2 : 2 ≤ p.1 + p.2) : 0 < treeN e g p := by
  refine Real.sqrt_pos.mpr (Finset.sum_pos (fun T _ ↦ mul_pos (treeProb_pos he T) ?_)
    Finset.univ_nonempty)
  rw [pathVertexSum_def, treePath_of_two_le T hp h2,
    Finset.sum_insert (inEdge_notMem_treePath_fst T hp h2), T.inEdge_snd hp h2]
  exact add_pos_of_pos_of_nonneg (hg p hp)
    (Finset.sum_nonneg fun f _ ↦ (hg f.2 f.snd_mem).le)

private lemma treeM_pos {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {f g : ℕ × ℕ → ℝ} (hf : ∀ q ∈ omegaLe N, 0 < f q) (hg : ∀ q ∈ omegaLe N, 0 < g q)
    {p : ℕ × ℕ} (hp : p ∈ omegaLe N) : 0 < treeM e f g p := by
  refine Real.sqrt_pos.mpr (mul_pos (hf p hp)
    (Finset.sum_pos (fun T _ ↦ mul_pos (treeProb_pos he T) ?_) Finset.univ_nonempty))
  rw [subtreeVertexSum_def]
  exact Finset.sum_pos (fun q hq ↦ hg q (mem_treeSubtree_iff.mp hq).2.1)
    ⟨p, self_mem_treeSubtree T hp⟩

private lemma sq_sub_sq_div_le {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (a ^ 2 - b ^ 2) / a ≤ 2 * (a - b) :=
  (div_le_iff₀ ha).mpr (by nlinarith [sq_nonneg (a - b)])

/-- Discrete Hardy-type estimates $\mathbb{E}[P^{r,s}(g / N)] \le 2 N_{r,s}$ and
$\mathbb{E}[T_{r,s}(g / M)] \le 2 M_{r,s} / f_{r,s}$ on $\Omega_{\le N}$. -/
theorem treeEstimates {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {f g : ℕ × ℕ → ℝ} (hf : ∀ p ∈ omegaLe N, 0 < f p)
    (hf_div : ∀ p ∈ omegaLe N, 1 < p.1 + p.2 → p.1 + p.2 < N →
      delr (fun q ↦ eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) p +
        dels (fun q ↦ ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) p = 0)
    (hg : ∀ p ∈ omegaLe N, 0 < g p) :
    (∀ p ∈ omegaLe N,
      treeExpect e (pathVertexSum (fun q ↦ g q / treeN e g q) p) ≤ 2 * treeN e g p) ∧
    (∀ p ∈ omegaLe N, 2 ≤ p.1 + p.2 →
      treeExpect e (subtreeVertexSum (fun q ↦ g q / treeM e f g q) p) ≤
        2 * treeM e f g p / f p) := by
  constructor
  · intro p hp
    let Nseq := treeN e g
    have hN10 : Nseq (1, 0) = 0 := by
      simp only [Nseq, treeN_def,
        show pathVertexSum g (1, 0) = fun _ ↦ 0 from funext (pathVertexSum_one_zero g),
        treeExpect_const he, Real.sqrt_zero]
    have hN01 : Nseq (0, 1) = 0 := by
      simp only [Nseq, treeN_def,
        show pathVertexSum g (0, 1) = fun _ ↦ 0 from funext (pathVertexSum_zero_one g),
        treeExpect_const he, Real.sqrt_zero]
    have hN_sq : ∀ q, Nseq q ^ 2 = treeExpect e (pathVertexSum g q) := fun q ↦
      Real.sq_sqrt (Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
        (Finset.sum_nonneg fun ed _ ↦ (hg ed.2 ed.snd_mem).le))
    let dN : TreeEdge N → ℝ := edgeDiff Nseq
    have hq_le : ∀ q ∈ omegaLe N, 2 ≤ q.1 + q.2 →
        g q / Nseq q ≤ 2 * (eer e q * edgeValR dN q + ees e q * edgeValS dN q) := by
      intro q hq hq2
      have hNq_pos : 0 < Nseq q := treeN_pos he hg hq hq2
      let hg_edge : TreeEdge N → ℝ := fun ed ↦ g ed.2
      have hg_eq : g q = treeExpect e (incomingEdgeVal hg_edge q) := by
        rw [treeExpect_incomingEdgeVal he hg_edge q]
        have hr_eq : eer e q * edgeValR hg_edge q = eer e q * g q := by
          by_cases hr : 1 ≤ q.1
          · simp [edgeValR_def, er_def, hq, hq2, hr, hg_edge, inHorizEdge_def]
          · rcases q with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
        have hs_eq : ees e q * edgeValS hg_edge q = ees e q * g q := by
          by_cases hs : 1 ≤ q.2
          · simp [edgeValS_def, es_def, hq, hq2, hs, hg_edge, inVertEdge_def]
          · rcases q with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
        rw [hr_eq, hs_eq, ← add_mul, eer_add_ees he hq hq2, one_mul]
      rw [hg_eq, treeExpect_incomingEdgeVal_eq_diff he hg_edge q]
      have hN_sq_fun : (fun u ↦ treeExpect e (pathEdgeSum hg_edge u)) = fun u ↦ Nseq u ^ 2 :=
        funext fun u ↦ (hN_sq u).symm
      rw [hN_sq_fun, add_div, mul_div_assoc, mul_div_assoc]
      have hr_le : eer e q * (delr (fun u ↦ Nseq u ^ 2) q / Nseq q) ≤
          2 * (eer e q * edgeValR dN q) := by
        by_cases hr : 1 ≤ q.1
        · have hd : delr (fun u ↦ Nseq u ^ 2) q = Nseq q ^ 2 - Nseq (q.1 - 1, q.2) ^ 2 := by
            simpa [Nat.sub_add_cancel hr] using
              delr_succ_fst (fun u ↦ Nseq u ^ 2) (r := q.1 - 1) (s := q.2) (by omega)
          have hed : edgeValR dN q = Nseq q - Nseq (q.1 - 1, q.2) := by
            simp [dN, edgeValR_def, er_def, hq, hq2, hr, inHorizEdge_def]
          rw [hd, hed, show 2 * (eer e q * (Nseq q - Nseq (q.1 - 1, q.2))) =
            eer e q * (2 * (Nseq q - Nseq (q.1 - 1, q.2))) by ring]
          exact mul_le_mul_of_nonneg_left (sq_sub_sq_div_le hNq_pos _) (eer_nonneg he q)
        · rcases q with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
      have hs_le : ees e q * (dels (fun u ↦ Nseq u ^ 2) q / Nseq q) ≤
          2 * (ees e q * edgeValS dN q) := by
        by_cases hs : 1 ≤ q.2
        · have hd : dels (fun u ↦ Nseq u ^ 2) q = Nseq q ^ 2 - Nseq (q.1, q.2 - 1) ^ 2 := by
            simpa [Nat.sub_add_cancel hs] using
              dels_succ_snd (fun u ↦ Nseq u ^ 2) (r := q.1) (s := q.2 - 1) (by omega)
          have hed : edgeValS dN q = Nseq q - Nseq (q.1, q.2 - 1) := by
            simp [dN, edgeValS_def, es_def, hq, hq2, hs, inVertEdge_def]
          rw [hd, hed, show 2 * (ees e q * (Nseq q - Nseq (q.1, q.2 - 1))) =
            ees e q * (2 * (Nseq q - Nseq (q.1, q.2 - 1))) by ring]
          exact mul_le_mul_of_nonneg_left (sq_sub_sq_div_le hNq_pos _) (ees_nonneg he q)
        · rcases q with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
      linarith
    calc
      treeExpect e (pathVertexSum (fun q ↦ g q / Nseq q) p)
          ≤ treeExpect e (fun T ↦ 2 * pathVertexSum
              (fun q ↦ eer e q * edgeValR dN q + ees e q * edgeValS dN q) p T) := by
            refine treeExpect_mono he fun T ↦ ?_
            rw [pathVertexSum_def, pathVertexSum_def, Finset.mul_sum]
            exact Finset.sum_le_sum fun ed _ ↦ hq_le ed.2 ed.snd_mem ed.two_le_snd_sum
      _ = 2 * treeExpect e (pathEdgeSum dN p) := by
            rw [treeExpect_const_mul, ← treeExpect_pathEdgeSum_eq_pathVertexSum he]
      _ = 2 * Nseq p := by
            rw [show pathEdgeSum dN p = fun _ ↦ Nseq p from
              funext fun T ↦ pathEdgeSum_edgeDiff_eq T hN10 hN01 hp, treeExpect_const he]
  · intro p hp h2
    let Mseq := treeM e f g
    have hM_sq : ∀ q ∈ omegaLe N, Mseq q ^ 2 = f q * treeExpect e (subtreeVertexSum g q) := by
      intro q hq
      exact Real.sq_sqrt (mul_nonneg (hf q hq).le (Finset.sum_nonneg fun T _ ↦
        mul_nonneg (treeProb_pos he T).le
          (Finset.sum_nonneg fun u hu ↦ (hg u (mem_treeSubtree_iff.mp hu).2.1).le)))
    have hq_le : ∀ q ∈ omegaLe N, 2 ≤ q.1 + q.2 →
        g q / Mseq q ≤ 2 * (Mseq q / f q -
          eer e (q.1 + 1, q.2) * (Mseq (q.1 + 1, q.2) / f (q.1 + 1, q.2)) -
          ees e (q.1, q.2 + 1) * (Mseq (q.1, q.2 + 1) / f (q.1, q.2 + 1))) := by
      intro q hq hq2
      have hMq_pos : 0 < Mseq q := treeM_pos he hf hg hq
      by_cases hlt : q.1 + q.2 < N
      · have hq1 : (q.1 + 1, q.2) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
        have hq2' : (q.1, q.2 + 1) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
        have hdiv := (div_eer_ees_eq_zero_iff he hq (by omega)).mp (hf_div q hq (by omega) hlt)
        have hstep := subtreeVertexSum_expect_step he g hq
        have hE0 : treeExpect e (subtreeVertexSum g q) = Mseq q ^ 2 * (1 / f q) := by
          rw [hM_sq q hq]; field_simp [(hf q hq).ne']
        have hE1 : treeExpect e (subtreeVertexSum g (q.1 + 1, q.2)) =
            Mseq (q.1 + 1, q.2) ^ 2 / f (q.1 + 1, q.2) := by
          rw [hM_sq _ hq1]; field_simp [(hf _ hq1).ne']
        have hE2 : treeExpect e (subtreeVertexSum g (q.1, q.2 + 1)) =
            Mseq (q.1, q.2 + 1) ^ 2 / f (q.1, q.2 + 1) := by
          rw [hM_sq _ hq2']; field_simp [(hf _ hq2').ne']
        have hg_rew : g q / Mseq q =
            (eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) *
                ((Mseq q ^ 2 - Mseq (q.1 + 1, q.2) ^ 2) / Mseq q) +
              (ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) *
                ((Mseq q ^ 2 - Mseq (q.1, q.2 + 1) ^ 2) / Mseq q) := by
          rw [hstep, hE0, hdiv, hE1, hE2]; ring
        have h1 := mul_le_mul_of_nonneg_left (sq_sub_sq_div_le hMq_pos (Mseq (q.1 + 1, q.2)))
          (div_nonneg (eer_nonneg he (q.1 + 1, q.2)) (hf _ hq1).le)
        have h2' := mul_le_mul_of_nonneg_left (sq_sub_sq_div_le hMq_pos (Mseq (q.1, q.2 + 1)))
          (div_nonneg (ees_nonneg he (q.1, q.2 + 1)) (hf _ hq2').le)
        have hcomb : 2 * (Mseq q / f q -
            eer e (q.1 + 1, q.2) * (Mseq (q.1 + 1, q.2) / f (q.1 + 1, q.2)) -
            ees e (q.1, q.2 + 1) * (Mseq (q.1, q.2 + 1) / f (q.1, q.2 + 1))) =
            (eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) * (2 * (Mseq q - Mseq (q.1 + 1, q.2))) +
              (ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) *
                (2 * (Mseq q - Mseq (q.1, q.2 + 1))) := by
          have hm : Mseq q / f q = Mseq q * (1 / f q) := by ring
          rw [hm, hdiv]; ring
        rw [hg_rew, hcomb]; linarith
      · have hN : q.1 + q.2 = N := by have := (mem_omegaLe_iff.mp hq).2; omega
        have hsub : ∀ T : SpanningTree N, subtreeVertexSum g q T = g q :=
          fun T ↦ by simp [subtreeVertexSum_def, treeSubtree_of_sum_eq T hq hN]
        have hMq_eq : Mseq q ^ 2 = f q * g q := by
          rw [hM_sq q hq, show subtreeVertexSum g q = fun _ ↦ g q from funext hsub,
            treeExpect_const he]
        have hq1_not : (q.1 + 1, q.2) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
        have hq2_not : (q.1, q.2 + 1) ∉ omegaLe N := by simp [mem_omegaLe_iff]; omega
        have heer0 : eer e (q.1 + 1, q.2) = 0 := by simp [eer_def, er_def, es_def, hq1_not]
        have hees0 : ees e (q.1, q.2 + 1) = 0 := by simp [ees_def, er_def, es_def, hq2_not]
        have hgf : g q / Mseq q = Mseq q / f q := by
          field_simp [hMq_pos.ne', (hf q hq).ne']; linarith
        have hpos : 0 < Mseq q / f q := div_pos hMq_pos (hf q hq)
        rw [hgf, heer0, hees0]; linarith
    calc
      treeExpect e (subtreeVertexSum (fun q ↦ g q / Mseq q) p)
          ≤ treeExpect e (fun T ↦ 2 * subtreeVertexSum
              (fun q ↦ Mseq q / f q -
                eer e (q.1 + 1, q.2) * (Mseq (q.1 + 1, q.2) / f (q.1 + 1, q.2)) -
                ees e (q.1, q.2 + 1) * (Mseq (q.1, q.2 + 1) / f (q.1, q.2 + 1))) p T) := by
            refine treeExpect_mono he fun T ↦ ?_
            rw [subtreeVertexSum_def, subtreeVertexSum_def, Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq ↦ hq_le q (mem_treeSubtree_iff.mp hq).2.1 ?_
            exact h2.trans (sum_ge_of_mem_treeSubtree T hq)
      _ = 2 * (Mseq p / f p) := by
            rw [treeExpect_const_mul,
              ← subtreeVertexSum_expect_telescope he (fun q ↦ Mseq q / f q) hp]
      _ = 2 * Mseq p / f p := by ring

/-- Discrete Fubini theorem exchanging expected path sums $\mathbb{E}[P^{r,s} h]$ and expected
subtree sums $\mathbb{E}[T_{r,s} g]$ over $\{2 \le r + s \le N\}$. -/
theorem treeExpect_fubini {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    (g : ℕ × ℕ → ℝ) (h : TreeEdge N → ℝ) :
    ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        treeExpect e (pathEdgeSum h p) * g p =
      ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        (eer e p * edgeValR h p + ees e p * edgeValS h p) *
          treeExpect e (subtreeVertexSum g p) := by
  classical
  let V₂ := (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2)
  have hTree_swap : ∀ T : SpanningTree N,
      ∑ p ∈ V₂, pathEdgeSum h p T * g p =
        ∑ q ∈ V₂, incomingEdgeVal h q T * subtreeVertexSum g q T := by
    intro T
    have h1 : ∑ p ∈ V₂, pathEdgeSum h p T * g p =
        ∑ p ∈ V₂, ∑ f ∈ T.edges, if f ∈ treePath T p then h f * g p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hfilt : T.edges.filter (fun f ↦ f ∈ treePath T p) = treePath T p := by
        ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hf ↦ treePath_subset_edges T p hf
      rw [pathEdgeSum_def, Finset.sum_mul, ← Finset.sum_filter, hfilt]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ f ∈ T.edges, ∑ p ∈ V₂, (if f ∈ treePath T p then h f * g p else 0) =
        ∑ f ∈ T.edges, h f * subtreeVertexSum g f.2 T := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hfilt : V₂.filter (fun p ↦ f ∈ treePath T p) = treeSubtree T f.2 := by
        ext p; simp only [V₂, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp_om, _⟩, hfp⟩
          exact (mem_treePath_iff_mem_treeSubtree T hf hp_om).mp hfp
        · intro hsub
          have hp_om := (mem_treeSubtree_iff.mp hsub).2.1
          exact ⟨⟨hp_om, f.two_le_snd_sum.trans (sum_ge_of_mem_treeSubtree T hsub)⟩,
            (mem_treePath_iff_mem_treeSubtree T hf hp_om).mpr hsub⟩
      rw [← Finset.sum_filter, hfilt, subtreeVertexSum_def, Finset.mul_sum]
    rw [h2]
    refine Finset.sum_bij (fun f _ ↦ f.2)
      (fun f _ ↦ Finset.mem_filter.mpr ⟨f.snd_mem, f.two_le_snd_sum⟩)
      (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
        obtain ⟨_, _, huniq⟩ := T.unique_incoming f₁.2 f₁.snd_mem f₁.two_le_snd_sum
        exact (huniq f₁ ⟨hf₁, rfl⟩).trans (huniq f₂ ⟨hf₂, hEq.symm⟩).symm)
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hq1, hq2⟩
        exact ⟨T.inEdge hq1 hq2, T.inEdge_mem hq1 hq2, T.inEdge_snd hq1 hq2⟩)
      fun f hf ↦ ?_
    have hin : incomingEdgeVal h f.2 T = h (T.inEdge f.snd_mem f.two_le_snd_sum) := by
      simp only [incomingEdgeVal_def, f.snd_mem, f.two_le_snd_sum, and_self, ↓reduceDIte]
    rw [hin, ← T.eq_inEdge hf]
  have hLHS : ∑ p ∈ V₂, treeExpect e (pathEdgeSum h p) * g p =
      ∑ q ∈ V₂, treeExpect e (fun T ↦ incomingEdgeVal h q T * subtreeVertexSum g q T) := by
    simp only [treeExpect_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [hTree_swap T]
  rw [hLHS]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rcases Finset.mem_filter.mp hq with ⟨hq_om, hq2⟩
  have hin : (fun T : SpanningTree N ↦ incomingEdgeVal h q T * subtreeVertexSum g q T) =
      fun T ↦ h (T.inEdge hq_om hq2) * subtreeVertexSum g q T := by
    ext T; simp only [incomingEdgeVal_def, hq_om, hq2, and_self, ↓reduceDIte]
  rw [hin, treeExpect_incoming_decomp he hq_om hq2
    (fun f T ↦ h f * subtreeVertexSum g q T)
    (fun _ _ T₁ T₂ hT ↦ congrArg (fun s ↦ _ * ∑ u ∈ s, g u)
      (treeSubtree_congr_of_ge (m := q.1 + q.2) le_rfl
        fun ed hed ↦ hT ed (by intro heq; rw [heq] at hed; omega)))]
  have hr_part : (if hr : 1 ≤ q.1 then
        eer e q * treeExpect e (fun T ↦ h (inHorizEdge q hq_om hq2 hr) * subtreeVertexSum g q T)
      else 0) = eer e q * edgeValR h q * treeExpect e (subtreeVertexSum g q) := by
    by_cases hr : 1 ≤ q.1
    · simp only [hr, ↓reduceDIte, treeExpect_const_mul, edgeValR_def, er_def, hq_om, hq2]; ring
    · simp [hr, edgeValR_def, er_def, hq_om, hq2]
  have hs_part : (if hs : 1 ≤ q.2 then
        ees e q * treeExpect e (fun T ↦ h (inVertEdge q hq_om hq2 hs) * subtreeVertexSum g q T)
      else 0) = ees e q * edgeValS h q * treeExpect e (subtreeVertexSum g q) := by
    by_cases hs : 1 ≤ q.2
    · simp only [hs, ↓reduceDIte, treeExpect_const_mul, edgeValS_def, es_def, hq_om, hq2]; ring
    · simp [hs, edgeValS_def, es_def, hq_om, hq2]
  rw [hr_part, hs_part]; ring

private lemma sq_treeExpect_pathEdgeSum_le {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {φ A B : TreeEdge N → ℝ} (hA : ∀ f, 0 ≤ A f) (hB : ∀ f, 0 ≤ B f)
    (hφ : ∀ f, φ f ^ 2 ≤ A f * B f) (p : ℕ × ℕ) :
    treeExpect e (pathEdgeSum φ p) ^ 2 ≤
      treeExpect e (pathEdgeSum A p) * treeExpect e (pathEdgeSum B p) := by
  let LA := treeExpect e (pathEdgeSum A p)
  let LB := treeExpect e (pathEdgeSum B p)
  let Lφ := treeExpect e (pathEdgeSum φ p)
  have hLA_nn : 0 ≤ LA := Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
    (Finset.sum_nonneg fun f _ ↦ hA f)
  have hLB_nn : 0 ≤ LB := Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
    (Finset.sum_nonneg fun f _ ↦ hB f)
  have hquad : ∀ t : ℝ, 0 < t → 2 * t * |Lφ| ≤ LA + t ^ 2 * LB := by
    intro t ht
    have hpt : ∀ f, |2 * t * φ f| ≤ A f + t ^ 2 * B f := fun f ↦ by
      have hsq : (2 * t * φ f) ^ 2 ≤ (A f + t ^ 2 * B f) ^ 2 :=
        calc
          (2 * t * φ f) ^ 2 = 4 * t ^ 2 * φ f ^ 2 := by ring
          _ ≤ 4 * t ^ 2 * (A f * B f) := mul_le_mul_of_nonneg_left (hφ f) (by positivity)
          _ ≤ (A f + t ^ 2 * B f) ^ 2 := by nlinarith [sq_nonneg (A f - t ^ 2 * B f)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
        (add_nonneg (hA f) (mul_nonneg (sq_nonneg t) (hB f))))
    have hpos_dir : 2 * t * Lφ ≤ LA + t ^ 2 * LB := by
      have h1 : treeExpect e (fun T ↦ 2 * t * pathEdgeSum φ p T) ≤
          treeExpect e (fun T ↦ pathEdgeSum A p T + t ^ 2 * pathEdgeSum B p T) := by
        refine treeExpect_mono he fun T ↦ ?_
        rw [pathEdgeSum_def, pathEdgeSum_def, pathEdgeSum_def, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun f _ ↦ (le_abs_self _).trans (hpt f)
      rwa [treeExpect_const_mul, treeExpect_add, treeExpect_const_mul] at h1
    have hneg_dir : -(2 * t * Lφ) ≤ LA + t ^ 2 * LB := by
      have h1 : treeExpect e (fun T ↦ -(2 * t) * pathEdgeSum φ p T) ≤
          treeExpect e (fun T ↦ pathEdgeSum A p T + t ^ 2 * pathEdgeSum B p T) := by
        refine treeExpect_mono he fun T ↦ ?_
        rw [pathEdgeSum_def, pathEdgeSum_def, pathEdgeSum_def, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun f _ ↦ ?_
        rw [show -(2 * t) * φ f = -(2 * t * φ f) by ring]
        exact (neg_le_abs _).trans (hpt f)
      rw [treeExpect_const_mul, treeExpect_add, treeExpect_const_mul] at h1
      linarith
    rcases abs_cases Lφ with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> linarith
  rcases hLB_nn.eq_or_lt with hLB0 | hLB_pos
  · have hLφ0 : Lφ = 0 := by
      by_contra hne
      have habs : 0 < |Lφ| := abs_pos.mpr hne
      have hq := hquad ((LA + 1) / (2 * |Lφ|)) (by positivity)
      rw [← hLB0, mul_zero, add_zero] at hq
      have hsimp : 2 * ((LA + 1) / (2 * |Lφ|)) * |Lφ| = LA + 1 := by field_simp [habs.ne']
      linarith
    change Lφ ^ 2 ≤ LA * LB
    rw [hLφ0, ← hLB0]; simp
  · by_cases hLφ0 : Lφ = 0
    · change Lφ ^ 2 ≤ LA * LB
      rw [hLφ0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hLA_nn hLB_nn
    · have habs : 0 < |Lφ| := abs_pos.mpr hLφ0
      have hq := hquad (|Lφ| / LB) (div_pos habs hLB_pos)
      have hmul := mul_le_mul_of_nonneg_right hq hLB_pos.le
      have h1 : 2 * (|Lφ| / LB) * |Lφ| * LB = 2 * Lφ ^ 2 := by
        have : |Lφ| * |Lφ| = Lφ ^ 2 := by rw [← sq, sq_abs]
        field_simp [hLB_pos.ne']; linarith
      have h2 : (LA + (|Lφ| / LB) ^ 2 * LB) * LB = LA * LB + Lφ ^ 2 := by
        have : |Lφ| ^ 2 = Lφ ^ 2 := sq_abs Lφ
        field_simp [hLB_pos.ne']; rw [this]
      linarith

/-- Discrete two-dimensional Poincaré inequality on $G_N$ for positive cluster weights $d_{r,s}$
and volume factors $f_{r,s}$ solving the divergence equation on $1 < r + s < N$. -/
theorem hardyInequality {N : ℕ} {e : TreeEdge N → ℝ} (he : ∀ f, 0 < e f)
    {f d u : ℕ × ℕ → ℝ} {K : ℝ}
    (hf : ∀ p ∈ omegaLe N, 0 < f p)
    (hf_div : ∀ p ∈ omegaLe N, 1 < p.1 + p.2 → p.1 + p.2 < N →
      delr (fun q ↦ eer e (q.1 + 1, q.2) / f (q.1 + 1, q.2)) p +
        dels (fun q ↦ ees e (q.1, q.2 + 1) / f (q.1, q.2 + 1)) p = 0)
    (hd : ∀ p ∈ omegaLe N, 0 < d p)
    (hK : ∀ p ∈ omegaLe N,
      treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) p) *
        (f p * treeExpect e (subtreeVertexSum d p)) ≤ K)
    (hu10 : u (1, 0) = 1) (hu01 : u (0, 1) = 1) :
    ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2), d p * psi (u p) ≤
      4 * K * ∑ p ∈ (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2),
        d p * (eer e p * delr (fun q ↦ Real.sqrt (psi (u q))) p ^ 2 +
          ees e p * dels (fun q ↦ Real.sqrt (psi (u q))) p ^ 2) := by
  let V₂ := (omegaLe N).filter (fun q ↦ 2 ≤ q.1 + q.2)
  rcases (by omega : N < 2 ∨ 2 ≤ N) with hNlt | hN2
  · have hV0 : V₂ = ∅ := by
      ext p; simp only [V₂, Finset.mem_filter, mem_omegaLe_iff, Finset.notMem_empty, iff_false]
      omega
    simp [V₂, hV0]
  · have h20 : (2, 0) ∈ omegaLe N := mem_omegaLe_iff.mpr ⟨by omega, by omega⟩
    have hfd_pos : ∀ q ∈ omegaLe N, 0 < 1 / (f q * d q) :=
      fun q hq ↦ one_div_pos.mpr (mul_pos (hf q hq) (hd q hq))
    let Nseq := treeN e (fun q ↦ 1 / (f q * d q))
    let Mseq := treeM e f d
    have hK_nn : 0 ≤ K := by
      have h0 : 0 ≤ treeExpect e (pathVertexSum (fun q ↦ 1 / (f q * d q)) (2, 0)) *
          (f (2, 0) * treeExpect e (subtreeVertexSum d (2, 0))) :=
        mul_nonneg (Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
          (Finset.sum_nonneg fun ed _ ↦ (hfd_pos ed.2 ed.snd_mem).le))
          (mul_nonneg (hf _ h20).le (Finset.sum_nonneg fun T _ ↦
            mul_nonneg (treeProb_pos he T).le
              (Finset.sum_nonneg fun q hq ↦ (hd q (mem_treeSubtree_iff.mp hq).2.1).le)))
      exact h0.trans (hK (2, 0) h20)
    have hNM_le : ∀ q ∈ omegaLe N, Nseq q * Mseq q ≤ Real.sqrt K := by
      intro q hq
      have h1 : Nseq q * Mseq q = Real.sqrt
          (treeExpect e (pathVertexSum (fun v ↦ 1 / (f v * d v)) q) *
            (f q * treeExpect e (subtreeVertexSum d q))) :=
        (Real.sqrt_mul (Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
          (Finset.sum_nonneg fun ed _ ↦ (hfd_pos ed.2 ed.snd_mem).le)) _).symm
      rw [h1]
      exact Real.sqrt_le_sqrt (hK q hq)
    obtain ⟨hEstN, _⟩ := treeEstimates he hf hf_div hfd_pos
    obtain ⟨_, hEstM⟩ := treeEstimates he hf hf_div hd
    let w : ℕ × ℕ → ℝ := fun q ↦ Real.sqrt (psi (u q))
    have hw10 : w (1, 0) = 0 := by simp [w, hu10]
    have hw01 : w (0, 1) = 0 := by simp [w, hu01]
    let A : TreeEdge N → ℝ := fun ed ↦ edgeDiff w ed ^ 2 * d ed.2 * f ed.2 * Nseq ed.2
    let B : TreeEdge N → ℝ := fun ed ↦ (1 / (f ed.2 * d ed.2)) / Nseq ed.2
    have hA_nn : ∀ ed, 0 ≤ A ed := fun ed ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hd ed.2 ed.snd_mem).le) (hf ed.2 ed.snd_mem).le)
      (Real.sqrt_nonneg _)
    have hB_nn : ∀ ed, 0 ≤ B ed := fun ed ↦
      div_nonneg (hfd_pos ed.2 ed.snd_mem).le (Real.sqrt_nonneg _)
    have hw_cs : ∀ ed : TreeEdge N, edgeDiff w ed ^ 2 ≤ A ed * B ed := by
      intro ed
      have hNpos := (treeN_pos he hfd_pos ed.snd_mem ed.two_le_snd_sum).ne'
      have hdpos := (hd ed.2 ed.snd_mem).ne'
      have hfpos := (hf ed.2 ed.snd_mem).ne'
      have hEq : A ed * B ed = edgeDiff w ed ^ 2 := by
        dsimp [A, B, Nseq]; field_simp [hNpos, hdpos, hfpos]
      linarith
    have hstep1 : ∑ p ∈ V₂, d p * psi (u p) ≤
        2 * ∑ p ∈ V₂, treeExpect e (pathEdgeSum A p) * (d p * Nseq p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_om := (Finset.mem_filter.mp hp).1
      have hpsi_eq : psi (u p) = treeExpect e (pathEdgeSum (edgeDiff w) p) ^ 2 := by
        have hw_sq : w p ^ 2 = psi (u p) := Real.sq_sqrt (psi_nonneg (u p))
        have hpath : pathEdgeSum (edgeDiff w) p = fun _ ↦ w p :=
          funext fun T ↦ pathEdgeSum_edgeDiff_eq T hw10 hw01 hp_om
        rw [hpath, treeExpect_const he, hw_sq]
      rw [hpsi_eq]
      have hcs := sq_treeExpect_pathEdgeSum_le he hA_nn hB_nn hw_cs p
      have hB_est : treeExpect e (pathEdgeSum B p) ≤ 2 * Nseq p := hEstN p hp_om
      have hEA_nn : 0 ≤ treeExpect e (pathEdgeSum A p) :=
        Finset.sum_nonneg fun T _ ↦ mul_nonneg (treeProb_pos he T).le
          (Finset.sum_nonneg fun ed _ ↦ hA_nn ed)
      calc
        d p * treeExpect e (pathEdgeSum (edgeDiff w) p) ^ 2
            ≤ d p * (treeExpect e (pathEdgeSum A p) * treeExpect e (pathEdgeSum B p)) :=
              mul_le_mul_of_nonneg_left hcs (hd p hp_om).le
        _ ≤ d p * (treeExpect e (pathEdgeSum A p) * (2 * Nseq p)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_est hEA_nn) (hd p hp_om).le
        _ = 2 * (treeExpect e (pathEdgeSum A p) * (d p * Nseq p)) := by ring
    have hfub := treeExpect_fubini he (fun q ↦ d q * Nseq q) A
    have hA_avg : ∀ p ∈ V₂, eer e p * edgeValR A p + ees e p * edgeValS A p =
        d p * (eer e p * delr w p ^ 2 + ees e p * dels w p ^ 2) * f p * Nseq p := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_om, hp2⟩
      have hr_eq : eer e p * edgeValR A p =
          eer e p * delr w p ^ 2 * d p * f p * Nseq p := by
        by_cases hr : 1 ≤ p.1
        · have hd1 : delr w p = w p - w (p.1 - 1, p.2) := by
            simpa [Nat.sub_add_cancel hr] using
              delr_succ_fst w (r := p.1 - 1) (s := p.2) (by omega)
          simp only [edgeValR_def, er_def, hp_om, hp2, hr, ↓reduceDIte, A, inHorizEdge_def,
            edgeDiff_apply, hd1]
          ring
        · rcases p with ⟨r, s⟩; obtain rfl : r = 0 := (by dsimp at *; omega); simp
      have hs_eq : ees e p * edgeValS A p =
          ees e p * dels w p ^ 2 * d p * f p * Nseq p := by
        by_cases hs : 1 ≤ p.2
        · have hd2 : dels w p = w p - w (p.1, p.2 - 1) := by
            simpa [Nat.sub_add_cancel hs] using
              dels_succ_snd w (r := p.1) (s := p.2 - 1) (by omega)
          simp only [edgeValS_def, es_def, hp_om, hp2, hs, ↓reduceDIte, A, inVertEdge_def,
            edgeDiff_apply, hd2]
          ring
        · rcases p with ⟨r, s⟩; obtain rfl : s = 0 := (by dsimp at *; omega); simp
      rw [hr_eq, hs_eq]; ring
    calc
      ∑ p ∈ V₂, d p * psi (u p)
          ≤ 2 * ∑ p ∈ V₂, treeExpect e (pathEdgeSum A p) * (d p * Nseq p) := hstep1
      _ = 2 * ∑ p ∈ V₂, (eer e p * edgeValR A p + ees e p * edgeValS A p) *
            treeExpect e (subtreeVertexSum (fun q ↦ d q * Nseq q) p) := by rw [hfub]
      _ ≤ 4 * K * ∑ p ∈ V₂, d p * (eer e p * delr w p ^ 2 + ees e p * dels w p ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_om, hp2⟩
            rw [hA_avg p hp]
            have hW_nn : 0 ≤ d p * (eer e p * delr w p ^ 2 + ees e p * dels w p ^ 2) :=
              mul_nonneg (hd p hp_om).le (add_nonneg
                (mul_nonneg (eer_nonneg he p) (sq_nonneg _))
                (mul_nonneg (ees_nonneg he p) (sq_nonneg _)))
            have hSub_le : treeExpect e (subtreeVertexSum (fun q ↦ d q * Nseq q) p) ≤
                Real.sqrt K * (2 * Mseq p / f p) := by
              calc
                treeExpect e (subtreeVertexSum (fun q ↦ d q * Nseq q) p)
                    ≤ treeExpect e (fun T ↦ Real.sqrt K *
                        subtreeVertexSum (fun q ↦ d q / Mseq q) p T) := by
                      refine treeExpect_mono he fun T ↦ ?_
                      rw [subtreeVertexSum_def, subtreeVertexSum_def, Finset.mul_sum]
                      refine Finset.sum_le_sum fun q hq ↦ ?_
                      have hq_om := (mem_treeSubtree_iff.mp hq).2.1
                      have hMq := treeM_pos he hf hd hq_om
                      have hNM := hNM_le q hq_om
                      have hle : Nseq q ≤ Real.sqrt K / Mseq q :=
                        (le_div_iff₀ hMq).mpr (by linarith [hNM])
                      calc
                        d q * Nseq q ≤ d q * (Real.sqrt K / Mseq q) :=
                          mul_le_mul_of_nonneg_left hle (hd q hq_om).le
                        _ = Real.sqrt K * (d q / Mseq q) := by ring
                _ = Real.sqrt K * treeExpect e (subtreeVertexSum (fun q ↦ d q / Mseq q) p) :=
                      treeExpect_const_mul _ _ _
                _ ≤ Real.sqrt K * (2 * Mseq p / f p) :=
                      mul_le_mul_of_nonneg_left (hEstM p hp_om hp2) (Real.sqrt_nonneg _)
            let W := d p * (eer e p * delr w p ^ 2 + ees e p * dels w p ^ 2)
            have hfNp_nn : 0 ≤ f p * Nseq p := mul_nonneg (hf p hp_om).le (Real.sqrt_nonneg _)
            have h2 : f p * Nseq p * (Real.sqrt K * (2 * Mseq p / f p)) =
                2 * Real.sqrt K * (Nseq p * Mseq p) := by
              field_simp [(hf p hp_om).ne']
            have h3 : 2 * Real.sqrt K * (Nseq p * Mseq p) ≤ 2 * K := by
              calc
                2 * Real.sqrt K * (Nseq p * Mseq p)
                    ≤ 2 * Real.sqrt K * Real.sqrt K :=
                      mul_le_mul_of_nonneg_left (hNM_le p hp_om) (by positivity)
                _ = 2 * (Real.sqrt K ^ 2) := by ring
                _ = 2 * K := by rw [Real.sq_sqrt hK_nn]
            calc
              2 * (W * f p * Nseq p *
                  treeExpect e (subtreeVertexSum (fun q ↦ d q * Nseq q) p))
                  = 2 * W * ((f p * Nseq p) *
                      treeExpect e (subtreeVertexSum (fun q ↦ d q * Nseq q) p)) := by ring
              _ ≤ 2 * W * ((f p * Nseq p) * (Real.sqrt K * (2 * Mseq p / f p))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hSub_le hfNp_nn) (by positivity)
              _ = 2 * W * (2 * Real.sqrt K * (Nseq p * Mseq p)) := by rw [h2]
              _ ≤ 2 * W * (2 * K) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = 4 * K * W := by ring


end Papers.arxiv_2609_29891
