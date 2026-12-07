module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian M. Cioabă, Abhay Jayarajan, M.
   Rajesh Kannan, Rahul Roy, "Maximizing the algebraic connectivity of graphs of given order and
   size: a proof of a conjecture of Kolokolnikov", arXiv:2608.09879 (v2),
   https://arxiv.org/abs/2608.09879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09879.Preliminaries
public import Papers.arxiv_2608_09879.MatrixInertia
public import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Non-Uniqueness Maximizer Examples and the $b = 3$ Counterexample (`arXiv:2608.09879v2`)

This module formalizes the extremal non-uniqueness examples from the final remarks and the
complete $b = 3$ counterexample from the appendix of `arXiv:2608.09879v2`:

1. **Non-uniqueness of $K_{2, n - 2}$ at $n = 8, 10$**:
   - The $3$-dimensional binary cube $Q_3$ (`binaryCube3`) on $8$ vertices has $12 = 2(8 - 2)$
     edges, algebraic connectivity $2$, and is not isomorphic to $K_{2, 6}$.
   - The Möbius ladder $M_8$ (`moebiusLadder8`) on $8$ vertices has $12 = 2(8 - 2)$ edges,
     algebraic connectivity $2$, and is isomorphic to neither $K_{2, 6}$ nor $Q_3$.
   - Adding any single edge between distinct non-adjacent vertices of the Petersen graph yields a
     $10$-vertex, $16$-edge ($16 = 2(10 - 2)$) graph with algebraic connectivity $2$ not isomorphic
     to $K_{2, 8}$ (`algebraicConnectivity_petersenGraph_sup_edge`, `petersenPlusEdge`).
2. **Leading-principal-minor diagonal congruence**:
   - Any real symmetric matrix whose leading principal minors $\Delta_1, \dots, \Delta_n$ are all
     nonzero is congruent to $\mathrm{diag}(\Delta_1 / \Delta_0, \dots, \Delta_n / \Delta_{n-1})$
     with $\Delta_0 = 1$ (`isCongruent_diagonal_leadingPrincipalMinor`).
3. **Counterexample for $b = 3$ on $n = 14$ vertices and $m = 33 = 3(14 - 3)$ edges**:
   - The explicit $14$-vertex, $33$-edge graph `appendixGraph` has four independent degree-$4$
     vertices and ten degree-$5$ vertices; Schur-complement reduction and leading principal minors
     $(\Delta_1, \dots, \Delta_{10}) = (1, 1, 1, -2, -9, -18, -17, -16, -7, -3)$ certify
     $a(G) > 3 = a(K_{3, 11})$ (`three_lt_algebraicConnectivity_appendixGraph`,
     `three_lt_maxAlgebraicConnectivity_fourteen_thirtyThree`).

## Main declarations

- **Non-uniqueness examples**: `binaryCube3`, `card_verts_binaryCube3`,
  `algebraicConnectivity_binaryCube3`, `isEmpty_iso_binaryCube3_completeBipartiteGraph`,
  `moebiusLadder8`, `card_verts_moebiusLadder8`, `algebraicConnectivity_moebiusLadder8`,
  `isEmpty_iso_moebiusLadder8_completeBipartiteGraph`, `isEmpty_iso_moebiusLadder8_binaryCube3`,
  `card_verts_petersen`, `algebraicConnectivity_petersenGraph_sup_edge`, `petersenPlusEdge`,
  `algebraicConnectivity_petersenPlusEdge`, `isEmpty_iso_petersenPlusEdge_completeBipartiteGraph`.
- **Leading principal minors**: `leadingPrincipalMinor`, `leadingPrincipalMinor_zero`,
  `leadingPrincipalMinor_full`, `isCongruent_diagonal_leadingPrincipalMinor`.
- **Appendix $b = 3$ counterexample**: `appendixGraph`, `card_verts_appendixGraph`,
  `card_edgeFinset_appendixGraph`, `appendixSchurM1`, `leadingPrincipalMinor_appendixSchurM1`,
  `matrixInertia_appendixSchurM1`, `three_lt_algebraicConnectivity_appendixGraph`,
  `algebraicConnectivity_completeBipartiteGraph_three_eleven_lt_appendixGraph`,
  `three_lt_maxAlgebraicConnectivity_fourteen_thirtyThree`.

## Source correspondence

- Section 6 (`document.tex`, lines 1094–1102): `binaryCube3`, `moebiusLadder8`, `petersenPlusEdge`,
  `algebraicConnectivity_petersenGraph_sup_edge`,
  `algebraicConnectivity_completeBipartiteGraph_lt_maxAlgebraicConnectivity_three`.
- Appendix (`document.tex`, lines 1147–1322): Lemma A.1 (,
  `isCongruent_diagonal_leadingPrincipalMinor`), Table 2 (, `appendixGraph`),
  Schur complement $M_1$ (`appendixSchurM1`), leading principal minors
  (`leadingPrincipalMinor_appendixSchurM1`), and $a(G) > 3$
  (`three_lt_algebraicConnectivity_appendixGraph`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix PaperLib.SimpleGraph

namespace Papers.arxiv_2608_09879

/-! ### 1. Section 6 Non-Uniqueness Maximizer Examples ($Q_3$, $M_8$, and $P^+$) -/

section NonUniquenessExamples

/-- The $3$-dimensional binary cube graph $Q_3 = K_2^{\Box 3}$ on `Fin 3 → Fin 2`. -/
abbrev binaryCube3 : SimpleGraph (Fin 3 → Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)).boxPower 3

/-- Definitional unfolding of `binaryCube3`. -/
lemma binaryCube3_def : binaryCube3 = (⊤ : SimpleGraph (Fin 2)).boxPower 3 :=
  rfl

/-- The binary cube $Q_3$ has $8$ vertices. -/
theorem card_verts_binaryCube3 : Fintype.card (Fin 3 → Fin 2) = 8 := by
  decide

/-- The binary cube $Q_3$ is $3$-regular. -/
theorem isRegularOfDegree_binaryCube3 : binaryCube3.IsRegularOfDegree 3 := by
  intro x
  revert x
  decide

/-- The binary cube $Q_3$ has $12 = 2(8 - 2)$ edges (`edgeFinset.card`). -/
theorem card_edgeFinset_binaryCube3 : binaryCube3.edgeFinset.card = 12 := by
  have hsum := binaryCube3.sum_degrees_eq_twice_card_edges
  simp_rw [isRegularOfDegree_binaryCube3.degree_eq, Finset.sum_const, Finset.card_univ,
    card_verts_binaryCube3, smul_eq_mul] at hsum
  omega

/-- The binary cube $Q_3$ has $12 = 2(8 - 2)$ edges (`edgeSet.ncard`). -/
theorem ncard_edgeSet_binaryCube3 : binaryCube3.edgeSet.ncard = 12 := by
  rw [← binaryCube3.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_binaryCube3]

private lemma binaryCube3_adjMatrix_cubic :
    (binaryCube3.adjMatrix ℝ - 1) * (binaryCube3.adjMatrix ℝ + 1) *
        (binaryCube3.adjMatrix ℝ + (3 : ℝ) • 1) =
      Matrix.of (fun _ _ ↦ (6 : ℝ)) := by
  have hZ :
      (binaryCube3.adjMatrix ℤ - 1) * (binaryCube3.adjMatrix ℤ + 1) *
          (binaryCube3.adjMatrix ℤ + (1 + 1 + 1)) =
        Matrix.of (fun _ _ ↦ (6 : ℤ)) := by
    decide
  let φ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℤ →+*
      Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hφ_adj : φ (binaryCube3.adjMatrix ℤ) = binaryCube3.adjMatrix ℝ := by
    ext x y; simp [φ, SimpleGraph.adjMatrix_apply]
  have hφ_J : φ (Matrix.of (fun _ _ ↦ (6 : ℤ))) = Matrix.of (fun _ _ ↦ (6 : ℝ)) := by
    ext x y; simp [φ]
  have hmap := congrArg φ hZ
  simp only [map_mul, map_sub, map_add, map_one, hφ_adj, hφ_J] at hmap
  have h3 : (1 + 1 + 1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ) = (3 : ℝ) • 1 := by
    ext x y; simp [Matrix.one_apply]; split_ifs <;> norm_num
  rwa [h3] at hmap

private lemma binaryCube3_adjMatrix_mulVec_of_lapMatrix {u : (Fin 3 → Fin 2) → ℝ} {μ : ℝ}
    (heig : binaryCube3.lapMatrix ℝ *ᵥ u = μ • u) :
    binaryCube3.adjMatrix ℝ *ᵥ u = (3 - μ) • u := by
  ext x
  have hx := congr_fun heig x
  rw [SimpleGraph.lapMatrix_mulVec_apply, isRegularOfDegree_binaryCube3.degree_eq x,
    ← SimpleGraph.adjMatrix_mulVec_apply] at hx
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hx ⊢
  linarith

/-- The $3$-dimensional binary cube $Q_3$ has algebraic connectivity $2$. -/
theorem algebraicConnectivity_binaryCube3 : binaryCube3.algebraicConnectivity = 2 := by
  let uZ : (Fin 3 → Fin 2) → ℤ := fun x ↦ if x 0 = 0 then 1 else -1
  let u : (Fin 3 → Fin 2) → ℝ := fun x ↦ (uZ x : ℝ)
  have huZ_sum : ∑ x : Fin 3 → Fin 2, uZ x = 0 := by decide
  have huZ_adj : binaryCube3.adjMatrix ℤ *ᵥ uZ = uZ := by decide
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congr_fun h0 (fun _ ↦ 0)
    simp [u, uZ] at hval
  have hu_sum : ∑ x : Fin 3 → Fin 2, u x = 0 := by
    simpa [u] using congrArg (Int.cast (R := ℝ)) huZ_sum
  have hu_adj : binaryCube3.adjMatrix ℝ *ᵥ u = u := by
    ext x
    have hmap := (Int.castRingHom ℝ).map_mulVec (binaryCube3.adjMatrix ℤ) uZ x
    have hmat : (binaryCube3.adjMatrix ℤ).map (Int.castRingHom ℝ) = binaryCube3.adjMatrix ℝ := by
      ext i j; simp [SimpleGraph.adjMatrix_apply]
    rw [hmat, huZ_adj] at hmap
    simpa [u, Function.comp_def] using hmap.symm
  have hu_lap : binaryCube3.lapMatrix ℝ *ᵥ u = (2 : ℝ) • u := by
    ext x
    rw [SimpleGraph.lapMatrix_mulVec_apply, isRegularOfDegree_binaryCube3.degree_eq x,
      ← SimpleGraph.adjMatrix_mulVec_apply, hu_adj]
    simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    ring
  have hle : binaryCube3.algebraicConnectivity ≤ 2 :=
    SimpleGraph.algebraicConnectivity_le_of_eigenvector binaryCube3 hu_ne hu_sum hu_lap
  have hnt : Nontrivial (Fin 3 → Fin 2) :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congr_fun h 0⟩
  obtain ⟨v, hv1, hv0, hv_eig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity binaryCube3
  set μ := binaryCube3.algebraicConnectivity
  have hv_adj : binaryCube3.adjMatrix ℝ *ᵥ v = (3 - μ) • v :=
    binaryCube3_adjMatrix_mulVec_of_lapMatrix hv_eig
  have hJ : Matrix.of (fun _ _ : Fin 3 → Fin 2 ↦ (6 : ℝ)) *ᵥ v = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hv0]
  have hv_rel := congrArg (· *ᵥ v) binaryCube3_adjMatrix_cubic
  have h1 : (binaryCube3.adjMatrix ℝ + (3 : ℝ) • 1) *ᵥ v = (6 - μ) • v := by
    rw [Matrix.add_mulVec, hv_adj, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (binaryCube3.adjMatrix ℝ + 1) *ᵥ v = (4 - μ) • v := by
    rw [Matrix.add_mulVec, hv_adj, Matrix.one_mulVec]
    ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
  have h3 : (binaryCube3.adjMatrix ℝ - 1) *ᵥ v = (2 - μ) • v := by
    rw [Matrix.sub_mulVec, hv_adj, Matrix.one_mulVec]
    ext x; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, h2,
    Matrix.mulVec_smul, h3, smul_smul, smul_smul, hJ] at hv_rel
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
  have hx₀_eq := congr_fun hv_rel x₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx₀_eq
  have hfac : (6 - μ) * (4 - μ) * (2 - μ) = 0 := (mul_eq_zero.mp hx₀_eq).resolve_right hx₀
  rcases mul_eq_zero.mp hfac with h64 | h2_eq
  · rcases mul_eq_zero.mp h64 with h6 | h4 <;> linarith
  · linarith

/-- The $3$-dimensional binary cube $Q_3$ is not isomorphic to $K_{2, 6}$. -/
theorem isEmpty_iso_binaryCube3_completeBipartiteGraph :
    IsEmpty (binaryCube3 ≃g completeBipartiteGraph (Fin 2) (Fin 6)) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg := e.symm.degree_eq (.inl 0)
  have hK : (completeBipartiteGraph (Fin 2) (Fin 6)).degree (.inl 0) = 6 := by decide
  rw [hK, isRegularOfDegree_binaryCube3.degree_eq] at hdeg
  omega

/-- The Möbius ladder $M_8$ on `Fin 8`, obtained from the $8$-cycle by joining opposite vertices
(`j = i + 4`). -/
def moebiusLadder8 : SimpleGraph (Fin 8) where
  Adj i j := j = i + 1 ∨ i = j + 1 ∨ j = i + 4
  symm.symm i j := by revert i j; decide
  loopless.irrefl i := by revert i; decide

/-- Decidable adjacency instance for `moebiusLadder8`. -/
instance instDecidableRelMoebiusLadder8Adj : DecidableRel moebiusLadder8.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (j = i + 1 ∨ i = j + 1 ∨ j = i + 4))

/-- Definitional unfolding of adjacency in `moebiusLadder8`. -/
lemma moebiusLadder8_def (i j : Fin 8) :
    moebiusLadder8.Adj i j = (j = i + 1 ∨ i = j + 1 ∨ j = i + 4) :=
  rfl

/-- Adjacency characterization of `moebiusLadder8`. -/
@[simp, grind =]
lemma moebiusLadder8_adj {i j : Fin 8} :
    moebiusLadder8.Adj i j ↔ j = i + 1 ∨ i = j + 1 ∨ j = i + 4 :=
  Iff.rfl

/-- The Möbius ladder $M_8$ has $8$ vertices. -/
theorem card_verts_moebiusLadder8 : Fintype.card (Fin 8) = 8 :=
  Fintype.card_fin 8

/-- The Möbius ladder $M_8$ is $3$-regular. -/
theorem isRegularOfDegree_moebiusLadder8 : moebiusLadder8.IsRegularOfDegree 3 := by
  intro i
  revert i
  decide

/-- The Möbius ladder $M_8$ has $12 = 2(8 - 2)$ edges (`edgeFinset.card`). -/
theorem card_edgeFinset_moebiusLadder8 : moebiusLadder8.edgeFinset.card = 12 := by
  have hsum := moebiusLadder8.sum_degrees_eq_twice_card_edges
  simp_rw [isRegularOfDegree_moebiusLadder8.degree_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- The Möbius ladder $M_8$ has $12 = 2(8 - 2)$ edges (`edgeSet.ncard`). -/
theorem ncard_edgeSet_moebiusLadder8 : moebiusLadder8.edgeSet.ncard = 12 := by
  rw [← moebiusLadder8.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_moebiusLadder8]

private lemma moebiusLadder8_adjMatrix_quartic :
    (moebiusLadder8.adjMatrix ℝ - 1) * (moebiusLadder8.adjMatrix ℝ + 1) *
        (moebiusLadder8.adjMatrix ℝ * moebiusLadder8.adjMatrix ℝ +
          (2 : ℝ) • moebiusLadder8.adjMatrix ℝ - 1) =
      Matrix.of (fun _ _ ↦ (14 : ℝ)) := by
  have hZ :
      (moebiusLadder8.adjMatrix ℤ - 1) * (moebiusLadder8.adjMatrix ℤ + 1) *
          (moebiusLadder8.adjMatrix ℤ * moebiusLadder8.adjMatrix ℤ +
            (moebiusLadder8.adjMatrix ℤ + moebiusLadder8.adjMatrix ℤ) - 1) =
        Matrix.of (fun _ _ ↦ (14 : ℤ)) := by
    decide
  let φ : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hφ_adj : φ (moebiusLadder8.adjMatrix ℤ) = moebiusLadder8.adjMatrix ℝ := by
    ext i j; simp [φ, SimpleGraph.adjMatrix_apply]
  have hφ_J : φ (Matrix.of (fun _ _ ↦ (14 : ℤ))) = Matrix.of (fun _ _ ↦ (14 : ℝ)) := by
    ext i j; simp [φ]
  have hmap := congrArg φ hZ
  simp only [map_mul, map_sub, map_add, map_one, hφ_adj, hφ_J] at hmap
  rwa [← two_smul ℝ (moebiusLadder8.adjMatrix ℝ)] at hmap

private lemma moebiusLadder8_adjMatrix_mulVec_of_lapMatrix {u : Fin 8 → ℝ} {μ : ℝ}
    (heig : moebiusLadder8.lapMatrix ℝ *ᵥ u = μ • u) :
    moebiusLadder8.adjMatrix ℝ *ᵥ u = (3 - μ) • u := by
  ext i
  have hi := congr_fun heig i
  rw [SimpleGraph.lapMatrix_mulVec_apply, isRegularOfDegree_moebiusLadder8.degree_eq i,
    ← SimpleGraph.adjMatrix_mulVec_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at hi ⊢
  linarith

/-- The Möbius ladder $M_8$ has algebraic connectivity $2$. -/
theorem algebraicConnectivity_moebiusLadder8 : moebiusLadder8.algebraicConnectivity = 2 := by
  let uZ : Fin 8 → ℤ := ![1, 0, -1, 0, 1, 0, -1, 0]
  let u : Fin 8 → ℝ := fun i ↦ (uZ i : ℝ)
  have huZ_sum : ∑ i : Fin 8, uZ i = 0 := by decide
  have huZ_adj : moebiusLadder8.adjMatrix ℤ *ᵥ uZ = uZ := by decide
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congr_fun h0 0
    simp [u, uZ] at hval
  have hu_sum : ∑ i : Fin 8, u i = 0 := by
    simpa [u] using congrArg (Int.cast (R := ℝ)) huZ_sum
  have hu_adj : moebiusLadder8.adjMatrix ℝ *ᵥ u = u := by
    ext i
    have hmap := (Int.castRingHom ℝ).map_mulVec (moebiusLadder8.adjMatrix ℤ) uZ i
    have hmat : (moebiusLadder8.adjMatrix ℤ).map (Int.castRingHom ℝ) =
        moebiusLadder8.adjMatrix ℝ := by
      ext r s; simp [SimpleGraph.adjMatrix_apply]
    rw [hmat, huZ_adj] at hmap
    simpa [u, Function.comp_def] using hmap.symm
  have hu_lap : moebiusLadder8.lapMatrix ℝ *ᵥ u = (2 : ℝ) • u := by
    ext i
    rw [SimpleGraph.lapMatrix_mulVec_apply, isRegularOfDegree_moebiusLadder8.degree_eq i,
      ← SimpleGraph.adjMatrix_mulVec_apply, hu_adj]
    simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]
    ring
  have hle : moebiusLadder8.algebraicConnectivity ≤ 2 :=
    SimpleGraph.algebraicConnectivity_le_of_eigenvector moebiusLadder8 hu_ne hu_sum hu_lap
  obtain ⟨v, hv1, hv0, hv_eig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity moebiusLadder8
  set μ := moebiusLadder8.algebraicConnectivity
  set lam := 3 - μ
  have hv_adj : moebiusLadder8.adjMatrix ℝ *ᵥ v = lam • v :=
    moebiusLadder8_adjMatrix_mulVec_of_lapMatrix hv_eig
  have hJ : Matrix.of (fun _ _ : Fin 8 ↦ (14 : ℝ)) *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hv0]
  have hv_rel := congrArg (· *ᵥ v) moebiusLadder8_adjMatrix_quartic
  have hq1 : (moebiusLadder8.adjMatrix ℝ * moebiusLadder8.adjMatrix ℝ +
      (2 : ℝ) • moebiusLadder8.adjMatrix ℝ - 1) *ᵥ v = (lam ^ 2 + 2 * lam - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv_adj, Matrix.mulVec_smul,
      hv_adj, Matrix.smul_mulVec, hv_adj, Matrix.one_mulVec]
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hq2 : (moebiusLadder8.adjMatrix ℝ + 1) *ᵥ v = (lam + 1) • v := by
    rw [Matrix.add_mulVec, hv_adj, Matrix.one_mulVec]
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  have hq3 : (moebiusLadder8.adjMatrix ℝ - 1) *ᵥ v = (lam - 1) • v := by
    rw [Matrix.sub_mulVec, hv_adj, Matrix.one_mulVec]
    ext i; simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [← Matrix.mulVec_mulVec, hq1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hq2,
    Matrix.mulVec_smul, hq3, smul_smul, smul_smul, hJ] at hv_rel
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have hi₀_eq := congr_fun hv_rel i₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi₀_eq
  have hfac : (lam ^ 2 + 2 * lam - 1) * (lam + 1) * (lam - 1) = 0 :=
    (mul_eq_zero.mp hi₀_eq).resolve_right hi₀
  have hlam_le : lam ≤ 1 := by
    rcases mul_eq_zero.mp hfac with hquad_plus | hminus
    · rcases mul_eq_zero.mp hquad_plus with hquad | hplus
      · nlinarith [sq_nonneg (lam - 1)]
      · linarith
    · linarith
  linarith

/-- The Möbius ladder $M_8$ is not isomorphic to $K_{2, 6}$. -/
theorem isEmpty_iso_moebiusLadder8_completeBipartiteGraph :
    IsEmpty (moebiusLadder8 ≃g completeBipartiteGraph (Fin 2) (Fin 6)) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg := e.symm.degree_eq (.inl 0)
  have hK : (completeBipartiteGraph (Fin 2) (Fin 6)).degree (.inl 0) = 6 := by decide
  rw [hK, isRegularOfDegree_moebiusLadder8.degree_eq] at hdeg
  omega

/-- The Möbius ladder $M_8$ is not isomorphic to the binary cube $Q_3$ ($M_8$ contains an odd
$5$-cycle whereas $Q_3$ is bipartite). -/
theorem isEmpty_iso_moebiusLadder8_binaryCube3 :
    IsEmpty (moebiusLadder8 ≃g binaryCube3) := by
  refine ⟨fun e ↦ ?_⟩
  let parity : (Fin 3 → Fin 2) → Fin 2 := fun x ↦ x 0 + x 1 + x 2
  have hpar : ∀ x y : Fin 3 → Fin 2, binaryCube3.Adj x y → parity y = parity x + 1 := by
    intro x y; revert x y; decide
  have h01 : parity (e 1) = parity (e 0) + 1 := hpar _ _ (e.map_rel_iff.mpr (by decide))
  have h12 : parity (e 2) = parity (e 1) + 1 := hpar _ _ (e.map_rel_iff.mpr (by decide))
  have h23 : parity (e 3) = parity (e 2) + 1 := hpar _ _ (e.map_rel_iff.mpr (by decide))
  have h34 : parity (e 4) = parity (e 3) + 1 := hpar _ _ (e.map_rel_iff.mpr (by decide))
  have h40 : parity (e 0) = parity (e 4) + 1 := hpar _ _ (e.map_rel_iff.mpr (by decide))
  rw [h34, h23, h12, h01] at h40
  revert h40
  generalize parity (e 0) = p0
  revert p0
  decide

/-- The Petersen vertex type `Fin 5 × Bool` has $10$ vertices. -/
theorem card_verts_petersen : Fintype.card (Fin 5 × Bool) = 10 := by
  decide

/-- Adding any single edge between distinct non-adjacent vertices of the Petersen graph yields a
graph with `edgeSet.ncard = 16` ($= 2(10 - 2)$). -/
theorem ncard_edgeSet_petersenGraph_sup_edge {a b : Fin 5 × Bool} (hab : a ≠ b)
    (hnadj : ¬ SimpleGraph.petersenGraph.Adj a b) :
    (SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeSet.ncard = 16 := by
  have hsingle :
      (SimpleGraph.fromEdgeSet ({s(a, b)} : Set (Sym2 (Fin 5 × Bool)))).edgeSet = {s(a, b)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rintro rfl
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
  have hnmem : s(a, b) ∉ SimpleGraph.petersenGraph.edgeSet := by
    rwa [SimpleGraph.mem_edgeSet]
  rw [SimpleGraph.edgeSet_sup, hsingle, Set.union_singleton,
    Set.ncard_insert_of_notMem hnmem (Set.toFinite _),
    PaperLib.SimpleGraph.ncard_edgeSet_petersenGraph]

/-- Adding any single edge between distinct non-adjacent vertices of the Petersen graph yields a
graph with `edgeFinset.card = 16` ($= 2(10 - 2)$). -/
theorem card_edgeFinset_petersenGraph_sup_edge {a b : Fin 5 × Bool} (hab : a ≠ b)
    (hnadj : ¬ SimpleGraph.petersenGraph.Adj a b) :
    (SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).edgeFinset.card = 16 := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    ncard_edgeSet_petersenGraph_sup_edge hab hnadj]

/-- Adding any single edge between distinct non-adjacent vertices of the Petersen graph preserves
algebraic connectivity $2$. -/
theorem algebraicConnectivity_petersenGraph_sup_edge {a b : Fin 5 × Bool} (hab : a ≠ b)
    (hnadj : ¬ SimpleGraph.petersenGraph.Adj a b) :
    (SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).algebraicConnectivity = 2 := by
  let _ := hab
  let _ := hnadj
  classical
  let G := SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hge : 2 ≤ G.algebraicConnectivity := by
    rw [← PaperLib.SimpleGraph.algebraicConnectivity_petersenGraph]
    exact SimpleGraph.algebraicConnectivity_mono le_sup_left
  let u₀Z : Fin 5 × Bool → ℤ := fun x ↦
    if x.2 then ![1, 0, 0, 0, -1] x.1 else ![1, 1, 0, -1, -1] x.1
  let u₁Z : Fin 5 × Bool → ℤ := fun x ↦ u₀Z (x.1 - 1, x.2)
  let u₀ : Fin 5 × Bool → ℝ := fun x ↦ (u₀Z x : ℝ)
  let u₁ : Fin 5 × Bool → ℝ := fun x ↦ (u₁Z x : ℝ)
  have hu₀Z_sum : ∑ x : Fin 5 × Bool, u₀Z x = 0 := by decide
  have hu₁Z_sum : ∑ x : Fin 5 × Bool, u₁Z x = 0 := by decide
  have hu₀Z_adj : SimpleGraph.petersenGraph.adjMatrix ℤ *ᵥ u₀Z = u₀Z := by decide
  have hu₁Z_adj : SimpleGraph.petersenGraph.adjMatrix ℤ *ᵥ u₁Z = u₁Z := by decide
  have hu₀_sum : ∑ x : Fin 5 × Bool, u₀ x = 0 := by
    simpa [u₀] using congrArg (Int.cast (R := ℝ)) hu₀Z_sum
  have hu₁_sum : ∑ x : Fin 5 × Bool, u₁ x = 0 := by
    simpa [u₁] using congrArg (Int.cast (R := ℝ)) hu₁Z_sum
  have hmat : (SimpleGraph.petersenGraph.adjMatrix ℤ).map (Int.castRingHom ℝ) =
      SimpleGraph.petersenGraph.adjMatrix ℝ := by
    ext r s; simp [SimpleGraph.adjMatrix_apply]
  have hu₀_lap : SimpleGraph.petersenGraph.lapMatrix ℝ *ᵥ u₀ = (2 : ℝ) • u₀ := by
    have hadj : SimpleGraph.petersenGraph.adjMatrix ℝ *ᵥ u₀ = u₀ := by
      ext x
      have hmap := (Int.castRingHom ℝ).map_mulVec (SimpleGraph.petersenGraph.adjMatrix ℤ) u₀Z x
      rw [hmat, hu₀Z_adj] at hmap
      simpa [u₀, Function.comp_def] using hmap.symm
    ext x
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.isRegularOfDegree_petersenGraph.degree_eq x,
      ← SimpleGraph.adjMatrix_mulVec_apply, hadj]
    simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]; ring
  have hu₁_lap : SimpleGraph.petersenGraph.lapMatrix ℝ *ᵥ u₁ = (2 : ℝ) • u₁ := by
    have hadj : SimpleGraph.petersenGraph.adjMatrix ℝ *ᵥ u₁ = u₁ := by
      ext x
      have hmap := (Int.castRingHom ℝ).map_mulVec (SimpleGraph.petersenGraph.adjMatrix ℤ) u₁Z x
      rw [hmat, hu₁Z_adj] at hmap
      simpa [u₁, Function.comp_def] using hmap.symm
    ext x
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.isRegularOfDegree_petersenGraph.degree_eq x,
      ← SimpleGraph.adjMatrix_mulVec_apply, hadj]
    simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul]; ring
  let w : Fin 5 × Bool → ℝ :=
    if u₀ a = u₀ b then u₀ else (u₀ a - u₀ b) • u₁ - (u₁ a - u₁ b) • u₀
  have hw_ne : w ≠ 0 := by
    dsimp only [w]
    split_ifs with h_eq
    · intro h0
      have hval := congr_fun h0 ((0 : Fin 5), true)
      simp [u₀, u₀Z] at hval
    · intro h0
      have hval := congr_fun h0 ((1 : Fin 5), true)
      have hu₀1 : u₀ ((1 : Fin 5), true) = 0 := by simp [u₀, u₀Z]
      have hu₁1 : u₁ ((1 : Fin 5), true) = 1 := by simp [u₁, u₁Z, u₀Z]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu₀1, hu₁1, mul_one, mul_zero,
        sub_zero, Pi.zero_apply] at hval
      exact h_eq (sub_eq_zero.mp hval)
  have hw_sum : ∑ x : Fin 5 × Bool, w x = 0 := by
    dsimp only [w]
    split_ifs
    · exact hu₀_sum
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hu₀_sum, hu₁_sum, mul_zero, sub_zero]
  have hw_ab : w a = w b := by
    dsimp only [w]
    split_ifs with h_eq
    · exact h_eq
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hw_lap : SimpleGraph.petersenGraph.lapMatrix ℝ *ᵥ w = (2 : ℝ) • w := by
    dsimp only [w]
    split_ifs
    · exact hu₀_lap
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu₀_lap, hu₁_lap,
        smul_sub, smul_comm (2 : ℝ), smul_comm (2 : ℝ)]
  have hray_eq :
      (∑ x : Fin 5 × Bool, ∑ y : Fin 5 × Bool, if G.Adj x y then (w x - w y) ^ 2 else 0) =
        ∑ x : Fin 5 × Bool, ∑ y : Fin 5 × Bool,
          if SimpleGraph.petersenGraph.Adj x y then (w x - w y) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hp : SimpleGraph.petersenGraph.Adj x y
    · have hg : G.Adj x y := Or.inl hp
      simp only [hp, hg, ↓reduceIte]
    · by_cases hg : G.Adj x y
      · simp only [hp, hg, ↓reduceIte]
        simp only [G, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp,
          false_or] at hg
        rcases Sym2.eq_iff.mp hg.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hw_ab]
      · simp only [hp, hg, ↓reduceIte]
  have hray_val :
      (1 / 2 : ℝ) * (∑ x : Fin 5 × Bool, ∑ y : Fin 5 × Bool,
          if SimpleGraph.petersenGraph.Adj x y then (w x - w y) ^ 2 else 0) =
        2 * ∑ x : Fin 5 × Bool, w x ^ 2 := by
    have hquad : w ⬝ᵥ (SimpleGraph.petersenGraph.lapMatrix ℝ *ᵥ w) =
        (∑ x : Fin 5 × Bool, ∑ y : Fin 5 × Bool,
          if SimpleGraph.petersenGraph.Adj x y then (w x - w y) ^ 2 else 0) / 2 := by
      rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.petersenGraph.lapMatrix_toLinearMap₂' ℝ w]
    have hdot : w ⬝ᵥ (SimpleGraph.petersenGraph.lapMatrix ℝ *ᵥ w) =
        2 * ∑ x : Fin 5 × Bool, w x ^ 2 := by
      rw [hw_lap, dotProduct_smul, smul_eq_mul]
      congr 1; simp [dotProduct, sq]
    linarith
  have hmul_le := SimpleGraph.algebraicConnectivity_mul_sum_sq_le G hw_sum
  rw [hray_eq, hray_val] at hmul_le
  have hsq_pos : 0 < ∑ x : Fin 5 × Bool, w x ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hw_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  exact le_antisymm (le_of_mul_le_mul_right hmul_le hsq_pos) hge

/-- No graph obtained by adding a single edge to the Petersen graph is isomorphic to $K_{2, 8}$. -/
theorem isEmpty_iso_petersenGraph_sup_edge_completeBipartiteGraph (a b : Fin 5 × Bool) :
    IsEmpty ((SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) ≃g
      completeBipartiteGraph (Fin 2) (Fin 8)) := by
  let G := SimpleGraph.petersenGraph ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨fun e ↦ ?_⟩
  let v := e.symm (.inl 0)
  have hdeg_eq : G.degree v = (completeBipartiteGraph (Fin 2) (Fin 8)).degree (.inl 0) :=
    e.symm.degree_eq (.inl 0)
  have hK : (completeBipartiteGraph (Fin 2) (Fin 8)).degree (.inl 0) = 8 := by decide
  have hsub :
      G.neighborFinset v ⊆ insert a (insert b (SimpleGraph.petersenGraph.neighborFinset v)) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    simp only [G, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hy
    rcases hy with hp | ⟨hs, _⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((SimpleGraph.petersenGraph.mem_neighborFinset v y).mpr hp))
    · rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
      · exact Finset.mem_insert_self y _
  have hle : G.degree v ≤ 5 := by
    rw [← G.card_neighborFinset_eq_degree]
    calc (G.neighborFinset v).card
        ≤ (insert a (insert b (SimpleGraph.petersenGraph.neighborFinset v))).card :=
          Finset.card_le_card hsub
      _ ≤ (insert b (SimpleGraph.petersenGraph.neighborFinset v)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (SimpleGraph.petersenGraph.neighborFinset v).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 5 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.isRegularOfDegree_petersenGraph.degree_eq]
  omega

/-- Concrete maximizer $P^+$ on $10$ vertices obtained by adding the edge
$\{(1, \mathrm{true}), (2, \mathrm{true})\}$ to the Petersen graph. -/
def petersenPlusEdge : SimpleGraph (Fin 5 × Bool) :=
  SimpleGraph.petersenGraph ⊔
    SimpleGraph.fromEdgeSet {s(((1 : Fin 5), true), ((2 : Fin 5), true))}

/-- Definitional unfolding of `petersenPlusEdge`. -/
lemma petersenPlusEdge_def :
    petersenPlusEdge =
      SimpleGraph.petersenGraph ⊔
        SimpleGraph.fromEdgeSet {s(((1 : Fin 5), true), ((2 : Fin 5), true))} :=
  rfl

/-- Decidable adjacency instance for `petersenPlusEdge`. -/
instance instDecidableRelPetersenPlusEdgeAdj : DecidableRel petersenPlusEdge.Adj := fun x y ↦
  decidable_of_iff
    (SimpleGraph.petersenGraph.Adj x y ∨
      (s(x, y) = s(((1 : Fin 5), true), ((2 : Fin 5), true)) ∧ x ≠ y))
    (by simp [petersenPlusEdge])

/-- The graph $P^+$ (`petersenPlusEdge`) has $16 = 2(10 - 2)$ edges (`edgeSet.ncard`). -/
theorem ncard_edgeSet_petersenPlusEdge : petersenPlusEdge.edgeSet.ncard = 16 :=
  ncard_edgeSet_petersenGraph_sup_edge (by decide) (by decide)

/-- The graph $P^+$ (`petersenPlusEdge`) has $16 = 2(10 - 2)$ edges (`edgeFinset.card`). -/
theorem card_edgeFinset_petersenPlusEdge : petersenPlusEdge.edgeFinset.card = 16 := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ncard_edgeSet_petersenPlusEdge]

/-- The graph $P^+$ (`petersenPlusEdge`) has algebraic connectivity $2$. -/
theorem algebraicConnectivity_petersenPlusEdge : petersenPlusEdge.algebraicConnectivity = 2 :=
  algebraicConnectivity_petersenGraph_sup_edge (by decide) (by decide)

/-- The graph $P^+$ (`petersenPlusEdge`) is not isomorphic to $K_{2, 8}$. -/
theorem isEmpty_iso_petersenPlusEdge_completeBipartiteGraph :
    IsEmpty (petersenPlusEdge ≃g completeBipartiteGraph (Fin 2) (Fin 8)) :=
  isEmpty_iso_petersenGraph_sup_edge_completeBipartiteGraph _ _

end NonUniquenessExamples

/-! ### 2. Appendix Leading-Principal-Minor Diagonal Congruence -/

section LeadingPrincipalMinor

/-- The $k$-th leading principal minor $\Delta_k$ of a real $n \times n$ matrix `A` (with
$\Delta_0 = 1$, and guarded by $0$ for $k > n$). -/
noncomputable def leadingPrincipalMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ n then (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det else 0

/-- Definitional unfolding of `leadingPrincipalMinor`. -/
lemma leadingPrincipalMinor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    leadingPrincipalMinor A k =
      if hk : k ≤ n then (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det else 0 :=
  rfl

/-- By convention on the empty $0 \times 0$ submatrix, $\Delta_0 = 1$. -/
@[simp]
lemma leadingPrincipalMinor_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    leadingPrincipalMinor A 0 = 1 := by
  simp [leadingPrincipalMinor]

/-- The $n$-th leading principal minor of an $n \times n$ matrix `A` is `A.det`. -/
lemma leadingPrincipalMinor_full {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    leadingPrincipalMinor A n = A.det := by
  simp only [leadingPrincipalMinor, le_rfl, ↓reduceDIte]
  have hid : Fin.castLE (le_rfl : n ≤ n) = id := by ext; rfl
  rw [hid, Matrix.submatrix_id_id]

private lemma det_toSquareBlockProp_le_eq_submatrix_castLE {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (M.toSquareBlockProp fun j : Fin n ↦ j ≤ i).det =
      (M.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det := by
  let e : Fin (i.1 + 1) ≃ {j : Fin n // j ≤ i} :=
    { toFun := fun k ↦ ⟨Fin.castLE i.2 k, Fin.le_def.mpr (Nat.lt_succ_iff.mp k.2)⟩
      invFun := fun j ↦ ⟨j.1.1, Nat.lt_succ_iff.mpr (Fin.le_def.mp j.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self e (M.toSquareBlockProp fun j : Fin n ↦ j ≤ i)]
  rfl

private lemma leadingPrincipalMinor_succ_eq_toSquareBlockProp {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    leadingPrincipalMinor A (i.1 + 1) = (A.toSquareBlockProp fun j : Fin n ↦ j ≤ i).det := by
  have hk : i.1 + 1 ≤ n := i.2
  simp only [leadingPrincipalMinor, hk, ↓reduceDIte]
  exact (det_toSquareBlockProp_le_eq_submatrix_castLE A i).symm

private lemma leadingPrincipalMinor_diagonal {n : ℕ} (d : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    leadingPrincipalMinor (Matrix.diagonal d) k = ∏ j : Fin k, d (Fin.castLE hk j) := by
  simp only [leadingPrincipalMinor, hk, ↓reduceDIte]
  have hsub :
      (Matrix.diagonal d).submatrix (Fin.castLE hk) (Fin.castLE hk) =
        Matrix.diagonal (fun j : Fin k ↦ d (Fin.castLE hk j)) := by
    ext r s
    simp [Matrix.diagonal_apply, Fin.castLE_inj]
  rw [hsub, Matrix.det_diagonal]

private lemma leadingPrincipalMinor_blockLDU {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (d : Fin n → ℝ) (hL : L.BlockUnitriangular (OrderDual.toDual ∘ id))
    (hU : U.BlockUnitriangular id) {k : ℕ} (hk : k ≤ n) :
    leadingPrincipalMinor (L * Matrix.diagonal d * U) k = ∏ j : Fin k, d (Fin.castLE hk j) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [leadingPrincipalMinor_succ_eq_toSquareBlockProp (L * Matrix.diagonal d * U) ⟨m, hk⟩,
      Matrix.det_toSquareBlockProp_blockLDU (b := id) (p := fun j : Fin n ↦ j ≤ ⟨m, hk⟩) hL hU
        (fun _ _ h₁ h₂ ↦ h₁.trans h₂),
      ← leadingPrincipalMinor_succ_eq_toSquareBlockProp (Matrix.diagonal d) ⟨m, hk⟩,
      leadingPrincipalMinor_diagonal d hk]

private lemma leadingPrincipalMinor_succ_blockLDU_eq_mul {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℝ}
    (d : Fin n → ℝ) (hL : L.BlockUnitriangular (OrderDual.toDual ∘ id))
    (hU : U.BlockUnitriangular id) (i : Fin n) :
    leadingPrincipalMinor (L * Matrix.diagonal d * U) (i.1 + 1) =
      leadingPrincipalMinor (L * Matrix.diagonal d * U) i.1 * d i := by
  have hk1 : i.1 + 1 ≤ n := i.2
  have hk0 : i.1 ≤ n := i.2.le
  rw [leadingPrincipalMinor_blockLDU d hL hU hk1, leadingPrincipalMinor_blockLDU d hL hU hk0,
    Fin.prod_univ_castSucc]
  congr 1

/-- Every real symmetric matrix `A` whose leading principal minors $\Delta_1, \dots, \Delta_n$ are
all nonzero is congruent to the diagonal matrix with diagonal entries
$\Delta_{i+1} / \Delta_i$ ($\Delta_0 = 1$). -/
theorem isCongruent_diagonal_leadingPrincipalMinor
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hΔ : ∀ i : Fin n, leadingPrincipalMinor A (i.1 + 1) ≠ 0) :
    IsCongruent A (Matrix.diagonal fun i : Fin n ↦
      leadingPrincipalMinor A (i.1 + 1) / leadingPrincipalMinor A i.1) := by
  have hunit : ∀ i : Fin n, IsUnit (A.toSquareBlockProp fun j : Fin n ↦ id j ≤ id i).det := by
    intro i
    rw [isUnit_iff_ne_zero]
    simpa [leadingPrincipalMinor_succ_eq_toSquareBlockProp] using hΔ i
  obtain ⟨L, D, U, hL, hD, hD', hU, hDdet, hALDU⟩ := (Matrix.exists_blockLDU_iff A).mp hunit
  have hD_diag : D = Matrix.diagonal (Matrix.diag D) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hD' (OrderDual.toDual_lt_toDual.mpr hlt)
      · exact hD hgt
  have hDT : Dᵀ = D := by rw [hD_diag, Matrix.diagonal_transpose]
  have hsymm_eq : L * D * U = Uᵀ * D * Lᵀ := by
    calc L * D * U = A := hALDU.symm
      _ = Aᵀ := hA.eq.symm
      _ = Uᵀ * D * Lᵀ := by rw [hALDU]; simp [Matrix.transpose_mul, hDT, Matrix.mul_assoc]
  have hUT : Uᵀ.BlockUnitriangular (OrderDual.toDual ∘ id) :=
    Matrix.blockUnitriangular_transpose_iff.mpr hU
  have hLT : Lᵀ.BlockUnitriangular id :=
    Matrix.blockUnitriangular_transpose_iff.mp (by rwa [Matrix.transpose_transpose])
  have hUL : U = Lᵀ :=
    (Matrix.eq_of_blockLDU_eq hL hD hD' hU hUT hD hD' hLT hDdet hsymm_eq).2.2
  have hprev_ne : ∀ i : Fin n, leadingPrincipalMinor A i.1 ≠ 0 := by
    intro i
    cases hm : i.1 with
    | zero => simp
    | succ m =>
      let j : Fin n := ⟨m, by omega⟩
      exact hΔ j
  have hdiag_eq :
      Matrix.diag D = fun i : Fin n ↦
        leadingPrincipalMinor A (i.1 + 1) / leadingPrincipalMinor A i.1 := by
    ext i
    have hmul :
        leadingPrincipalMinor A (i.1 + 1) = leadingPrincipalMinor A i.1 * Matrix.diag D i := by
      have hA_eq : A = L * Matrix.diagonal (Matrix.diag D) * U := by rwa [← hD_diag]
      rw [hA_eq]
      exact leadingPrincipalMinor_succ_blockLDU_eq_mul (Matrix.diag D) hL hU i
    rw [hmul, mul_div_cancel_left₀ _ (hprev_ne i)]
  have hcongr_symm :
      IsCongruent (Matrix.diagonal fun i : Fin n ↦
        leadingPrincipalMinor A (i.1 + 1) / leadingPrincipalMinor A i.1) A := by
    refine ⟨L, hL.isUnit_det, ?_⟩
    rw [← hdiag_eq, ← hD_diag, ← hUL, ← hALDU]
  exact hcongr_symm.symm

end LeadingPrincipalMinor

/-! ### 3. Appendix $14$-Vertex, $33$-Edge Counterexample for $b = 3$ -/

section AppendixCounterexample

/-- Boolean adjacency indicator of the $14$-vertex, $33$-edge counterexample graph on `Fin 14`
($0$-indexed vertices $0, \dots, 13$ corresponding to $1, \dots, 14$). -/
def appendixAdjBool (i j : Fin 14) : Bool :=
  match min i.1 j.1, max i.1 j.1 with
  | 0, 4 | 0, 8 | 0, 9 | 0, 10
  | 1, 5 | 1, 8 | 1, 10 | 1, 11
  | 2, 8 | 2, 11 | 2, 12 | 2, 13
  | 3, 7 | 3, 8 | 3, 9 | 3, 12
  | 4, 7 | 4, 11 | 4, 12 | 4, 13
  | 5, 6 | 5, 7 | 5, 9 | 5, 13
  | 6, 8 | 6, 9 | 6, 12 | 6, 13
  | 7, 10 | 7, 11 | 9, 11
  | 10, 12 | 10, 13 => true
  | _, _ => false

/-- Symmetry of `appendixAdjBool`. -/
lemma appendixAdjBool_symm (i j : Fin 14) :
    appendixAdjBool i j = appendixAdjBool j i := by
  simp only [appendixAdjBool, Nat.min_comm i.1 j.1, Nat.max_comm i.1 j.1]

/-- The $14$-vertex, $33$-edge simple graph on `Fin 14` defined by `appendixAdjBool`. -/
def appendixGraph : SimpleGraph (Fin 14) where
  Adj i j := appendixAdjBool i j = true
  symm.symm i j h := by rwa [appendixAdjBool_symm]
  loopless.irrefl i := by revert i; decide

/-- Decidable adjacency instance for `appendixGraph`. -/
instance instDecidableRelAppendixGraphAdj : DecidableRel appendixGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (appendixAdjBool i j = true))

/-- Definitional unfolding of adjacency in `appendixGraph`. -/
lemma appendixGraph_def (i j : Fin 14) :
    appendixGraph.Adj i j = (appendixAdjBool i j = true) :=
  rfl

/-- Adjacency characterization of `appendixGraph`. -/
@[simp, grind =]
lemma appendixGraph_adj {i j : Fin 14} :
    appendixGraph.Adj i j ↔ appendixAdjBool i j = true :=
  Iff.rfl

/-- The graph `appendixGraph` has $14$ vertices. -/
theorem card_verts_appendixGraph : Fintype.card (Fin 14) = 14 :=
  Fintype.card_fin 14

/-- The graph `appendixGraph` has $33 = 3(14 - 3)$ edges (`edgeFinset.card`). -/
theorem card_edgeFinset_appendixGraph : appendixGraph.edgeFinset.card = 33 := by
  decide

/-- The graph `appendixGraph` has $33 = 3(14 - 3)$ edges (`edgeSet.ncard`). -/
theorem ncard_edgeSet_appendixGraph : appendixGraph.edgeSet.ncard = 33 := by
  rw [← appendixGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_appendixGraph]

/-- Vertices $0, 1, 2, 3$ (corresponding to $1, 2, 3, 4$) in `appendixGraph` have degree $4$. -/
theorem degree_appendixGraph_of_lt_four :
    ∀ i : Fin 14, i.1 < 4 → appendixGraph.degree i = 4 := by
  decide

/-- Vertices $4, \dots, 13$ (corresponding to $5, \dots, 14$) in `appendixGraph` have degree $5$. -/
theorem degree_appendixGraph_of_ge_four :
    ∀ i : Fin 14, 4 ≤ i.1 → appendixGraph.degree i = 5 := by
  decide

/-- The subset $T_1 = \{v \in V(G) : d(v) = 4\} = \{0, 1, 2, 3\}$ of degree-$4$ vertices of
`appendixGraph`. -/
def appendixDegFourFinset : Finset (Fin 14) :=
  Finset.univ.filter fun v ↦ appendixGraph.degree v = 4

/-- Definitional unfolding of `appendixDegFourFinset`. -/
lemma appendixDegFourFinset_def :
    appendixDegFourFinset = Finset.univ.filter fun v ↦ appendixGraph.degree v = 4 :=
  rfl

/-- `appendixDegFourFinset` has cardinality $4$. -/
theorem card_appendixDegFourFinset : appendixDegFourFinset.card = 4 := by
  decide

/-- `appendixDegFourFinset` is an independent set in `appendixGraph`. -/
theorem isIndepSet_appendixDegFourFinset :
    appendixGraph.IsIndepSet (appendixDegFourFinset : Set (Fin 14)) := by
  rw [← inducedEdgeCount_eq_zero_iff_isIndepSet]
  decide

/-- The explicit $10 \times 10$ integer matrix representing the Schur complement $M_1$ of the
identity block in $L(G) - 3 I$. -/
def appendixSchurM1Int : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 8 => 0
    | 2, 0 => 0 | 2, 2 => 2 | 2, 3 => 0 | 2, 6 => 0 | 2, 7 => 0
    | 3, 2 => 0 | 3, 3 => 1 | 3, 9 => 0
    | 4, 4 => -2 | 4, 5 => -2 | 4, 6 => -2 | 4, 7 => -2 | 4, 8 => -2
    | 5, 4 => -2 | 5, 5 => 0 | 5, 9 => 0
    | 6, 2 => 0 | 6, 4 => -2 | 6, 6 => 0
    | 7, 2 => 0 | 7, 4 => -2 | 7, 7 => 0
    | 8, 1 => 0 | 8, 4 => -2 | 8, 8 => 0
    | 9, 3 => 0 | 9, 5 => 0 | 9, 9 => 1
    | _, _ => -1

/-- The $4 \times 10$ cross-adjacency submatrix $B_1$ of `appendixGraph` between $T_1 = \{0..3\}$
and $T_1^c = \{4..13\}$. -/
noncomputable def appendixB1 : Matrix (Fin 4) (Fin 10) ℝ :=
  (appendixGraph.adjMatrix ℝ).submatrix
    (fun i : Fin 4 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inl i))
    (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j))

/-- Definitional unfolding of `appendixB1`. -/
lemma appendixB1_def :
    appendixB1 =
      (appendixGraph.adjMatrix ℝ).submatrix
        (fun i : Fin 4 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inl i))
        (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j)) :=
  rfl

/-- The $10 \times 10$ bottom-right block $D_{T_1^c} - A(G[T_1^c]) - 3 I$ of
`appendixGraph.lapMatrix ℝ - 3 • 1` on $T_1^c$. -/
noncomputable def appendixZ22 : Matrix (Fin 10) (Fin 10) ℝ :=
  (appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).submatrix
    (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j))
    (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j))

/-- Definitional unfolding of `appendixZ22`. -/
lemma appendixZ22_def :
    appendixZ22 =
      (appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).submatrix
        (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j))
        (fun j : Fin 10 ↦ (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) (.inr j)) :=
  rfl

/-- The $10 \times 10$ Schur complement $M_1$ of the degree-$4$ identity block in
`appendixGraph.lapMatrix ℝ - 3 • 1`. -/
noncomputable def appendixSchurM1 : Matrix (Fin 10) (Fin 10) ℝ :=
  appendixZ22 - (-appendixB1)ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * (-appendixB1)

/-- Definitional unfolding of `appendixSchurM1`. -/
lemma appendixSchurM1_def :
    appendixSchurM1 =
      appendixZ22 - (-appendixB1)ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * (-appendixB1) :=
  rfl

private lemma appendix_lapMatrix_sub_three_submatrix_eq_fromBlocks :
    (appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14)
        (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) =
      Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) (-appendixB1) (-appendixB1)ᵀ
        appendixZ22 := by
  let e14 : Fin 4 ⊕ Fin 10 ≃ Fin 14 := finSumFinEquiv
  let LInt : Matrix (Fin 14) (Fin 14) ℤ :=
    appendixGraph.lapMatrix ℤ - (1 + 1 + 1 : Matrix (Fin 14) (Fin 14) ℤ)
  let B1Int : Matrix (Fin 4) (Fin 10) ℤ :=
    (appendixGraph.adjMatrix ℤ).submatrix (fun i ↦ e14 (.inl i)) (fun j ↦ e14 (.inr j))
  let Z22Int : Matrix (Fin 10) (Fin 10) ℤ :=
    LInt.submatrix (fun j ↦ e14 (.inr j)) (fun j ↦ e14 (.inr j))
  have hZ :
      LInt.submatrix e14 e14 =
        Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ) (-B1Int) (-B1Int)ᵀ Z22Int := by
    decide
  have hL_map : LInt.map (Int.castRingHom ℝ) =
      appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ) := by
    ext r s
    simp [LInt, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  have hB1_map : B1Int.map (Int.castRingHom ℝ) = appendixB1 := by
    ext r s
    simp [B1Int, e14, appendixB1, SimpleGraph.adjMatrix_apply]
  have hZ22_map : Z22Int.map (Int.castRingHom ℝ) = appendixZ22 := by
    rw [← Matrix.submatrix_map, hL_map]
    rfl
  ext r s
  have hentry := congr_fun (congr_fun (congrArg (Matrix.map · (Int.castRingHom ℝ)) hZ) r) s
  rw [← Matrix.submatrix_map, hL_map] at hentry
  rcases r with r | r <;> rcases s with s | s
  · simpa [Matrix.one_apply] using hentry
  · simpa [← hB1_map] using hentry
  · simpa [← hB1_map] using hentry
  · simpa [← hZ22_map] using hentry

/-- The Schur complement `appendixSchurM1` coincides with `appendixSchurM1Int` cast to `ℝ`. -/
theorem appendixSchurM1_eq_map_int :
    appendixSchurM1 = appendixSchurM1Int.map (Int.castRingHom ℝ) := by
  let e14 : Fin 4 ⊕ Fin 10 ≃ Fin 14 := finSumFinEquiv
  let LInt : Matrix (Fin 14) (Fin 14) ℤ :=
    appendixGraph.lapMatrix ℤ - (1 + 1 + 1 : Matrix (Fin 14) (Fin 14) ℤ)
  let B1Int : Matrix (Fin 4) (Fin 10) ℤ :=
    (appendixGraph.adjMatrix ℤ).submatrix (fun i ↦ e14 (.inl i)) (fun j ↦ e14 (.inr j))
  let Z22Int : Matrix (Fin 10) (Fin 10) ℤ :=
    LInt.submatrix (fun j ↦ e14 (.inr j)) (fun j ↦ e14 (.inr j))
  have hZ : Z22Int - (-B1Int)ᵀ * (-B1Int) = appendixSchurM1Int := by decide
  let φ : Matrix (Fin 10) (Fin 10) ℤ →+* Matrix (Fin 10) (Fin 10) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hL_map : LInt.map (Int.castRingHom ℝ) =
      appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ) := by
    ext r s
    simp [LInt, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  have hZ22 : φ Z22Int = appendixZ22 := by
    change Z22Int.map (Int.castRingHom ℝ) = appendixZ22
    rw [← Matrix.submatrix_map, hL_map]
    rfl
  have hB1 : B1Int.map (Int.castRingHom ℝ) = appendixB1 := by
    ext r s; simp [B1Int, e14, appendixB1, SimpleGraph.adjMatrix_apply]
  have hB1T : (B1Intᵀ).map (Int.castRingHom ℝ) = appendixB1ᵀ := by
    rw [← hB1]; rfl
  have hmul : φ ((-B1Int)ᵀ * (-B1Int)) = (-appendixB1)ᵀ * (-appendixB1) := by
    have hneg : (-B1Int)ᵀ * (-B1Int) = B1Intᵀ * B1Int := by simp
    have hnegR : (-appendixB1)ᵀ * (-appendixB1) = appendixB1ᵀ * appendixB1 := by simp
    rw [hneg, hnegR, ← hB1T, ← hB1]
    ext r s
    simp [φ, Matrix.mul_apply]
  have hmap := congrArg φ hZ
  rw [map_sub, hZ22, hmul] at hmap
  rw [appendixSchurM1_def, inv_one, Matrix.mul_one]
  exact hmap

/-- `appendixSchurM1` is real symmetric. -/
theorem isSymm_appendixSchurM1 : appendixSchurM1.IsSymm := by
  have hZ : appendixSchurM1Intᵀ = appendixSchurM1Int := by decide
  rw [Matrix.IsSymm, appendixSchurM1_eq_map_int]
  change (appendixSchurM1Intᵀ).map (Int.castRingHom ℝ) = _
  rw [hZ]

/-- `appendixSchurM1` is Hermitian. -/
theorem isHermitian_appendixSchurM1 : appendixSchurM1.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_appendixSchurM1.eq

private def appendixS1Int : Fin 10 → ℤ :=
  ![1, 1, 1, 2, 9, 2, 17, 16, 7, 1]

private def appendixW1Int : Fin 10 → ℤ :=
  ![17136, 17136, 17136, -8568, 952, 8568, 56, 63, 153, 7344]

private def appendixL1Int : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then appendixS1Int i
    else if i.1 < j.1 then 0
    else match i.1, j.1 with
    | 1, 0 => 0
    | 2, 0 => 0 | 2, 1 => -1
    | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => -1
    | 4, 0 => -1 | 4, 1 => -1 | 4, 2 => -2 | 4, 3 => 5
    | 5, 0 => -1 | 5, 1 => -1 | 5, 2 => -2 | 5, 3 => 5 | 5, 4 => 9
    | 6, 0 => -1 | 6, 1 => -1 | 6, 2 => -1 | 6, 3 => 4 | 6, 4 => 8 | 6, 5 => 1
    | 7, 0 => -1 | 7, 1 => -1 | 7, 2 => -1 | 7, 3 => 4 | 7, 4 => 8 | 7, 5 => 1 | 7, 6 => -1
    | 8, 0 => -1 | 8, 1 => 0 | 8, 2 => -1 | 8, 3 => 3 | 8, 4 => 5 | 8, 5 => 1 | 8, 6 => 5
    | 8, 7 => 5
    | 9, 0 => -1 | 9, 1 => -1 | 9, 2 => -2 | 9, 3 => 4 | 9, 4 => 6 | 9, 5 => 1 | 9, 6 => -3
    | 9, 7 => -3 | 9, 8 => -1
    | _, _ => 0

private lemma appendixS1Int_cast_ne_zero (i : Fin 10) : (appendixS1Int i : ℝ) ≠ 0 := by
  fin_cases i <;> simp [appendixS1Int]

private noncomputable def appendixL1Real : Matrix (Fin 10) (Fin 10) ℝ :=
  appendixL1Int.map (Int.castRingHom ℝ) *
    Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹)

private noncomputable def appendixD1Real (i : Fin 10) : ℝ :=
  (appendixW1Int i : ℝ) * (appendixS1Int i : ℝ) ^ 2 / 17136

private lemma appendixL1Real_blockUnitriangular :
    appendixL1Real.BlockUnitriangular (OrderDual.toDual ∘ (id : Fin 10 → Fin 10)) := by
  refine Matrix.blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun r s hrs ↦ ?_
  have hle : r.1 ≤ s.1 := not_lt.mp (hrs ∘ OrderDual.toDual_lt_toDual.mpr)
  rw [appendixL1Real, Matrix.mul_diagonal]
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hrseq : r = s := Fin.ext heq
    subst hrseq
    simp [appendixL1Int, mul_inv_cancel₀ (appendixS1Int_cast_ne_zero r)]
  · have hrsne : r ≠ s := Fin.ne_of_lt hlt
    have h0 : appendixL1Int r s = 0 := by
      dsimp only [appendixL1Int, Matrix.of_apply]
      split_ifs with h1
      · omega
      · omega
    simp [h0, Matrix.one_apply_ne hrsne]

private lemma appendixSchurM1_eq_blockLDU :
    appendixSchurM1 =
      appendixL1Real * Matrix.diagonal appendixD1Real * appendixL1Realᵀ := by
  have hZ :
      (17136 : ℤ) • appendixSchurM1Int =
        appendixL1Int * Matrix.diagonal appendixW1Int * appendixL1Intᵀ := by
    decide
  let φ : Matrix (Fin 10) (Fin 10) ℤ →+* Matrix (Fin 10) (Fin 10) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have hmap := congrArg φ hZ
  have hLHS : φ ((17136 : ℤ) • appendixSchurM1Int) = (17136 : ℝ) • appendixSchurM1 := by
    rw [map_zsmul]
    change (17136 : ℤ) • appendixSchurM1Int.map (Int.castRingHom ℝ) = _
    rw [← appendixSchurM1_eq_map_int]
    ext r s
    simp [zsmul_eq_mul, smul_eq_mul]
  rw [hLHS, map_mul, map_mul] at hmap
  have hLT : φ appendixL1Intᵀ = (appendixL1Int.map (Int.castRingHom ℝ))ᵀ := by
    ext r s; simp [φ]
  have hW : φ (Matrix.diagonal appendixW1Int) =
      Matrix.diagonal (fun i : Fin 10 ↦ (appendixW1Int i : ℝ)) := by
    ext r s; simp [φ, Matrix.diagonal_apply]
  rw [hLT, hW] at hmap
  have hmid :
      Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹) *
          Matrix.diagonal appendixD1Real *
          Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹) =
        (1 / 17136 : ℝ) • Matrix.diagonal (fun i : Fin 10 ↦ (appendixW1Int i : ℝ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, appendixD1Real]
      have hs0 := appendixS1Int_cast_ne_zero r
      field_simp
    · simp [Matrix.diagonal_apply_ne _ hrs]
  have hprod :
      appendixL1Real * Matrix.diagonal appendixD1Real * appendixL1Realᵀ =
        (1 / 17136 : ℝ) • ((appendixL1Int.map (Int.castRingHom ℝ)) *
          Matrix.diagonal (fun i : Fin 10 ↦ (appendixW1Int i : ℝ)) *
          (appendixL1Int.map (Int.castRingHom ℝ))ᵀ) := by
    have hL1T :
        appendixL1Realᵀ =
          Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹) *
            (appendixL1Int.map (Int.castRingHom ℝ))ᵀ := by
      simp [appendixL1Real, Matrix.transpose_mul]
    rw [hL1T]
    dsimp only [appendixL1Real]
    calc
      (appendixL1Int.map (Int.castRingHom ℝ) *
            Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹)) *
          Matrix.diagonal appendixD1Real *
          (Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹) *
            (appendixL1Int.map (Int.castRingHom ℝ))ᵀ)
        = appendixL1Int.map (Int.castRingHom ℝ) *
            (Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹) *
              Matrix.diagonal appendixD1Real *
              Matrix.diagonal (fun i : Fin 10 ↦ ((appendixS1Int i : ℝ))⁻¹)) *
            (appendixL1Int.map (Int.castRingHom ℝ))ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (1 / 17136 : ℝ) • ((appendixL1Int.map (Int.castRingHom ℝ)) *
            Matrix.diagonal (fun i : Fin 10 ↦ (appendixW1Int i : ℝ)) *
            (appendixL1Int.map (Int.castRingHom ℝ))ᵀ) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
  rw [hprod]
  change appendixSchurM1 = (1 / 17136 : ℝ) • (φ appendixL1Int *
    Matrix.diagonal (fun i : Fin 10 ↦ (appendixW1Int i : ℝ)) *
    (appendixL1Int.map (Int.castRingHom ℝ))ᵀ)
  rw [← hmap, smul_smul]
  norm_num

/-- The exact leading principal minors $(\Delta_1, \dots, \Delta_{10})$ of `appendixSchurM1` are
$(1, 1, 1, -2, -9, -18, -17, -16, -7, -3)$. -/
theorem leadingPrincipalMinor_appendixSchurM1 :
    (leadingPrincipalMinor appendixSchurM1 1 = 1) ∧
    (leadingPrincipalMinor appendixSchurM1 2 = 1) ∧
    (leadingPrincipalMinor appendixSchurM1 3 = 1) ∧
    (leadingPrincipalMinor appendixSchurM1 4 = -2) ∧
    (leadingPrincipalMinor appendixSchurM1 5 = -9) ∧
    (leadingPrincipalMinor appendixSchurM1 6 = -18) ∧
    (leadingPrincipalMinor appendixSchurM1 7 = -17) ∧
    (leadingPrincipalMinor appendixSchurM1 8 = -16) ∧
    (leadingPrincipalMinor appendixSchurM1 9 = -7) ∧
    (leadingPrincipalMinor appendixSchurM1 10 = -3) := by
  have hL := appendixL1Real_blockUnitriangular
  have hU : appendixL1Realᵀ.BlockUnitriangular (id : Fin 10 → Fin 10) :=
    Matrix.blockUnitriangular_transpose_iff.mp (by rwa [Matrix.transpose_transpose])
  have hd0 : appendixD1Real 0 = 1 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd1 : appendixD1Real 1 = 1 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd2 : appendixD1Real 2 = 1 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd3 : appendixD1Real 3 = -2 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd4 : appendixD1Real 4 = 9 / 2 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd5 : appendixD1Real 5 = 2 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd6 : appendixD1Real 6 = 17 / 18 := by
    norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd7 : appendixD1Real 7 = 16 / 17 := by
    norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd8 : appendixD1Real 8 = 7 / 16 := by
    norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hd9 : appendixD1Real 9 = 3 / 7 := by norm_num [appendixD1Real, appendixW1Int, appendixS1Int]
  have hstep : ∀ i : Fin 10,
      leadingPrincipalMinor appendixSchurM1 (i.1 + 1) =
        leadingPrincipalMinor appendixSchurM1 i.1 * appendixD1Real i := fun i ↦ by
    rw [appendixSchurM1_eq_blockLDU]
    exact leadingPrincipalMinor_succ_blockLDU_eq_mul appendixD1Real hL hU i
  have h0 : leadingPrincipalMinor appendixSchurM1 0 = 1 := leadingPrincipalMinor_zero _
  have h1 : leadingPrincipalMinor appendixSchurM1 1 = 1 := by
    simpa [h0, hd0] using hstep 0
  have h2 : leadingPrincipalMinor appendixSchurM1 2 = 1 := by
    simpa [h1, hd1] using hstep 1
  have h3 : leadingPrincipalMinor appendixSchurM1 3 = 1 := by
    simpa [h2, hd2] using hstep 2
  have h4 : leadingPrincipalMinor appendixSchurM1 4 = -2 := by
    have := hstep 3; dsimp at this; rw [h3, hd3] at this; linarith
  have h5 : leadingPrincipalMinor appendixSchurM1 5 = -9 := by
    have := hstep 4; dsimp at this; rw [h4, hd4] at this; linarith
  have h6 : leadingPrincipalMinor appendixSchurM1 6 = -18 := by
    have := hstep 5; dsimp at this; rw [h5, hd5] at this; linarith
  have h7 : leadingPrincipalMinor appendixSchurM1 7 = -17 := by
    have := hstep 6; dsimp at this; rw [h6, hd6] at this; linarith
  have h8 : leadingPrincipalMinor appendixSchurM1 8 = -16 := by
    have := hstep 7; dsimp at this; rw [h7, hd7] at this; linarith
  have h9 : leadingPrincipalMinor appendixSchurM1 9 = -7 := by
    have := hstep 8; dsimp at this; rw [h8, hd8] at this; linarith
  have h10 : leadingPrincipalMinor appendixSchurM1 10 = -3 := by
    have := hstep 9; dsimp at this; rw [h9, hd9] at this; linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- By leading-principal-minor diagonal congruence, `appendixSchurM1` has $9$ positive eigenvalues,
$1$ negative eigenvalue, and $0$ zero eigenvalues. -/
theorem matrixInertia_appendixSchurM1 :
    matrixInertia isHermitian_appendixSchurM1 = (9, 1, 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := leadingPrincipalMinor_appendixSchurM1
  have h0 : leadingPrincipalMinor appendixSchurM1 0 = 1 := leadingPrincipalMinor_zero _
  have hΔ : ∀ i : Fin 10, leadingPrincipalMinor appendixSchurM1 (i.1 + 1) ≠ 0 := by
    intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  let d : Fin 10 → ℝ := fun i ↦
    leadingPrincipalMinor appendixSchurM1 (i.1 + 1) / leadingPrincipalMinor appendixSchurM1 i.1
  have hcongr := isCongruent_diagonal_leadingPrincipalMinor isSymm_appendixSchurM1 hΔ
  rw [(isCongruent_iff_matrixInertia_eq isHermitian_appendixSchurM1
    (Matrix.isHermitian_diagonal d)).mp hcongr, matrixInertia_diagonal]
  have hpos_set : (Finset.univ.filter fun i : Fin 10 ↦ 0 < d i) = Finset.univ.erase 3 := by
    ext i; fin_cases i <;> simp [d, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hneg_set : (Finset.univ.filter fun i : Fin 10 ↦ d i < 0) = {3} := by
    ext i; fin_cases i <;> simp [d, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> norm_num
  have hzero_set : (Finset.univ.filter fun i : Fin 10 ↦ d i = 0) = ∅ := by
    ext i; fin_cases i <;> simp [d, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hpos_set, hneg_set, hzero_set]
  decide

/-- The shifted Laplacian `appendixGraph.lapMatrix ℝ - 3 • 1` has inertia `(13, 1, 0)`. -/
theorem matrixInertia_appendixGraph_lapMatrix_sub_three :
    matrixInertia (isHermitian_lapMatrix_sub_smul_one appendixGraph 3) = (13, 1, 0) := by
  let e14 : Fin 4 ⊕ Fin 10 ≃ Fin 14 := finSumFinEquiv
  have hL : (appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).IsHermitian :=
    isHermitian_lapMatrix_sub_smul_one appendixGraph 3
  have hsub_inert : matrixInertia (hL.submatrix e14) = matrixInertia hL :=
    matrixInertia_submatrix_equiv hL e14
  have hcongr :
      IsCongruent
        ((appendixGraph.lapMatrix ℝ - (3 : ℝ) • (1 : Matrix (Fin 14) (Fin 14) ℝ)).submatrix
          e14 e14)
        (Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 appendixSchurM1) := by
    rw [show e14 = (finSumFinEquiv : Fin 4 ⊕ Fin 10 ≃ Fin 14) from rfl,
      appendix_lapMatrix_sub_three_submatrix_eq_fromBlocks, appendixSchurM1_def]
    exact isCongruent_fromBlocks_schurComplement (-appendixB1) appendixZ22 Matrix.isSymm_one
      (by simp)
  have hDiag :
      (Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 appendixSchurM1).IsHermitian :=
    Matrix.IsHermitian.fromBlocks
      (Matrix.isHermitian_one : (1 : Matrix (Fin 4) (Fin 4) ℝ).IsHermitian)
      (by simp) isHermitian_appendixSchurM1
  have hinert_eq : matrixInertia (hL.submatrix e14) = matrixInertia hDiag :=
    (isCongruent_iff_matrixInertia_eq (hL.submatrix e14) hDiag).mp hcongr
  rw [← hsub_inert, hinert_eq,
    matrixInertia_fromBlocks_zero Matrix.isHermitian_one isHermitian_appendixSchurM1,
    matrixInertia_one, matrixInertia_appendixSchurM1, Fintype.card_fin]
  rfl

/-- The $14$-vertex, $33$-edge graph `appendixGraph` satisfies $a(G) > 3$. -/
theorem three_lt_algebraicConnectivity_appendixGraph :
    3 < appendixGraph.algebraicConnectivity := by
  rw [lt_algebraicConnectivity_iff_matrixInertia appendixGraph (by norm_num : (0 : ℝ) < 3),
    matrixInertia_appendixGraph_lapMatrix_sub_three, Fintype.card_fin]

/-- On $n = 14$ vertices and $m = 33 = 3(14 - 3)$ edges, `appendixGraph` has strictly larger
algebraic connectivity than the complete bipartite graph $K_{3, 11}$. -/
theorem algebraicConnectivity_completeBipartiteGraph_three_eleven_lt_appendixGraph :
    (completeBipartiteGraph (Fin 3) (Fin 11)).algebraicConnectivity <
      appendixGraph.algebraicConnectivity := by
  have hK : (completeBipartiteGraph (Fin 3) (Fin 11)).algebraicConnectivity = 3 := by
    rw [PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph
      (α := Fin 3) (β := Fin 11) (by decide)]
    norm_num
  linarith [three_lt_algebraicConnectivity_appendixGraph]

/-- On $n = 14$ vertices and $m = 33 = 3(14 - 3)$ edges, the extremal algebraic connectivity
satisfies $\alpha(14, 33) > 3$. -/
theorem three_lt_maxAlgebraicConnectivity_fourteen_thirtyThree :
    3 < maxAlgebraicConnectivity 14 33 := by
  have hle := algebraicConnectivity_le_maxAlgebraicConnectivity appendixGraph
  rw [Fintype.card_fin, card_edgeFinset_appendixGraph] at hle
  linarith [three_lt_algebraicConnectivity_appendixGraph]

/-- Complete bipartite graphs $K_{3, n - 3}$ do not in general maximize algebraic connectivity
among simple graphs on $n$ vertices with $3(n - 3)$ edges (witnessed at $n = 14$). -/
theorem algebraicConnectivity_completeBipartiteGraph_lt_maxAlgebraicConnectivity_three :
    (completeBipartiteGraph (Fin 3) (Fin (14 - 3))).algebraicConnectivity <
      maxAlgebraicConnectivity 14 (3 * (14 - 3)) := by
  change (completeBipartiteGraph (Fin 3) (Fin 11)).algebraicConnectivity <
    maxAlgebraicConnectivity 14 33
  have hK : (completeBipartiteGraph (Fin 3) (Fin 11)).algebraicConnectivity = 3 := by
    rw [PaperLib.SimpleGraph.algebraicConnectivity_completeBipartiteGraph
      (α := Fin 3) (β := Fin 11) (by decide)]
    norm_num
  linarith [three_lt_maxAlgebraicConnectivity_fourteen_thirtyThree]

end AppendixCounterexample

end Papers.arxiv_2608_09879
