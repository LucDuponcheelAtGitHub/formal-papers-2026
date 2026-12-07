module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mandal, Pallabi Manna, "The
   Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs",
   arXiv:2610.08599, https://arxiv.org/abs/2610.08599. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2610_08599.CGraph
public import Papers.arxiv_2610_08599.DiameterAndMaster

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Distance Signless Laplacian Spectrum of $\mathcal{C}$-Graphs

This module formalizes Section 4.1–4.4 of `arXiv:2610.08599` for the distance signless
Laplacian matrix `D^Q(G) = Tr(G) + D(G)` (`SimpleGraph.distSignlessLapMatrix`) of connected
$\mathcal{C}$-graphs `cGraph α`:

1. **Diameter-2 matrix identity**: `D^Q(G) = (2n - 4)I + 2J - Q(G)` for any finite connected
   graph with `G.diam ≤ 2`, specialized to `cGraph α`, together with closed-form intra-block
   and cross-block distances on `cGraph α`.
2. **Local twin eigenvalues (`thm:DQlocal`)**: `distSignlessLocalEig α i` (`Tr_i - 1` for
   clique blocks `Even i.1`, `Tr_i - 2` for independent blocks `Odd i.1`) with explicit twin
   difference eigenvectors `twinDiffVec α i a b`, linear independence of `α i - 1` vectors,
   eigenspace dimension lower bound, and characteristic-root multiplicity lower bound.
3. **Equitable quotient matrix and full spectrum (`thm:DQquotient`)**: `distSignlessQuotient α`
   realized via `Matrix.shiftedBlockEquitableQuotient`, its exact entries, nonnegativity, row sums
   `2 * Tr_i`, equitable partition property, quotient characteristic polynomial divisibility and
   real splitting, and exact root-multiset decomposition.
4. **Distinct eigenvalue bound (`thm:DQdistinctbound`)**: at most `2 * m` distinct eigenvalues in
   both `charpoly.roots.toFinset.card` and `(spectrum ℝ _).ncard`.
5. **Characteristic polynomial factorization (`thm:DQpoly`)**: product formula in terms of
   `(distSignlessQuotient α).charpoly` and the local twin factors, including the split form over
   clique (`Even i.1 ∧ 2 ≤ α i`) and independent (`Odd i.1 ∧ 2 ≤ α i`) blocks.
6. **Worked example (`ex:DQ`)**: exact block degrees, transmissions, quotient matrix, local
   eigenvalue multiset, and factored characteristic polynomial for `C(4, 3, 2, 2)`.

## Main declarations

- `distSignlessLapMatrix_eq_sub_signlessLapMatrix`,
  `distSignlessLapMatrix_cGraph_eq_sub_signlessLapMatrix`
- `dist_cGraph_same_block`, `dist_cGraph_ne_block`, `dist_cGraph_twin_eq`
- `distSignlessLocalEig`, `twinDiffVec`, `distSignlessLapMatrix_mulVec_twinDiffVec`,
  `linearIndependent_twinDiffVec`, `sub_one_le_finrank_eigenspace_distSignlessLocalEig`,
  `sub_one_le_count_roots_distSignlessLocalEig`, `hasEigenvalue_distSignlessLocalEig`,
  `mem_spectrum_distSignlessLocalEig`, `distSignlessLocalEig_spec_and_multiplicity`
- `distSignlessQuotient`, `distSignlessQuotient_apply_self`, `distSignlessQuotient_apply_of_ne`,
  `distSignlessQuotient_nonneg`, `sum_distSignlessQuotient_row`,
  `distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix`,
  `isEquitablePartition_distSignlessLapMatrix_cGraph`, `charpoly_distSignlessQuotient_dvd`,
  `splits_charpoly_distSignlessQuotient`, `roots_charpoly_distSignlessLapMatrix_cGraph`
- `card_distinctDistSignlessLapEigenvalues_le`, `ncard_spectrum_distSignlessLapMatrix_cGraph_le`
- `charpoly_distSignlessLapMatrix_cGraph`, `charpoly_distSignlessLapMatrix_cGraph_eq_prod_even_odd`
- `ex_4_3_2_2_blockDegree`, `ex_4_3_2_2_blockTransmission`, `ex_4_3_2_2_distSignlessQuotient`,
  `ex_4_3_2_2_localEigMultiset`, `ex_4_3_2_2_charpoly`

## Source correspondence

- `ArXiv.tex` (`arXiv:2610.08599`):
  - Section 4, line 360: `distSignlessLapMatrix_eq_sub_signlessLapMatrix`,
    `distSignlessLapMatrix_cGraph_eq_sub_signlessLapMatrix`.
  - Theorem 4.1 (`ArXiv.tex:366–378`): `distSignlessLocalEig`, `twinDiffVec`,
    `distSignlessLapMatrix_mulVec_twinDiffVec`, `linearIndependent_twinDiffVec`,
    `sub_one_le_finrank_eigenspace_distSignlessLocalEig`,
    `sub_one_le_count_roots_distSignlessLocalEig`, `distSignlessLocalEig_spec_and_multiplicity`.
  - Theorem 4.3 (`ArXiv.tex:388–400`): `distSignlessQuotient`,
    `distSignlessQuotient_apply_self`, `distSignlessQuotient_apply_of_ne`,
    `distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix`,
    `isEquitablePartition_distSignlessLapMatrix_cGraph`, `charpoly_distSignlessQuotient_dvd`,
    `splits_charpoly_distSignlessQuotient`, `roots_charpoly_distSignlessLapMatrix_cGraph`.
  - Example 4.4 (`ArXiv.tex:402–408`): `ex_4_3_2_2_blockDegree`,
    `ex_4_3_2_2_blockTransmission`, `ex_4_3_2_2_distSignlessQuotient`,
    `ex_4_3_2_2_localEigMultiset`, `ex_4_3_2_2_charpoly`.
  - Theorem 4.5 (`ArXiv.tex:413–419`):
    `card_distinctDistSignlessLapEigenvalues_le`, `ncard_spectrum_distSignlessLapMatrix_cGraph_le`.
  - Theorem 4.6 (`ArXiv.tex:426–435`): `charpoly_distSignlessLapMatrix_cGraph`,
    `charpoly_distSignlessLapMatrix_cGraph_eq_prod_even_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Diameter-2 Signless Identity and Pairwise Distances in $\mathcal{C}$-Graphs -/

section DiameterTwoAndDistances

open SimpleGraph

/-- For every finite connected graph `G` with `G.diam ≤ 2`, the distance signless Laplacian
over any commutative ring `R` satisfies `D^Q(G) = (2n - 4)I + 2J - Q(G)`. -/
theorem distSignlessLapMatrix_eq_sub_signlessLapMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : G.diam ≤ 2) :
    G.distSignlessLapMatrix R =
      (2 * (Fintype.card V : R) - 4) • (1 : Matrix V V R) +
        (2 : R) • Matrix.of (fun _ _ : V ↦ (1 : R)) - G.signlessLapMatrix R := by
  ext u v
  rw [distSignlessLapMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply]
  have hdist := distanceMatrix_eq_two_mul_of_diam_le_two (R := R) hconn hdiam
  have hdist_uv := congrFun (congrFun hdist u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.one_apply] at hdist_uv ⊢
  rw [hdist_uv]
  by_cases huv : u = v
  · subst huv
    have htr := transmission_eq_two_mul_sub_degree_of_diam_le_two hconn hdiam u
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    have hdeg : G.degree u + 1 ≤ Fintype.card V := G.degree_lt_card_verts u
    have htr_cast : (G.transmission u : R) =
        2 * ((Fintype.card V : R) - 1) - (G.degree u : R) := by
      have h1n : G.transmission u + G.degree u = 2 * (Fintype.card V - 1) := by omega
      have h1 : (G.transmission u : R) + (G.degree u : R) =
          ((2 * (Fintype.card V - 1) : ℕ) : R) := by
        rw [← Nat.cast_add, h1n]
      have h2 : ((2 * (Fintype.card V - 1) : ℕ) : R) =
          (2 : R) * ((Fintype.card V : R) - 1) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hcard, Nat.cast_one]
      linear_combination h1 + h2
    simp only [transmissionMatrix_apply_eq, signlessLapMatrix_apply_eq, adjMatrix_apply,
      G.loopless.irrefl u, ↓reduceIte, sub_zero, htr_cast]
    ring
  · simp only [transmissionMatrix_apply_ne G R huv, zero_add,
      signlessLapMatrix_apply_ne G R huv, adjMatrix_apply, huv, ↓reduceIte, mul_zero]
    ring

/-- Specialization of `distSignlessLapMatrix_eq_sub_signlessLapMatrix` to a connected
$\mathcal{C}$-graph `cGraph α` (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`). -/
theorem distSignlessLapMatrix_cGraph_eq_sub_signlessLapMatrix {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (R : Type*) [CommRing R] :
    (cGraph α).distSignlessLapMatrix R =
      (2 * ((∑ k : Fin m, α k : ℕ) : R) - 4) •
          (1 : Matrix (Σ i : Fin m, Fin (α i)) (Σ i : Fin m, Fin (α i)) R) +
        (2 : R) • Matrix.of (fun _ _ ↦ (1 : R)) - (cGraph α).signlessLapMatrix R := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  simpa [card_cGraph] using distSignlessLapMatrix_eq_sub_signlessLapMatrix (R := R) hconn hdiam

/-- In a connected $\mathcal{C}$-graph (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), distinct vertices in
block `i` have distance `1` if `Even i.1` (clique block) and `2` if `Odd i.1` (independent block).
-/
theorem dist_cGraph_same_block {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) {a b : Fin (α i)} (hab : a ≠ b) :
    (cGraph α).dist ⟨i, a⟩ ⟨i, b⟩ = if Even i.1 then 1 else 2 := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  have hne : (⟨i, a⟩ : Σ k, Fin (α k)) ≠ ⟨i, b⟩ := fun h ↦
    hab (eq_of_heq (Sigma.mk.inj h).2)
  rw [dist_eq_ite_of_diam_le_two hconn hdiam]
  simp only [hne, ↓reduceIte, cGraph_adj_same_block_iff_even hm α i hab]

/-- In a connected $\mathcal{C}$-graph (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), vertices in distinct
blocks `i ≠ j` have distance `1` if `Odd (max i.1 j.1)` and `2` otherwise. -/
theorem dist_cGraph_ne_block {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) {i j : Fin m} (hij : i ≠ j) (a : Fin (α i)) (b : Fin (α j)) :
    (cGraph α).dist ⟨i, a⟩ ⟨j, b⟩ = if Odd (max i.1 j.1) then 1 else 2 := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  have hne : (⟨i, a⟩ : Σ k, Fin (α k)) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
  have hodd : Odd (m - max i.1 j.1) ↔ Odd (max i.1 j.1) := by
    have hlt : max i.1 j.1 < m := max_lt i.isLt j.isLt
    rw [← Nat.not_even_iff_odd, Nat.even_sub (Nat.le_of_lt hlt), ← Nat.not_even_iff_odd]
    simp [hm]
  rw [dist_eq_ite_of_diam_le_two hconn hdiam]
  simp only [hne, ↓reduceIte, cGraph_adj_of_ne_block α hij a b, hodd]

/-- Twin vertices `⟨i, a⟩` and `⟨i, b⟩` in block `i` of a connected $\mathcal{C}$-graph have
equal distance to every vertex `v ∉ {⟨i, a⟩, ⟨i, b⟩}`. -/
theorem dist_cGraph_twin_eq {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) {a b : Fin (α i)}
    {v : Σ k : Fin m, Fin (α k)} (hva : v ≠ ⟨i, a⟩) (hvb : v ≠ ⟨i, b⟩) :
    (cGraph α).dist v ⟨i, a⟩ = (cGraph α).dist v ⟨i, b⟩ := by
  rcases v with ⟨j, c⟩
  by_cases hji : j = i
  · subst hji
    have hca : c ≠ a := fun h ↦ hva (by subst h; rfl)
    have hcb : c ≠ b := fun h ↦ hvb (by subst h; rfl)
    rw [dist_cGraph_same_block hm2 hm hα j hca, dist_cGraph_same_block hm2 hm hα j hcb]
  · rw [dist_cGraph_ne_block hm2 hm hα hji c a, dist_cGraph_ne_block hm2 hm hα hji c b]

end DiameterTwoAndDistances

/-! ### 2. Local Twin Eigenvalues (`thm:DQlocal`) -/

section LocalEigenvalues

open SimpleGraph

/-- Local twin eigenvalue of `D^Q(C(α))` at block `i : Fin m`:
`Tr_i - 1` when `Even i.1` (odd `1`-based block, clique) and `Tr_i - 2` when `Odd i.1`
(even `1`-based block, independent set). -/
@[expose]
def distSignlessLocalEig {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : ℝ :=
  (blockTransmission α i : ℝ) - if Even i.1 then 1 else 2

/-- Definitional unfolding of `distSignlessLocalEig`. -/
theorem distSignlessLocalEig_def {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    distSignlessLocalEig α i = (blockTransmission α i : ℝ) - if Even i.1 then 1 else 2 := rfl

/-- Evaluation of `distSignlessLocalEig` on a clique block (`Even i.1`). -/
theorem distSignlessLocalEig_of_even {m : ℕ} (α : Fin m → ℕ) {i : Fin m} (hi : Even i.1) :
    distSignlessLocalEig α i = (blockTransmission α i : ℝ) - 1 := by
  simp [distSignlessLocalEig_def, hi]

/-- Evaluation of `distSignlessLocalEig` on an independent block (`Odd i.1`). -/
theorem distSignlessLocalEig_of_odd {m : ℕ} (α : Fin m → ℕ) {i : Fin m} (hi : Odd i.1) :
    distSignlessLocalEig α i = (blockTransmission α i : ℝ) - 2 := by
  simp [distSignlessLocalEig_def, Nat.not_even_iff_odd.mpr hi]

/-- Twin difference vector `e_{⟨i, a⟩} - e_{⟨i, b⟩}` on `Σ k : Fin m, Fin (α k)`. -/
@[expose]
def twinDiffVec {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (a b : Fin (α i)) :
    (Σ k : Fin m, Fin (α k)) → ℝ :=
  Pi.single (⟨i, a⟩ : Σ k : Fin m, Fin (α k)) (1 : ℝ) -
    Pi.single (⟨i, b⟩ : Σ k : Fin m, Fin (α k)) (1 : ℝ)

/-- Definitional unfolding of `twinDiffVec`. -/
theorem twinDiffVec_def {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (a b : Fin (α i)) :
    twinDiffVec α i a b =
      Pi.single (⟨i, a⟩ : Σ k : Fin m, Fin (α k)) (1 : ℝ) -
        Pi.single (⟨i, b⟩ : Σ k : Fin m, Fin (α k)) (1 : ℝ) := rfl

@[simp]
theorem twinDiffVec_apply {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (a b : Fin (α i))
    (v : Σ k : Fin m, Fin (α k)) :
    twinDiffVec α i a b v =
      (if v = ⟨i, a⟩ then (1 : ℝ) else 0) - if v = ⟨i, b⟩ then (1 : ℝ) else 0 := by
  simp [twinDiffVec_def, Pi.single_apply]

/-- For distinct `a ≠ b` in block `i`, `twinDiffVec α i a b` is nonzero. -/
theorem twinDiffVec_ne_zero {m : ℕ} (α : Fin m → ℕ) (i : Fin m) {a b : Fin (α i)}
    (hab : a ≠ b) : twinDiffVec α i a b ≠ 0 := by
  intro h
  have hev := congrFun h ⟨i, a⟩
  have hne : (⟨i, a⟩ : Σ k, Fin (α k)) ≠ ⟨i, b⟩ := fun hs ↦
    hab (eq_of_heq (Sigma.mk.inj hs).2)
  simp [hne] at hev

/-- Twin difference vectors for distinct vertices `a ≠ b` in block `i` are eigenvectors of
`(cGraph α).distSignlessLapMatrix ℝ` with eigenvalue `distSignlessLocalEig α i`. -/
theorem distSignlessLapMatrix_mulVec_twinDiffVec {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (i : Fin m) {a b : Fin (α i)} (hab : a ≠ b) :
    (cGraph α).distSignlessLapMatrix ℝ *ᵥ twinDiffVec α i a b =
      distSignlessLocalEig α i • twinDiffVec α i a b := by
  ext v
  have hab_mk : (⟨i, a⟩ : Σ k, Fin (α k)) ≠ ⟨i, b⟩ := fun h ↦
    hab (eq_of_heq (Sigma.mk.inj h).2)
  have hmul :
      ((cGraph α).distSignlessLapMatrix ℝ *ᵥ twinDiffVec α i a b) v =
        (cGraph α).distSignlessLapMatrix ℝ v ⟨i, a⟩ -
          (cGraph α).distSignlessLapMatrix ℝ v ⟨i, b⟩ := by
    rw [Matrix.mulVec, dotProduct]
    simp only [twinDiffVec_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hmul, Pi.smul_apply, smul_eq_mul, twinDiffVec_apply]
  by_cases hva : v = ⟨i, a⟩
  · subst hva
    simp only [distSignlessLapMatrix_apply_eq, distSignlessLapMatrix_apply_ne _ _ hab_mk,
      transmission_cGraph hm2 hm hα, dist_cGraph_same_block hm2 hm hα i hab, ↓reduceIte, hab_mk,
      distSignlessLocalEig_def]
    split_ifs <;> norm_num
  · by_cases hvb : v = ⟨i, b⟩
    · subst hvb
      simp only [distSignlessLapMatrix_apply_ne _ _ hab_mk.symm, distSignlessLapMatrix_apply_eq,
        transmission_cGraph hm2 hm hα, dist_cGraph_same_block hm2 hm hα i hab.symm, hab_mk.symm,
        ↓reduceIte, distSignlessLocalEig_def]
      split_ifs <;> norm_num
    · simp only [distSignlessLapMatrix_apply_ne _ _ hva, distSignlessLapMatrix_apply_ne _ _ hvb,
        dist_cGraph_twin_eq hm2 hm hα i hva hvb, hva, hvb, ↓reduceIte, sub_self, mul_zero]

/-- Twin difference vectors for `a ≠ b` belong to the `distSignlessLocalEig α i`-eigenspace
of `(cGraph α).distSignlessLapMatrix ℝ`. -/
theorem twinDiffVec_mem_eigenspace {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) {a b : Fin (α i)} (hab : a ≠ b) :
    twinDiffVec α i a b ∈
      Module.End.eigenspace ((cGraph α).distSignlessLapMatrix ℝ).mulVecLin
        (distSignlessLocalEig α i) := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact distSignlessLapMatrix_mulVec_twinDiffVec hm2 hm hα i hab

/-- The `α i - 1` twin difference vectors `twinDiffVec α i ⟨k + 1, _⟩ ⟨0, _⟩` in block `i` are
linearly independent over `ℝ`. -/
theorem linearIndependent_twinDiffVec {m : ℕ} (α : Fin m → ℕ) (i : Fin m) (hi : 1 ≤ α i) :
    LinearIndependent ℝ fun k : Fin (α i - 1) ↦
      twinDiffVec α i ⟨k.1 + 1, by omega⟩ ⟨0, hi⟩ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hval := congrFun hg ⟨i, ⟨j.1 + 1, by omega⟩⟩
  rw [Finset.sum_apply] at hval
  have hj0 : (⟨i, ⟨j.1 + 1, by omega⟩⟩ : Σ k, Fin (α k)) ≠ ⟨i, ⟨0, hi⟩⟩ := fun h ↦ by
    have := Fin.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
    omega
  have hsum :
      (∑ k : Fin (α i - 1),
          (g k • twinDiffVec α i ⟨k.1 + 1, by omega⟩ ⟨0, hi⟩)
            ⟨i, ⟨j.1 + 1, by omega⟩⟩) = g j := by
    rw [Finset.sum_eq_single j]
    · simp [hj0]
    · intro k _ hkj
      have hne : (⟨i, ⟨j.1 + 1, by omega⟩⟩ : Σ t, Fin (α t)) ≠
          ⟨i, ⟨k.1 + 1, by omega⟩⟩ := fun h ↦ by
        have hk := Fin.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
        exact hkj (Fin.ext (by omega))
      simp [hne, hj0]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, Pi.zero_apply] at hval
  exact hval

/-- Eigenspace dimension lower bound (`thm:DQlocal`): the `distSignlessLocalEig α i`-eigenspace
of `(cGraph α).distSignlessLapMatrix ℝ` has dimension at least `α i - 1`. -/
theorem sub_one_le_finrank_eigenspace_distSignlessLocalEig {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (i : Fin m) :
    α i - 1 ≤
      Module.finrank ℝ
        (Module.End.eigenspace ((cGraph α).distSignlessLapMatrix ℝ).mulVecLin
          (distSignlessLocalEig α i)) := by
  let E :=
    Module.End.eigenspace ((cGraph α).distSignlessLapMatrix ℝ).mulVecLin
      (distSignlessLocalEig α i)
  let v : Fin (α i - 1) → E := fun k ↦
    ⟨twinDiffVec α i ⟨k.1 + 1, by have := k.2; have := hα i; omega⟩ ⟨0, hα i⟩,
      twinDiffVec_mem_eigenspace hm2 hm hα i (a := ⟨k.1 + 1, by have := k.2; have := hα i; omega⟩)
        (b := ⟨0, hα i⟩) (Fin.ne_of_val_ne (Nat.succ_ne_zero k.1))⟩
  have hli : LinearIndependent ℝ v := by
    have hcomp : ((E.subtype) ∘ v) =
        fun k : Fin (α i - 1) ↦
          twinDiffVec α i ⟨k.1 + 1, by have := k.2; have := hα i; omega⟩ ⟨0, hα i⟩ := rfl
    exact LinearIndependent.of_comp E.subtype (hcomp ▸ linearIndependent_twinDiffVec α i (hα i))
  simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Characteristic-root multiplicity lower bound (`thm:DQlocal`): `distSignlessLocalEig α i`
occurs at least `α i - 1` times in `((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots`. -/
theorem sub_one_le_count_roots_distSignlessLocalEig {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (i : Fin m) :
    α i - 1 ≤
      ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count (distSignlessLocalEig α i) := by
  let M := (cGraph α).distSignlessLapMatrix ℝ
  let E := Module.End.eigenspace M.mulVecLin (distSignlessLocalEig α i)
  have hdvd : (Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ Module.finrank ℝ E ∣
      M.charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem M.mulVecLin E
      (distSignlessLocalEig α i) fun _ hx ↦ Module.End.mem_eigenspace_iff.mp hx
  have hle :
      ((Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ Module.finrank ℝ E).roots ≤
        M.charpoly.roots :=
    Polynomial.roots.le_of_dvd M.charpoly_monic.ne_zero hdvd
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton] at hle
  have hcount := (Multiset.le_iff_count.mp hle) (distSignlessLocalEig α i)
  rw [Multiset.count_replicate_self] at hcount
  exact (sub_one_le_finrank_eigenspace_distSignlessLocalEig hm2 hm hα i).trans hcount

/-- When `2 ≤ α i`, `distSignlessLocalEig α i` is an eigenvalue of
`((cGraph α).distSignlessLapMatrix ℝ).mulVecLin`. -/
theorem hasEigenvalue_distSignlessLocalEig {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) (hi : 2 ≤ α i) :
    Module.End.HasEigenvalue ((cGraph α).distSignlessLapMatrix ℝ).mulVecLin
      (distSignlessLocalEig α i) := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  have hne : (⟨1, by omega⟩ : Fin (α i)) ≠ ⟨0, hα i⟩ := Fin.ne_of_val_ne one_ne_zero
  exact ⟨twinDiffVec α i ⟨1, by omega⟩ ⟨0, hα i⟩,
    twinDiffVec_mem_eigenspace hm2 hm hα i hne, twinDiffVec_ne_zero α i hne⟩

/-- When `2 ≤ α i`, `distSignlessLocalEig α i` belongs to
`spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ)`. -/
theorem mem_spectrum_distSignlessLocalEig {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) (hi : 2 ≤ α i) :
    distSignlessLocalEig α i ∈ spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ) := by
  rw [Matrix.mem_spectrum_iff_mem_roots_charpoly]
  have hcount :
      0 < ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count (distSignlessLocalEig α i) :=
    lt_of_lt_of_le (by omega) (sub_one_le_count_roots_distSignlessLocalEig hm2 hm hα i)
  exact Multiset.count_pos.mp hcount

/-- **Theorem (`thm:DQlocal`)**: for any block `i` with `2 ≤ α i`, `distSignlessLocalEig α i`
is in `spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ)` with eigenspace dimension and algebraic
multiplicity at least `α i - 1`. -/
theorem distSignlessLocalEig_spec_and_multiplicity {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) (i : Fin m) (hi : 2 ≤ α i) :
    distSignlessLocalEig α i ∈ spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ) ∧
      α i - 1 ≤
        Module.finrank ℝ
          (Module.End.eigenspace ((cGraph α).distSignlessLapMatrix ℝ).mulVecLin
            (distSignlessLocalEig α i)) ∧
      α i - 1 ≤
        ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.count (distSignlessLocalEig α i) :=
  ⟨mem_spectrum_distSignlessLocalEig hm2 hm hα i hi,
    sub_one_le_finrank_eigenspace_distSignlessLocalEig hm2 hm hα i,
    sub_one_le_count_roots_distSignlessLocalEig hm2 hm hα i⟩

end LocalEigenvalues

/-! ### 3. Quotient Matrix and Full Spectral Decomposition (`thm:DQquotient`) -/

section QuotientAndFullSpectrum

open SimpleGraph

/-- The `m × m` distance signless Laplacian quotient matrix `Q_{D^Q}` of `cGraph α`, built via
`Matrix.shiftedBlockEquitableQuotient`. -/
@[expose]
def distSignlessQuotient {m : ℕ} (α : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.shiftedBlockEquitableQuotient α
    (fun i ↦ (blockTransmission α i : ℝ))
    (fun i ↦ if Even i.1 then (1 : ℝ) else 2)
    (Matrix.of fun i j ↦ if Odd (max i.1 j.1) then (1 : ℝ) else 2)

/-- Definitional unfolding of `distSignlessQuotient`. -/
theorem distSignlessQuotient_def {m : ℕ} (α : Fin m → ℕ) :
    distSignlessQuotient α =
      Matrix.shiftedBlockEquitableQuotient α
        (fun i ↦ (blockTransmission α i : ℝ))
        (fun i ↦ if Even i.1 then (1 : ℝ) else 2)
        (Matrix.of fun i j ↦ if Odd (max i.1 j.1) then (1 : ℝ) else 2) := rfl

@[simp]
theorem distSignlessQuotient_apply_self {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    distSignlessQuotient α i i =
      (blockTransmission α i : ℝ) +
        ((α i - 1 : ℕ) : ℝ) * (if Even i.1 then (1 : ℝ) else 2) := by
  simp [distSignlessQuotient_def]

@[simp]
theorem distSignlessQuotient_apply_of_ne {m : ℕ} (α : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) :
    distSignlessQuotient α i j =
      (α j : ℝ) * (if Odd (max i.1 j.1) then (1 : ℝ) else 2) := by
  simp [distSignlessQuotient_def, hij]

/-- Entrywise expansion of `distSignlessQuotient α i j`. -/
theorem distSignlessQuotient_apply {m : ℕ} (α : Fin m → ℕ) (i j : Fin m) :
    distSignlessQuotient α i j =
      if i = j then
        (blockTransmission α i : ℝ) +
          ((α i - 1 : ℕ) : ℝ) * (if Even i.1 then (1 : ℝ) else 2)
      else
        (α j : ℝ) * (if Odd (max i.1 j.1) then (1 : ℝ) else 2) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Every entry of `distSignlessQuotient α` is nonnegative. -/
theorem distSignlessQuotient_nonneg {m : ℕ} (α : Fin m → ℕ) (i j : Fin m) :
    0 ≤ distSignlessQuotient α i j := by
  by_cases hij : i = j
  · subst hij
    rw [distSignlessQuotient_apply_self]
    split_ifs <;> positivity
  · rw [distSignlessQuotient_apply_of_ne α hij]
    split_ifs <;> positivity

/-- For a connected $\mathcal{C}$-graph (`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`),
`(cGraph α).distSignlessLapMatrix ℝ` equals `Matrix.shiftedBlockEquitableMatrix` with diagonal
block shifts `blockTransmission α i`, intra-block weights `if Even i.1 then 1 else 2`, and
inter-block weights `if Odd (max i.1 j.1) then 1 else 2`. -/
theorem distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    (cGraph α).distSignlessLapMatrix ℝ =
      Matrix.shiftedBlockEquitableMatrix α
        (fun i ↦ (blockTransmission α i : ℝ))
        (fun i ↦ if Even i.1 then (1 : ℝ) else 2)
        (Matrix.of fun i j ↦ if Odd (max i.1 j.1) then (1 : ℝ) else 2) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : (⟨i, a⟩ : Σ k, Fin (α k)) = ⟨j, b⟩
  · have hij : i = j := congrArg Sigma.fst huv
    subst hij
    obtain rfl : a = b := eq_of_heq (Sigma.mk.inj huv).2
    simp only [↓reduceIte, distSignlessLapMatrix_apply_eq, transmission_cGraph hm2 hm hα]
  · simp only [huv, ↓reduceIte, distSignlessLapMatrix_apply_ne _ _ huv]
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
      simp only [↓reduceIte, dist_cGraph_same_block hm2 hm hα i hab]
      split_ifs <;> norm_num
    · simp only [hij, ↓reduceIte, dist_cGraph_ne_block hm2 hm hα hij a b, Matrix.of_apply]
      split_ifs <;> norm_num

/-- The block projection `Sigma.fst` is an equitable partition of
`(cGraph α).distSignlessLapMatrix ℝ` with quotient matrix `distSignlessQuotient α`. -/
theorem isEquitablePartition_distSignlessLapMatrix_cGraph {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    Matrix.IsEquitablePartition Sigma.fst (distSignlessQuotient α)
      ((cGraph α).distSignlessLapMatrix ℝ) := by
  rw [distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix hm2 hm hα,
    distSignlessQuotient_def]
  exact Matrix.isEquitablePartition_shiftedBlockEquitableMatrix α _ _ _

/-- Each row sum `∑ j, distSignlessQuotient α i j` equals `2 * (blockTransmission α i : ℝ)`. -/
theorem sum_distSignlessQuotient_row {m : ℕ} (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) (i : Fin m) :
    ∑ j : Fin m, distSignlessQuotient α i j = 2 * (blockTransmission α i : ℝ) := by
  have hm2 : 2 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    have := i.isLt
    omega
  have heq := isEquitablePartition_distSignlessLapMatrix_cGraph hm2 hm hα
  let u : Σ k : Fin m, Fin (α k) := ⟨i, ⟨0, hα i⟩⟩
  have hrow :
      ∑ j : Fin m, distSignlessQuotient α i j =
        ∑ v : Σ k : Fin m, Fin (α k), (cGraph α).distSignlessLapMatrix ℝ u v := by
    have hcongr :
        ∑ j : Fin m, distSignlessQuotient α i j =
          ∑ j : Fin m, ∑ v ∈ Finset.univ.filter (fun v : Σ k, Fin (α k) ↦ v.1 = j),
            (cGraph α).distSignlessLapMatrix ℝ u v :=
      Finset.sum_congr rfl fun j _ ↦ (heq u j).symm
    rw [hcongr]
    exact Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (fun v _ ↦ Finset.mem_univ v.1) _
  have hsum :
      ∑ v : Σ k : Fin m, Fin (α k), (cGraph α).distSignlessLapMatrix ℝ u v =
        2 * ((cGraph α).transmission u : ℝ) := by
    have hmul :
        ∑ v : Σ k : Fin m, Fin (α k), (cGraph α).distSignlessLapMatrix ℝ u v =
          ((cGraph α).distSignlessLapMatrix ℝ *ᵥ (1 : (Σ k, Fin (α k)) → ℝ)) u := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, distSignlessLapMatrix_mulVec_apply_split, transmission_def, Nat.cast_sum]
    simp only [Pi.one_apply, mul_one]
    have hdist :
        ∑ v : Σ k : Fin m, Fin (α k), ((cGraph α).dist v u : ℝ) =
          ∑ v : Σ k : Fin m, Fin (α k), ((cGraph α).dist u v : ℝ) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm]
    rw [hdist, two_mul]
  rw [hrow, hsum, transmission_cGraph hm2 hm hα]

/-- Characteristic-polynomial divisibility: `(distSignlessQuotient α).charpoly` divides
`((cGraph α).distSignlessLapMatrix ℝ).charpoly`. -/
theorem charpoly_distSignlessQuotient_dvd {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ k, 1 ≤ α k) :
    (distSignlessQuotient α).charpoly ∣ ((cGraph α).distSignlessLapMatrix ℝ).charpoly :=
  (isEquitablePartition_distSignlessLapMatrix_cGraph hm2 hm hα).charpoly_dvd
    fun i ↦ ⟨⟨i, ⟨0, hα i⟩⟩, rfl⟩

/-- Every root of `(distSignlessQuotient α).charpoly` is a root of
`((cGraph α).distSignlessLapMatrix ℝ).charpoly`. -/
theorem isRoot_charpoly_distSignlessLapMatrix_of_quotient {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) {μ : ℝ}
    (hμ : (distSignlessQuotient α).charpoly.IsRoot μ) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly.IsRoot μ :=
  (isEquitablePartition_distSignlessLapMatrix_cGraph hm2 hm hα).isRoot_charpoly
    (fun i ↦ ⟨⟨i, ⟨0, hα i⟩⟩, rfl⟩) hμ

/-- Every eigenvalue of `distSignlessQuotient α` belongs to
`spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ)`. -/
theorem mem_spectrum_distSignlessLapMatrix_of_quotient {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (distSignlessQuotient α)) :
    μ ∈ spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact isRoot_charpoly_distSignlessLapMatrix_of_quotient hm2 hm hα hμ

/-- Whenever all blocks are nonempty (`∀ k, 1 ≤ α k`), `(distSignlessQuotient α).charpoly` splits
completely over `ℝ`. -/
theorem splits_charpoly_distSignlessQuotient {m : ℕ} {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    (distSignlessQuotient α).charpoly.Splits := by
  rw [distSignlessQuotient_def]
  refine Matrix.splits_charpoly_shiftedBlockEquitableQuotient α hα _ _ ?_
  ext i j
  simp [Matrix.transpose_apply, max_comm]

/-- Counting algebraic multiplicity, `(distSignlessQuotient α).charpoly.roots` has cardinality `m`.
-/
theorem card_roots_charpoly_distSignlessQuotient {m : ℕ} {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    (distSignlessQuotient α).charpoly.roots.card = m := by
  rw [Polynomial.splits_iff_card_roots.mp (splits_charpoly_distSignlessQuotient hα),
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **Theorem (`thm:DQquotient`, root-multiset form)**: for a connected $\mathcal{C}$-graph
(`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), the root multiset of
`((cGraph α).distSignlessLapMatrix ℝ).charpoly` is the sum of
`(distSignlessQuotient α).charpoly.roots` and
`∑ i : Fin m, Multiset.replicate (α i - 1) (distSignlessLocalEig α i)`. -/
theorem roots_charpoly_distSignlessLapMatrix_cGraph {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots =
      (distSignlessQuotient α).charpoly.roots +
        ∑ i : Fin m, Multiset.replicate (α i - 1) (distSignlessLocalEig α i) := by
  rw [distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix hm2 hm hα,
    Matrix.roots_charpoly_shiftedBlockEquitableMatrix α hα, distSignlessQuotient_def]
  rfl

end QuotientAndFullSpectrum

/-! ### 4. Number of Distinct Eigenvalues (`thm:DQdistinctbound`) -/

section DistinctEigenvaluesBound

/-- **Theorem (`thm:DQdistinctbound`, root-set form)**: for any connected $\mathcal{C}$-graph
(`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), `D^Q(C(α))` has at most `2 * m` distinct characteristic
roots. -/
theorem card_distinctDistSignlessLapEigenvalues_le {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly.roots.toFinset.card ≤ 2 * m := by
  rw [roots_charpoly_distSignlessLapMatrix_cGraph hm2 hm hα, Multiset.toFinset_add]
  have hQ : (distSignlessQuotient α).charpoly.roots.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]))
  have hL_sub :
      (∑ i : Fin m, Multiset.replicate (α i - 1) (distSignlessLocalEig α i)).toFinset ⊆
        Finset.univ.image (distSignlessLocalEig α) := by
    intro μ hμ
    rw [Multiset.mem_toFinset, Multiset.mem_sum] at hμ
    obtain ⟨i, _, hi⟩ := hμ
    rw [Multiset.eq_of_mem_replicate hi]
    exact Finset.mem_image_of_mem (distSignlessLocalEig α) (Finset.mem_univ i)
  have hL :
      (∑ i : Fin m, Multiset.replicate (α i - 1) (distSignlessLocalEig α i)).toFinset.card ≤ m :=
    (Finset.card_le_card hL_sub).trans
      ((Finset.card_image_le).trans_eq (by simp))
  calc
    ((distSignlessQuotient α).charpoly.roots.toFinset ∪
        (∑ i : Fin m, Multiset.replicate (α i - 1) (distSignlessLocalEig α i)).toFinset).card
        ≤ (distSignlessQuotient α).charpoly.roots.toFinset.card +
            (∑ i : Fin m,
              Multiset.replicate (α i - 1) (distSignlessLocalEig α i)).toFinset.card :=
          Finset.card_union_le _ _
    _ ≤ m + m := Nat.add_le_add hQ hL
    _ = 2 * m := (two_mul m).symm

/-- **Theorem (`thm:DQdistinctbound`, spectrum form)**: for any connected $\mathcal{C}$-graph
(`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`),
`(spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ)).ncard ≤ 2 * m`. -/
theorem ncard_spectrum_distSignlessLapMatrix_cGraph_le {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    (spectrum ℝ ((cGraph α).distSignlessLapMatrix ℝ)).ncard ≤ 2 * m := by
  rw [Matrix.ncard_spectrum_eq_card_toFinset_roots_charpoly]
  exact card_distinctDistSignlessLapEigenvalues_le hm2 hm hα

end DistinctEigenvaluesBound

/-! ### 5. Characteristic Polynomial Factorization (`thm:DQpoly`) -/

section CharacteristicPolynomial

/-- **Theorem (`thm:DQpoly`)**: for a connected $\mathcal{C}$-graph
(`2 ≤ m`, `Even m`, `∀ k, 1 ≤ α k`), the characteristic polynomial of `D^Q(C(α))` factors as
`Q_{D^Q}.charpoly * ∏ i, (X - C (distSignlessLocalEig α i)) ^ (α i - 1)`. -/
theorem charpoly_distSignlessLapMatrix_cGraph {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m)
    {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly =
      (distSignlessQuotient α).charpoly *
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ (α i - 1) := by
  rw [distSignlessLapMatrix_cGraph_eq_shiftedBlockEquitableMatrix hm2 hm hα,
    Matrix.charpoly_shiftedBlockEquitableMatrix α hα, distSignlessQuotient_def]
  rfl

/-- Explicit clique/independent block split of `thm:DQpoly`:
`χ_{D^Q(C(α))}(x) = Q_{D^Q}.charpoly * ∏_{Even i.1, 2 ≤ α i} (x - (Tr_i - 1))^(α_i - 1) *
∏_{Odd i.1, 2 ≤ α i} (x - (Tr_i - 2))^(α_i - 1)`. -/
theorem charpoly_distSignlessLapMatrix_cGraph_eq_prod_even_odd {m : ℕ} (hm2 : 2 ≤ m)
    (hm : Even m) {α : Fin m → ℕ} (hα : ∀ k, 1 ≤ α k) :
    ((cGraph α).distSignlessLapMatrix ℝ).charpoly =
      (distSignlessQuotient α).charpoly *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ Even i.1 ∧ 2 ≤ α i),
          (Polynomial.X - Polynomial.C ((blockTransmission α i : ℝ) - 1)) ^ (α i - 1)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ Odd i.1 ∧ 2 ≤ α i),
          (Polynomial.X - Polynomial.C ((blockTransmission α i : ℝ) - 2)) ^ (α i - 1)) := by
  rw [charpoly_distSignlessLapMatrix_cGraph hm2 hm hα, mul_assoc]
  congr 1
  have hfilt :
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ (α i - 1)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 2 ≤ α i),
          (Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ (α i - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin m ↦ 2 ≤ α i)]
    have hrest :
        ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 2 ≤ α i),
          (Polynomial.X - Polynomial.C (distSignlessLocalEig α i)) ^ (α i - 1) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hlt : ¬ 2 ≤ α i := (Finset.mem_filter.mp hi).2
        rw [show α i - 1 = 0 by omega, pow_zero]
    rw [hrest, mul_one]
  rw [hfilt, ← Finset.prod_filter_mul_prod_filter_not
    (s := Finset.univ.filter (fun i : Fin m ↦ 2 ≤ α i)) (p := fun i : Fin m ↦ Even i.1)]
  congr 1
  · rw [Finset.filter_filter]
    have hset :
        Finset.univ.filter (fun i : Fin m ↦ 2 ≤ α i ∧ Even i.1) =
          Finset.univ.filter (fun i : Fin m ↦ Even i.1 ∧ 2 ≤ α i) := by
      ext i; simp [and_comm]
    rw [hset]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [distSignlessLocalEig_of_even α (Finset.mem_filter.mp hi).2.1]
  · rw [Finset.filter_filter]
    have hset :
        Finset.univ.filter (fun i : Fin m ↦ 2 ≤ α i ∧ ¬ Even i.1) =
          Finset.univ.filter (fun i : Fin m ↦ Odd i.1 ∧ 2 ≤ α i) := by
      ext i; simp [Nat.not_even_iff_odd, and_comm]
    rw [hset]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [distSignlessLocalEig_of_odd α (Finset.mem_filter.mp hi).2.1]

end CharacteristicPolynomial

/-! ### 6. Worked Example: `C(4, 3, 2, 2)` (`ex:DQ`) -/

section ExampleDQ

/-- Block degrees of `C(4, 3, 2, 2)` (`ex:DQ`): `d = (8, 6, 3, 9)`. -/
theorem ex_4_3_2_2_blockDegree : blockDegree ![4, 3, 2, 2] = ![8, 6, 3, 9] := by
  funext i
  fin_cases i <;> decide

/-- Block transmissions of `C(4, 3, 2, 2)` (`ex:DQ`): `Tr = (12, 14, 17, 11)`. -/
theorem ex_4_3_2_2_blockTransmission : blockTransmission ![4, 3, 2, 2] = ![12, 14, 17, 11] := by
  funext i
  fin_cases i <;>
    simp [blockTransmission_def, Fin.sum_univ_four, ex_4_3_2_2_blockDegree]

/-- Exact `4 × 4` quotient matrix `Q_{D^Q}` of `C(4, 3, 2, 2)` (`ex:DQ`). -/
theorem ex_4_3_2_2_distSignlessQuotient :
    distSignlessQuotient ![4, 3, 2, 2] =
      Matrix.of (fun i j : Fin 4 ↦
        (![ ![15, 3, 4, 2], ![4, 18, 4, 2], ![8, 6, 18, 2], ![4, 3, 2, 13] ] :
          Fin 4 → Fin 4 → ℝ) i j) := by
  have hpar : Even 0 ∧ ¬ Even 1 ∧ Even 2 ∧ ¬ Even 3 ∧ Odd 1 ∧ ¬ Odd 2 ∧ Odd 3 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex_4_3_2_2_blockTransmission, hpar] <;>
    norm_num

/-- Block-by-block local eigenvalues of `C(4, 3, 2, 2)` (`ex:DQ`): `(11, 12, 16, 9)`. -/
theorem ex_4_3_2_2_distSignlessLocalEig :
    distSignlessLocalEig ![4, 3, 2, 2] = ![11, 12, 16, 9] := by
  have hpar : Even 0 ∧ ¬ Even 1 ∧ Even 2 ∧ ¬ Even 3 := by decide
  funext i
  fin_cases i <;>
    simp [distSignlessLocalEig_def, ex_4_3_2_2_blockTransmission, hpar] <;>
    norm_num

/-- Local eigenvalue multiset `{11, 11, 11, 12, 12, 16, 9}` of `C(4, 3, 2, 2)` (`ex:DQ`). -/
theorem ex_4_3_2_2_localEigMultiset :
    (∑ i : Fin 4,
        Multiset.replicate (![4, 3, 2, 2] i - 1) (distSignlessLocalEig ![4, 3, 2, 2] i)) =
      ({11, 11, 11, 12, 12, 16, 9} : Multiset ℝ) := by
  rw [Fin.sum_univ_four, ex_4_3_2_2_distSignlessLocalEig]
  norm_num
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- Explicit characteristic polynomial factorization for `C(4, 3, 2, 2)` (`ex:DQ`). -/
theorem ex_4_3_2_2_charpoly :
    ((cGraph ![4, 3, 2, 2]).distSignlessLapMatrix ℝ).charpoly =
      (distSignlessQuotient ![4, 3, 2, 2]).charpoly *
        ((Polynomial.X - Polynomial.C 11) ^ 3 *
          (Polynomial.X - Polynomial.C 12) ^ 2 *
          (Polynomial.X - Polynomial.C 16) *
          (Polynomial.X - Polynomial.C 9)) := by
  have hm2 : 2 ≤ 4 := by decide
  have hm : Even 4 := by decide
  have hα : ∀ k : Fin 4, 1 ≤ ![4, 3, 2, 2] k := fun k ↦ by fin_cases k <;> decide
  rw [charpoly_distSignlessLapMatrix_cGraph hm2 hm hα, Fin.prod_univ_four,
    ex_4_3_2_2_distSignlessLocalEig]
  norm_num [mul_assoc]

end ExampleDQ

end Papers.arxiv_2610_08599
