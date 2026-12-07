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

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2610_08599.CGraph

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Cograph Diameter Bound, Master Distance-Laplacian Identity, and Spectral Reflections

This module formalizes Section 2 (Lemma 2.1, Lemma 2.2) and the supporting Laplacian
complement, disjoint-union, and reflection calculus for Section 3 of `arXiv:2610.08599`:

1. **Creation-sequence prefix sums, minimum block size, and block transmissions**:
   `partialSum`, `minBlockSize`, `blockTransmission`, `minTransmission` (`Tr_min(G)`).
2. **Diameter bound for connected cographs (Lemma 2.1)**: every connected cograph has extended
   diameter at most `2` (and hence `G.diam ≤ 2` and `D(G) = 2(J - I) - A(G)`), giving the
   closed-form block transmission `Tr_i = 2(n - 1) - d_i` for connected $\mathcal{C}$-graphs.
3. **Master distance-Laplacian identity (Lemma 2.2)**: for any finite connected graph `G` with
   `G.diam ≤ 2`, `D^L(G) = 2nI - 2J - L(G)`, and via the invariant complementary decomposition
   `(V → ℝ) = span {1} ⊕ {x | ∑ v, x v = 0}`, the characteristic-polynomial reflection formula
   `(D^L(G)).charpoly.roots = 0 ::ₘ (spec*(L(G))).map (2n - ·)`, together with exact root
   multisets for `L(Gᶜ)`, `L(G ⊕g H)`, and `L(⊤)`.

## Main declarations

- `partialSum`, `minBlockSize`, `blockTransmission`, `minTransmission`
- `edist_le_two_of_connected_isCograph`, `diam_le_two_of_connected_isCograph`,
  `distanceMatrix_eq_two_mul_of_diam_le_two`, `distanceMatrix_cGraph`,
  `transmission_eq_two_mul_sub_degree_of_diam_le_two`, `transmission_cGraph`
- `distLapMatrix_eq_master`, `lapMatrix_compl_eq`, `lapMatrix_sum_eq_fromBlocks`,
  `allOnesSubspace`, `zeroSumSubspace`, `isCompl_allOnesSubspace_zeroSumSubspace`,
  `lapMatrix_charpoly_eq_X_mul_restrict`, `distLapMatrix_charpoly_eq_reflect`,
  `roots_charpoly_distLapMatrix_of_diam_le_two`, `roots_charpoly_lapMatrix_compl`,
  `roots_charpoly_lapMatrix_sum`, `roots_charpoly_lapMatrix_top`

## Source correspondence

- `ArXiv.tex` (`arXiv:2610.08599`):
  - Creation-sequence notation `n_i` and `α_min` (Section 2, line 92): `partialSum`,
    `minBlockSize`.
  - Lemma 2.1 (`ArXiv.tex:94–100`): `edist_le_two_of_connected_isCograph`,
    `diam_le_two_of_connected_isCograph`, `distanceMatrix_eq_two_mul_of_diam_le_two`,
    `distanceMatrix_cGraph`.
  - Lemma 2.2 (`ArXiv.tex:106–115`): `distLapMatrix_eq_master`, `distLapMatrix_charpoly_eq_reflect`,
    `roots_charpoly_distLapMatrix_of_diam_le_two`.
  - Laplacian complement, union, and complete-graph formulas (Section 3.1, lines 135–138):
    `lapMatrix_compl_eq`, `lapMatrix_sum_eq_fromBlocks`, `roots_charpoly_lapMatrix_compl`,
    `roots_charpoly_lapMatrix_sum`, `roots_charpoly_lapMatrix_top`.
  - Block transmissions `Tr_i = 2(n - 1) - d_i` and `Tr_min` (Section 4, lines 362, 443):
    `blockTransmission`, `transmission_cGraph`, `minTransmission`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_08599

open scoped Matrix Polynomial

/-! ### 1. Creation-Sequence Prefix Sums, Minimum Block Size, and Transmissions -/

section CreationSequenceHelpers

/-- Partial vertex-count sum `n_k = α₁ + ⋯ + α_k` (using `0`-based cutoff `i.1 < k`).
In particular `partialSum α 0 = 0` and `partialSum α m = ∑ i : Fin m, α i`. -/
@[expose]
def partialSum {m : ℕ} (α : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.1 < k then α i else 0

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_def {m : ℕ} (α : Fin m → ℕ) (k : ℕ) :
    partialSum α k = ∑ i : Fin m, if i.1 < k then α i else 0 := rfl

@[simp]
theorem partialSum_zero {m : ℕ} (α : Fin m → ℕ) : partialSum α 0 = 0 := by
  simp [partialSum_def]

theorem partialSum_succ_of_lt {m : ℕ} (α : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    partialSum α (k + 1) = partialSum α k + α ⟨k, hk⟩ := by
  rw [partialSum_def, partialSum_def,
    ← Finset.sum_erase_add (s := Finset.univ)
      (f := fun i : Fin m ↦ if i.1 < k + 1 then α i else 0) (a := (⟨k, hk⟩ : Fin m))
      (Finset.mem_univ (⟨k, hk⟩ : Fin m)),
    ← Finset.sum_erase_add (s := Finset.univ)
      (f := fun i : Fin m ↦ if i.1 < k then α i else 0) (a := (⟨k, hk⟩ : Fin m))
      (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
  have hk1 : (if (⟨k, hk⟩ : Fin m).1 < k + 1 then α ⟨k, hk⟩ else 0) = α ⟨k, hk⟩ := by simp
  have hk0 : (if (⟨k, hk⟩ : Fin m).1 < k then α ⟨k, hk⟩ else 0) = 0 := by simp
  rw [hk1, hk0, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
  simp only [hiff]

theorem partialSum_eq_sum_of_le {m : ℕ} (α : Fin m → ℕ) {k : ℕ} (hk : m ≤ k) :
    partialSum α k = ∑ i : Fin m, α i := by
  rw [partialSum_def]
  exact Finset.sum_congr rfl fun i _ ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

@[simp]
theorem partialSum_total {m : ℕ} (α : Fin m → ℕ) : partialSum α m = ∑ i : Fin m, α i :=
  partialSum_eq_sum_of_le α le_rfl

theorem partialSum_le_of_le {m : ℕ} (α : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    partialSum α a ≤ partialSum α b := by
  rw [partialSum_def, partialSum_def]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs with h1 h2 <;> omega

theorem partialSum_le_total {m : ℕ} (α : Fin m → ℕ) (k : ℕ) :
    partialSum α k ≤ ∑ i : Fin m, α i := by
  rw [partialSum_def]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega

theorem partialSum_pos_of_pos {m : ℕ} {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    0 < partialSum α k := by
  have h0m : 0 < m := by omega
  have hle : α ⟨0, h0m⟩ ≤ partialSum α k := by
    rw [partialSum_def]
    calc α ⟨0, h0m⟩
        = if (⟨0, h0m⟩ : Fin m).1 < k then α ⟨0, h0m⟩ else 0 := by
          simp [show 0 < k by omega]
      _ ≤ ∑ i : Fin m, if i.1 < k then α i else 0 :=
          Finset.single_le_sum (f := fun i : Fin m ↦ if i.1 < k then α i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  exact lt_of_lt_of_le (hα ⟨0, h0m⟩) hle

/-- Minimum block size `α_min = min_{1 ≤ i ≤ m} α_i` (totalized to `0` when `m = 0`). -/
@[expose]
def minBlockSize {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  if hm : 0 < m then Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α else 0

theorem minBlockSize_def {m : ℕ} (α : Fin m → ℕ) :
    minBlockSize α =
      if hm : 0 < m then Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α else 0 :=
  rfl

theorem minBlockSize_le {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : minBlockSize α ≤ α i := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [minBlockSize_def]
  simp only [hm, ↓reduceDIte]
  exact Finset.inf'_le α (Finset.mem_univ i)

theorem exists_eq_minBlockSize {m : ℕ} (hm : 0 < m) (α : Fin m → ℕ) :
    ∃ i : Fin m, α i = minBlockSize α := by
  rw [minBlockSize_def]
  simp only [hm, ↓reduceDIte]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ α
  exact ⟨i, hi.symm⟩

theorem one_le_minBlockSize {m : ℕ} (hm : 0 < m) {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    1 ≤ minBlockSize α := by
  obtain ⟨i, hi⟩ := exists_eq_minBlockSize hm α
  rw [← hi]
  exact hα i

theorem minBlockSize_le_partialSum {m : ℕ} (α : Fin m → ℕ) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    minBlockSize α ≤ partialSum α k := by
  have hm : 0 < m := by omega
  have h1 : minBlockSize α ≤ α ⟨0, hm⟩ := minBlockSize_le α ⟨0, hm⟩
  have h2 : α ⟨0, hm⟩ ≤ partialSum α k := by
    rw [partialSum_def]
    calc α ⟨0, hm⟩
        = if (⟨0, hm⟩ : Fin m).1 < k then α ⟨0, hm⟩ else 0 := by
          simp [show 0 < k by omega]
      _ ≤ ∑ i : Fin m, if i.1 < k then α i else 0 :=
          Finset.single_le_sum (f := fun i : Fin m ↦ if i.1 < k then α i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  exact h1.trans h2

/-- Closed-form transmission `Tr_i = 2(n - 1) - d_i` of block `i` in `cGraph α`. -/
@[expose]
def blockTransmission {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : ℕ :=
  2 * ((∑ k : Fin m, α k) - 1) - blockDegree α i

theorem blockTransmission_def {m : ℕ} (α : Fin m → ℕ) (i : Fin m) :
    blockTransmission α i = 2 * ((∑ k : Fin m, α k) - 1) - blockDegree α i :=
  rfl

/-- Minimum vertex transmission `Tr_min(G)` of a finite simple graph `G` (`0` if `V` is empty). -/
@[expose]
noncomputable def minTransmission {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  if hV : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' hV G.transmission else 0

theorem minTransmission_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minTransmission G =
      if hV : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' hV G.transmission else 0 :=
  rfl

theorem minTransmission_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    minTransmission G ≤ G.transmission v := by
  have hV : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
  rw [minTransmission_def]
  simp only [hV, ↓reduceDIte]
  exact Finset.inf'_le G.transmission (Finset.mem_univ v)

theorem exists_transmission_eq_minTransmission {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ v : V, G.transmission v = minTransmission G := by
  have hV : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  rw [minTransmission_def]
  simp only [hV, ↓reduceDIte]
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' hV G.transmission
  exact ⟨v, hv.symm⟩

theorem minTransmission_le_maxTransmission {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minTransmission G ≤ G.maxTransmission := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [SimpleGraph.maxTransmission_eq_zero_of_subsingleton, minTransmission_def]
    have hne : ¬ (Finset.univ : Finset V).Nonempty := by simp [Finset.univ_eq_empty]
    simp only [hne, ↓reduceDIte, le_rfl]
  · obtain ⟨v, hv⟩ := exists_transmission_eq_minTransmission G
    rw [← hv]
    exact G.transmission_le_maxTransmission v

end CreationSequenceHelpers

/-! ### 2. Connected Cograph Diameter Bound (Lemma 2.1) -/

section DiameterTwo

open SimpleGraph

/-- Every pair of vertices in a connected cograph has extended distance at most `2`. -/
theorem edist_le_two_of_connected_isCograph {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) (u v : V) :
    G.edist u v ≤ 2 :=
  hcog.edist_le_two_of_reachable (hconn u v)

/-- Every connected cograph has extended diameter at most `2`. -/
theorem ediam_le_two_of_connected_isCograph {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) :
    G.ediam ≤ 2 :=
  ediam_le_of_edist_le fun u v ↦ edist_le_two_of_connected_isCograph hconn hcog u v

/-- **Lemma (Lemma 2.1)**: Every connected cograph has diameter at most `2` (`G.diam ≤ 2`). -/
theorem diam_le_two_of_connected_isCograph {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hcog : G.IsCograph) :
    G.diam ≤ 2 := by
  have hed := ediam_le_two_of_connected_isCograph hconn hcog
  rw [SimpleGraph.diam]
  have hne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
  exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hed

theorem ediam_le_two_of_connected_of_diam_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    G.ediam ≤ 2 := by
  have : Nonempty V := hconn.nonempty
  have hne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  rw [← ENat.natCast_toNat hne]
  exact_mod_cast hdiam

/-- In a finite connected graph with `G.diam ≤ 2`, distinct non-adjacent vertices have distance
`2`, adjacent vertices have distance `1`, and `G.dist u u = 0`. -/
theorem dist_eq_ite_of_diam_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam ≤ 2) [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  have hed : G.ediam ≤ 2 := ediam_le_two_of_connected_of_diam_le_two hconn hdiam
  have hne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
  have hle2 : G.dist u v ≤ 2 := G.dist_le_diam hne_top |>.trans hdiam
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    · simp only [hadj, ↓reduceIte]
      have hed_ne : G.edist u v ≠ ⊤ := SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn u v)
      have h1lt : 1 < G.dist u v := by
        by_contra hle1
        have hed_le1 : G.edist u v ≤ 1 := by
          rw [← ENat.natCast_toNat hed_ne]
          exact_mod_cast (Nat.not_lt.mp hle1)
        rcases G.edist_le_one_iff_adj_or_eq.mp hed_le1 with h | h
        · exact hadj h
        · exact huv h
      omega

/-- **Lemma (Lemma 2.1, matrix form)**: For every finite connected graph `G` with `G.diam ≤ 2`,
the distance matrix over any ring `R` satisfies `D(G) = 2(J - I) - A(G)`. -/
theorem distanceMatrix_eq_two_mul_of_diam_le_two {V R : Type*} [Finite V] [DecidableEq V]
    [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    G.distanceMatrix R =
      (2 : R) • (Matrix.of (fun _ _ : V ↦ (1 : R)) - (1 : Matrix V V R)) - G.adjMatrix R := by
  ext u v
  simp only [distanceMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.one_apply, adjMatrix_apply]
  rw [dist_eq_ite_of_diam_le_two hconn hdiam u v]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · simp only [huv, ↓reduceIte, hadj, Nat.cast_one]
      norm_num
    · simp only [huv, ↓reduceIte, hadj, Nat.cast_ofNat]
      norm_num

/-- **Lemma (Lemma 2.1, $\mathcal{C}$-graph specialization)**: Every connected $\mathcal{C}$-graph
(`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) satisfies `diam ≤ 2` and `D(G) = 2(J - I) - A(G)`. -/
theorem distanceMatrix_cGraph {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) (R : Type*) [CommRing R] :
    (cGraph α).distanceMatrix R =
      (2 : R) • (Matrix.of (fun _ _ ↦ (1 : R)) - 1) - (cGraph α).adjMatrix R :=
  distanceMatrix_eq_two_mul_of_diam_le_two (connected_cGraph hm2 hm hα)
    (diam_le_two_of_connected_isCograph (connected_cGraph hm2 hm hα) (isCograph_cGraph α))

/-- In any finite connected graph `G` with `G.diam ≤ 2`, the vertex transmission satisfies
`G.transmission v = 2 * (Fintype.card V - 1) - G.degree v`. -/
theorem transmission_eq_two_mul_sub_degree_of_diam_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2)
    (v : V) :
    G.transmission v = 2 * (Fintype.card V - 1) - G.degree v := by
  classical
  rw [SimpleGraph.transmission_def]
  have hsum :
      ∑ w : V, G.dist v w =
        ∑ w : V, (if v = w then 0 else if G.Adj v w then 1 else 2) :=
    Finset.sum_congr rfl fun w _ ↦ dist_eq_ite_of_diam_le_two hconn hdiam v w
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [↓reduceIte, zero_add]
  have hcongr :
      ∑ w ∈ Finset.univ.erase v, (if v = w then 0 else if G.Adj v w then 1 else 2) =
        ∑ w ∈ Finset.univ.erase v, (2 - if G.Adj v w then 1 else 0) :=
    Finset.sum_congr rfl fun w hw ↦ by
      have hvw : v ≠ w := (Finset.mem_erase.mp hw).1.symm
      simp only [hvw, ↓reduceIte]
      split_ifs <;> omega
  have hsub :
      ∑ w ∈ Finset.univ.erase v, (2 - if G.Adj v w then 1 else 0) +
          ∑ w ∈ Finset.univ.erase v, (if G.Adj v w then 1 else 0) =
        ∑ _w ∈ Finset.univ.erase v, 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> omega
  have hconst : ∑ _w ∈ Finset.univ.erase v, 2 = 2 * (Fintype.card V - 1) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hdeg : ∑ w ∈ Finset.univ.erase v, (if G.Adj v w then 1 else 0) = G.degree v := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hcongr]
  omega

/-- Every vertex in block `i` of a connected $\mathcal{C}$-graph `cGraph α` has transmission
`blockTransmission α i = 2(n - 1) - d_i`. -/
theorem transmission_cGraph {m : ℕ} (hm2 : 2 ≤ m) (hm : Even m) {α : Fin m → ℕ}
    (hα : ∀ i, 1 ≤ α i) (i : Fin m) (a : Fin (α i)) :
    (cGraph α).transmission ⟨i, a⟩ = blockTransmission α i := by
  have hconn := connected_cGraph hm2 hm hα
  have hdiam := diam_le_two_of_connected_isCograph hconn (isCograph_cGraph α)
  rw [transmission_eq_two_mul_sub_degree_of_diam_le_two hconn hdiam,
    degree_cGraph, card_cGraph, blockTransmission_def]

end DiameterTwo

/-! ### 3. Master Distance-Laplacian Identity and Invariant Subspace Reflections (Lemma 2.2) -/

section MasterAndReflections

open SimpleGraph

/-- **Lemma (Lemma 2.2, matrix identity)**: For every finite connected graph `G` with
`G.diam ≤ 2`, the distance Laplacian over any ring `R` satisfies
`D^L(G) = 2nI - 2J - L(G)`. -/
theorem distLapMatrix_eq_master {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    G.distLapMatrix R =
      (2 * (Fintype.card V : R)) • (1 : Matrix V V R) -
        (2 : R) • Matrix.of (fun _ _ : V ↦ (1 : R)) - G.lapMatrix R := by
  ext u v
  rw [distLapMatrix_def, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply]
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
    simp only [transmissionMatrix_def, Matrix.diagonal_apply_eq, lapMatrix, Matrix.sub_apply,
      degMatrix, adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero, htr_cast]
    ring
  · simp only [transmissionMatrix_def, Matrix.diagonal_apply_ne _ huv, lapMatrix,
      Matrix.sub_apply, degMatrix, adjMatrix_apply, huv, ↓reduceIte, zero_sub]
    ring

/-- For every finite simple graph `G`, `L(Gᶜ) = nI - J - L(G)` over any commutative ring `R`. -/
theorem lapMatrix_compl_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    Gᶜ.lapMatrix R =
      (Fintype.card V : R) • (1 : Matrix V V R) - Matrix.of (fun _ _ : V ↦ (1 : R)) -
        G.lapMatrix R := by
  ext u v
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply, adjMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    have hdeg : Gᶜ.degree u = Fintype.card V - 1 - G.degree u := by
      have h1 : Gᶜ.degree u + G.degree u = Fintype.card V - 1 := by
        rw [G.degree_compl, Nat.sub_add_cancel]
        exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
      omega
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    have h2 : G.degree u + 1 ≤ Fintype.card V := G.degree_lt_card_verts u
    have hcast : (Gᶜ.degree u : R) = (Fintype.card V : R) - 1 - (G.degree u : R) := by
      rw [hdeg, Nat.cast_sub (by omega), Nat.cast_sub h1, Nat.cast_one]
    simp only [compl_adj, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      G.loopless.irrefl u, sub_zero, mul_one, hcast]
  · simp only [huv, ↓reduceIte, mul_zero, zero_sub, compl_adj, ne_eq, not_false_eq_true,
      true_and]
    by_cases hadj : G.Adj u v <;> simp [hadj]

/-- Disjoint-union Laplacian block matrix identity:
`L(G ⊕g H)` equals `Matrix.fromBlocks (L G) 0 0 (L H)` over any commutative ring `R`. -/
theorem lapMatrix_sum_eq_fromBlocks {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [CommRing R]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).lapMatrix R = Matrix.fromBlocks (G.lapMatrix R) 0 0 (H.lapMatrix R) := by
  have hdegL : ∀ u : V, (G ⊕g H).degree (.inl u) = G.degree u := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ match x with | .inl y => y | .inr _ => u) ?_ ?_ ?_
    · rintro (y | y) hy
      · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact SimpleGraph.sum_adj_inl.mp hy
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact absurd hy (SimpleGraph.not_adj_sum_inl_inr u y)
    · rintro (y₁ | y₁) hy₁ (y₂ | y₂) hy₂ heq
      · simpa using heq
      · rw [SimpleGraph.mem_neighborFinset] at hy₂
        exact absurd hy₂ (SimpleGraph.not_adj_sum_inl_inr u y₂)
      · rw [SimpleGraph.mem_neighborFinset] at hy₁
        exact absurd hy₁ (SimpleGraph.not_adj_sum_inl_inr u y₁)
      · rw [SimpleGraph.mem_neighborFinset] at hy₁
        exact absurd hy₁ (SimpleGraph.not_adj_sum_inl_inr u y₁)
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨.inl y, (SimpleGraph.mem_neighborFinset (G ⊕g H) (.inl u) (.inl y)).mpr
        (SimpleGraph.sum_adj_inl.mpr hy), rfl⟩
  have hdegR : ∀ w : W, (G ⊕g H).degree (.inr w) = H.degree w := fun w ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ match x with | .inr y => y | .inl _ => w) ?_ ?_ ?_
    · rintro (y | y) hy
      · rw [SimpleGraph.mem_neighborFinset] at hy
        exact absurd hy.symm (SimpleGraph.not_adj_sum_inl_inr y w)
      · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact SimpleGraph.sum_adj_inr.mp hy
    · rintro (y₁ | y₁) hy₁ (y₂ | y₂) hy₂ heq
      · rw [SimpleGraph.mem_neighborFinset] at hy₁
        exact absurd hy₁.symm (SimpleGraph.not_adj_sum_inl_inr y₁ w)
      · rw [SimpleGraph.mem_neighborFinset] at hy₁
        exact absurd hy₁.symm (SimpleGraph.not_adj_sum_inl_inr y₁ w)
      · rw [SimpleGraph.mem_neighborFinset] at hy₂
        exact absurd hy₂.symm (SimpleGraph.not_adj_sum_inl_inr y₂ w)
      · simpa using heq
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact ⟨.inr y, (SimpleGraph.mem_neighborFinset (G ⊕g H) (.inr w) (.inr y)).mpr
        (SimpleGraph.sum_adj_inr.mpr hy), rfl⟩
  ext (u | u) (v | v)
  · by_cases huv : u = v
    · subst huv
      simp only [Matrix.fromBlocks_apply₁₁, lapMatrix, Matrix.sub_apply, degMatrix,
        Matrix.diagonal_apply_eq, adjMatrix_apply, (G ⊕g H).loopless.irrefl (.inl u),
        G.loopless.irrefl u, ↓reduceIte, sub_zero]
      congr 1
      convert (hdegL u)
    · simp [lapMatrix, degMatrix, adjMatrix_apply, huv]
  · simp [lapMatrix, degMatrix, adjMatrix_apply]
  · simp [lapMatrix, degMatrix, adjMatrix_apply]
  · by_cases huv : u = v
    · subst huv
      simp only [Matrix.fromBlocks_apply₂₂, lapMatrix, Matrix.sub_apply, degMatrix,
        Matrix.diagonal_apply_eq, adjMatrix_apply, (G ⊕g H).loopless.irrefl (.inr u),
        H.loopless.irrefl u, ↓reduceIte, sub_zero]
      congr 1
      convert (hdegR u)
    · simp [lapMatrix, degMatrix, adjMatrix_apply, huv]

/-- Root multiset of the disjoint union Laplacian `L(G ⊕g H)` is the multiset sum of the
Laplacian root multisets of `G` and `H`. -/
theorem roots_charpoly_lapMatrix_sum {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] :
    ((G ⊕g H).lapMatrix ℝ).charpoly.roots =
      (G.lapMatrix ℝ).charpoly.roots + (H.lapMatrix ℝ).charpoly.roots := by
  rw [lapMatrix_sum_eq_fromBlocks, Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero (G.lapMatrix ℝ).charpoly_monic.ne_zero
      (H.lapMatrix ℝ).charpoly_monic.ne_zero)]

/-- The `1`-dimensional constant subspace `span ℝ {1}` of `V → ℝ`. -/
def allOnesSubspace (V : Type*) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ {(1 : V → ℝ)}

/-- The zero-sum hyperplane `{x : V → ℝ | ∑ v, x v = 0}`. -/
def zeroSumSubspace (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {x | ∑ v : V, x v = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ v : V, (x v + y v) = 0
    simpa [Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
  smul_mem' c x hx := by
    change ∑ v : V, (c • x) v = 0
    simpa [← Finset.mul_sum] using congrArg (c * ·) hx

@[simp]
theorem mem_allOnesSubspace_iff {V : Type*} {x : V → ℝ} :
    x ∈ allOnesSubspace V ↔ ∃ c : ℝ, x = c • (1 : V → ℝ) := by
  simp only [allOnesSubspace, Submodule.mem_span_singleton, eq_comm]

@[simp]
theorem mem_zeroSumSubspace_iff {V : Type*} [Fintype V] {x : V → ℝ} :
    x ∈ zeroSumSubspace V ↔ ∑ v : V, x v = 0 :=
  Iff.rfl

/-- For nonempty finite `V`, `allOnesSubspace V` and `zeroSumSubspace V` are complementary
subspaces of `V → ℝ`. -/
theorem isCompl_allOnesSubspace_zeroSumSubspace (V : Type*) [Fintype V] [Nonempty V] :
    IsCompl (allOnesSubspace V) (zeroSumSubspace V) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, mem_allOnesSubspace_iff, mem_zeroSumSubspace_iff,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨c, rfl⟩, hsum⟩
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at hsum
      have hc : c = 0 := (mul_eq_zero.mp hsum).resolve_left hne
      simp [hc]
    · rintro rfl
      exact ⟨⟨0, by simp⟩, by simp⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let c : ℝ := (∑ v : V, x v) / (Fintype.card V : ℝ)
    have hx : x = c • (1 : V → ℝ) + (x - c • (1 : V → ℝ)) := by simp
    rw [hx]
    refine Submodule.add_mem_sup (mem_allOnesSubspace_iff.mpr ⟨c, rfl⟩) ?_
    rw [mem_zeroSumSubspace_iff]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [c]
    field_simp [hne]
    ring

theorem finrank_allOnesSubspace (V : Type*) [Nonempty V] :
    Module.finrank ℝ (allOnesSubspace V) = 1 := by
  rw [allOnesSubspace, finrank_span_singleton]
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have h0 : (1 : V → ℝ) v = 0 := congrFun h v
  simp at h0

theorem finrank_zeroSumSubspace (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (zeroSumSubspace V) = Fintype.card V - 1 := by
  have hprod :=
    (Submodule.prodEquivOfIsCompl (allOnesSubspace V) (zeroSumSubspace V)
      (isCompl_allOnesSubspace_zeroSumSubspace V)).finrank_eq
  rw [Module.finrank_prod, finrank_allOnesSubspace, Module.finrank_pi] at hprod
  omega

private lemma symm_mulVec_mem_zeroSumSubspace {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (h1 : M *ᵥ (1 : V → ℝ) = 0)
    (x : V → ℝ) :
    M.mulVecLin x ∈ zeroSumSubspace V := by
  rw [mem_zeroSumSubspace_iff]
  have hdot : ∑ v : V, (M *ᵥ x) v = (1 : V → ℝ) ⬝ᵥ (M *ᵥ x) := by simp [dotProduct]
  rw [Matrix.mulVecLin_apply, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq,
    h1, zero_dotProduct]

private lemma allOnes_mulVec_of_mem_zeroSumSubspace {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : x ∈ zeroSumSubspace V) :
    (Matrix.of (fun _ _ : V ↦ (1 : ℝ))) *ᵥ x = 0 := by
  ext v
  rw [mem_zeroSumSubspace_iff] at hx
  simp [Matrix.mulVec, dotProduct, hx]

/-- Characteristic polynomial of `a • 1 - f` on a finite-dimensional real space `W` equals
`(-1) ^ dim W • f.charpoly.comp (C a - X)`. -/
private lemma charpoly_smul_one_sub {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (f : Module.End ℝ W) (a : ℝ) :
    (a • (1 : Module.End ℝ W) - f).charpoly =
      ((-1 : ℝ) ^ Module.finrank ℝ W) • f.charpoly.comp (Polynomial.C a - Polynomial.X) := by
  have hneg : a • (1 : Module.End ℝ W) - f = -(f - a • (1 : Module.End ℝ W)) := by
    ext x; simp
  rw [hneg, LinearMap.charpoly_neg, LinearMap.charpoly_sub_smul, Polynomial.comp_assoc]
  have hcomp : (Polynomial.X + Polynomial.C a).comp (-Polynomial.X) =
      Polynomial.C a - Polynomial.X := by
    simp [sub_eq_add_neg, add_comm]
  rw [hcomp, Polynomial.smul_eq_C_mul]
  congr 1
  simp [Polynomial.C_pow]

/-- If `f.charpoly` splits over `ℝ`, then `(a • 1 - f).charpoly` equals the monic product
`∏ μ ∈ f.charpoly.roots, (X - C (a - μ))`, and its root multiset is `f.charpoly.roots.map (a - ·)`.
-/
private lemma charpoly_smul_one_sub_of_splits {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {f : Module.End ℝ W} (hf : f.charpoly.Splits) (a : ℝ) :
    (a • (1 : Module.End ℝ W) - f).charpoly =
        (f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C (a - μ)).prod ∧
      (a • (1 : Module.End ℝ W) - f).charpoly.roots = f.charpoly.roots.map (a - ·) := by
  have hprod : f.charpoly = (f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    hf.eq_prod_roots_of_monic f.charpoly_monic
  have hcard : f.charpoly.roots.card = Module.finrank ℝ W := by
    rw [← hf.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have hcomp : f.charpoly.comp (Polynomial.C a - Polynomial.X) =
      (f.charpoly.roots.map fun μ ↦ -(Polynomial.X - Polynomial.C (a - μ))).prod := by
    conv_lhs => rw [hprod]
    rw [Polynomial.multiset_prod_comp, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun μ _ ↦ ?_)
    simp only [Function.comp_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_sub]
    ring
  have hsign : ∀ s : Multiset ℝ[X],
      ((-1 : ℝ) ^ s.card) • (s.map fun p ↦ -p).prod = s.prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons p s ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ',
        Polynomial.smul_eq_C_mul]
      calc Polynomial.C ((-1 : ℝ) * (-1) ^ s.card) * (-p * (s.map (- ·)).prod)
          = Polynomial.C (-1 : ℝ) * (-p * (Polynomial.C ((-1) ^ s.card) *
              (s.map (- ·)).prod)) := by
              rw [map_mul]; ring
        _ = Polynomial.C (-1 : ℝ) * (-p * (((-1 : ℝ) ^ s.card) • (s.map (- ·)).prod)) := by
              rw [Polynomial.smul_eq_C_mul]
        _ = Polynomial.C (-1 : ℝ) * (-p * s.prod) := by rw [ih]
        _ = p * s.prod := by simp
  have hchar : (a • (1 : Module.End ℝ W) - f).charpoly =
      (f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C (a - μ)).prod := by
    rw [charpoly_smul_one_sub, hcomp, ← hcard]
    let s := f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C (a - μ)
    have hsc : s.card = f.charpoly.roots.card := Multiset.card_map _ _
    have hmap : (f.charpoly.roots.map fun μ ↦ -(Polynomial.X - Polynomial.C (a - μ))) =
        s.map (- ·) := by
      simp [s, Multiset.map_map]
    rw [← hsc, hmap, hsign]
  refine ⟨hchar, ?_⟩
  have hmap2 :
      (f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C (a - μ)) =
        (f.charpoly.roots.map (a - ·)).map fun x ↦ Polynomial.X - Polynomial.C x := by
    simp [Multiset.map_map]
  rw [hchar, hmap2, Polynomial.roots_multiset_prod_X_sub_C]

private lemma inv_lapMatrix_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ x ∈ allOnesSubspace V, (G.lapMatrix ℝ).mulVecLin x ∈ allOnesSubspace V := by
  rintro x hx
  obtain ⟨c, rfl⟩ := mem_allOnesSubspace_iff.mp hx
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
  exact Submodule.zero_mem _

private lemma restrict_lapMatrix_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).mulVecLin.restrict (inv_lapMatrix_allOnes G) = 0 := by
  ext ⟨x, hx⟩
  obtain ⟨c, rfl⟩ := mem_allOnesSubspace_iff.mp hx
  simp [G.lapMatrix_mulVec_one_eq_zero ℝ]

/-- Canonical factoring `χ_{L(G)}(y) = y · ψ(y)` where `ψ` is the characteristic polynomial of
`L(G)` restricted to the zero-sum hyperplane `{x | ∑ v, x v = 0}`. -/
theorem lapMatrix_charpoly_eq_X_mul_restrict {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ hT : ∀ x ∈ zeroSumSubspace V, (G.lapMatrix ℝ).mulVecLin x ∈ zeroSumSubspace V,
      (G.lapMatrix ℝ).charpoly =
          Polynomial.X * ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly ∧
        ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.Splits ∧
        (G.lapMatrix ℝ).charpoly.roots =
          0 ::ₘ ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.roots := by
  have hT : ∀ x ∈ zeroSumSubspace V, (G.lapMatrix ℝ).mulVecLin x ∈ zeroSumSubspace V :=
    fun x _ ↦ symm_mulVec_mem_zeroSumSubspace (G.isSymm_lapMatrix ℝ)
      (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  refine ⟨hT, ?_⟩
  have hfact : (G.lapMatrix ℝ).charpoly =
      ((G.lapMatrix ℝ).mulVecLin.restrict (inv_lapMatrix_allOnes G)).charpoly *
        ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly := by
    rw [← Matrix.charpoly_mulVecLin]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant (G.lapMatrix ℝ).mulVecLin
      (isCompl_allOnesSubspace_zeroSumSubspace V) (inv_lapMatrix_allOnes G) hT
  have hS_char :
      ((G.lapMatrix ℝ).mulVecLin.restrict (inv_lapMatrix_allOnes G)).charpoly = Polynomial.X := by
    rw [restrict_lapMatrix_allOnes G, LinearMap.charpoly_zero, finrank_allOnesSubspace, pow_one]
  rw [hS_char] at hfact
  have hL_splits : (G.lapMatrix ℝ).charpoly.Splits :=
    (G.isSymm_lapMatrix ℝ).splits_charpoly_real
  have hψ_ne : ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly ≠ 0 :=
    LinearMap.charpoly_monic _ |>.ne_zero
  have hψ_splits : ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.Splits := by
    have hmul : (Polynomial.X * ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly).Splits :=
      hfact ▸ hL_splits
    exact ((Polynomial.splits_mul Polynomial.X_ne_zero hψ_ne).mp hmul).2
  have hroots : (G.lapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.roots := by
    rw [hfact, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hψ_ne), Polynomial.roots_X,
      Multiset.singleton_add]
  exact ⟨hfact, hψ_splits, hroots⟩

private lemma charpoly_affine_sub_lapMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℝ) :
    let n : ℝ := Fintype.card V
    let M : Matrix V V ℝ :=
      (b * n) • (1 : Matrix V V ℝ) - b • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - G.lapMatrix ℝ
    (∀ ψ : ℝ[X], (G.lapMatrix ℝ).charpoly = Polynomial.X * ψ →
      M.charpoly =
        ((-1 : ℝ) ^ (Fintype.card V - 1)) •
          (Polynomial.X * ψ.comp (Polynomial.C (b * n) - Polynomial.X))) ∧
      ∀ hT : ∀ x ∈ zeroSumSubspace V, (G.lapMatrix ℝ).mulVecLin x ∈ zeroSumSubspace V,
        M.charpoly.roots =
          0 ::ₘ (((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.roots.map fun μ ↦ b * n - μ) := by
  intro n M
  obtain ⟨hT0, hfact0, hψ0_splits, _⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_smul, (G.isSymm_lapMatrix ℝ).eq]
    congr 1
  have hM1 : M *ᵥ (1 : V → ℝ) = 0 := by
    ext v
    have hn : ∑ _w : V, (1 : ℝ) = n := by simp [n]
    have hJ : ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ (1 : V → ℝ)) v = n := by
      simpa [Matrix.mulVec, dotProduct] using hn
    have hL1 : (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) v = 0 :=
      congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) v
    change (((b * n) • (1 : Matrix V V ℝ) - b • Matrix.of (fun _ _ : V ↦ (1 : ℝ)) -
        G.lapMatrix ℝ) *ᵥ (1 : V → ℝ)) v = 0
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, hJ, hL1]
    ring
  have hS_inv : ∀ x ∈ allOnesSubspace V, M.mulVecLin x ∈ allOnesSubspace V := by
    rintro x hx
    obtain ⟨c, rfl⟩ := mem_allOnesSubspace_iff.mp hx
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hM1, smul_zero]
    exact Submodule.zero_mem _
  have hT_inv : ∀ x ∈ zeroSumSubspace V, M.mulVecLin x ∈ zeroSumSubspace V :=
    fun x _ ↦ symm_mulVec_mem_zeroSumSubspace hMsymm hM1 x
  have hM_fact :
      M.charpoly =
        (M.mulVecLin.restrict hS_inv).charpoly * (M.mulVecLin.restrict hT_inv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_allOnesSubspace_zeroSumSubspace V) hS_inv hT_inv
  have hS_res : M.mulVecLin.restrict hS_inv = 0 := by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := mem_allOnesSubspace_iff.mp hx
    simp [hM1]
  have hS_char : (M.mulVecLin.restrict hS_inv).charpoly = Polynomial.X := by
    rw [hS_res, LinearMap.charpoly_zero, finrank_allOnesSubspace, pow_one]
  have hT_res :
      M.mulVecLin.restrict hT_inv =
        (b * n) • (1 : Module.End ℝ (zeroSumSubspace V)) -
          (G.lapMatrix ℝ).mulVecLin.restrict hT0 := by
    ext ⟨x, hx⟩
    have hj : (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ x = 0 :=
      allOnes_mulVec_of_mem_zeroSumSubspace hx
    simp only [LinearMap.restrict_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul, Matrix.mulVecLin_apply, M,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hj, smul_zero, sub_zero]
  have hT_char :=
    charpoly_smul_one_sub ((G.lapMatrix ℝ).mulVecLin.restrict hT0) (b * n)
  have hT_roots :=
    charpoly_smul_one_sub_of_splits hψ0_splits (b * n)
  rw [← hT_res] at hT_char hT_roots
  refine ⟨fun ψ hψ ↦ ?_, fun hT ↦ ?_⟩
  · have hψ_eq : ψ = ((G.lapMatrix ℝ).mulVecLin.restrict hT0).charpoly :=
      mul_left_cancel₀ Polynomial.X_ne_zero (hψ.symm.trans hfact0)
    rw [hM_fact, hS_char, hT_char, finrank_zeroSumSubspace, ← hψ_eq, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul]
    ring
  · have hsame : ((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly =
        ((G.lapMatrix ℝ).mulVecLin.restrict hT0).charpoly := by
      congr 1
    rw [hM_fact, hS_char, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (LinearMap.charpoly_monic _).ne_zero), Polynomial.roots_X, Multiset.singleton_add,
      hT_roots.2, hsame]

/-- **Master spectral identity (Lemma 2.2, characteristic polynomial form)**:
For a finite connected graph `G` with `G.diam ≤ 2` on `n = Fintype.card V` vertices, if
`χ_{L(G)}(y) = y · ψ(y)` (Theorem 3.15), then
`χ_{D^L(G)}(x) = (-1)^(n - 1) · x · ψ(2n - x)`. -/
theorem distLapMatrix_charpoly_eq_reflect {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2)
    {ψ : ℝ[X]} (hψ : (G.lapMatrix ℝ).charpoly = Polynomial.X * ψ) :
    let n : ℝ := Fintype.card V
    (G.distLapMatrix ℝ).charpoly =
      ((-1 : ℝ) ^ (Fintype.card V - 1)) •
        (Polynomial.X * ψ.comp (Polynomial.C (2 * n) - Polynomial.X)) := by
  have : Nonempty V := hconn.nonempty
  rw [distLapMatrix_eq_master hconn hdiam]
  simpa using (charpoly_affine_sub_lapMatrix G 2).1 ψ hψ

/-- Root-multiset form of Lemma 2.2: writing `ψ` for `(L(G)).charpoly / X` (so
`0 ::ₘ ψ.roots = (L(G)).charpoly.roots`), the root multiset of `(D^L(G)).charpoly` is
`0 ::ₘ ψ.roots.map (2n - ·)`. -/
theorem roots_charpoly_distLapMatrix_of_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam ≤ 2) :
    ∃ R : Multiset ℝ, (G.lapMatrix ℝ).charpoly.roots = 0 ::ₘ R ∧
      (G.distLapMatrix ℝ).charpoly.roots = 0 ::ₘ R.map (fun μ ↦ 2 * (Fintype.card V : ℝ) - μ) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hT, _, _, hL⟩ := lapMatrix_charpoly_eq_X_mul_restrict G
  refine ⟨((G.lapMatrix ℝ).mulVecLin.restrict hT).charpoly.roots, hL, ?_⟩
  rw [distLapMatrix_eq_master hconn hdiam]
  simpa [mul_assoc] using (charpoly_affine_sub_lapMatrix G 2).2 hT

/-- Root-multiset complementation rule: for every nonempty finite graph `H`,
`(Hᶜ.lapMatrix ℝ).charpoly.roots = 0 ::ₘ ((H.lapMatrix ℝ).charpoly.roots.erase 0).map (|V| - ·)`.
-/
theorem roots_charpoly_lapMatrix_compl {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] :
    (Hᶜ.lapMatrix ℝ).charpoly.roots =
      0 ::ₘ ((H.lapMatrix ℝ).charpoly.roots.erase 0).map (fun μ ↦ (Fintype.card V : ℝ) - μ) := by
  obtain ⟨hT, _, _, hL⟩ := lapMatrix_charpoly_eq_X_mul_restrict H
  rw [hL, Multiset.erase_cons_head, lapMatrix_compl_eq]
  simpa using (charpoly_affine_sub_lapMatrix H 1).2 hT

/-- Laplacian root multiset of the complete graph `⊤` on `Fin k` (`1 ≤ k`):
`0 ::ₘ Multiset.replicate (k - 1) (k : ℝ)`. -/
theorem roots_charpoly_lapMatrix_top {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin k)).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ Multiset.replicate (k - 1) (k : ℝ) := by
  have hkpos : 0 < k := hk
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  have hc : ((⊤ : SimpleGraph (Fin k)).lapMatrix ℝ) =
      ((1 : ℝ) * (Fintype.card (Fin k) : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) -
        (1 : ℝ) • Matrix.of (fun _ _ : Fin k ↦ (1 : ℝ)) -
          (⊥ : SimpleGraph (Fin k)).lapMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [lapMatrix, degMatrix, Nat.cast_sub hk]
    · simp [lapMatrix, degMatrix, huv]
  have hbot := (charpoly_affine_sub_lapMatrix (⊥ : SimpleGraph (Fin k)) 1).2
  have hT : ∀ x ∈ zeroSumSubspace (Fin k),
      ((⊥ : SimpleGraph (Fin k)).lapMatrix ℝ).mulVecLin x ∈ zeroSumSubspace (Fin k) := by
    intro x _
    simp
  have hres0 : (((⊥ : SimpleGraph (Fin k)).lapMatrix ℝ).mulVecLin.restrict hT) = 0 := by
    ext ⟨x, hx⟩
    simp
  have hroots0 : (((⊥ : SimpleGraph (Fin k)).lapMatrix ℝ).mulVecLin.restrict hT).charpoly.roots =
      Multiset.replicate (k - 1) (0 : ℝ) := by
    rw [hres0, LinearMap.charpoly_zero, finrank_zeroSumSubspace, Fintype.card_fin,
      Polynomial.roots_X_pow, Multiset.nsmul_singleton]
  rw [hc, hbot hT]
  simp only [one_mul, Fintype.card_fin]
  rw [hroots0, Multiset.map_replicate, sub_zero]

end MasterAndReflections

end Papers.arxiv_2610_08599
