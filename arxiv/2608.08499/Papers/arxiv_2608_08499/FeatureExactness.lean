module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Hritiz Gogoi, Vishnu
   Narayanan, "Max-$k$-Cut via Node Features", arXiv:2608.08499,
   https://arxiv.org/abs/2608.08499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08499.Defs

import Papers.arxiv_2608_08499.ElliptopeExactness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Max-$k$-Cut via Node Features: Feature-Structural SDP Exactness

Formalization of the feature-structural exactness theorems and counterexample remark in Section 3
of `arXiv:2608.08499`:

- Positive semidefiniteness of the node-feature Gram matrix $F^\top F$ and Frobenius orthogonality
  $\langle F^\top F, Z(c) \rangle = 0$ under perfect feature balance.
- Exactness of the Frieze--Jerrum Max-$k$-Cut SDP when a graph admits a perfectly
  feature-balanced $k$-partition.
- Exactness of the Frieze--Jerrum Max-$k$-Cut SDP under non-negative feature dominance.
- Four-vertex signed rank-1 counterexample for $k = 3$ demonstrating that coordinatewise
  non-negativity is essential for feature-dominance SDP exactness when $k \ge 3$ (Remark at
  lines 637--648).
- Concrete 4-vertex, 2-dimensional intended-domain non-vacuity witnesses for both exactness
  criteria.

## Main declarations

- `posSemidef_toMatrix_featureGram`: positive semidefiniteness of `(featureGram f).toMatrix`.
- `inner_featureGram_partitionMatrix_eq_zero_of_balanced`: Frobenius orthogonality
  $\langle F^\top F, Z(c) \rangle = 0$ for a perfectly feature-balanced $k$-partition.
- `isFJSDPExact_of_perfectFeatureBalanced`: SDP exactness and optimal cut value under perfect
  feature balance.
- `isFJSDPExact_of_featureDominance`: SDP exactness under non-negative feature dominance.
- `nonneg_essential_for_featureDominance_k_three`: signed rank-1 instance on `Fin 4` for $k = 3$
  with $\mathrm{OPT} = 19$ and an explicit elliptope point achieving objective $497/26 > 19$.
- `exists_perfectFeatureBalanced_witness`, `exists_featureDominance_witness`: non-degenerate
  4-vertex, 2-dimensional intended-domain witnesses.

## Source correspondence

- `main.tex`, Section 3 (Proposition 6 at `main.tex:427--501`,
  Proposition 7 at `main.tex:503--635`, and Remark 8 at `main.tex:637--648`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators InnerProductSpace

section FeatureGramProperties

/-- The node-feature Gram matrix $F^\top F \in \mathbb{S}^V$ is positive semidefinite. -/
theorem posSemidef_toMatrix_featureGram {V : Type*} [Finite V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) :
    (featureGram f).toMatrix.PosSemidef := by
  let _ := Fintype.ofFinite V
  have hsum :
      (featureGram f).toMatrix =
        ∑ p : Fin r,
          (Matrix.SymmFrobenius.outerSelf
            (WithLp.toLp 2 (fun i : V ↦ f i p))).toMatrix := by
    ext i j
    rw [toMatrix_featureGram_apply, PiLp.inner_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, RCLike.inner_apply, mul_comm]
  rw [hsum]
  refine Finset.sum_induction _ (fun A : Matrix V V ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun p _ ↦ ?_
  exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _

/-- Under perfect feature balance ($k \ge 2$), each column $z_j$ of $Z(c)$ annihilates the
feature matrix: $\sum_i Z_{ij} f_i = 0$. -/
private lemma sum_partitionMatrix_smul_eq_zero_of_balanced {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (hk : 2 ≤ k) {c : V → Fin k}
    (hbal : IsPerfectFeatureBalanced f c) (j : V) :
    ∑ i : V, (partitionMatrix V k c).toMatrix i j • f i = 0 := by
  classical
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith
  have hfib :
      (∑ i : V, (partitionMatrix V k c).toMatrix i j • f i) =
        ∑ m : Fin k,
          ∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = m),
            (partitionMatrix V k c).toMatrix i j • f i := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ (partitionMatrix V k c).toMatrix i j • f i)
  rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c j))]
  have hdiag_part :
      (∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = c j),
        (partitionMatrix V k c).toMatrix i j • f i) =
      partFeatureSum f c (c j) := by
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = c j),
          (partitionMatrix V k c).toMatrix i j • f i) =
        ∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = c j), f i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hci : c i = c j := (Finset.mem_filter.mp hi).2
      simp [toMatrix_partitionMatrix_apply, hci]
    rw [hcongr]
    ext p
    simp [partFeatureSum_apply]
  have hoff_part :
      (∑ m ∈ Finset.univ.erase (c j),
        ∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = m),
          (partitionMatrix V k c).toMatrix i j • f i) =
      (-(1 / ((k : ℝ) - 1))) •
        ∑ m ∈ Finset.univ.erase (c j), partFeatureSum f c m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≠ c j := (Finset.mem_erase.mp hm).1
    have hcongr :
        (∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = m),
          (partitionMatrix V k c).toMatrix i j • f i) =
        ∑ i ∈ Finset.univ.filter (fun v : V ↦ c v = m),
          (-(1 / ((k : ℝ) - 1))) • f i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hci : c i = m := (Finset.mem_filter.mp hi).2
      have hcij : c i ≠ c j := hci ▸ hmj
      simp [toMatrix_partitionMatrix_apply, hcij]
    rw [hcongr, ← Finset.smul_sum]
    congr 1
  rw [hdiag_part, hoff_part]
  have hsum_bal :
      (∑ m ∈ Finset.univ.erase (c j), partFeatureSum f c m) =
        ((k - 1 : ℕ) : ℝ) • partFeatureSum f c (c j) := by
    have hcongr :
        (∑ m ∈ Finset.univ.erase (c j), partFeatureSum f c m) =
          ∑ _m ∈ Finset.univ.erase (c j), partFeatureSum f c (c j) :=
      Finset.sum_congr rfl fun m _ ↦ (isPerfectFeatureBalanced_iff.mp hbal) m (c j)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (c j)),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum_bal, smul_smul]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 :=
    by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
  have hcoeff : (-(1 / ((k : ℝ) - 1))) * ((k - 1 : ℕ) : ℝ) = -1 := by
    rw [hcast]
    field_simp [hk1]
  rw [hcoeff, neg_one_smul, add_neg_cancel]

/-- For $k \ge 2$ and any perfectly feature-balanced $k$-partition $c : V \to \mathrm{Fin}\ k$,
the feature Gram matrix $F^\top F$ is Frobenius-orthogonal to $Z(c)$:
$\langle F^\top F, Z(c) \rangle = 0$. -/
theorem inner_featureGram_partitionMatrix_eq_zero_of_balanced {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (hk : 2 ≤ k) {c : V → Fin k}
    (hbal : IsPerfectFeatureBalanced f c) :
    inner ℝ (featureGram f) (partitionMatrix V k c) = 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [toMatrix_featureGram_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol :
      (∑ i : V, inner ℝ (f i) (f j) * (partitionMatrix V k c).toMatrix i j) =
        inner ℝ (∑ i : V, (partitionMatrix V k c).toMatrix i j • f i) (f j) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, mul_comm]
  rw [hcol, sum_partitionMatrix_smul_eq_zero_of_balanced f hk hbal j, inner_zero_left]

end FeatureGramProperties

section PerfectBalanceExactness

/-- If a weighted graph $W$ admits a feature representation $f$ and a perfectly feature-balanced
$k$-partition $c$ ($k \ge 2$), then the Frieze--Jerrum Max-$k$-Cut SDP is exact and
`maxKCutOpt W k = cutVal W c`. -/
theorem isFJSDPExact_of_perfectFeatureBalanced {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    {r : ℕ} {f : V → EuclideanSpace ℝ (Fin r)} (hf : IsFeatureRep W f)
    {k : ℕ} (hk : 2 ≤ k) {c : V → Fin k}
    (hbal : IsPerfectFeatureBalanced f c) :
    IsFJSDPExact W k ∧ maxKCutOpt W k = cutVal W c := by
  set M := featureGram f
  set d : V → ℝ := fun i ↦ M.toMatrix i i
  have hcert :
      -W = diagMatrix d - M -
        ∑ p ∈ activePairs V k (partitionMatrix V k c), (0 : ℝ) • edgeBasis V p.1 p.2 := by
    ext i j
    simp only [map_neg, map_sub, Matrix.neg_apply, Matrix.sub_apply,
      toMatrix_diagMatrix_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    by_cases hij : i = j
    · subst hij
      simp [d, (isWeightedGraphMatrix_iff.mp hW) i]
    · simp only [hij, ↓reduceIte, zero_sub, neg_inj]
      rw [(isFeatureRep_iff.mp hf) i j hij, toMatrix_featureGram_apply]
  obtain ⟨_, hmax, hexact⟩ :=
    normal_cone_exactness_certificate hW hk c d
      (posSemidef_toMatrix_featureGram f)
      (inner_featureGram_partitionMatrix_eq_zero_of_balanced f hk hbal)
      (fun _ ↦ 0) (fun _ _ ↦ le_rfl) hcert
  refine ⟨hexact, ?_⟩
  rw [(isFJSDPExact_and_maxKCutOpt_eq_of_max W hk hmax rfl).2, fjObj_partitionMatrix W hk c]

end PerfectBalanceExactness

section FeatureDominanceExactness

/-- Entry `(p, q)` of the off-diagonal edge basis matrix `edgeBasis V i j` for `i ≠ j`. -/
private lemma toMatrix_edgeBasis_apply_of_ne {V : Type*} [Finite V] [DecidableEq V]
    {i j : V} (hij : i ≠ j) (p q : V) :
    (edgeBasis V i j).toMatrix p q =
      (1 / 2 : ℝ) * if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 1 else 0 := by
  let _ := Fintype.ofFinite V
  by_cases hpq : p = q
  · subst hpq
    have h1 : (edgeBasis V i j).toMatrix p p =
        (Matrix.SymmFrobenius.symmSingle p p).toMatrix i j := by
      calc (edgeBasis V i j).toMatrix p p
          = inner ℝ (Matrix.SymmFrobenius.symmSingle p p) (edgeBasis V i j) :=
              (Matrix.SymmFrobenius.inner_symmSingle_self_left p _).symm
        _ = inner ℝ (edgeBasis V i j) (Matrix.SymmFrobenius.symmSingle p p) :=
              real_inner_comm _ _
        _ = (Matrix.SymmFrobenius.symmSingle p p).toMatrix i j :=
              inner_edgeBasis_right_of_ne hij _
    have hne : i ≠ p ∨ j ≠ p := by
      by_cases hip : i = p
      · exact .inr fun hjp ↦ hij (hip.trans hjp.symm)
      · exact .inl hip
    have h2 : (Matrix.SymmFrobenius.symmSingle p p).toMatrix i j = 0 :=
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne hne hne
    have h3 : ¬ ((p = i ∧ p = j) ∨ (p = j ∧ p = i)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hij rfl
    simp [h1, h2, h3]
  · have h1 : 2 * (edgeBasis V i j).toMatrix p q =
        (Matrix.SymmFrobenius.symmSingle p q).toMatrix i j := by
      calc 2 * (edgeBasis V i j).toMatrix p q
          = inner ℝ (Matrix.SymmFrobenius.symmSingle p q) (edgeBasis V i j) :=
              (Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hpq _).symm
        _ = inner ℝ (edgeBasis V i j) (Matrix.SymmFrobenius.symmSingle p q) :=
              real_inner_comm _ _
        _ = (Matrix.SymmFrobenius.symmSingle p q).toMatrix i j :=
              inner_edgeBasis_right_of_ne hij _
    rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h1
    have hiff : ((i = p ∧ j = q) ∨ (i = q ∧ j = p)) ↔ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    have hif :
        (if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (1 : ℝ) else 0) =
          if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ℝ) else 0 :=
      ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    linarith

/-- Evaluates the `(i, j)` entry of a symmetric active-pair edge-basis combination at `Z(c)`. -/
private lemma sum_activePairs_smul_edgeBasis_apply {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) (lam : V × V → ℝ)
    (hlam_symm : ∀ u v : V, lam (v, u) = lam (u, v)) (i j : V) :
    (∑ p ∈ activePairs V k (partitionMatrix V k c), lam p • edgeBasis V p.1 p.2).toMatrix i j =
      if c i = c j then 0 else lam (i, j) := by
  classical
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hne_one : -(1 / ((k : ℝ) - 1)) ≠ 1 := by
    have hneg : -(1 / ((k : ℝ) - 1)) < 0 :=
      neg_lt_zero.mpr (div_pos zero_lt_one (by linarith))
    linarith
  rw [map_sum, Matrix.sum_apply]
  by_cases hcij : c i = c j
  · simp only [hcij, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hp_ne, hp_val⟩ := (mem_activePairs_iff).mp hp
    rw [toMatrix_partitionMatrix_apply] at hp_val
    have hcp : c p.1 ≠ c p.2 := by
      intro heq
      simp only [heq, ↓reduceIte] at hp_val
      exact hne_one hp_val.symm
    simp only [map_smul, Matrix.smul_apply, toMatrix_edgeBasis_apply_of_ne hp_ne, smul_eq_mul]
    have hnot : ¬ ((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hcp hcij
      · exact hcp hcij.symm
    simp [hnot]
  · simp only [hcij, ↓reduceIte]
    have hij : i ≠ j := fun h ↦ hcij (congrArg c h)
    have hp1 : (i, j) ∈ activePairs V k (partitionMatrix V k c) := by
      rw [mem_activePairs_iff]
      simp [hij, toMatrix_partitionMatrix_apply, hcij]
    have hp2 : (j, i) ∈ activePairs V k (partitionMatrix V k c) := by
      rw [mem_activePairs_iff]
      simp [hij.symm, toMatrix_partitionMatrix_apply, Ne.symm hcij]
    have hp12 : (j, i) ∈ (activePairs V k (partitionMatrix V k c)).erase (i, j) := by
      refine Finset.mem_erase.mpr ⟨?_, hp2⟩
      intro heq
      exact hij (Prod.mk.inj heq).1.symm
    rw [← Finset.add_sum_erase _ _ hp1, ← Finset.add_sum_erase _ _ hp12]
    have hrest :
        (∑ p ∈ ((activePairs V k (partitionMatrix V k c)).erase (i, j)).erase (j, i),
          (lam p • edgeBasis V p.1 p.2).toMatrix i j) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hp_ne, _⟩ := (mem_activePairs_iff).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have hp_ne_ji : p ≠ (j, i) := (Finset.mem_erase.mp hp).1
      have hp_ne_ij : p ≠ (i, j) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
      simp only [map_smul, Matrix.smul_apply, toMatrix_edgeBasis_apply_of_ne hp_ne, smul_eq_mul]
      have hnot : ¬ ((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hp_ne_ij rfl
        · exact hp_ne_ji rfl
      simp [hnot]
    rw [hrest, add_zero]
    simp only [map_smul, Matrix.smul_apply, toMatrix_edgeBasis_apply_of_ne hij,
      toMatrix_edgeBasis_apply_of_ne hij.symm, smul_eq_mul, and_self, true_or, or_true,
      ↓reduceIte, hlam_symm i j]
    ring

/-- The $k$-partition placing each vertex of $I$ (`I.card = k - 1`) in a distinct singleton part
and all vertices of $V \setminus I$ in the final part `Fin.last (k - 1)`. -/
private noncomputable def dominatingPartition {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (I : Finset V) (hI : I.card = k - 1) : V → Fin k := by
  classical
  let e : I ≃ Fin (k - 1) := Fintype.equivFinOfCardEq (by simpa using hI)
  have hkk : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  exact fun v ↦
    if hv : v ∈ I then (e ⟨v, hv⟩).castSucc.cast hkk else (Fin.last (k - 1)).cast hkk

/-- Two vertices lie in the same part of `dominatingPartition` if and only if they are the same
vertex in $I$ or both lie in $V \setminus I$. -/
private lemma dominatingPartition_eq_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (I : Finset V) (hI : I.card = k - 1) (u v : V) :
    dominatingPartition hk I hI u = dominatingPartition hk I hI v ↔
      (u ∈ I ∧ v ∈ I ∧ u = v) ∨ (u ∉ I ∧ v ∉ I) := by
  classical
  let e : I ≃ Fin (k - 1) := Fintype.equivFinOfCardEq (by simpa using hI)
  have hkk : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  change (if hu : u ∈ I then (e ⟨u, hu⟩).castSucc.cast hkk else (Fin.last (k - 1)).cast hkk) =
    (if hv : v ∈ I then (e ⟨v, hv⟩).castSucc.cast hkk else (Fin.last (k - 1)).cast hkk) ↔ _
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · simp only [hu, hv, ↓reduceDIte, and_self, true_and, not_true_eq_false, or_false]
    constructor
    · intro h
      have h1 : (e ⟨u, hu⟩).castSucc = (e ⟨v, hv⟩).castSucc := Fin.cast_injective hkk h
      have h2 : e ⟨u, hu⟩ = e ⟨v, hv⟩ := Fin.castSucc_injective (k - 1) h1
      exact congrArg Subtype.val (e.injective h2)
    · rintro rfl
      rfl
  · simp only [hu, hv, ↓reduceDIte, and_false, not_true_eq_false, false_and, or_self, iff_false]
    intro h
    have h1 : (e ⟨u, hu⟩).castSucc = Fin.last (k - 1) := Fin.cast_injective hkk h
    exact Fin.castSucc_ne_last _ h1
  · simp only [hu, hv, ↓reduceDIte, false_and, not_true_eq_false, and_false, or_self, iff_false]
    intro h
    have h1 : Fin.last (k - 1) = (e ⟨v, hv⟩).castSucc := Fin.cast_injective hkk h
    exact Fin.castSucc_ne_last _ h1.symm
  · simp [hu, hv]

/-- Modified feature vectors $\widetilde{f}_i = \sum_{j \notin I} f_j$ for $i \in I$ and
$\widetilde{f}_i = f_i$ for $i \notin I$. -/
private noncomputable def dominatingModifiedFeatures {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (I : Finset V) : V → EuclideanSpace ℝ (Fin r) := by
  classical
  let s : EuclideanSpace ℝ (Fin r) := ∑ j ∈ Finset.univ \ I, f j
  exact fun i ↦ if i ∈ I then s else f i

/-- The modified feature vectors are perfectly balanced under `dominatingPartition`. -/
private lemma isPerfectFeatureBalanced_dominatingModifiedFeatures {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (hk : 2 ≤ k)
    (I : Finset V) (hI : I.card = k - 1) :
    IsPerfectFeatureBalanced (dominatingModifiedFeatures f I) (dominatingPartition hk I hI) := by
  classical
  let e : I ≃ Fin (k - 1) := Fintype.equivFinOfCardEq (by simpa using hI)
  have hkk : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  let s : EuclideanSpace ℝ (Fin r) := ∑ j ∈ Finset.univ \ I, f j
  have hpart : ∀ ℓ : Fin k,
      partFeatureSum (dominatingModifiedFeatures f I) (dominatingPartition hk I hI) ℓ = s := by
    intro ℓ
    have hcast : (ℓ.cast hkk.symm).cast hkk = ℓ := by
      ext
      rfl
    rw [← hcast]
    refine Fin.lastCases ?_ (fun t ↦ ?_) (ℓ.cast hkk.symm)
    · have hfilt :
          Finset.univ.filter (fun v : V ↦
            dominatingPartition hk I hI v = (Fin.last (k - 1)).cast hkk) =
          Finset.univ \ I := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        change (if hv : v ∈ I then (e ⟨v, hv⟩).castSucc.cast hkk else (Fin.last (k - 1)).cast hkk) =
          (Fin.last (k - 1)).cast hkk ↔ v ∉ I
        by_cases hv : v ∈ I
        · simp only [hv, ↓reduceDIte, not_true_eq_false, iff_false]
          intro h
          exact Fin.castSucc_ne_last _ (Fin.cast_injective hkk h)
        · simp [hv]
      ext p
      rw [partFeatureSum_apply, hfilt]
      simp only [s, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      simp [dominatingModifiedFeatures, hjI]
    · let u : V := (e.symm t).1
      have huI : u ∈ I := (e.symm t).2
      have hfilt :
          Finset.univ.filter (fun v : V ↦
            dominatingPartition hk I hI v = t.castSucc.cast hkk) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change (if hv : v ∈ I then (e ⟨v, hv⟩).castSucc.cast hkk else (Fin.last (k - 1)).cast hkk) =
          t.castSucc.cast hkk ↔ v = u
        by_cases hv : v ∈ I
        · simp only [hv, ↓reduceDIte]
          constructor
          · intro h
            have h1 : (e ⟨v, hv⟩).castSucc = t.castSucc := Fin.cast_injective hkk h
            have h2 : e ⟨v, hv⟩ = t := Fin.castSucc_injective (k - 1) h1
            have h3 : (⟨v, hv⟩ : I) = e.symm t := (e.symm_apply_eq.mpr h2.symm).symm
            exact congrArg Subtype.val h3
          · rintro rfl
            simp [u, e.apply_symm_apply]
        · simp only [hv, ↓reduceDIte]
          constructor
          · intro h
            have h1 : Fin.last (k - 1) = t.castSucc := Fin.cast_injective hkk h
            exact False.elim (Fin.castSucc_ne_last _ h1.symm)
          · rintro rfl
            exact False.elim (hv huI)
      ext p
      rw [partFeatureSum_apply, hfilt, Finset.sum_singleton]
      simp [dominatingModifiedFeatures, huI, s]
  rw [isPerfectFeatureBalanced_iff]
  intro ℓ m
  rw [hpart ℓ, hpart m]

/-- For non-negative features with dominating set $I$, the modified inner product
$\langle \widetilde{f}_i, \widetilde{f}_j \rangle$ is bounded above by $\langle f_i, f_j \rangle$
whenever $i$ and $j$ lie in different parts of `dominatingPartition`. -/
private lemma inner_dominatingModifiedFeatures_le_of_ne {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} (hnonneg : IsNonnegFeatures f)
    {k : ℕ} (hk : 2 ≤ k) {I : Finset V} (hdom : IsFeatureDominating f k I)
    {i j : V} (hcij : dominatingPartition hk I hdom.1 i ≠ dominatingPartition hk I hdom.1 j) :
    inner ℝ (dominatingModifiedFeatures f I i) (dominatingModifiedFeatures f I j) ≤
      inner ℝ (f i) (f j) := by
  classical
  have hs_nonneg : ∀ p : Fin r, 0 ≤ (∑ m ∈ Finset.univ \ I, f m) p := by
    intro p
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun m _ ↦ (isNonnegFeatures_iff.mp hnonneg) m p
  have hfilt_eq : ∀ u : V, (∑ m ∈ Finset.univ \ I, f m) =
      ∑ j ∈ @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ,
        f j := by
    intro _
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v; simp
  have hcoord_dom : ∀ i ∈ I, ∀ p : Fin r, (∑ m ∈ Finset.univ \ I, f m) p ≤ f i p := by
    intro i hi p
    rw [hfilt_eq i, WithLp.ofLp_sum, Finset.sum_apply]
    exact hdom.2 i hi p
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dominatingModifiedFeatures,
      hi, hj, ↓reduceIte]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul (hcoord_dom j hj p) (hcoord_dom i hi p) (hs_nonneg p)
      ((isNonnegFeatures_iff.mp hnonneg) j p)
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dominatingModifiedFeatures,
      hi, hj, ↓reduceIte]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hcoord_dom i hi p) ((isNonnegFeatures_iff.mp hnonneg) j p)
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dominatingModifiedFeatures,
      hi, hj, ↓reduceIte]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hcoord_dom j hj p) ((isNonnegFeatures_iff.mp hnonneg) i p)
  · exfalso
    exact hcij ((dominatingPartition_eq_iff hk I hdom.1 i j).mpr (.inr ⟨hi, hj⟩))

/-- If a weighted graph $W$ has a coordinatewise non-negative feature representation $f$ admitting
a feature-dominating subset of size $k - 1$ ($k \ge 2$), then the Frieze--Jerrum Max-$k$-Cut SDP
is exact. -/
theorem isFJSDPExact_of_featureDominance {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    {r : ℕ} {f : V → EuclideanSpace ℝ (Fin r)} (hf : IsFeatureRep W f)
    (hnonneg : IsNonnegFeatures f) {k : ℕ} (hk : 2 ≤ k)
    (hdom : HasFeatureDominance f k) :
    IsFJSDPExact W k := by
  classical
  obtain ⟨I, hI⟩ := (hasFeatureDominance_iff).mp hdom
  set c := dominatingPartition hk I hI.1
  set f_tilde := dominatingModifiedFeatures f I
  set M := featureGram f_tilde
  set d : V → ℝ := fun i ↦ M.toMatrix i i
  set lam : V × V → ℝ := fun p ↦ W.toMatrix p.1 p.2 - M.toMatrix p.1 p.2
  have hbal : IsPerfectFeatureBalanced f_tilde c :=
    isPerfectFeatureBalanced_dominatingModifiedFeatures f hk I hI.1
  have hlam : ∀ p ∈ activePairs V k (partitionMatrix V k c), 0 ≤ lam p := by
    intro p hp
    obtain ⟨hp_ne, hp_val⟩ := (mem_activePairs_iff).mp hp
    rw [toMatrix_partitionMatrix_apply] at hp_val
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hne_one : -(1 / ((k : ℝ) - 1)) ≠ 1 := by
      have hneg : -(1 / ((k : ℝ) - 1)) < 0 :=
        neg_lt_zero.mpr (div_pos zero_lt_one (by linarith))
      linarith
    have hcp : c p.1 ≠ c p.2 := by
      intro heq
      simp only [heq, ↓reduceIte] at hp_val
      exact hne_one hp_val.symm
    dsimp only [lam]
    rw [sub_nonneg, (isFeatureRep_iff.mp hf) p.1 p.2 hp_ne, toMatrix_featureGram_apply]
    exact inner_dominatingModifiedFeatures_le_of_ne hnonneg hk hI hcp
  have hlam_symm : ∀ u v : V, lam (v, u) = lam (u, v) := by
    intro u v
    dsimp only [lam]
    rw [W.toMatrix_apply_comm v u, M.toMatrix_apply_comm v u]
  have hcert :
      -W = diagMatrix d - M -
        ∑ p ∈ activePairs V k (partitionMatrix V k c), lam p • edgeBasis V p.1 p.2 := by
    ext i j
    simp only [map_neg, map_sub, Matrix.neg_apply, Matrix.sub_apply, toMatrix_diagMatrix_apply]
    rw [sum_activePairs_smul_edgeBasis_apply hk c lam hlam_symm i j]
    by_cases hij : i = j
    · subst hij
      simp [d, (isWeightedGraphMatrix_iff.mp hW) i]
    · simp only [hij, ↓reduceIte, zero_sub]
      by_cases hcij : c i = c j
      · simp only [hcij, ↓reduceIte, sub_zero, neg_inj]
        obtain ⟨_, _, rfl⟩ | ⟨hiI, hjI⟩ := (dominatingPartition_eq_iff hk I hI.1 i j).mp hcij
        · exact False.elim (hij rfl)
        · rw [(isFeatureRep_iff.mp hf) i j hij, toMatrix_featureGram_apply]
          simp [f_tilde, dominatingModifiedFeatures, hiI, hjI]
      · simp only [hcij, ↓reduceIte]
        dsimp only [lam]
        ring
  exact (normal_cone_exactness_certificate hW hk c d
    (posSemidef_toMatrix_featureGram f_tilde)
    (inner_featureGram_partitionMatrix_eq_zero_of_balanced f_tilde hk hbal)
    lam hlam hcert).2.2

end FeatureDominanceExactness

section CounterexampleNonnegEssential

/-- Four-vertex signed rank-1 feature vectors $f = (-2, 1, 3, 6)$ in $\mathbb{R}^1$ showing that
coordinatewise non-negativity is essential for feature-dominance SDP exactness when $k \ge 3$. -/
noncomputable def counterexampleFeatures : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![-2], WithLp.toLp 2 ![1], WithLp.toLp 2 ![3], WithLp.toLp 2 ![6]]

/-- Definitional unfolding of `counterexampleFeatures`. -/
theorem counterexampleFeatures_def :
    counterexampleFeatures =
      ![WithLp.toLp 2 ![-2], WithLp.toLp 2 ![1], WithLp.toLp 2 ![3], WithLp.toLp 2 ![6]] := by
  rfl

/-- Weighted graph matrix $W \in \mathbb{S}^4$ induced by `counterexampleFeatures` with zero
diagonal and $W_{ij} = \langle f_i, f_j \rangle$ for $i \neq j$. -/
noncomputable def counterexampleWeight : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then (0 : ℝ) else inner ℝ (counterexampleFeatures i) (counterexampleFeatures j))
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm, real_inner_comm])

/-- Entry formula for `counterexampleWeight`. -/
theorem counterexampleWeight_def (i j : Fin 4) :
    counterexampleWeight.toMatrix i j =
      if i = j then (0 : ℝ) else inner ℝ (counterexampleFeatures i) (counterexampleFeatures j) := by
  rw [counterexampleWeight]; rfl

/-- Dominating vertex subset $I = \{2, 3\} \subseteq \mathrm{Fin}\ 4$ of cardinality $k - 1 = 2$. -/
def counterexampleDomSet : Finset (Fin 4) := {2, 3}

/-- Definitional unfolding of `counterexampleDomSet`. -/
theorem counterexampleDomSet_def : counterexampleDomSet = ({2, 3} : Finset (Fin 4)) := by
  rfl

/-- Explicit 5-dimensional unit vectors whose Gram matrix lies in $\mathcal{L}_{4,3}$ and achieves
Frieze--Jerrum SDP objective $497 / 26 > 19$ on `counterexampleWeight`. -/
private noncomputable def counterexampleGramVecs : Fin 4 → EuclideanSpace ℝ (Fin 5) :=
  ![WithLp.toLp 2 ![12 / 13, 5 / 13, 0, 0, 0],
    WithLp.toLp 2 ![-(1 / 2), -(1 / 10), 4 / 5, 3 / 10, 1 / 10],
    WithLp.toLp 2 ![-(1 / 2), 7 / 10, -(1 / 2), -(1 / 10), 0],
    WithLp.toLp 2 ![1, 0, 0, 0, 0]]

private lemma counterexampleWeight_apply (i j : Fin 4) :
    counterexampleWeight.toMatrix i j =
      if i = j then (0 : ℝ) else
        counterexampleFeatures i 0 * counterexampleFeatures j 0 := by
  simp only [counterexampleWeight, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma cutVal_counterexampleWeight_eq (c : Fin 4 → Fin 3) :
    cutVal counterexampleWeight c =
      (if c 0 ≠ c 1 then (-2 : ℝ) else 0) +
      (if c 0 ≠ c 2 then (-6 : ℝ) else 0) +
      (if c 0 ≠ c 3 then (-12 : ℝ) else 0) +
      (if c 1 ≠ c 2 then (3 : ℝ) else 0) +
      (if c 1 ≠ c 3 then (6 : ℝ) else 0) +
      (if c 2 ≠ c 3 then (18 : ℝ) else 0) := by
  rw [cutVal_def]
  simp only [Fin.sum_univ_four, counterexampleWeight_apply, counterexampleFeatures,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, WithLp.ofLp_toLp]
  by_cases h01 : c 0 = c 1 <;> by_cases h02 : c 0 = c 2 <;>
    by_cases h03 : c 0 = c 3 <;> by_cases h12 : c 1 = c 2 <;>
    by_cases h13 : c 1 = c 3 <;> by_cases h23 : c 2 = c 3 <;>
    simp [h01, h02, h03, h12, h13, h23, eq_comm] <;> norm_num

private lemma maxKCutOpt_counterexampleWeight :
    maxKCutOpt counterexampleWeight 3 = 19 := by
  let c₀ : Fin 4 → Fin 3 := ![0, 1, 2, 0]
  have hc₀ : cutVal counterexampleWeight c₀ = 19 := by
    rw [cutVal_counterexampleWeight_eq]
    simp only [c₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    norm_num
  refine le_antisymm ?_ (hc₀ ▸ cutVal_le_maxKCutOpt counterexampleWeight c₀)
  refine csSup_le ⟨19, ⟨c₀, hc₀⟩⟩ ?_
  rintro _ ⟨c, rfl⟩
  dsimp only
  rw [cutVal_counterexampleWeight_eq]
  by_cases h01 : c 0 = c 1 <;> by_cases h02 : c 0 = c 2 <;>
    by_cases h03 : c 0 = c 3 <;> by_cases h12 : c 1 = c 2 <;>
    by_cases h13 : c 1 = c 3 <;> by_cases h23 : c 2 = c 3 <;>
    simp_all <;> norm_num

/-- Non-negativity is essential for feature-dominance SDP exactness when $k \ge 3$: on the 4-vertex
signed rank-1 feature instance $f = (-2, 1, 3, 6)$ with $k = 3$, the set $I = \{2, 3\}$ satisfies
$f_i \ge |f_0| + |f_1| = 3 \ge f_0 + f_1$, $\mathrm{OPT} = 19$, yet the Frieze--Jerrum SDP
attains value $497/26 > 19$ on $\mathcal{L}_{4,3}$ and is not exact. -/
theorem nonneg_essential_for_featureDominance_k_three :
    IsWeightedGraphMatrix counterexampleWeight ∧
    IsFeatureRep counterexampleWeight counterexampleFeatures ∧
    IsFeatureDominating counterexampleFeatures 3 counterexampleDomSet ∧
    HasFeatureDominance counterexampleFeatures 3 ∧
    (∀ i ∈ counterexampleDomSet,
      |counterexampleFeatures 0 0| + |counterexampleFeatures 1 0| ≤
        counterexampleFeatures i 0) ∧
    maxKCutOpt counterexampleWeight 3 = 19 ∧
    (∃ X ∈ kWayElliptope (Fin 4) 3, 19 < fjObj counterexampleWeight 3 X) ∧
    ¬ IsFJSDPExact counterexampleWeight 3 := by
  have hW : IsWeightedGraphMatrix counterexampleWeight := fun i ↦ by
    change (if i = i then (0 : ℝ) else _) = 0
    simp
  have hf : IsFeatureRep counterexampleWeight counterexampleFeatures := fun i j hij ↦ by
    change (if i = j then (0 : ℝ) else _) = _
    simp [hij]
  have hdomI : IsFeatureDominating counterexampleFeatures 3 counterexampleDomSet := by
    rw [isFeatureDominating_iff]
    refine ⟨by decide, fun i hi p ↦ ?_⟩
    trans (∑ j ∈ ({0, 1} : Finset (Fin 4)), counterexampleFeatures j p)
    · exact le_of_eq (Finset.sum_congr
        (by ext x; fin_cases x <;> simp [counterexampleDomSet]) fun _ _ ↦ rfl)
    · fin_cases p
      simp only [Finset.mem_insert, Finset.mem_singleton, counterexampleDomSet] at hi
      rcases hi with rfl | rfl <;>
        simp [counterexampleFeatures, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] <;>
        norm_num
  have hdom : HasFeatureDominance counterexampleFeatures 3 :=
    (hasFeatureDominance_iff).mpr ⟨counterexampleDomSet, hdomI⟩
  have habs_dom : ∀ i ∈ counterexampleDomSet,
      |counterexampleFeatures 0 0| + |counterexampleFeatures 1 0| ≤
        counterexampleFeatures i 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, counterexampleDomSet] at hi
    rcases hi with rfl | rfl <;> simp [counterexampleFeatures] <;> norm_num
  have hopt : maxKCutOpt counterexampleWeight 3 = 19 := maxKCutOpt_counterexampleWeight
  let X := featureGram counterexampleGramVecs
  have hX_mem : X ∈ kWayElliptope (Fin 4) 3 := by
    rw [mem_kWayElliptope_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, posSemidef_toMatrix_featureGram counterexampleGramVecs⟩
    · dsimp only [X]
      rw [toMatrix_featureGram_apply, PiLp.inner_apply, Fin.sum_univ_five]
      fin_cases i <;>
        simp [counterexampleGramVecs] <;>
        norm_num
    · dsimp only [X]
      rw [toMatrix_featureGram_apply, PiLp.inner_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        first
        | exact False.elim (hij rfl)
        | (simp [counterexampleGramVecs]; norm_num)
  have hX_obj : fjObj counterexampleWeight 3 X = 497 / 26 := by
    rw [fjObj_def]
    simp only [X, Fin.sum_univ_four, counterexampleWeight_apply, toMatrix_featureGram_apply,
      counterexampleFeatures, counterexampleGramVecs, PiLp.inner_apply, Fin.sum_univ_five,
      Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, WithLp.ofLp_toLp]
    norm_num
  have hX_gt : (19 : ℝ) < fjObj counterexampleWeight 3 X := by
    rw [hX_obj]
    norm_num
  have hnot_exact : ¬ IsFJSDPExact counterexampleWeight 3 := by
    intro hexact
    obtain ⟨c, hc⟩ := (isFJSDPExact_iff).mp hexact
    have hle : fjObj counterexampleWeight 3 X ≤ maxKCutOpt counterexampleWeight 3 :=
      (hc X hX_mem).trans (cutVal_le_maxKCutOpt counterexampleWeight c)
    linarith
  exact ⟨hW, hf, hdomI, hdom, habs_dom, hopt, ⟨X, hX_mem, hX_gt⟩, hnot_exact⟩

end CounterexampleNonnegEssential

section NonVacuityWitnesses

/-- Non-degenerate 4-vertex, 2-dimensional feature vectors $(1, 2), (2, 1), (3, 3), (3, 3)$
admitting a perfectly feature-balanced $3$-partition. -/
noncomputable def balancedWitnessFeatures : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![3, 3], WithLp.toLp 2 ![3, 3]]

/-- Definitional unfolding of `balancedWitnessFeatures`. -/
theorem balancedWitnessFeatures_def :
    balancedWitnessFeatures =
      ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![3, 3],
        WithLp.toLp 2 ![3, 3]] := by
  rfl

/-- Weighted graph matrix on `Fin 4` represented by `balancedWitnessFeatures`. -/
noncomputable def balancedWitnessWeight : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then (0 : ℝ) else
        inner ℝ (balancedWitnessFeatures i) (balancedWitnessFeatures j))
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm, real_inner_comm])

/-- Entry formula for `balancedWitnessWeight`. -/
theorem balancedWitnessWeight_def (i j : Fin 4) :
    balancedWitnessWeight.toMatrix i j =
      if i = j then (0 : ℝ) else
        inner ℝ (balancedWitnessFeatures i) (balancedWitnessFeatures j) := by
  rw [balancedWitnessWeight]; rfl

/-- Balanced $3$-partition `![0, 0, 1, 2]` grouping $\{0, 1\}$, $\{2\}$, and $\{3\}$ with equal
aggregate feature sum $(3, 3)$. -/
def balancedWitnessPartition : Fin 4 → Fin 3 := ![0, 0, 1, 2]

/-- Definitional unfolding of `balancedWitnessPartition`. -/
theorem balancedWitnessPartition_def :
    balancedWitnessPartition = (![0, 0, 1, 2] : Fin 4 → Fin 3) := by
  rfl

/-- Intended-domain non-vacuity witness for perfect feature balance on `Fin 4` with $r = 2$ and
$k = 3$. -/
theorem exists_perfectFeatureBalanced_witness :
    IsWeightedGraphMatrix balancedWitnessWeight ∧
    IsFeatureRep balancedWitnessWeight balancedWitnessFeatures ∧
    IsPerfectFeatureBalanced balancedWitnessFeatures balancedWitnessPartition ∧
    IsFJSDPExact balancedWitnessWeight 3 ∧
    maxKCutOpt balancedWitnessWeight 3 =
      cutVal balancedWitnessWeight balancedWitnessPartition := by
  have hW : IsWeightedGraphMatrix balancedWitnessWeight := fun i ↦ by
    change (if i = i then (0 : ℝ) else _) = 0
    simp
  have hf : IsFeatureRep balancedWitnessWeight balancedWitnessFeatures := fun i j hij ↦ by
    change (if i = j then (0 : ℝ) else _) = _
    simp [hij]
  have hbal : IsPerfectFeatureBalanced balancedWitnessFeatures balancedWitnessPartition := by
    rw [isPerfectFeatureBalanced_iff]
    intro ℓ m
    ext p
    rw [partFeatureSum_apply, partFeatureSum_apply, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases ℓ <;> fin_cases m <;> fin_cases p <;>
      simp [balancedWitnessFeatures, balancedWitnessPartition] <;>
      norm_num
  obtain ⟨hexact, hopt⟩ := isFJSDPExact_of_perfectFeatureBalanced hW hf (by decide) hbal
  exact ⟨hW, hf, hbal, hexact, hopt⟩

/-- Non-degenerate 4-vertex, 2-dimensional non-negative feature vectors
$(1, 2), (2, 1), (4, 3), (3, 5)$ with dominating pair $I = \{2, 3\}$ for $k = 3$. -/
noncomputable def dominatingWitnessFeatures : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![4, 3], WithLp.toLp 2 ![3, 5]]

/-- Definitional unfolding of `dominatingWitnessFeatures`. -/
theorem dominatingWitnessFeatures_def :
    dominatingWitnessFeatures =
      ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![4, 3],
        WithLp.toLp 2 ![3, 5]] := by
  rfl

/-- Weighted graph matrix on `Fin 4` represented by `dominatingWitnessFeatures`. -/
noncomputable def dominatingWitnessWeight : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 4 ↦
      if i = j then (0 : ℝ) else
        inner ℝ (dominatingWitnessFeatures i) (dominatingWitnessFeatures j))
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm, real_inner_comm])

/-- Entry formula for `dominatingWitnessWeight`. -/
theorem dominatingWitnessWeight_def (i j : Fin 4) :
    dominatingWitnessWeight.toMatrix i j =
      if i = j then (0 : ℝ) else
        inner ℝ (dominatingWitnessFeatures i) (dominatingWitnessFeatures j) := by
  rw [dominatingWitnessWeight]; rfl

/-- Intended-domain non-vacuity witness for non-negative feature dominance on `Fin 4` with
$r = 2$ and $k = 3$. -/
theorem exists_featureDominance_witness :
    IsWeightedGraphMatrix dominatingWitnessWeight ∧
    IsFeatureRep dominatingWitnessWeight dominatingWitnessFeatures ∧
    IsNonnegFeatures dominatingWitnessFeatures ∧
    HasFeatureDominance dominatingWitnessFeatures 3 ∧
    IsFJSDPExact dominatingWitnessWeight 3 := by
  have hW : IsWeightedGraphMatrix dominatingWitnessWeight := fun i ↦ by
    change (if i = i then (0 : ℝ) else _) = 0
    simp
  have hf : IsFeatureRep dominatingWitnessWeight dominatingWitnessFeatures := fun i j hij ↦ by
    change (if i = j then (0 : ℝ) else _) = _
    simp [hij]
  have hnonneg : IsNonnegFeatures dominatingWitnessFeatures := by
    intro i p
    fin_cases i <;> fin_cases p <;> simp [dominatingWitnessFeatures]
  have hdom : HasFeatureDominance dominatingWitnessFeatures 3 := by
    refine (hasFeatureDominance_iff).mpr ⟨{2, 3}, (isFeatureDominating_iff).mpr ⟨by decide, ?_⟩⟩
    intro i hi p
    trans (∑ j ∈ ({0, 1} : Finset (Fin 4)), dominatingWitnessFeatures j p)
    · exact le_of_eq (Finset.sum_congr (by ext x; fin_cases x <;> simp) fun _ _ ↦ rfl)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      fin_cases p <;> rcases hi with rfl | rfl <;>
        simp [dominatingWitnessFeatures, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] <;>
        norm_num
  exact ⟨hW, hf, hnonneg, hdom,
    isFJSDPExact_of_featureDominance hW hf hnonneg (by decide) hdom⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_08499
