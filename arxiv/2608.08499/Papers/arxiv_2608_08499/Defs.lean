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

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Max-$k$-Cut via Node Features: Core Definitions

Core mathematical definitions and API lemmas for the Frieze--Jerrum semidefinite relaxation
of Max-$k$-Cut and node-feature representations (`arXiv:2608.08499`, Sections 2--4).

## Main declarations

- `IsWeightedGraphMatrix`: zero-diagonal predicate on a symmetric weight matrix
  $W \in \mathbb{S}^V$.
- `cutVal`, `maxKCutOpt`: objective value of a $k$-partition $c : V \to \mathrm{Fin}\ k$ and the
  optimal Max-$k$-Cut value.
- `kWayElliptope`, `fjObj`, `partitionMatrix`, `partitionMatrices`, `activePairs`, `IsFJSDPExact`:
  feasible set $\mathcal{L}_{V,k}$, Frieze--Jerrum SDP objective, $k$-partition matrices
  $\mathcal{Q}_{V,k}$, active constraint pairs $\mathcal{A}(Z)$, and SDP exactness.
- `IsFeatureRep`, `IsNonnegFeatures`, `partFeatureSum`, `totalFeatureSum`, `featureEnergy`,
  `IsPerfectFeatureBalanced`, `IsFeatureDominating`, `HasFeatureDominance`: node feature
  vectors, aggregate part feature sums, squared-norm energy $\Phi$, perfect feature balance, and
  feature dominance.

## Source correspondence

- `main.tex`, Section 2, Section 3, and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators InnerProductSpace

section WeightedGraph

/-- A symmetric matrix $W \in \mathbb{S}^V$ represents a loopless undirected weighted graph when
all diagonal entries vanish. -/
@[expose] def IsWeightedGraphMatrix {V : Type*} (W : Matrix.SymmFrobenius V) : Prop :=
  ∀ i : V, W.toMatrix i i = 0

@[simp, grind =]
theorem isWeightedGraphMatrix_iff {V : Type*} {W : Matrix.SymmFrobenius V} :
    IsWeightedGraphMatrix W ↔ ∀ i : V, W.toMatrix i i = 0 :=
  Iff.rfl

/-- The $k$-cut value $\mathrm{Cut}(c) = \frac{1}{2} \sum_{c(i) \neq c(j)} W_{ij}$ of a vertex
partition $c : V \to \mathrm{Fin}\ k$ on a symmetric weighted graph $W \in \mathbb{S}^V$. -/
noncomputable def cutVal {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) {k : ℕ}
    (c : V → Fin k) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if c i ≠ c j then W.toMatrix i j else 0

theorem cutVal_def {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) {k : ℕ}
    (c : V → Fin k) :
    cutVal W c =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, if c i ≠ c j then W.toMatrix i j else 0 := by
  rfl

/-- Optimal Max-$k$-Cut objective value
$\mathrm{OPT} = \max_{c : V \to \mathrm{Fin}\ k} \mathrm{Cut}(c)$ for $k \ge 1$. -/
@[expose] noncomputable def maxKCutOpt {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    (k : ℕ) : ℝ :=
  sSup (Set.range (fun c : V → Fin k ↦ cutVal W c))

theorem cutVal_le_maxKCutOpt {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (c : V → Fin k) : cutVal W c ≤ maxKCutOpt W k :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self c)

theorem exists_optimal_cut {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : V → Fin k, cutVal W c = maxKCutOpt W k := by
  have hne : Nonempty (V → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  exact (Set.finite_range (fun c : V → Fin k ↦ cutVal W c)).isCompact.sSup_mem
    (Set.range_nonempty _)

end WeightedGraph

section Elliptope

/-- The $k$-way elliptope $\mathcal{L}_{V,k} \subseteq \mathbb{S}^V$, consisting of positive
semidefinite symmetric matrices with unit diagonal and off-diagonal entries at least
$-1 / (k - 1)$. -/
@[expose] def kWayElliptope (V : Type*) (k : ℕ) : Set (Matrix.SymmFrobenius V) :=
  {X | (∀ i : V, X.toMatrix i i = 1) ∧
    (∀ i j : V, i ≠ j → -(1 / ((k : ℝ) - 1)) ≤ X.toMatrix i j) ∧
    X.toMatrix.PosSemidef}

theorem kWayElliptope_def (V : Type*) (k : ℕ) :
    kWayElliptope V k =
      {X | (∀ i : V, X.toMatrix i i = 1) ∧
        (∀ i j : V, i ≠ j → -(1 / ((k : ℝ) - 1)) ≤ X.toMatrix i j) ∧
        X.toMatrix.PosSemidef} := by
  rfl

@[simp, grind =]
theorem mem_kWayElliptope_iff {V : Type*} {k : ℕ} {X : Matrix.SymmFrobenius V} :
    X ∈ kWayElliptope V k ↔
      (∀ i : V, X.toMatrix i i = 1) ∧
      (∀ i j : V, i ≠ j → -(1 / ((k : ℝ) - 1)) ≤ X.toMatrix i j) ∧
      X.toMatrix.PosSemidef :=
  Iff.rfl

/-- For $k = 2$, the $2$-way elliptope on $\mathrm{Fin}\ d$ coincides with `Matrix.elliptope d`. -/
theorem mem_kWayElliptope_two_iff_mem_elliptope {d : ℕ}
    {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ kWayElliptope (Fin d) 2 ↔ X.toMatrix ∈ Matrix.elliptope d := by
  rw [mem_kWayElliptope_iff, Matrix.mem_elliptope_iff]
  constructor
  · rintro ⟨hdiag, _, hpsd⟩
    exact ⟨hpsd, fun i ↦ hdiag i⟩
  · rintro ⟨hpsd, hstd⟩
    refine ⟨fun i ↦ hstd i, fun i j hij ↦ ?_, hpsd⟩
    have hnorm : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hnorm, div_one]
    let v : Fin d → ℝ := fun t ↦ (if t = i then 1 else 0) + (if t = j then 1 else 0)
    have hq := hpsd.dotProduct_mulVec_nonneg v
    simp [v, dotProduct, Matrix.mulVec, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_ite_eq'] at hq
    have hsym : X.toMatrix j i = X.toMatrix i j := X.toMatrix_apply_comm j i
    have hii : X.toMatrix i i = 1 := hstd i
    have hjj : X.toMatrix j j = 1 := hstd j
    linarith

/-- Objective function $\frac{k-1}{2k} \sum_{i,j} W_{ij} (1 - X_{ij})$ of the Frieze--Jerrum
semidefinite relaxation for Max-$k$-Cut. -/
noncomputable def fjObj {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) (k : ℕ)
    (X : Matrix.SymmFrobenius V) : ℝ :=
  (((k : ℝ) - 1) / (2 * (k : ℝ))) *
    ∑ i : V, ∑ j : V, W.toMatrix i j * (1 - X.toMatrix i j)

theorem fjObj_def {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) (k : ℕ)
    (X : Matrix.SymmFrobenius V) :
    fjObj W k X =
      (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        ∑ i : V, ∑ j : V, W.toMatrix i j * (1 - X.toMatrix i j) := by
  rfl

/-- Expresses `fjObj W k X` in terms of the total edge weight and the Frobenius inner product
$\langle W, X \rangle$. -/
theorem fjObj_eq_const_sub_inner {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) (k : ℕ)
    (X : Matrix.SymmFrobenius V) :
    fjObj W k X =
      (((k : ℝ) - 1) / (2 * (k : ℝ))) *
        ((∑ i : V, ∑ j : V, W.toMatrix i j) - inner ℝ W X) := by
  rw [fjObj_def, Matrix.SymmFrobenius.inner_eq_sum]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The $k$-partition matrix $Z(c) \in \mathbb{S}^V$ associated with a $k$-partition
$c : V \to \mathrm{Fin}\ k$, having entries $1$ when $c(i) = c(j)$ and $-1 / (k - 1)$
otherwise. -/
noncomputable def partitionMatrix (V : Type*) (k : ℕ)
    (c : V → Fin k) : Matrix.SymmFrobenius V :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : V ↦ if c i = c j then (1 : ℝ) else -(1 / ((k : ℝ) - 1)))
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm])

@[simp, grind =]
theorem toMatrix_partitionMatrix_apply {V : Type*} (k : ℕ) (c : V → Fin k) (i j : V) :
    (partitionMatrix V k c).toMatrix i j =
      if c i = c j then (1 : ℝ) else -(1 / ((k : ℝ) - 1)) := by
  simp [partitionMatrix]

/-- On a $k$-partition matrix $Z(c)$ with $k \ge 2$, the Frieze--Jerrum SDP objective equals
`cutVal W c`. -/
theorem fjObj_partitionMatrix {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) :
    fjObj W k (partitionMatrix V k c) = cutVal W c := by
  rw [fjObj_def, cutVal_def, Finset.mul_sum, Finset.mul_sum]
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toMatrix_partitionMatrix_apply]
  by_cases hcij : c i = c j
  · simp [hcij]
  · simp only [hcij, ne_eq, not_false_eq_true, ↓reduceIte]
    field_simp [hk1, hk0]
    ring

/-- The set $\mathcal{Q}_{V,k} \subseteq \mathbb{S}^V$ of all $k$-partition matrices. -/
@[expose] noncomputable def partitionMatrices (V : Type*) (k : ℕ) : Set (Matrix.SymmFrobenius V) :=
  Set.range (partitionMatrix V k)

@[simp, grind =]
theorem mem_partitionMatrices_iff {V : Type*} {k : ℕ} {Z : Matrix.SymmFrobenius V} :
    Z ∈ partitionMatrices V k ↔ ∃ c : V → Fin k, partitionMatrix V k c = Z :=
  Iff.rfl

/-- Active constraint pairs $\mathcal{A}(Z) = \{(i, j) \mid i \neq j \wedge Z_{ij} = -1/(k-1)\}$
of a matrix $Z \in \mathbb{S}^V$ in the $k$-way elliptope. -/
noncomputable def activePairs (V : Type*) [Fintype V] (k : ℕ)
    (Z : Matrix.SymmFrobenius V) : Finset (V × V) :=
  @Finset.filter (V × V)
    (fun p : V × V ↦ p.1 ≠ p.2 ∧ Z.toMatrix p.1 p.2 = -(1 / ((k : ℝ) - 1)))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_activePairs_iff {V : Type*} [Fintype V] {k : ℕ}
    {Z : Matrix.SymmFrobenius V} {p : V × V} :
    p ∈ activePairs V k Z ↔ p.1 ≠ p.2 ∧ Z.toMatrix p.1 p.2 = -(1 / ((k : ℝ) - 1)) := by
  classical
  simp [activePairs]

/-- The Frieze--Jerrum SDP relaxation on $(W, k)$ is exact when there exists a $k$-partition
$c : V \to \mathrm{Fin}\ k$ whose cut value bounds `fjObj W k X` for all
$X \in \mathcal{L}_{V,k}$. -/
def IsFJSDPExact {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ X ∈ kWayElliptope V k, fjObj W k X ≤ cutVal W c

theorem isFJSDPExact_iff {V : Type*} [Fintype V] {W : Matrix.SymmFrobenius V} {k : ℕ} :
    IsFJSDPExact W k ↔ ∃ c : V → Fin k, ∀ X ∈ kWayElliptope V k, fjObj W k X ≤ cutVal W c :=
  Iff.rfl

/-- Symmetric unit edge basis matrix $E^{ij} = \frac{1}{2}(e_i e_j^\top + e_j e_i^\top)$ in
$\mathbb{S}^V$. -/
noncomputable def edgeBasis (V : Type*) (i j : V) : Matrix.SymmFrobenius V :=
  (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j

@[simp, grind =]
theorem inner_edgeBasis_right_of_ne {V : Type*} [Fintype V] {i j : V} (hij : i ≠ j)
    (X : Matrix.SymmFrobenius V) :
    inner ℝ (edgeBasis V i j) X = X.toMatrix i j := by
  rw [edgeBasis, real_inner_smul_left,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij]
  ring

@[simp, grind =]
theorem inner_edgeBasis_left_of_ne {V : Type*} [Fintype V] (X : Matrix.SymmFrobenius V)
    {i j : V} (hij : i ≠ j) :
    inner ℝ X (edgeBasis V i j) = X.toMatrix i j := by
  rw [real_inner_comm, inner_edgeBasis_right_of_ne hij]

/-- Symmetric diagonal matrix $\mathrm{Diag}(d) \in \mathbb{S}^V$. -/
noncomputable def diagMatrix {V : Type*} (d : V → ℝ) : Matrix.SymmFrobenius V :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : V ↦ @ite _ (i = j) (Classical.propDecidable _) (d i) 0)
    (by
      classical
      ext i j
      by_cases h : i = j <;> simp [h, eq_comm])

@[simp, grind =]
theorem toMatrix_diagMatrix_apply {V : Type*} (d : V → ℝ) (i j : V) :
    (diagMatrix d).toMatrix i j = @ite _ (i = j) (Classical.propDecidable _) (d i) 0 := by
  rw [diagMatrix]; rfl

/-- Any diagonal matrix $D \in \mathrm{DIAG}_V$ is orthogonal in Frobenius inner product to
$Y - Z$ whenever $Y, Z \in \mathcal{L}_{V,k}$. -/
theorem inner_diagMatrix_sub_eq_zero {V : Type*} [Fintype V] (d : V → ℝ) {k : ℕ}
    {Y Z : Matrix.SymmFrobenius V} (hY : Y ∈ kWayElliptope V k)
    (hZ : Z ∈ kWayElliptope V k) :
    inner ℝ (diagMatrix d) (Y - Z) = 0 := by
  classical
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hY.1 i, hZ.1 i]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

end Elliptope

section Features

/-- Symmetric Gram matrix $F^\top F \in \mathbb{S}^V$ of node feature vectors
$f : V \to \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ r)$. -/
noncomputable def featureGram {V : Type*} {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) : Matrix.SymmFrobenius V :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : V ↦ inner ℝ (f i) (f j))
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, real_inner_comm])

@[simp, grind =]
theorem toMatrix_featureGram_apply {V : Type*} {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (i j : V) :
    (featureGram f).toMatrix i j = inner ℝ (f i) (f j) := by
  rw [featureGram]; rfl

/-- Feature vectors $f : V \to \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ r)$ represent
the weighted graph matrix $W \in \mathbb{S}^V$ when $W_{ij} = \langle f_i, f_j \rangle$ for all
$i \neq j$. -/
@[expose] def IsFeatureRep {V : Type*} {r : ℕ} (W : Matrix.SymmFrobenius V)
    (f : V → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ i j : V, i ≠ j → W.toMatrix i j = inner ℝ (f i) (f j)

@[simp, grind =]
theorem isFeatureRep_iff {V : Type*} {r : ℕ} {W : Matrix.SymmFrobenius V}
    {f : V → EuclideanSpace ℝ (Fin r)} :
    IsFeatureRep W f ↔ ∀ i j : V, i ≠ j → W.toMatrix i j = inner ℝ (f i) (f j) :=
  Iff.rfl

/-- A family of feature vectors is coordinatewise non-negative ($f_i \in \mathbb{R}_+^r$). -/
@[expose] def IsNonnegFeatures {V : Type*} {r : ℕ} (f : V → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ (i : V) (p : Fin r), 0 ≤ f i p

@[simp, grind =]
theorem isNonnegFeatures_iff {V : Type*} {r : ℕ} {f : V → EuclideanSpace ℝ (Fin r)} :
    IsNonnegFeatures f ↔ ∀ (i : V) (p : Fin r), 0 ≤ f i p :=
  Iff.rfl

/-- Aggregate feature vector $s_\ell = \sum_{c(i) = \ell} f_i$ assigned to part $\ell$. -/
@[expose] def partFeatureSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k)
    (ℓ : Fin k) : EuclideanSpace ℝ (Fin r) :=
  ∑ i ∈ Finset.univ.filter (fun v ↦ c v = ℓ), f i

theorem partFeatureSum_def {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k)
    (ℓ : Fin k) :
    partFeatureSum f c ℓ = ∑ i ∈ Finset.univ.filter (fun v ↦ c v = ℓ), f i := by
  rfl

@[simp, grind =]
theorem partFeatureSum_apply {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k)
    (ℓ : Fin k) (p : Fin r) :
    partFeatureSum f c ℓ p =
      ∑ i ∈ Finset.univ.filter (fun v ↦ c v = ℓ), f i p := by
  simp [partFeatureSum]

/-- Total feature vector $t = \sum_{i \in V} f_i$. -/
def totalFeatureSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  ∑ i : V, f i

@[simp, grind =]
theorem totalFeatureSum_apply {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (p : Fin r) :
    totalFeatureSum f p = ∑ i : V, f i p := by
  simp [totalFeatureSum]

theorem sum_partFeatureSum_eq_totalFeatureSum {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k) :
    ∑ ℓ : Fin k, partFeatureSum f c ℓ = totalFeatureSum f := by
  simp only [partFeatureSum, totalFeatureSum]
  exact Finset.sum_fiberwise_of_maps_to
    (g := c) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _) f

/-- Sum-of-squared-norms potential $\Phi(c) = \sum_{\ell} \|s_\ell\|^2$ of a $k$-partition. -/
noncomputable def featureEnergy {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k) : ℝ :=
  ∑ ℓ : Fin k, ‖partFeatureSum f c ℓ‖ ^ 2

theorem featureEnergy_def {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k) :
    featureEnergy f c = ∑ ℓ : Fin k, ‖partFeatureSum f c ℓ‖ ^ 2 := by
  rfl

/-- A $k$-partition $c : V \to \mathrm{Fin}\ k$ is perfectly feature balanced when all parts have
identical aggregate feature sums. -/
@[expose] def IsPerfectFeatureBalanced {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ ℓ m : Fin k, partFeatureSum f c ℓ = partFeatureSum f c m

@[simp, grind =]
theorem isPerfectFeatureBalanced_iff {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} {k : ℕ} {c : V → Fin k} :
    IsPerfectFeatureBalanced f c ↔ ∀ ℓ m : Fin k, partFeatureSum f c ℓ = partFeatureSum f c m :=
  Iff.rfl

/-- A subset $I \subseteq V$ of cardinality $k - 1$ is feature-dominating when every $i \in I$
coordinatewise dominates $\sum_{j \notin I} f_j$. -/
@[expose] def IsFeatureDominating {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) (I : Finset V) : Prop :=
  I.card = k - 1 ∧
    ∀ i ∈ I, ∀ p : Fin r,
      (∑ j ∈ @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ,
        f j p) ≤ f i p

theorem isFeatureDominating_iff {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} {k : ℕ} {I : Finset V} :
    IsFeatureDominating f k I ↔
      I.card = k - 1 ∧
        ∀ i ∈ I, ∀ p : Fin r,
          (∑ j ∈ @Finset.filter V (fun v ↦ v ∉ I) (fun _ ↦ Classical.propDecidable _) Finset.univ,
            f j p) ≤ f i p :=
  Iff.rfl

/-- Existence of a feature-dominating set of cardinality $k - 1$. -/
@[expose] def HasFeatureDominance {V : Type*} [Fintype V] {r : ℕ}
    (f : V → EuclideanSpace ℝ (Fin r)) (k : ℕ) : Prop :=
  ∃ I : Finset V, IsFeatureDominating f k I

theorem hasFeatureDominance_iff {V : Type*} [Fintype V] {r : ℕ}
    {f : V → EuclideanSpace ℝ (Fin r)} {k : ℕ} :
    HasFeatureDominance f k ↔ ∃ I : Finset V, IsFeatureDominating f k I :=
  Iff.rfl

end Features

end Papers.arxiv_2608_08499
