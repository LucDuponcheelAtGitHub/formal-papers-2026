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
public import PaperLib.Optimization.Conic.Elliptope.NormalCone
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Matrix.Order
import PaperLib.LinearAlgebra.Matrix.Elliptope.ExtremePoints
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Max-$k$-Cut via Node Features: Elliptope Geometry and Normal-Cone Exactness

Elliptope feasibility, weak duality, extreme-point and full-dimensional normal-cone geometry of
$k$-partition matrices, and normal-cone exactness certificates for the Frieze--Jerrum
semidefinite relaxation of Max-$k$-Cut (`arXiv:2608.08499`, Section 3).

## Main declarations

- `partitionMatrix_mem_kWayElliptope`: feasibility of every $k$-partition matrix $Z(c)$ in
  $\mathcal{L}_{V,k}$ for $k \ge 2$ via a rank-one sum-of-squares decomposition.
- `cutVal_eq_fjObj_partitionMatrix`, `cutVal_le_fjObj_of_max`, `maxKCutOpt_le_fjObj_of_max`,
  `cutVal_le_fjObj_of_exact`, `isFJSDPExact_and_maxKCutOpt_eq_of_max`: weak duality and SDP
  exactness when an integral $k$-partition matrix attains the SDP optimum.
- `partitionMatrix_mem_extremePoints`, `partitionMatrix_normalCone_span_eq_top`,
  `partitionMatrix_isConvexVertex`: every $k$-partition matrix is an extreme point of
  $\mathcal{L}_{V,k}$ with full-dimensional normal cone (equivalently a geometric vertex
  `Optimization.IsConvexVertex` of $\mathcal{L}_{V,k}$).
- `mem_partitionMatrices_two_of_normalCone_span_eq_top`,
  `kWayElliptope_vertex_iff_mem_partitionMatrices_two`,
  `kWayElliptope_isConvexVertex_iff_mem_partitionMatrices_two`: for $k = 2$, the converse vertex
  characterization $\mathrm{Vert}(\mathcal{L}_{V,2}) = \mathcal{Q}_{V,2}$ (Laurent--Poljak 1995).
- `diagMatrix_sub_posSemidef_mem_normalCone`: membership of $D - M$ in the normal cone
  $\mathcal{N}(\mathcal{L}_{V,k}, Z)$ when $D$ is diagonal, $M \succeq 0$, and
  $\langle M, Z \rangle = 0$.
- `normal_cone_exactness_certificate`: normal-cone optimality and exactness certificate for the
  Frieze--Jerrum Max-$k$-Cut SDP.

## Source correspondence

- `main.tex`, Section 2 (`main.tex:126--235`) and Section 3
  (Observation 3 at `main.tex:269--271`, Theorem 4 at `main.tex:276--374`, and
  Lemma 5 at `main.tex:379--423`).

## Formalization Notes

- For Observation 3 (`main.tex:269--271`), the forward inclusion
  $\mathcal{Q}_{V,k} \subseteq \mathrm{Vert}(\mathcal{L}_{V,k})$ is proved for all $k \ge 2$
  (`partitionMatrix_mem_extremePoints`, `partitionMatrix_normalCone_span_eq_top`), and the full
  bidirectional characterization $\mathrm{Vert}(\mathcal{L}_{V,2}) = \mathcal{Q}_{V,2}$ is
  proved for $k = 2$ (`kWayElliptope_vertex_iff_mem_partitionMatrices_two`). The converse
  inclusion $\mathrm{Vert}(\mathcal{L}_{V,k}) \subseteq \mathcal{Q}_{V,k}$ fails for $k = 3$,
  as formally refuted in `ElliptopeCounterexample.lean` via a $58$-vertex rank-$8$ $E_8$
  counterexample (`exists_isConvexVertex_kWayElliptope_notMem_partitionMatrices_three`).
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators InnerProductSpace

section PartitionMatrixFeasibility

/-- Centered indicator vector
$u_\ell - \frac{1}{k}\mathbf{1} \in \mathrm{EuclideanSpace}\ \mathbb{R}\ V$ for part
$\ell : \mathrm{Fin}\ k$ under a $k$-partition $c : V \to \mathrm{Fin}\ k$. -/
noncomputable def partCenteredVec (V : Type*) (k : ℕ)
    (c : V → Fin k) (ℓ : Fin k) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i : V ↦ (if c i = ℓ then (1 : ℝ) else 0) - 1 / (k : ℝ))

@[simp, grind =]
theorem partCenteredVec_apply {V : Type*} (k : ℕ)
    (c : V → Fin k) (ℓ : Fin k) (i : V) :
    (partCenteredVec V k c ℓ).ofLp i =
      (if c i = ℓ then (1 : ℝ) else 0) - 1 / (k : ℝ) := by
  simp [partCenteredVec]

/-- Rank-one sum-of-squares decomposition
$Z(c) = \frac{k}{k-1} \sum_{\ell : \mathrm{Fin}\ k}
(u_\ell - \frac{1}{k}\mathbf{1})(u_\ell - \frac{1}{k}\mathbf{1})^\top$
for any $k$-partition $c : V \to \mathrm{Fin}\ k$ with $k \ge 2$. -/
theorem partitionMatrix_eq_smul_sum_outerSelf {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    partitionMatrix V k c =
      (((k : ℝ) / ((k : ℝ) - 1)) •
        ∑ ℓ : Fin k, Matrix.SymmFrobenius.outerSelf (partCenteredVec V k c ℓ)) := by
  classical
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by linarith
  ext i j
  rw [toMatrix_partitionMatrix_apply]
  simp only [map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, partCenteredVec_apply, smul_eq_mul]
  have hexp :
      (∑ ℓ : Fin k, ((if c i = ℓ then (1 : ℝ) else 0) - 1 / (k : ℝ)) *
        ((if c j = ℓ then (1 : ℝ) else 0) - 1 / (k : ℝ))) =
      (∑ ℓ : Fin k, (if c i = ℓ then (1 : ℝ) else 0) * (if c j = ℓ then (1 : ℝ) else 0)) -
        (1 / (k : ℝ)) * (∑ ℓ : Fin k, (if c i = ℓ then (1 : ℝ) else 0)) -
        (1 / (k : ℝ)) * (∑ ℓ : Fin k, (if c j = ℓ then (1 : ℝ) else 0)) +
        (∑ _ℓ : Fin k, (1 / (k : ℝ)) * (1 / (k : ℝ))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  rw [hexp]
  have hsum_i : (∑ ℓ : Fin k, (if c i = ℓ then (1 : ℝ) else 0)) = 1 := by
    simp
  have hsum_j : (∑ ℓ : Fin k, (if c j = ℓ then (1 : ℝ) else 0)) = 1 := by
    simp
  have hsum_c : (∑ _ℓ : Fin k, (1 / (k : ℝ)) * (1 / (k : ℝ))) = 1 / (k : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]
  rw [hsum_i, hsum_j, hsum_c]
  by_cases hcij : c i = c j
  · simp only [hcij, ↓reduceIte]
    have hsum_ij :
        (∑ ℓ : Fin k, (if c j = ℓ then (1 : ℝ) else 0) * (if c j = ℓ then (1 : ℝ) else 0)) = 1 := by
      have hterm : ∀ ℓ : Fin k,
          (if c j = ℓ then (1 : ℝ) else 0) * (if c j = ℓ then (1 : ℝ) else 0) =
            if c j = ℓ then (1 : ℝ) else 0 := by
        intro ℓ
        by_cases h : c j = ℓ <;> simp [h]
      simp [hterm]
    rw [hsum_ij]
    field_simp [hk0, hk1]
    ring
  · simp only [hcij, ↓reduceIte]
    have hsum_ij :
        (∑ ℓ : Fin k, (if c i = ℓ then (1 : ℝ) else 0) * (if c j = ℓ then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      by_cases hi : c i = ℓ
      · subst hi
        simp [Ne.symm hcij]
      · simp [hi]
    rw [hsum_ij]
    field_simp [hk0, hk1]
    ring

/-- Every $k$-partition matrix $Z(c)$ ($k \ge 2$) is positive semidefinite. -/
theorem posSemidef_toMatrix_partitionMatrix {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    (partitionMatrix V k c).toMatrix.PosSemidef := by
  let _ := Fintype.ofFinite V
  rw [partitionMatrix_eq_smul_sum_outerSelf hk c]
  simp only [map_smul, map_sum]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hscale : 0 ≤ (k : ℝ) / ((k : ℝ) - 1) := by
    apply div_nonneg <;> linarith
  refine Matrix.PosSemidef.smul ?_ hscale
  refine Finset.sum_induction _ (fun A : Matrix V V ℝ ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun ℓ _ ↦ ?_
  exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (partCenteredVec V k c ℓ)

/-- Every $k$-partition matrix $Z(c)$ ($k \ge 2$) lies in the $k$-way elliptope
$\mathcal{L}_{V,k}$. -/
theorem partitionMatrix_mem_kWayElliptope {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    partitionMatrix V k c ∈ kWayElliptope V k := by
  classical
  rw [mem_kWayElliptope_iff]
  refine ⟨fun i ↦ ?_, fun i j _ ↦ ?_, posSemidef_toMatrix_partitionMatrix hk c⟩
  · simp [toMatrix_partitionMatrix_apply]
  · rw [toMatrix_partitionMatrix_apply]
    by_cases hcij : c i = c j
    · simp only [hcij, ↓reduceIte]
      have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpos : 0 ≤ 1 / ((k : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    · simp [hcij]

/-- For $k \ge 2$, the set $\mathcal{Q}_{V,k}$ of $k$-partition matrices is contained in
$\mathcal{L}_{V,k}$. -/
theorem partitionMatrices_subset_kWayElliptope (V : Type*) [Finite V] {k : ℕ} (hk : 2 ≤ k) :
    partitionMatrices V k ⊆ kWayElliptope V k := by
  rintro _ ⟨c, rfl⟩
  exact partitionMatrix_mem_kWayElliptope hk c

/-- For $k \ge 2$, the $k$-way elliptope $\mathcal{L}_{V,k}$ is nonempty. -/
theorem kWayElliptope_nonempty (V : Type*) [Finite V] {k : ℕ} (hk : 2 ≤ k) :
    (kWayElliptope V k).Nonempty :=
  ⟨partitionMatrix V k (fun _ ↦ ⟨0, by omega⟩), partitionMatrix_mem_kWayElliptope hk _⟩

/-- The $k$-way elliptope $\mathcal{L}_{V,k}$ is convex. -/
theorem convex_kWayElliptope (V : Type*) (k : ℕ) :
    Convex ℝ (kWayElliptope V k) := by
  rw [kWayElliptope_def]
  intro X hX Y hY a b ha hb hab
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, (hX.2.2.smul ha).add (hY.2.2.smul hb)⟩
  · simp [hX.1 i, hY.1 i, hab]
  · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hXi := hX.2.1 i j hij
    have hYi := hY.2.1 i j hij
    calc -(1 / ((k : ℝ) - 1))
        = a * -(1 / ((k : ℝ) - 1)) + b * -(1 / ((k : ℝ) - 1)) := by
            rw [← add_mul, hab, one_mul]
      _ ≤ a * X.toMatrix i j + b * Y.toMatrix i j :=
            add_le_add (mul_le_mul_of_nonneg_left hXi ha) (mul_le_mul_of_nonneg_left hYi hb)

end PartitionMatrixFeasibility

section WeakDuality

/-- The cut value of a $k$-partition $c$ ($k \ge 2$) equals the Frieze--Jerrum SDP objective at
$Z(c)$. -/
theorem cutVal_eq_fjObj_partitionMatrix {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) :
    cutVal W c = fjObj W k (partitionMatrix V k c) :=
  (fjObj_partitionMatrix W hk c).symm

/-- Weak duality at any SDP maximizer: if $Z$ maximizes `fjObj W k` over $\mathcal{L}_{V,k}$
($k \ge 2$), then `cutVal W c ≤ fjObj W k Z` for every $k$-partition $c$. -/
theorem cutVal_le_fjObj_of_max {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) {Z : Matrix.SymmFrobenius V}
    (hmax : ∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k Z) (c : V → Fin k) :
    cutVal W c ≤ fjObj W k Z := by
  rw [cutVal_eq_fjObj_partitionMatrix W hk c]
  exact hmax (partitionMatrix V k c) (partitionMatrix_mem_kWayElliptope hk c)

/-- Weak duality for the optimal Max-$k$-Cut value: if $Z$ maximizes `fjObj W k` over
$\mathcal{L}_{V,k}$ ($k \ge 2$), then `maxKCutOpt W k ≤ fjObj W k Z`. -/
theorem maxKCutOpt_le_fjObj_of_max {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) {Z : Matrix.SymmFrobenius V}
    (hmax : ∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k Z) :
    maxKCutOpt W k ≤ fjObj W k Z := by
  have hne : (Set.range (fun c : V → Fin k ↦ cutVal W c)).Nonempty :=
    ⟨cutVal W (fun _ ↦ ⟨0, by omega⟩), Set.mem_range_self _⟩
  refine csSup_le hne ?_
  rintro _ ⟨c, rfl⟩
  exact cutVal_le_fjObj_of_max W hk hmax c

/-- When the Frieze--Jerrum SDP is exact ($k \ge 2$), every $k$-partition's cut value is bounded
above by the SDP value of an exact $k$-partition matrix. -/
theorem cutVal_le_fjObj_of_exact {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) (hexact : IsFJSDPExact W k) :
    ∃ c₀ : V → Fin k,
      (∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k (partitionMatrix V k c₀)) ∧
      (∀ c : V → Fin k, cutVal W c ≤ fjObj W k (partitionMatrix V k c₀)) ∧
      maxKCutOpt W k = fjObj W k (partitionMatrix V k c₀) := by
  obtain ⟨c₀, hc₀⟩ := (isFJSDPExact_iff).mp hexact
  have hmax : ∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k (partitionMatrix V k c₀) := by
    intro Y hY
    rw [fjObj_partitionMatrix W hk c₀]
    exact hc₀ Y hY
  refine ⟨c₀, hmax, fun c ↦ cutVal_le_fjObj_of_max W hk hmax c, ?_⟩
  refine le_antisymm (maxKCutOpt_le_fjObj_of_max W hk hmax) ?_
  rw [fjObj_partitionMatrix W hk c₀]
  exact cutVal_le_maxKCutOpt W c₀

/-- If an SDP maximizer $Z$ over $\mathcal{L}_{V,k}$ ($k \ge 2$) is a $k$-partition matrix
$Z = Z(c)$, then the Frieze--Jerrum SDP is exact and `maxKCutOpt W k = fjObj W k Z`. -/
theorem isFJSDPExact_and_maxKCutOpt_eq_of_max {V : Type*} [Fintype V]
    (W : Matrix.SymmFrobenius V) {k : ℕ} (hk : 2 ≤ k)
    {Z : Matrix.SymmFrobenius V} {c : V → Fin k}
    (hmax : ∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k Z)
    (hZ : Z = partitionMatrix V k c) :
    IsFJSDPExact W k ∧ maxKCutOpt W k = fjObj W k Z := by
  subst hZ
  refine ⟨(isFJSDPExact_iff).mpr ⟨c, fun Y hY ↦ ?_⟩, ?_⟩
  · exact (hmax Y hY).trans_eq (fjObj_partitionMatrix W hk c)
  · refine le_antisymm (maxKCutOpt_le_fjObj_of_max W hk hmax) ?_
    rw [fjObj_partitionMatrix W hk c]
    exact cutVal_le_maxKCutOpt W c

end WeakDuality

section NormalConeCertificate

/-- For any $Z \in \mathcal{L}_{V,k}$, diagonal vector $d : V \to \mathbb{R}$, and positive
semidefinite matrix $M \in \mathbb{S}^V$ complementary to $Z$ ($\langle M, Z \rangle = 0$), the
matrix $\mathrm{Diag}(d) - M$ belongs to the normal cone $\mathcal{N}(\mathcal{L}_{V,k}, Z)$. -/
theorem diagMatrix_sub_posSemidef_mem_normalCone {V : Type*} [Fintype V] {k : ℕ}
    {Z : Matrix.SymmFrobenius V} (hZ : Z ∈ kWayElliptope V k)
    (d : V → ℝ) {M : Matrix.SymmFrobenius V}
    (hM : M.toMatrix.PosSemidef) (hMZ : inner ℝ M Z = 0) :
    diagMatrix d - M ∈ Optimization.normalCone (kWayElliptope V k) Z := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hZ, fun Y hY ↦ ?_⟩
  calc inner ℝ (diagMatrix d - M) (Y - Z)
      = inner ℝ (diagMatrix d) (Y - Z) - inner ℝ M (Y - Z) := inner_sub_left _ _ _
    _ = 0 - (inner ℝ M Y - inner ℝ M Z) := by
        rw [inner_diagMatrix_sub_eq_zero d hY hZ, inner_sub_right]
    _ = -(inner ℝ M Y) := by rw [hMZ]; ring
    _ ≤ 0 := by
        rw [neg_nonpos, Matrix.SymmFrobenius.inner_eq_trace_mul]
        exact hM.trace_mul_nonneg hY.2.2

/-- For any $Z \in \mathcal{L}_{V,k}$ and any active pair $p \in \mathcal{A}(Z)$, the negated
edge basis matrix $-E^{p_1 p_2}$ belongs to $\mathcal{N}(\mathcal{L}_{V,k}, Z)$. -/
theorem neg_edgeBasis_mem_normalCone_of_mem_activePairs {V : Type*} [Fintype V] {k : ℕ}
    {Z : Matrix.SymmFrobenius V} (hZ : Z ∈ kWayElliptope V k)
    {p : V × V} (hp : p ∈ activePairs V k Z) :
    -edgeBasis V p.1 p.2 ∈ Optimization.normalCone (kWayElliptope V k) Z := by
  rw [mem_activePairs_iff] at hp
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hZ, fun Y hY ↦ ?_⟩
  rw [inner_neg_left, inner_edgeBasis_right_of_ne hp.1]
  simp only [map_sub, Matrix.sub_apply]
  have hYij : -(1 / ((k : ℝ) - 1)) ≤ Y.toMatrix p.1 p.2 := hY.2.1 p.1 p.2 hp.1
  linarith [hp.2]

/-- If $-W \in \mathcal{N}(\mathcal{L}_{V,k}, Z)$ for $Z \in \mathcal{L}_{V,k}$ and $k \ge 2$, then
$Z$ maximizes `fjObj W k` over $\mathcal{L}_{V,k}$. -/
theorem fjObj_le_of_neg_mem_normalCone {V : Type*} [Fintype V] (W : Matrix.SymmFrobenius V)
    {k : ℕ} (hk : 2 ≤ k) {Z : Matrix.SymmFrobenius V}
    (hnorm : -W ∈ Optimization.normalCone (kWayElliptope V k) Z)
    {Y : Matrix.SymmFrobenius V} (hY : Y ∈ kWayElliptope V k) :
    fjObj W k Y ≤ fjObj W k Z := by
  rw [Optimization.mem_normalCone_iff] at hnorm
  have hinner : inner ℝ (-W) (Y - Z) ≤ 0 := hnorm.2 Y hY
  rw [inner_neg_left, inner_sub_right] at hinner
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcoeff : 0 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    apply div_nonneg <;> linarith
  rw [fjObj_eq_const_sub_inner, fjObj_eq_const_sub_inner]
  exact mul_le_mul_of_nonneg_left (by linarith) hcoeff

/-- Normal-cone exactness certificate: if $-W$ decomposes at $Z = Z(c)$ ($k \ge 2$) as
$\mathrm{Diag}(d) - M - \sum_{(i,j) \in \mathcal{A}(Z)} \lambda_{ij} E^{ij}$ with $M \succeq 0$,
$\langle M, Z \rangle = 0$, and $\lambda_{ij} \ge 0$ on $\mathcal{A}(Z)$, then
$-W \in \mathcal{N}(\mathcal{L}_{V,k}, Z)$, $Z$ maximizes `fjObj W k` over $\mathcal{L}_{V,k}$,
and the Frieze--Jerrum SDP is exact. -/
theorem normal_cone_exactness_certificate {V : Type*} [Fintype V]
    {W : Matrix.SymmFrobenius V} (hW : IsWeightedGraphMatrix W)
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k)
    (d : V → ℝ) {M : Matrix.SymmFrobenius V}
    (hM : M.toMatrix.PosSemidef) (hMZ : inner ℝ M (partitionMatrix V k c) = 0)
    (lam : V × V → ℝ)
    (hlam : ∀ p ∈ activePairs V k (partitionMatrix V k c), 0 ≤ lam p)
    (hcert : -W = diagMatrix d - M -
      ∑ p ∈ activePairs V k (partitionMatrix V k c), lam p • edgeBasis V p.1 p.2) :
    -W ∈ Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c) ∧
      (∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k (partitionMatrix V k c)) ∧
      IsFJSDPExact W k := by
  have _ := hW
  set Z := partitionMatrix V k c
  have hZ : Z ∈ kWayElliptope V k := partitionMatrix_mem_kWayElliptope hk c
  have hDM : diagMatrix d - M ∈ Optimization.normalCone (kWayElliptope V k) Z :=
    diagMatrix_sub_posSemidef_mem_normalCone hZ d hM hMZ
  have hsum :
      (∑ p ∈ activePairs V k Z, lam p • (-edgeBasis V p.1 p.2)) ∈
        Optimization.normalCone (kWayElliptope V k) Z := by
    refine Finset.sum_induction _ (fun X ↦ X ∈ Optimization.normalCone (kWayElliptope V k) Z)
      (fun _ _ h1 h2 ↦ Optimization.add_mem_normalCone h1 h2)
      (Optimization.zero_mem_normalCone hZ) fun p hp ↦ ?_
    exact Optimization.smul_mem_normalCone (hlam p hp)
      (neg_edgeBasis_mem_normalCone_of_mem_activePairs hZ hp)
  have hnegW : -W ∈ Optimization.normalCone (kWayElliptope V k) Z := by
    have hadd := Optimization.add_mem_normalCone hDM hsum
    have heq :
        (diagMatrix d - M) + ∑ p ∈ activePairs V k Z, lam p • (-edgeBasis V p.1 p.2) = -W := by
      rw [hcert, sub_eq_add_neg (diagMatrix d - M), ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_neg]
    rwa [heq] at hadd
  have hmax : ∀ Y ∈ kWayElliptope V k, fjObj W k Y ≤ fjObj W k Z :=
    fun _ hY ↦ fjObj_le_of_neg_mem_normalCone W hk hnegW hY
  exact ⟨hnegW, hmax, (isFJSDPExact_and_maxKCutOpt_eq_of_max W hk hmax rfl).1⟩

end NormalConeCertificate

section ElliptopeVertices

/-- Every entry of a matrix $Y \in \mathcal{L}_{V,k}$ is at most $1$. -/
theorem toMatrix_apply_le_one_of_mem_kWayElliptope {V : Type*} [Finite V] {k : ℕ}
    {Y : Matrix.SymmFrobenius V} (hY : Y ∈ kWayElliptope V k) (i j : V) :
    Y.toMatrix i j ≤ 1 := by
  classical
  let _ := Fintype.ofFinite V
  have hq := hY.2.2.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
    hY.1 i, hY.1 j, Y.toMatrix_apply_comm j i] at hq
  linarith

/-- Every $k$-partition matrix $Z(c)$ ($k \ge 2$) is an extreme point of $\mathcal{L}_{V,k}$. -/
theorem partitionMatrix_mem_extremePoints {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    partitionMatrix V k c ∈ (kWayElliptope V k).extremePoints ℝ := by
  classical
  rw [mem_extremePoints]
  refine ⟨partitionMatrix_mem_kWayElliptope hk c, fun Y₁ hY₁ Y₂ hY₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hentry : ∀ i j : V,
      Y₁.toMatrix i j = (partitionMatrix V k c).toMatrix i j ∧
        Y₂.toMatrix i j = (partitionMatrix V k c).toMatrix i j := by
    intro i j
    have hcomb_ij :
        a * Y₁.toMatrix i j + b * Y₂.toMatrix i j = (partitionMatrix V k c).toMatrix i j := by
      have h := congrFun₂ (congrArg Matrix.SymmFrobenius.toMatrix hcomb) i j
      simpa using h
    rw [toMatrix_partitionMatrix_apply] at hcomb_ij ⊢
    by_cases hcij : c i = c j
    · simp only [hcij, ↓reduceIte] at hcomb_ij ⊢
      have h1 : Y₁.toMatrix i j ≤ 1 := toMatrix_apply_le_one_of_mem_kWayElliptope hY₁ i j
      have h2 : Y₂.toMatrix i j ≤ 1 := toMatrix_apply_le_one_of_mem_kWayElliptope hY₂ i j
      have ha_nonneg : 0 ≤ a * (1 - Y₁.toMatrix i j) := mul_nonneg ha.le (sub_nonneg.mpr h1)
      have hb_nonneg : 0 ≤ b * (1 - Y₂.toMatrix i j) := mul_nonneg hb.le (sub_nonneg.mpr h2)
      have hsum0 : a * (1 - Y₁.toMatrix i j) + b * (1 - Y₂.toMatrix i j) = 0 := by
        linear_combination hab - hcomb_ij
      have ha_eq : a * (1 - Y₁.toMatrix i j) = 0 := by linarith
      have hb_eq : b * (1 - Y₂.toMatrix i j) = 0 := by linarith
      have h1' : 1 - Y₁.toMatrix i j = 0 := (mul_eq_zero.mp ha_eq).resolve_left ha.ne'
      have h2' : 1 - Y₂.toMatrix i j = 0 := (mul_eq_zero.mp hb_eq).resolve_left hb.ne'
      exact ⟨by linarith, by linarith⟩
    · simp only [hcij, ↓reduceIte] at hcomb_ij ⊢
      have hij : i ≠ j := fun h ↦ hcij (congrArg c h)
      set m : ℝ := -(1 / ((k : ℝ) - 1))
      have h1 : m ≤ Y₁.toMatrix i j := hY₁.2.1 i j hij
      have h2 : m ≤ Y₂.toMatrix i j := hY₂.2.1 i j hij
      have ha_nonneg : 0 ≤ a * (Y₁.toMatrix i j - m) := mul_nonneg ha.le (sub_nonneg.mpr h1)
      have hb_nonneg : 0 ≤ b * (Y₂.toMatrix i j - m) := mul_nonneg hb.le (sub_nonneg.mpr h2)
      have hsum0 : a * (Y₁.toMatrix i j - m) + b * (Y₂.toMatrix i j - m) = 0 := by
        linear_combination hcomb_ij - m * hab
      have ha_eq : a * (Y₁.toMatrix i j - m) = 0 := by linarith
      have hb_eq : b * (Y₂.toMatrix i j - m) = 0 := by linarith
      have h1' : Y₁.toMatrix i j - m = 0 := (mul_eq_zero.mp ha_eq).resolve_left ha.ne'
      have h2' : Y₂.toMatrix i j - m = 0 := (mul_eq_zero.mp hb_eq).resolve_left hb.ne'
      exact ⟨by linarith, by linarith⟩
  exact ⟨Matrix.SymmFrobenius.ext fun i j ↦ (hentry i j).1,
    Matrix.SymmFrobenius.ext fun i j ↦ (hentry i j).2⟩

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

/-- Rank-one outer product $(e_i - e_j)(e_i - e_j)^\top$ for $i \neq j$ expressed as
$\mathrm{Diag}(\delta_i + \delta_j) - 2 E^{ij}$. -/
private lemma outerSelf_basisSub_eq_diagMatrix_sub_two_smul_edgeBasis {V : Type*}
    [Finite V] [DecidableEq V] {i j : V} (hij : i ≠ j) :
    let v : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    Matrix.SymmFrobenius.outerSelf v =
      diagMatrix (fun t : V ↦ (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0)) -
      (2 : ℝ) • edgeBasis V i j := by
  dsimp only
  ext p q
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Pi.sub_apply, Pi.single_apply,
    map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, toMatrix_diagMatrix_apply,
    toMatrix_edgeBasis_apply_of_ne hij, smul_eq_mul]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j <;>
    by_cases hpq : p = q <;>
    simp_all [hij.symm]

/-- When $c(i) = c(j)$, the outer product $(e_i - e_j)(e_i - e_j)^\top$ is Frobenius-orthogonal
to $Z(c)$. -/
private lemma inner_outerSelf_basisSub_partitionMatrix_eq_zero {V : Type*}
    [Fintype V] [DecidableEq V] (k : ℕ) (c : V → Fin k) {i j : V} (hcij : c i = c j) :
    let v : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    inner ℝ (Matrix.SymmFrobenius.outerSelf v) (partitionMatrix V k c) = 0 := by
  dsimp only
  rw [Matrix.SymmFrobenius.inner_outerSelf_left]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single_one,
    single_dotProduct, one_mul, Matrix.col_apply, toMatrix_partitionMatrix_apply, hcij, eq_comm]
  ring

private lemma mem_span_of_eq_smul {V : Type*}
    {S : Set (Matrix.SymmFrobenius V)} {A X : Matrix.SymmFrobenius V} (r : ℝ)
    (hA : A ∈ S) (hX : r • A = X) :
    X ∈ Submodule.span ℝ S := by
  subst hX
  exact Submodule.smul_mem _ r (Submodule.subset_span hA)

private lemma mem_span_of_eq_smul_add {V : Type*}
    {S : Set (Matrix.SymmFrobenius V)} {A B X : Matrix.SymmFrobenius V} (r : ℝ)
    (hA : A ∈ S) (hB : B ∈ S) (hX : r • (A + B) = X) :
    X ∈ Submodule.span ℝ S := by
  subst hX
  exact Submodule.smul_mem _ r
    (Submodule.add_mem _ (Submodule.subset_span hA) (Submodule.subset_span hB))

private lemma edgeBasis_mem_span_normalCone_of_ne_partition {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) {i j : V} (hij : i ≠ j) (hcij : c i ≠ c j) :
    edgeBasis V i j ∈
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c)) := by
  have hZ : partitionMatrix V k c ∈ kWayElliptope V k := partitionMatrix_mem_kWayElliptope hk c
  have hp : (i, j) ∈ activePairs V k (partitionMatrix V k c) := by
    rw [mem_activePairs_iff]
    refine ⟨hij, ?_⟩
    simp only [toMatrix_partitionMatrix_apply, hcij, ↓reduceIte]
  have hnegE := neg_edgeBasis_mem_normalCone_of_mem_activePairs hZ hp
  have hrel : (-1 : ℝ) • (-edgeBasis V i j) = edgeBasis V i j := by
    ext p q
    simp only [map_smul, map_neg, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  exact mem_span_of_eq_smul (-1 : ℝ) hnegE hrel

/-- For $k \ge 2$, every off-diagonal edge basis matrix $E^{ij}$ ($i \neq j$) lies in the linear
span of the normal cone $\mathcal{N}(\mathcal{L}_{V,k}, Z(c))$. -/
theorem edgeBasis_mem_span_normalCone_partitionMatrix {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) {i j : V} (hij : i ≠ j) :
    edgeBasis V i j ∈
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c)) := by
  let _ := Classical.decEq V
  have hZ : partitionMatrix V k c ∈ kWayElliptope V k := partitionMatrix_mem_kWayElliptope hk c
  by_cases hcij : c i = c j
  · obtain ⟨M, d, hM_eq, hnegM, hdiag⟩ :
        ∃ (M : Matrix.SymmFrobenius V) (d : V → ℝ),
          M = diagMatrix d - (2 : ℝ) • edgeBasis V i j ∧
          -M ∈ Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c) ∧
          diagMatrix d ∈ Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c) := by
      refine ⟨Matrix.SymmFrobenius.outerSelf
          (WithLp.toLp 2 (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))),
        fun t ↦ (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0),
        outerSelf_basisSub_eq_diagMatrix_sub_two_smul_edgeBasis hij, ?_, ?_⟩
      · have h0 := diagMatrix_sub_posSemidef_mem_normalCone hZ (fun _ ↦ 0)
          (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _)
          (inner_outerSelf_basisSub_partitionMatrix_eq_zero k c hcij)
        have hnegM_eq :
            diagMatrix (fun _ : V ↦ (0 : ℝ)) -
              Matrix.SymmFrobenius.outerSelf
                (WithLp.toLp 2 (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
            -Matrix.SymmFrobenius.outerSelf
              (WithLp.toLp 2 (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) := by
          ext p q; simp
        exact hnegM_eq ▸ h0
      · have h0 := diagMatrix_sub_posSemidef_mem_normalCone hZ
          (fun t ↦ (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0))
          Matrix.PosSemidef.zero (inner_zero_left _)
        have hdiag_eq :
            diagMatrix (fun t ↦
              (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0)) - 0 =
            diagMatrix (fun t ↦
              (if t = i then (1 : ℝ) else 0) + (if t = j then (1 : ℝ) else 0)) := by
          ext p q; simp
        exact hdiag_eq ▸ h0
    have hrel : (1 / 2 : ℝ) • (diagMatrix d + -M) = edgeBasis V i j := by
      have hent := congrArg Matrix.SymmFrobenius.toMatrix hM_eq
      ext p q
      have hpq := congrFun₂ hent p q
      simp only [map_smul, map_add, map_neg, map_sub, Matrix.smul_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul] at hpq ⊢
      linarith
    exact mem_span_of_eq_smul_add (1 / 2 : ℝ) hdiag hnegM hrel
  · exact edgeBasis_mem_span_normalCone_of_ne_partition hk c hij hcij

/-- Every symmetric matrix $A \in \mathbb{S}^V$ decomposes into its diagonal part plus a linear
combination of off-diagonal edge basis matrices $E^{ij}$ ($i \neq j$). -/
private lemma symmFrobenius_eq_diagMatrix_add_sum_edgeBasis {V : Type*}
    [Fintype V] [DecidableEq V] (A : Matrix.SymmFrobenius V) :
    A = diagMatrix (fun i : V ↦ A.toMatrix i i) +
      ∑ i : V, ∑ j : V,
        if i ≠ j then A.toMatrix i j • edgeBasis V i j else 0 := by
  ext p q
  simp only [map_add, map_sum, Matrix.add_apply, Matrix.sum_apply,
    toMatrix_diagMatrix_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    symm
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, map_smul, Matrix.smul_apply,
        toMatrix_edgeBasis_apply_of_ne hij, smul_eq_mul]
      have hfalse : ¬ ((p = i ∧ p = j) ∨ (p = j ∧ p = i)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hij rfl
      simp [hfalse]
  · simp only [hpq, ↓reduceIte, zero_add]
    have hterm : ∀ i j : V,
        (if i ≠ j then A.toMatrix i j • edgeBasis V i j else 0).toMatrix p q =
          (if i = p ∧ j = q then (1 / 2 : ℝ) * A.toMatrix p q else 0) +
          (if i = q ∧ j = p then (1 / 2 : ℝ) * A.toMatrix p q else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ (i = p ∧ i = q) := fun ⟨h1, h2⟩ ↦ hpq (h1.symm.trans h2)
        have h2 : ¬ (i = q ∧ i = p) := fun ⟨h1, h2⟩ ↦ hpq (h2.symm.trans h1)
        simp [h1, h2]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, map_smul, Matrix.smul_apply,
          toMatrix_edgeBasis_apply_of_ne hij, smul_eq_mul]
        by_cases h1 : i = p ∧ j = q
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hpq]
          ring
        · by_cases h2 : i = q ∧ j = p
          · rcases h2 with ⟨rfl, rfl⟩
            have hsym : A.toMatrix j i = A.toMatrix i j := A.toMatrix_apply_comm j i
            simp [hpq, hsym]
            ring
          · have h1' : ¬ (p = i ∧ q = j) := fun ⟨a, b⟩ ↦ h1 ⟨a.symm, b.symm⟩
            have h2' : ¬ (p = j ∧ q = i) := fun ⟨a, b⟩ ↦ h2 ⟨b.symm, a.symm⟩
            simp [h1, h2, h1', h2']
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 :
        (∑ i : V, ∑ j : V, if i = p ∧ j = q then (1 / 2 : ℝ) * A.toMatrix p q else 0) =
          (1 / 2 : ℝ) * A.toMatrix p q := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hip
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hip]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    have hs2 :
        (∑ i : V, ∑ j : V, if i = q ∧ j = p then (1 / 2 : ℝ) * A.toMatrix p q else 0) =
          (1 / 2 : ℝ) * A.toMatrix p q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hiq]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    rw [hs1, hs2]
    ring

/-- Every $k$-partition matrix $Z(c)$ ($k \ge 2$) has full-dimensional normal cone in
$\mathbb{S}^V$ (its linear span is $\top$), so every $k$-partition matrix is a vertex of
$\mathcal{L}_{V,k}$. -/
theorem partitionMatrix_normalCone_span_eq_top {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k) :
    Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c)) = ⊤ := by
  let _ := Classical.decEq V
  rw [eq_top_iff]
  intro A _
  have hZ : partitionMatrix V k c ∈ kWayElliptope V k := partitionMatrix_mem_kWayElliptope hk c
  have hmem :
      diagMatrix (fun i : V ↦ A.toMatrix i i) +
        ∑ i : V, ∑ j : V,
          (if i ≠ j then A.toMatrix i j • edgeBasis V i j else 0) ∈
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c)) := by
    refine Submodule.add_mem _ ?_ ?_
    · have hdiag : diagMatrix (fun i : V ↦ A.toMatrix i i) ∈
          Optimization.normalCone (kWayElliptope V k) (partitionMatrix V k c) := by
        have h0 := diagMatrix_sub_posSemidef_mem_normalCone hZ (fun i : V ↦ A.toMatrix i i)
          Matrix.PosSemidef.zero (inner_zero_left _)
        have hdiag_eq :
            diagMatrix (fun i : V ↦ A.toMatrix i i) - 0 =
              diagMatrix (fun i : V ↦ A.toMatrix i i) := by
          ext p q; simp
        exact hdiag_eq ▸ h0
      exact Submodule.subset_span hdiag
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hij : i ≠ j
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact Submodule.smul_mem _ _ (edgeBasis_mem_span_normalCone_partitionMatrix hk c hij)
      · simp [hij]
  exact (symmFrobenius_eq_diagMatrix_add_sum_edgeBasis A).symm ▸ hmem

private noncomputable def symmFrobeniusUpperTriEquiv (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) ≃ₗ[ℝ] (Matrix.UpperTriIdx d → ℝ) where
  toFun X := Matrix.upperTriFromMatrix d X.toMatrix
  map_add' _ _ := by ext p; simp
  map_smul' _ _ := by ext p; simp
  invFun v := Matrix.SymmFrobenius.ofIsSymm (Matrix.symmFromUpperTri d v)
    (Matrix.isSymm_symmFromUpperTri v)
  left_inv X := Matrix.SymmFrobenius.toMatrix_injective (by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.symmFromUpperTri_upperTriFromMatrix X.isSymm_toMatrix])
  right_inv v := by
    ext p
    change Matrix.upperTriFromMatrix d
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.symmFromUpperTri d v)
        (Matrix.isSymm_symmFromUpperTri v)).toMatrix p = v p
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.upperTriFromMatrix_symmFromUpperTri]

private lemma finrank_symmFrobenius (d : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin d)) = d * (d + 1) / 2 := by
  rw [(symmFrobeniusUpperTriEquiv d).finrank_eq, Module.finrank_pi, Matrix.card_upperTriIdx]

private noncomputable def symmOuter {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.SymmFrobenius (Fin d) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ u.ofLp i * v.ofLp j + v.ofLp i * u.ofLp j)
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      ring)

private lemma toMatrix_symmOuter_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    (symmOuter u v).toMatrix i j = u.ofLp i * v.ofLp j + v.ofLp i * u.ofLp j := rfl

private lemma symmOuter_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    symmOuter u v = symmOuter v u := by
  ext i j
  simp only [toMatrix_symmOuter_apply]
  ring

private lemma outerSelf_sum_eq_sum_symmOuter {d m : ℕ} (w : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin m → ℝ) :
    Matrix.SymmFrobenius.outerSelf (∑ a : Fin m, c a • w a) =
      ∑ a : Fin m, ∑ b : Fin m, ((1 / 2 : ℝ) * (c a * c b)) • symmOuter (w a) (w b) := by
  ext i j
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, toMatrix_symmOuter_apply]
  have hswap :
      (∑ a : Fin m, ∑ b : Fin m, c a * c b * ((w b).ofLp i * (w a).ofLp j)) =
        ∑ a : Fin m, ∑ b : Fin m, c a * c b * ((w a).ofLp i * (w b).ofLp j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hhalf :
      (∑ a : Fin m, ∑ b : Fin m,
        (1 / 2 : ℝ) * (c a * c b) *
          ((w a).ofLp i * (w b).ofLp j + (w b).ofLp i * (w a).ofLp j)) =
      (1 / 2 : ℝ) * (∑ a : Fin m, ∑ b : Fin m, c a * c b * ((w a).ofLp i * (w b).ofLp j)) +
      (1 / 2 : ℝ) * (∑ a : Fin m, ∑ b : Fin m, c a * c b * ((w b).ofLp i * (w a).ofLp j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hhalf, hswap, Finset.sum_mul]
  have hprod :
      (∑ a : Fin m, c a * (w a).ofLp i * ∑ b : Fin m, c b * (w b).ofLp j) =
        ∑ a : Fin m, ∑ b : Fin m, c a * c b * ((w a).ofLp i * (w b).ofLp j) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hprod]
  ring

private lemma diagMatrix_mem_diagBasisSpan {d : ℕ} (g : Fin d → ℝ) :
    diagMatrix g ∈
      Submodule.span ℝ (Set.range fun i : Fin d ↦ diagMatrix (Pi.single i (1 : ℝ))) := by
  classical
  have hdecomp : diagMatrix g = ∑ i : Fin d, g i • diagMatrix (Pi.single i (1 : ℝ)) := by
    ext p q
    simp only [toMatrix_diagMatrix_apply, map_sum, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      symm
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hip
        simp [hip.symm]
      · intro hp
        exact False.elim (hp (Finset.mem_univ p))
    · simp [hpq]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private noncomputable def finKerSubmodule {d : ℕ} (Z : Matrix.SymmFrobenius (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {w | Matrix.mulVec Z.toMatrix w.ofLp = 0}
  add_mem' {u v} hu hv := by
    change Matrix.mulVec Z.toMatrix (u + v).ofLp = 0
    rw [WithLp.ofLp_add, Matrix.mulVec_add, hu, hv, add_zero]
  zero_mem' := by
    change Matrix.mulVec Z.toMatrix (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0
    simp
  smul_mem' c {u} hu := by
    change Matrix.mulVec Z.toMatrix (c • u).ofLp = 0
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hu, smul_zero]

private lemma rank_add_finrank_finKerSubmodule {d : ℕ} (Z : Matrix.SymmFrobenius (Fin d)) :
    Z.toMatrix.rank + Module.finrank ℝ (finKerSubmodule Z) = d := by
  let e : finKerSubmodule Z ≃ₗ[ℝ] LinearMap.ker Z.toMatrix.mulVecLin :=
    { toFun := fun w ↦ ⟨w.1.ofLp, w.2⟩
      invFun := fun v ↦ ⟨WithLp.toLp 2 v.1, v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext i; rfl
      right_inv := fun v ↦ by ext i; rfl }
  have hkr : Module.finrank ℝ (finKerSubmodule Z) =
      Module.finrank ℝ (LinearMap.ker Z.toMatrix.mulVecLin) := e.finrank_eq
  have hrk : Z.toMatrix.rank = Module.finrank ℝ (LinearMap.range Z.toMatrix.mulVecLin) := by
    rw [Matrix.rank]
  have hrnk := LinearMap.finrank_range_add_finrank_ker Z.toMatrix.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrnk
  omega

private lemma rank_le_one_of_normalCone_span_eq_top_two_fin {d : ℕ}
    {Z : Matrix.SymmFrobenius (Fin d)} (hZ : Z ∈ kWayElliptope (Fin d) 2)
    (hspan : Submodule.span ℝ (Optimization.normalCone (kWayElliptope (Fin d) 2) Z) = ⊤) :
    Z.toMatrix.rank ≤ 1 := by
  classical
  let K := finKerSubmodule Z
  let m := Module.finrank ℝ K
  let B := Module.finBasis ℝ K
  let diagSpan : Submodule ℝ (Matrix.SymmFrobenius (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin d ↦ diagMatrix (Pi.single i (1 : ℝ)))
  let kerSpan : Submodule ℝ (Matrix.SymmFrobenius (Fin d)) :=
    Submodule.span ℝ
      (Set.range fun p : Matrix.UpperTriIdx m ↦ symmOuter (B p.1.1 : EuclideanSpace ℝ (Fin d))
        (B p.1.2 : EuclideanSpace ℝ (Fin d)))
  have hZ_psd : Z.toMatrix.PosSemidef := hZ.2.2
  have hsub : Optimization.normalCone (kWayElliptope (Fin d) 2) Z ⊆
      ((diagSpan ⊔ kerSpan : Submodule ℝ (Matrix.SymmFrobenius (Fin d))) :
        Set (Matrix.SymmFrobenius (Fin d))) := by
    intro Y hY
    have hk2 : kWayElliptope (Fin d) 2 = Matrix.SymmFrobenius.elliptope d := by
      ext X; exact mem_kWayElliptope_two_iff_mem_elliptope
    have hY' : Y ∈ VariationalAnalysis.convexNormalCone (Matrix.SymmFrobenius.elliptope d) Z := by
      rw [← hk2]
      exact hY
    obtain ⟨_, g, M, hM_psd, hZM, hYmat⟩ :=
      Matrix.SymmFrobenius.mem_convexNormalCone_elliptope_iff.mp hY'
    obtain ⟨p, w, hw, rfl⟩ :=
      (Matrix.SymmFrobenius.posSemidef_and_inner_eq_zero_iff_exists_outerSelf_ker hZ_psd).mp
        ⟨hM_psd, hZM⟩
    have hY_eq : Y = diagMatrix g - ∑ j : Fin p, Matrix.SymmFrobenius.outerSelf (w j) := by
      ext i j
      have hij := congrFun₂ hYmat i j
      simp only [hij, map_sub, Matrix.sub_apply]
      rw [toMatrix_diagMatrix_apply, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h]
    rw [SetLike.mem_coe, hY_eq]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (diagMatrix_mem_diagBasisSpan g)) ?_
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ ↦ ?_)
    let wj : K := ⟨w j, hw j⟩
    have hwj : w j = ∑ a : Fin m, B.repr wj a • (B a : EuclideanSpace ℝ (Fin d)) := by
      calc w j = K.subtype wj := rfl
        _ = K.subtype (∑ a : Fin m, B.repr wj a • B a) := by rw [B.sum_repr wj]
        _ = ∑ a : Fin m, B.repr wj a • (B a : EuclideanSpace ℝ (Fin d)) := by
          simp only [map_sum, map_smul]; rfl
    rw [hwj, outerSelf_sum_eq_sum_symmOuter]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ ?_
    by_cases hab : a ≤ b
    · exact Submodule.subset_span ⟨⟨(a, b), hab⟩, rfl⟩
    · rw [symmOuter_comm]
      exact Submodule.subset_span ⟨⟨(b, a), (not_le.mp hab).le⟩, rfl⟩
  have hsup_top : diagSpan ⊔ kerSpan = ⊤ := by
    rw [eq_top_iff, ← hspan]
    exact Submodule.span_le.mpr hsub
  have hfin_eq : Module.finrank ℝ (Matrix.SymmFrobenius (Fin d)) ≤
      Module.finrank ℝ diagSpan + Module.finrank ℝ kerSpan := by
    have h1 : Module.finrank ℝ (Matrix.SymmFrobenius (Fin d)) =
        Module.finrank ℝ ↥(diagSpan ⊔ kerSpan) := by
      rw [hsup_top]
      exact (finrank_top (R := ℝ) (M := Matrix.SymmFrobenius (Fin d))).symm
    rw [h1]
    linarith [Submodule.finrank_sup_add_finrank_inf_eq diagSpan kerSpan]
  have hdiag_le : Module.finrank ℝ diagSpan ≤ d := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hker_le : Module.finrank ℝ kerSpan ≤ m * (m + 1) / 2 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp [Matrix.card_upperTriIdx])
  rw [finrank_symmFrobenius d] at hfin_eq
  have hd_even : 2 * (d * (d + 1) / 2) = d * (d + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have hm_even : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have hquad : d * (d + 1) ≤ 2 * d + m * (m + 1) := by omega
  have hrk : Z.toMatrix.rank + m = d := rank_add_finrank_finKerSubmodule Z
  by_contra hgt
  have hr2 : 2 ≤ Z.toMatrix.rank := by omega
  have hd2 : 2 ≤ d := by omega
  have hm_le : m ≤ d - 2 := by omega
  have hmul_le : m * (m + 1) ≤ (d - 2) * (d - 1) :=
    Nat.mul_le_mul hm_le (by omega)
  have hsub2 : d - 2 + 2 = d := Nat.sub_add_cancel hd2
  have hsub1 : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
  nlinarith

private lemma mem_partitionMatrices_two_of_rank_le_one_fin {d : ℕ}
    {Z : Matrix.SymmFrobenius (Fin d)} (hZ : Z ∈ kWayElliptope (Fin d) 2)
    (hrank : Z.toMatrix.rank ≤ 1) :
    Z ∈ partitionMatrices (Fin d) 2 := by
  obtain ⟨Fmat, hFmat⟩ :=
    hZ.2.2.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin 1) hrank
  let v : Fin d → ℝ := fun i ↦ Fmat 0 i
  have hv_sq : ∀ i : Fin d, v i * v i = 1 := fun i ↦ by
    have hii := congrFun₂ hFmat i i
    rw [hZ.1 i, Matrix.mul_apply] at hii
    simpa [v, Matrix.conjTranspose_apply] using hii.symm
  have hv_pm : ∀ i : Fin d, v i = 1 ∨ v i = -1 := fun i ↦ by
    have h : (v i - 1) * (v i + 1) = 0 := by linarith [hv_sq i]
    rcases mul_eq_zero.mp h with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let c : Fin d → Fin 2 := fun i ↦ if v i = 1 then 0 else 1
  refine ⟨c, ?_⟩
  ext i j
  have hij := congrFun₂ hFmat i j
  rw [Matrix.mul_apply] at hij
  simp only [Fin.sum_univ_one, Matrix.conjTranspose_apply, star_trivial] at hij
  rw [toMatrix_partitionMatrix_apply, hij]
  rcases hv_pm i with hi | hi <;> rcases hv_pm j with hj | hj <;>
    simp [c, v, hi, hj] <;> norm_num

private noncomputable def symmCongr {V W : Type*} (e : V ≃ W) :
    Matrix.SymmFrobenius V ≃ₗ[ℝ] Matrix.SymmFrobenius W where
  toFun X := Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e.symm e.symm) (by
    ext i j
    simp [X.toMatrix_apply_comm])
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  invFun Y := Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix e e) (by
    ext i j
    simp [Y.toMatrix_apply_comm])
  left_inv X := by ext i j; change X.toMatrix (e.symm (e i)) (e.symm (e j)) = _; simp
  right_inv Y := by ext i j; change Y.toMatrix (e (e.symm i)) (e (e.symm j)) = _; simp

private lemma toMatrix_symmCongr_apply {V W : Type*} (e : V ≃ W)
    (X : Matrix.SymmFrobenius V) (i j : W) :
    (symmCongr e X).toMatrix i j = X.toMatrix (e.symm i) (e.symm j) := rfl

private lemma symmCongr_inner {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (X Y : Matrix.SymmFrobenius V) :
    inner ℝ (symmCongr e X) (symmCongr e Y) = inner ℝ X Y := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  calc ∑ i : W, ∑ j : W, (symmCongr e X).toMatrix i j * (symmCongr e Y).toMatrix i j
      = ∑ i : W, ∑ j : V, X.toMatrix (e.symm i) j * Y.toMatrix (e.symm i) j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [toMatrix_symmCongr_apply] using
            Equiv.sum_comp e.symm (fun j : V ↦ X.toMatrix (e.symm i) j * Y.toMatrix (e.symm i) j)
    _ = ∑ i : V, ∑ j : V, X.toMatrix i j * Y.toMatrix i j := by
          simpa using Equiv.sum_comp e.symm
            (fun i : V ↦ ∑ j : V, X.toMatrix i j * Y.toMatrix i j)

private lemma symmCongr_mem_kWayElliptope_iff {V W : Type*} (e : V ≃ W)
    {k : ℕ} {X : Matrix.SymmFrobenius V} :
    symmCongr e X ∈ kWayElliptope W k ↔ X ∈ kWayElliptope V k := by
  constructor
  · intro ⟨hdiag, hoff, hpsd⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · simpa [toMatrix_symmCongr_apply] using hdiag (e i)
    · have he : e i ≠ e j := fun h ↦ hij (e.injective h)
      simpa [toMatrix_symmCongr_apply] using hoff (e i) (e j) he
    · have hsub : (symmCongr e X).toMatrix.submatrix e e = X.toMatrix := by
        ext i j; simp [toMatrix_symmCongr_apply]
      rw [← hsub]
      exact hpsd.submatrix e
  · intro ⟨hdiag, hoff, hpsd⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · simpa [toMatrix_symmCongr_apply] using hdiag (e.symm i)
    · have he : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
      simpa [toMatrix_symmCongr_apply] using hoff (e.symm i) (e.symm j) he
    · have hsub : (symmCongr e X).toMatrix = X.toMatrix.submatrix e.symm e.symm := by
        ext i j; rfl
      rw [hsub]
      exact hpsd.submatrix e.symm

private lemma symmCongr_mem_normalCone_iff {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {k : ℕ} {Z Y : Matrix.SymmFrobenius V} :
    symmCongr e Y ∈ Optimization.normalCone (kWayElliptope W k) (symmCongr e Z) ↔
      Y ∈ Optimization.normalCone (kWayElliptope V k) Z := by
  simp only [Optimization.mem_normalCone_iff, symmCongr_mem_kWayElliptope_iff]
  constructor
  · rintro ⟨hZ, hle⟩
    refine ⟨hZ, fun X hX ↦ ?_⟩
    have h := hle (symmCongr e X) ((symmCongr_mem_kWayElliptope_iff e).mpr hX)
    rwa [← map_sub, symmCongr_inner] at h
  · rintro ⟨hZ, hle⟩
    refine ⟨hZ, fun X hX ↦ ?_⟩
    have hX' : (symmCongr e).symm X ∈ kWayElliptope V k := by
      rw [← symmCongr_mem_kWayElliptope_iff e]
      simpa using hX
    have h := hle ((symmCongr e).symm X) hX'
    have hrew : symmCongr e ((symmCongr e).symm X - Z) = X - symmCongr e Z := by
      rw [map_sub, LinearEquiv.apply_symm_apply]
    rwa [← symmCongr_inner e, hrew] at h

/-- Converse of Observation 3 for $k = 2$ (Laurent--Poljak 1995): any matrix
$Z \in \mathcal{L}_{V,2}$ whose normal cone has full-dimensional span in $\mathbb{S}^V$ is a
$2$-partition matrix in $\mathcal{Q}_{V,2}$. -/
theorem mem_partitionMatrices_two_of_normalCone_span_eq_top {V : Type*} [Fintype V]
    {Z : Matrix.SymmFrobenius V} (hZ : Z ∈ kWayElliptope V 2)
    (hspan : Submodule.span ℝ (Optimization.normalCone (kWayElliptope V 2) Z) = ⊤) :
    Z ∈ partitionMatrices V 2 := by
  let e := Fintype.equivFin V
  let Z' := symmCongr e Z
  have hZ' : Z' ∈ kWayElliptope (Fin (Fintype.card V)) 2 :=
    (symmCongr_mem_kWayElliptope_iff e).mpr hZ
  have hspan' :
      Submodule.span ℝ
        (Optimization.normalCone (kWayElliptope (Fin (Fintype.card V)) 2) Z') = ⊤ := by
    rw [eq_top_iff]
    intro Y' _
    have hY_mem : (symmCongr e).symm Y' ∈
        Submodule.span ℝ (Optimization.normalCone (kWayElliptope V 2) Z) := by
      rw [hspan]; trivial
    have hmap :
        Submodule.map (symmCongr e).toLinearMap
          (Submodule.span ℝ (Optimization.normalCone (kWayElliptope V 2) Z)) ≤
        Submodule.span ℝ
          (Optimization.normalCone (kWayElliptope (Fin (Fintype.card V)) 2) Z') := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨Y, hY, rfl⟩
      exact Submodule.subset_span ((symmCongr_mem_normalCone_iff e).mpr hY)
    have hmem_map : Y' ∈ Submodule.map (symmCongr e).toLinearMap
        (Submodule.span ℝ (Optimization.normalCone (kWayElliptope V 2) Z)) :=
      ⟨(symmCongr e).symm Y', hY_mem, LinearEquiv.apply_symm_apply _ Y'⟩
    exact hmap hmem_map
  have hrank : Z'.toMatrix.rank ≤ 1 :=
    rank_le_one_of_normalCone_span_eq_top_two_fin hZ' hspan'
  obtain ⟨c', hc'⟩ := mem_partitionMatrices_two_of_rank_le_one_fin hZ' hrank
  refine ⟨c' ∘ e, ?_⟩
  ext i j
  have hij := congrFun₂ (congrArg Matrix.SymmFrobenius.toMatrix hc') (e i) (e j)
  simpa [Z', toMatrix_symmCongr_apply, toMatrix_partitionMatrix_apply] using hij

/-- Full bidirectional vertex characterization of $\mathcal{L}_{V,2}$ (Observation 3 for $k = 2$,
Laurent--Poljak 1995): a matrix $Z \in \mathbb{S}^V$ is an extreme point of $\mathcal{L}_{V,2}$
with full-dimensional normal cone if and only if $Z \in \mathcal{Q}_{V,2}$. -/
theorem kWayElliptope_vertex_iff_mem_partitionMatrices_two {V : Type*} [Fintype V]
    {Z : Matrix.SymmFrobenius V} :
    (Z ∈ (kWayElliptope V 2).extremePoints ℝ ∧
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope V 2) Z) = ⊤) ↔
      Z ∈ partitionMatrices V 2 := by
  refine ⟨fun ⟨hext, hspan⟩ ↦ ?_, ?_⟩
  · exact mem_partitionMatrices_two_of_normalCone_span_eq_top hext.1 hspan
  · rintro ⟨c, rfl⟩
    exact ⟨partitionMatrix_mem_extremePoints (by decide) c,
      partitionMatrix_normalCone_span_eq_top (by decide) c⟩

private lemma span_normalCone_eq_direction_affineSpan {V : Type*} [Fintype V] {k : ℕ}
    {Z : Matrix.SymmFrobenius V} (hZ : Z ∈ kWayElliptope V k) :
    (affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z)).direction =
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) Z) := by
  have h0 : (0 : Matrix.SymmFrobenius V) ∈ Optimization.normalCone (kWayElliptope V k) Z :=
    Optimization.zero_mem_normalCone hZ
  rw [direction_affineSpan]
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  · rw [Submodule.span_le]
    intro a ha
    have hmem : a -ᵥ (0 : Matrix.SymmFrobenius V) ∈
        vectorSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z) :=
      vsub_mem_vectorSpan ℝ ha h0
    simpa using hmem

/-- Equivalence between `Optimization.IsConvexVertex` (nonempty interior of the normal cone) and
being an extreme point of $\mathcal{L}_{V,k}$ whose normal cone spans $\mathbb{S}^V$
(`main.tex:199`). -/
theorem isConvexVertex_kWayElliptope_iff_mem_extremePoints_and_span_eq_top
    {V : Type*} [Fintype V] {k : ℕ} {Z : Matrix.SymmFrobenius V} :
    Optimization.IsConvexVertex (kWayElliptope V k) Z ↔
      Z ∈ (kWayElliptope V k).extremePoints ℝ ∧
        Submodule.span ℝ (Optimization.normalCone (kWayElliptope V k) Z) = ⊤ := by
  have hconv : Convex ℝ (Optimization.normalCone (kWayElliptope V k) Z) :=
    Optimization.convex_normalCone _ _
  have hcone_eq :
      VariationalAnalysis.convexNormalCone (kWayElliptope V k) Z =
        Optimization.normalCone (kWayElliptope V k) Z := rfl
  constructor
  · intro hv
    refine ⟨hv.mem_extremePoints, ?_⟩
    have haff : affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z) = ⊤ :=
      hconv.interior_nonempty_iff_affineSpan_eq_top.mp (hcone_eq ▸ hv.interior_nonempty)
    rw [← span_normalCone_eq_direction_affineSpan hv.mem, haff]
    simp
  · rintro ⟨hext, hspan⟩
    have hdir :
        (affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z)).direction = ⊤ := by
      rw [span_normalCone_eq_direction_affineSpan hext.1, hspan]
    have haff : affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have h0 : (0 : Matrix.SymmFrobenius V) ∈
          affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z) :=
        subset_affineSpan ℝ _ (Optimization.zero_mem_normalCone hext.1)
      have hxdir : x -ᵥ (0 : Matrix.SymmFrobenius V) ∈
          (affineSpan ℝ (Optimization.normalCone (kWayElliptope V k) Z)).direction := by
        rw [hdir]; trivial
      simpa using AffineSubspace.vadd_mem_of_mem_direction hxdir h0
    exact ⟨hext.1, hcone_eq ▸ hconv.interior_nonempty_iff_affineSpan_eq_top.mpr haff⟩

/-- Every $k$-partition matrix $Z(c)$ ($k \ge 2$) is a geometric vertex
`Optimization.IsConvexVertex` of $\mathcal{L}_{V,k}$ (forward direction of Observation 3,
`main.tex:269--271`). -/
theorem partitionMatrix_isConvexVertex {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (c : V → Fin k) :
    Optimization.IsConvexVertex (kWayElliptope V k) (partitionMatrix V k c) :=
  isConvexVertex_kWayElliptope_iff_mem_extremePoints_and_span_eq_top.mpr
    ⟨partitionMatrix_mem_extremePoints hk c, partitionMatrix_normalCone_span_eq_top hk c⟩

/-- Full bidirectional geometric-vertex characterization of $\mathcal{L}_{V,2}$ via
`Optimization.IsConvexVertex` (Observation 3 for $k = 2$, Laurent--Poljak 1995). -/
theorem kWayElliptope_isConvexVertex_iff_mem_partitionMatrices_two {V : Type*} [Fintype V]
    {Z : Matrix.SymmFrobenius V} :
    Optimization.IsConvexVertex (kWayElliptope V 2) Z ↔ Z ∈ partitionMatrices V 2 :=
  isConvexVertex_kWayElliptope_iff_mem_extremePoints_and_span_eq_top.trans
    kWayElliptope_vertex_iff_mem_partitionMatrices_two

end ElliptopeVertices

end Papers.arxiv_2608_08499
