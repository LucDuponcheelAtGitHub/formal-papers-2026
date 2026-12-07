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

import Papers.arxiv_2608_08499.ElliptopeCounterexampleCert
import Papers.arxiv_2608_08499.ElliptopeCounterexampleData
import Papers.arxiv_2608_08499.ElliptopeExactness
import Papers.arxiv_2608_08499.FeatureExactness
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Max-$k$-Cut via Node Features: $k = 3$ Counterexample to the Elliptope Vertex Converse

Explicit $58$-vertex rank-$8$ counterexample constructed from the $E_8$ root system showing that
the converse of Observation 3 (`main.tex:269--271`, *"The vertices of $\mathcal{L}_{n,k}$ are
the $k$-partition matrices"*) fails for $k = 3$.

Specifically, `counterexample58Matrix` is the Gram matrix $Z = V V^\top \in \mathbb{S}^{58}$ of
$58$ normalized $E_8$ vectors (`counterexample58Vec`) satisfying:
1. $Z \in \mathcal{L}_{58, 3}$ (`counterexample58Matrix_mem_kWayElliptope`);
2. $\mathrm{span}(\mathcal{N}(\mathcal{L}_{58, 3}, Z)) = \top$, hence $Z$ is both a geometric
   vertex `Optimization.IsConvexVertex` and an extreme point of $\mathcal{L}_{58, 3}$
   (`counterexample58Matrix_isConvexVertex`, `counterexample58Matrix_mem_extremePoints`);
3. $Z_{0,1} = 0 \notin \{1, -1/2\}$, so $Z \notin \mathcal{Q}_{58, 3}$
   (`counterexample58Matrix_notMem_partitionMatrices`).

## Main declarations

- `counterexample58Vec`, `counterexample58Matrix`: the $58$-vector $E_8$ configuration and its
  $58 \times 58$ Gram matrix.
- `counterexample58Matrix_mem_kWayElliptope`, `counterexample58Matrix_notMem_partitionMatrices`:
  feasibility in $\mathcal{L}_{58,3}$ and non-membership in $\mathcal{Q}_{58,3}$.
- `counterexample58Matrix_normalCone_span_eq_top`, `counterexample58Matrix_isConvexVertex`,
  `counterexample58Matrix_mem_extremePoints`: full-dimensional normal cone and vertex property.
- `exists_isConvexVertex_kWayElliptope_notMem_partitionMatrices_three`,
  `not_forall_isConvexVertex_kWayElliptope_mem_partitionMatrices_three`: formal refutation of the
  $k = 3$ converse of Observation 3 (`main.tex:269--271`).

## Source correspondence

- Refutes the reverse inclusion $\mathrm{Vert}(\mathcal{L}_{V,k}) \subseteq \mathcal{Q}_{V,k}$
  in Observation 3 (`main.tex:269--271`) for $k = 3$ (the forward inclusion proved in
  `ElliptopeExactness.lean` holds for all $k \ge 2$, and the full bidirectional equivalence holds
  for $k = 2$).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators InnerProductSpace

section Counterexample58

/-- Explicit $58$-vector configuration in $\mathbb{R}^8$ obtained by normalizing the $E_8$
root-subset vectors (`vInt i c / √8`). -/
noncomputable def counterexample58Vec (i : Fin 58) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 (fun c : Fin 8 ↦ (vInt i c : ℝ) / Real.sqrt 8)

/-- Gram matrix $Z = F^\top F \in \mathbb{S}^{58}$ of `counterexample58Vec`. -/
noncomputable def counterexample58Matrix : Matrix.SymmFrobenius (Fin 58) :=
  featureGram counterexample58Vec

private lemma toMatrix_counterexample58Matrix_apply (i j : Fin 58) :
    counterexample58Matrix.toMatrix i j =
      (∑ c : Fin 8, (vInt i c : ℝ) * (vInt j c : ℝ)) / 8 := by
  rw [counterexample58Matrix, toMatrix_featureGram_apply, PiLp.inner_apply]
  simp only [counterexample58Vec, RCLike.inner_apply, conj_trivial]
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := by norm_num
  have hterm : ∀ c : Fin 8,
      ((vInt j c : ℝ) / Real.sqrt 8) * ((vInt i c : ℝ) / Real.sqrt 8) =
        ((vInt i c : ℝ) * (vInt j c : ℝ)) / 8 := fun c ↦ by
    rw [div_mul_div_comm, h8, mul_comm (vInt j c : ℝ)]
  simp_rw [hterm, ← Finset.sum_div]

/-- The $58 \times 58$ Gram matrix `counterexample58Matrix` lies in $\mathcal{L}_{58, 3}$. -/
theorem counterexample58Matrix_mem_kWayElliptope :
    counterexample58Matrix ∈ kWayElliptope (Fin 58) 3 := by
  rw [mem_kWayElliptope_iff]
  refine ⟨fun i ↦ ?_, fun i j _ ↦ ?_, posSemidef_toMatrix_featureGram counterexample58Vec⟩
  · rw [toMatrix_counterexample58Matrix_apply]
    have h8 : (∑ c : Fin 8, (vInt i c : ℝ) * (vInt i c : ℝ)) = 8 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) (cert_v_norm i)
      push_cast at hcast
      exact hcast
    rw [h8]
    norm_num
  · rw [toMatrix_counterexample58Matrix_apply]
    have hge : (-4 : ℝ) ≤ ∑ c : Fin 8, (vInt i c : ℝ) * (vInt j c : ℝ) := by
      have hcast : ((-4 : ℤ) : ℝ) ≤ ((∑ c : Fin 8, vInt i c * vInt j c : ℤ) : ℝ) := by
        exact_mod_cast cert_v_dot_ge i j
      push_cast at hcast
      exact hcast
    linarith

/-- Since `counterexample58Matrix.toMatrix 0 1 = 0 ∉ {1, -1/2}`, `counterexample58Matrix` is
not a $3$-partition matrix. -/
theorem counterexample58Matrix_notMem_partitionMatrices :
    counterexample58Matrix ∉ partitionMatrices (Fin 58) 3 := by
  rintro ⟨c, hc⟩
  have h01_Z : counterexample58Matrix.toMatrix 0 1 = 0 := by
    rw [toMatrix_counterexample58Matrix_apply]
    have h0 : (∑ c : Fin 8, (vInt 0 c : ℝ) * (vInt 1 c : ℝ)) = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) cert_v01_dot
      push_cast at hcast
      exact hcast
    rw [h0]
    norm_num
  have h01_P := congrFun₂ (congrArg Matrix.SymmFrobenius.toMatrix hc) 0 1
  rw [toMatrix_partitionMatrix_apply, h01_Z] at h01_P
  by_cases hc01 : c 0 = c 1
  · simp [hc01] at h01_P
  · simp [hc01] at h01_P
    norm_num at h01_P

private noncomputable def v0Inv : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 4 : ℝ) • v0AdjInt.map Int.cast

private lemma v0Real_mul_v0Inv (c d : Fin 8) :
    ∑ a : Fin 8, (vInt (basisFin a) c : ℝ) * v0Inv a d = if c = d then 1 else 0 := by
  have hint := congrFun₂ cert_v0Adj_mul c d
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hint
  have hreal : (∑ a : Fin 8, (vInt (basisFin a) c : ℝ) * (v0AdjInt a d : ℝ)) =
      if c = d then (4 : ℝ) else 0 := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hint
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  simp only [v0Inv, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  calc ∑ a : Fin 8, (vInt (basisFin a) c : ℝ) * ((1 / 4 : ℝ) * (v0AdjInt a d : ℝ))
      = (1 / 4 : ℝ) * ∑ a : Fin 8, (vInt (basisFin a) c : ℝ) * (v0AdjInt a d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (1 / 4 : ℝ) * (if c = d then (4 : ℝ) else 0) := by rw [hreal]
    _ = if c = d then 1 else 0 := by split_ifs <;> norm_num

private lemma v0Inv_mul_v0Real (a b : Fin 8) :
    ∑ c : Fin 8, v0Inv a c * (vInt (basisFin b) c : ℝ) = if a = b then 1 else 0 := by
  have hint := congrFun₂ cert_v0Adj_mul_left a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hint
  have hreal : (∑ c : Fin 8, (v0AdjInt a c : ℝ) * (vInt (basisFin b) c : ℝ)) =
      if a = b then (4 : ℝ) else 0 := by
    have hcast := congrArg (Int.cast : ℤ → ℝ) hint
    push_cast at hcast
    split_ifs at hcast ⊢ <;> simpa using hcast
  simp only [v0Inv, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  calc ∑ c : Fin 8, ((1 / 4 : ℝ) * (v0AdjInt a c : ℝ)) * (vInt (basisFin b) c : ℝ)
      = (1 / 4 : ℝ) * ∑ c : Fin 8, (v0AdjInt a c : ℝ) * (vInt (basisFin b) c : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = (1 / 4 : ℝ) * (if a = b then (4 : ℝ) else 0) := by rw [hreal]
    _ = if a = b then 1 else 0 := by split_ifs <;> norm_num

private noncomputable def alpha (i : Fin 58) (a : Fin 8) : ℝ :=
  ∑ c : Fin 8, (vInt i c : ℝ) * v0Inv a c

private lemma sum_alpha_mul_vInt (i : Fin 58) (d : Fin 8) :
    ∑ a : Fin 8, alpha i a * (vInt (basisFin a) d : ℝ) = (vInt i d : ℝ) := by
  simp only [alpha, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ c : Fin 8,
      (∑ a : Fin 8, (vInt i c : ℝ) * v0Inv a c * (vInt (basisFin a) d : ℝ)) =
        (vInt i c : ℝ) * (if d = c then 1 else 0) := fun c ↦ by
    calc ∑ a : Fin 8, (vInt i c : ℝ) * v0Inv a c * (vInt (basisFin a) d : ℝ)
        = (vInt i c : ℝ) * ∑ a : Fin 8, (vInt (basisFin a) d : ℝ) * v0Inv a c := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (vInt i c : ℝ) * (if d = c then 1 else 0) := by rw [v0Real_mul_v0Inv d c]
  simp_rw [hterm]
  simp

private lemma alpha_basis (b a : Fin 8) :
    alpha (basisFin b) a = if a = b then 1 else 0 := by
  rw [alpha]
  calc ∑ c : Fin 8, (vInt (basisFin b) c : ℝ) * v0Inv a c
      = ∑ c : Fin 8, v0Inv a c * (vInt (basisFin b) c : ℝ) := by
          refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    _ = if a = b then 1 else 0 := v0Inv_mul_v0Real a b

private noncomputable def wVec (i : Fin 58) : EuclideanSpace ℝ (Fin 58) :=
  WithLp.toLp 2
    (Pi.single i (1 : ℝ) - ∑ a : Fin 8, alpha i a • Pi.single (basisFin a) (1 : ℝ))

private lemma sum_vInt_mul_wVec (i : Fin 58) (d : Fin 8) :
    ∑ s : Fin 58, (vInt s d : ℝ) * (wVec i).ofLp s = 0 := by
  have hw : ∀ s : Fin 58,
      (wVec i).ofLp s =
        (if s = i then (1 : ℝ) else 0) -
          ∑ a : Fin 8, alpha i a * (if s = basisFin a then (1 : ℝ) else 0) := fun s ↦ by
    simp [wVec, Pi.single_apply, Finset.sum_apply, eq_comm]
  simp_rw [hw, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ s : Fin 58, (vInt s d : ℝ) * (if s = i then (1 : ℝ) else 0)) = (vInt i d : ℝ) := by
    simp
  have h2 :
      (∑ s : Fin 58,
        (vInt s d : ℝ) * ∑ a : Fin 8, alpha i a * (if s = basisFin a then (1 : ℝ) else 0)) =
        (vInt i d : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have ha : ∀ a : Fin 8,
        (∑ s : Fin 58, (vInt s d : ℝ) * (alpha i a * (if s = basisFin a then (1 : ℝ) else 0))) =
          alpha i a * (vInt (basisFin a) d : ℝ) := fun a ↦ by
      simp [mul_comm]
    simp_rw [ha]
    exact sum_alpha_mul_vInt i d
  rw [h1, h2, sub_self]

/-- The normal cone of $\mathcal{L}_{58, 3}$ at `counterexample58Matrix` spans all of
$\mathbb{S}^{58}$. -/
theorem counterexample58Matrix_normalCone_span_eq_top :
    Submodule.span ℝ
      (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix) = ⊤ := by
  classical
  set Z := counterexample58Matrix
  set N := Optimization.normalCone (kWayElliptope (Fin 58) 3) Z
  have hZ : Z ∈ kWayElliptope (Fin 58) 3 := counterexample58Matrix_mem_kWayElliptope
  refine Submodule.orthogonal_eq_bot_iff.mp ?_
  rw [eq_bot_iff]
  intro A hA
  rw [Submodule.mem_orthogonal] at hA
  have hNA : ∀ Y ∈ N, inner ℝ Y A = 0 := fun Y hY ↦ hA Y (Submodule.subset_span hY)
  have hA_diag : ∀ i : Fin 58, A.toMatrix i i = 0 := by
    intro i
    have hdiag_mem : diagMatrix (Pi.single i (1 : ℝ)) ∈ N := by
      have h0 := diagMatrix_sub_posSemidef_mem_normalCone hZ (Pi.single i (1 : ℝ))
        Matrix.PosSemidef.zero (inner_zero_left _)
      have hsub : diagMatrix (Pi.single i (1 : ℝ)) - 0 = diagMatrix (Pi.single i (1 : ℝ)) := by
        ext p q; simp
      exact hsub ▸ h0
    have h0 := hNA _ hdiag_mem
    rw [Matrix.SymmFrobenius.inner_eq_sum] at h0
    have hsum :
        (∑ p : Fin 58, ∑ q : Fin 58, (diagMatrix (Pi.single i (1 : ℝ))).toMatrix p q *
          A.toMatrix p q) = A.toMatrix i i := by
      simp [toMatrix_diagMatrix_apply, Pi.single_apply, eq_comm]
    rwa [hsum] at h0
  have hA_edge : ∀ {i j : Fin 58}, i ≠ j → Z.toMatrix i j = -(1 / 2 : ℝ) →
      A.toMatrix i j = 0 := by
    intro i j hij hZij
    have hp : (i, j) ∈ activePairs (Fin 58) 3 Z := by
      rw [mem_activePairs_iff]
      refine ⟨hij, ?_⟩
      linarith
    have hneg_mem := neg_edgeBasis_mem_normalCone_of_mem_activePairs hZ hp
    have h0 := hNA _ hneg_mem
    rw [inner_neg_left, inner_edgeBasis_right_of_ne hij] at h0
    linarith
  have hA_ker : ∀ u : EuclideanSpace ℝ (Fin 58),
      (∀ c : Fin 8, ∑ s : Fin 58, (vInt s c : ℝ) * u.ofLp s = 0) →
      ∑ s : Fin 58, ∑ t : Fin 58, u.ofLp s * A.toMatrix s t * u.ofLp t = 0 := by
    intro u hu
    have hM_psd : (Matrix.SymmFrobenius.outerSelf u).toMatrix.PosSemidef :=
      Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf u
    have hMZ : inner ℝ (Matrix.SymmFrobenius.outerSelf u) Z = 0 := by
      rw [Matrix.SymmFrobenius.inner_eq_sum]
      have hZ_eq : ∀ s t : Fin 58,
          (Matrix.SymmFrobenius.outerSelf u).toMatrix s t * Z.toMatrix s t =
            (1 / 8 : ℝ) * ∑ c : Fin 8,
              ((vInt s c : ℝ) * u.ofLp s) * ((vInt t c : ℝ) * u.ofLp t) := fun s t ↦ by
        simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        change (u.ofLp s * u.ofLp t) * counterexample58Matrix.toMatrix s t = _
        rw [toMatrix_counterexample58Matrix_apply, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      simp_rw [hZ_eq]
      simp_rw [← Finset.mul_sum]
      have hswap1 :
          (∑ s : Fin 58, ∑ t : Fin 58, ∑ c : Fin 8,
            ((vInt s c : ℝ) * u.ofLp s) * ((vInt t c : ℝ) * u.ofLp t)) =
          ∑ c : Fin 8, (∑ s : Fin 58, (vInt s c : ℝ) * u.ofLp s) *
            (∑ t : Fin 58, (vInt t c : ℝ) * u.ofLp t) := by
        have hinner : ∀ s : Fin 58,
            (∑ t : Fin 58, ∑ c : Fin 8,
              ((vInt s c : ℝ) * u.ofLp s) * ((vInt t c : ℝ) * u.ofLp t)) =
            ∑ c : Fin 8, ∑ t : Fin 58,
              ((vInt s c : ℝ) * u.ofLp s) * ((vInt t c : ℝ) * u.ofLp t) :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
      have hzero : (∑ c : Fin 8, (∑ s : Fin 58, (vInt s c : ℝ) * u.ofLp s) *
          (∑ t : Fin 58, (vInt t c : ℝ) * u.ofLp t)) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by rw [hu c, zero_mul]
      rw [hswap1, hzero, mul_zero]
    have hneg_mem : -Matrix.SymmFrobenius.outerSelf u ∈ N := by
      have h0 := diagMatrix_sub_posSemidef_mem_normalCone hZ (fun _ ↦ 0) hM_psd hMZ
      have hsub : diagMatrix (fun _ : Fin 58 ↦ (0 : ℝ)) - Matrix.SymmFrobenius.outerSelf u =
          -Matrix.SymmFrobenius.outerSelf u := by
        ext p q; simp
      exact hsub ▸ h0
    have h0 := hNA _ hneg_mem
    rw [inner_neg_left, Matrix.SymmFrobenius.inner_eq_sum] at h0
    have heq : (∑ s : Fin 58, ∑ t : Fin 58,
        (Matrix.SymmFrobenius.outerSelf u).toMatrix s t * A.toMatrix s t) =
        ∑ s : Fin 58, ∑ t : Fin 58, u.ofLp s * A.toMatrix s t * u.ofLp t := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      ring
    linarith
  have hA_pol : ∀ i j : Fin 58,
      ∑ s : Fin 58, ∑ t : Fin 58, (wVec i).ofLp s * A.toMatrix s t * (wVec j).ofLp t = 0 := by
    intro i j
    have hp := hA_ker (wVec i + wVec j) fun c ↦ by
      simp_rw [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        sum_vInt_mul_wVec, add_zero]
    have hm := hA_ker (wVec i - wVec j) fun c ↦ by
      simp_rw [WithLp.ofLp_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
        sum_vInt_mul_wVec, sub_zero]
    have hdiff :
        (∑ s : Fin 58, ∑ t : Fin 58,
          (wVec i + wVec j).ofLp s * A.toMatrix s t * (wVec i + wVec j).ofLp t) -
        (∑ s : Fin 58, ∑ t : Fin 58,
          (wVec i - wVec j).ofLp s * A.toMatrix s t * (wVec i - wVec j).ofLp t) =
        4 * ∑ s : Fin 58, ∑ t : Fin 58, (wVec i).ofLp s * A.toMatrix s t * (wVec j).ofLp t := by
      have hsym :
          (∑ s : Fin 58, ∑ t : Fin 58, (wVec j).ofLp s * A.toMatrix s t * (wVec i).ofLp t) =
          ∑ s : Fin 58, ∑ t : Fin 58, (wVec i).ofLp s * A.toMatrix s t * (wVec j).ofLp t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [A.toMatrix_apply_comm t s]
        ring
      have hexp :
          (∑ s : Fin 58, ∑ t : Fin 58,
            ((wVec i).ofLp s + (wVec j).ofLp s) * A.toMatrix s t *
              ((wVec i).ofLp t + (wVec j).ofLp t)) -
          (∑ s : Fin 58, ∑ t : Fin 58,
            ((wVec i).ofLp s - (wVec j).ofLp s) * A.toMatrix s t *
              ((wVec i).ofLp t - (wVec j).ofLp t)) =
          2 * (∑ s : Fin 58, ∑ t : Fin 58, (wVec i).ofLp s * A.toMatrix s t * (wVec j).ofLp t) +
          2 * (∑ s : Fin 58, ∑ t : Fin 58, (wVec j).ofLp s * A.toMatrix s t * (wVec i).ofLp t) := by
        simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
      rw [hexp, hsym]
      ring
    linarith
  have hA_exp : ∀ i j : Fin 58,
      A.toMatrix i j - ∑ a : Fin 8, alpha i a * A.toMatrix (basisFin a) j -
        ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin b) i +
        ∑ a : Fin 8, ∑ b : Fin 8, alpha i a * alpha j b * A.toMatrix (basisFin a) (basisFin b) =
        0 := by
    intro i j
    have hw : ∀ (k s : Fin 58),
        (wVec k).ofLp s =
          (if s = k then (1 : ℝ) else 0) -
            ∑ a : Fin 8, alpha k a * (if s = basisFin a then (1 : ℝ) else 0) := fun k s ↦ by
      simp [wVec, Pi.single_apply, Finset.sum_apply, eq_comm]
    have hpol := hA_pol i j
    have hinner_t : ∀ s : Fin 58,
        (∑ t : Fin 58, A.toMatrix s t * (wVec j).ofLp t) =
          A.toMatrix s j - ∑ b : Fin 8, alpha j b * A.toMatrix s (basisFin b) := fun s ↦ by
      simp_rw [hw j, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [mul_comm]
    have hrew :
        (∑ s : Fin 58, ∑ t : Fin 58, (wVec i).ofLp s * A.toMatrix s t * (wVec j).ofLp t) =
        ∑ s : Fin 58, (wVec i).ofLp s * ∑ t : Fin 58, A.toMatrix s t * (wVec j).ofLp t := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hrew] at hpol
    simp_rw [hinner_t, hw i, sub_mul, Finset.sum_sub_distrib] at hpol
    have hs1 :
        (∑ s : Fin 58, (if s = i then (1 : ℝ) else 0) *
          (A.toMatrix s j - ∑ b : Fin 8, alpha j b * A.toMatrix s (basisFin b))) =
        A.toMatrix i j - ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin b) i := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ by rw [A.toMatrix_apply_comm i (basisFin b)]
    have hs2 :
        (∑ s : Fin 58, (∑ a : Fin 8, alpha i a * (if s = basisFin a then (1 : ℝ) else 0)) *
          (A.toMatrix s j - ∑ b : Fin 8, alpha j b * A.toMatrix s (basisFin b))) =
        (∑ a : Fin 8, alpha i a * A.toMatrix (basisFin a) j) -
          ∑ a : Fin 8, ∑ b : Fin 8,
            alpha i a * alpha j b * A.toMatrix (basisFin a) (basisFin b) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have ha : ∀ a : Fin 8,
          (∑ s : Fin 58, alpha i a * (if s = basisFin a then (1 : ℝ) else 0) *
            (A.toMatrix s j - ∑ b : Fin 8, alpha j b * A.toMatrix s (basisFin b))) =
          alpha i a * A.toMatrix (basisFin a) j -
            ∑ b : Fin 8, alpha i a * alpha j b * A.toMatrix (basisFin a) (basisFin b) := by
        intro a
        have h1 : ∀ s : Fin 58,
            alpha i a * (if s = basisFin a then (1 : ℝ) else 0) *
              (A.toMatrix s j - ∑ b : Fin 8, alpha j b * A.toMatrix s (basisFin b)) =
            if s = basisFin a then
              alpha i a * (A.toMatrix (basisFin a) j -
                ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b))
            else 0 := fun s ↦ by
          by_cases h : s = basisFin a <;> simp [h]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [ha, Finset.sum_sub_distrib]
    rw [hs1, hs2] at hpol
    linarith
  let B : Fin 58 → Fin 8 → ℝ := fun j c ↦
    ∑ a : Fin 8, v0Inv a c *
      (A.toMatrix (basisFin a) j -
        (1 / 2 : ℝ) * ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b))
  have hVB : ∀ i j : Fin 58,
      ∑ c : Fin 8, (vInt i c : ℝ) * B j c =
        ∑ a : Fin 8, alpha i a * A.toMatrix (basisFin a) j -
          (1 / 2 : ℝ) *
            ∑ a : Fin 8, ∑ b : Fin 8, alpha i a * alpha j b *
              A.toMatrix (basisFin a) (basisFin b) := by
    intro i j
    have hmul :
        (∑ c : Fin 8, (vInt i c : ℝ) * B j c) =
          ∑ c : Fin 8, ∑ a : Fin 8, (vInt i c : ℝ) * (v0Inv a c *
            (A.toMatrix (basisFin a) j -
              (1 / 2 : ℝ) * ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b))) :=
      Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _
    rw [hmul, Finset.sum_comm]
    have ha : ∀ a : Fin 8,
        (∑ c : Fin 8, (vInt i c : ℝ) * (v0Inv a c *
          (A.toMatrix (basisFin a) j -
            (1 / 2 : ℝ) * ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b)))) =
        alpha i a * A.toMatrix (basisFin a) j -
          (1 / 2 : ℝ) * ∑ b : Fin 8, alpha i a * alpha j b *
            A.toMatrix (basisFin a) (basisFin b) := by
      intro a
      calc ∑ c : Fin 8, (vInt i c : ℝ) * (v0Inv a c *
            (A.toMatrix (basisFin a) j -
              (1 / 2 : ℝ) * ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b)))
          = (∑ c : Fin 8, (vInt i c : ℝ) * v0Inv a c) *
              (A.toMatrix (basisFin a) j -
                (1 / 2 : ℝ) * ∑ b : Fin 8, alpha j b * A.toMatrix (basisFin a) (basisFin b)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = alpha i a * A.toMatrix (basisFin a) j -
              (1 / 2 : ℝ) * ∑ b : Fin 8, alpha i a * alpha j b *
                A.toMatrix (basisFin a) (basisFin b) := by
              change alpha i a * _ = _
              rw [mul_sub, mul_left_comm (alpha i a) (1 / 2 : ℝ), Finset.mul_sum]
              simp_rw [← mul_assoc]
    refine (Finset.sum_congr rfl fun a _ ↦ ha a).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hAB : ∀ i j : Fin 58,
      ∑ c : Fin 8, ((vInt i c : ℝ) * B j c + (vInt j c : ℝ) * B i c) = A.toMatrix i j := by
    intro i j
    rw [Finset.sum_add_distrib, hVB i j, hVB j i]
    have hswap :
        (∑ a : Fin 8, ∑ b : Fin 8, alpha j a * alpha i b * A.toMatrix (basisFin a) (basisFin b)) =
          ∑ a : Fin 8, ∑ b : Fin 8,
            alpha i a * alpha j b * A.toMatrix (basisFin a) (basisFin b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [A.toMatrix_apply_comm (basisFin b) (basisFin a)]
      ring
    rw [hswap]
    linarith [hA_exp i j]
  have hVB_basis : ∀ a b : Fin 8,
      ∑ c : Fin 8, (vInt (basisFin a) c : ℝ) * B (basisFin b) c =
        (1 / 2 : ℝ) * A.toMatrix (basisFin a) (basisFin b) := by
    intro a b
    rw [hVB (basisFin a) (basisFin b)]
    simp_rw [alpha_basis]
    have hs1 :
        (∑ x : Fin 8, (if x = a then (1 : ℝ) else 0) * A.toMatrix (basisFin x) (basisFin b)) =
          A.toMatrix (basisFin a) (basisFin b) := by
      simp
    have hs2 :
        (∑ x : Fin 8, ∑ y : Fin 8,
          (if x = a then (1 : ℝ) else 0) * (if y = b then (1 : ℝ) else 0) *
            A.toMatrix (basisFin x) (basisFin y)) =
          A.toMatrix (basisFin a) (basisFin b) := by
      simp
    rw [hs1, hs2]
    ring
  have hcert0 : ∀ k : Fin 464, evalCertEq ℝ (certEq k) B = 0 := by
    intro k
    cases hk : certEq k with
    | diag a =>
        rw [evalCertEq_diag]
        have h2 := hAB a a
        simp_rw [← two_mul] at h2
        rw [← Finset.mul_sum, hA_diag a] at h2
        linarith
    | basis a b =>
        rw [evalCertEq_basis, Finset.sum_sub_distrib, hVB_basis a b, hVB_basis b a,
          A.toMatrix_apply_comm (basisFin a) (basisFin b), sub_self]
    | edge a b =>
        rw [evalCertEq_edge]
        have hdot := cert_edge_dot k a b hk
        have hab : a ≠ b := by
          intro heq
          subst heq
          have hn := cert_v_norm a
          omega
        have hZij : Z.toMatrix a b = -(1 / 2 : ℝ) := by
          change counterexample58Matrix.toMatrix a b = -(1 / 2 : ℝ)
          rw [toMatrix_counterexample58Matrix_apply]
          have hcast := congrArg (Int.cast : ℤ → ℝ) hdot
          push_cast at hcast
          rw [hcast]
          norm_num
        rw [hAB a b, hA_edge hab hZij]
  have hB0 : ∀ v c, B v c = 0 := cert_evalCertEq_eq_zero_imp B hcert0
  ext i j
  have hij := hAB i j
  simp only [hB0, mul_zero, add_zero, Finset.sum_const_zero] at hij
  exact hij.symm

/-- `counterexample58Matrix` is a geometric vertex `Optimization.IsConvexVertex` of
$\mathcal{L}_{58, 3}$. -/
theorem counterexample58Matrix_isConvexVertex :
    Optimization.IsConvexVertex (kWayElliptope (Fin 58) 3) counterexample58Matrix := by
  have hZ := counterexample58Matrix_mem_kWayElliptope
  have hspan := counterexample58Matrix_normalCone_span_eq_top
  have hconv :
      Convex ℝ (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix) :=
    Optimization.convex_normalCone _ _
  have hcone_eq :
      VariationalAnalysis.convexNormalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix =
        Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix := rfl
  have h0 : (0 : Matrix.SymmFrobenius (Fin 58)) ∈
      Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix :=
    Optimization.zero_mem_normalCone hZ
  have hdir :
      (affineSpan ℝ
        (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix)).direction =
        ⊤ := by
    rw [direction_affineSpan, eq_top_iff, ← hspan, Submodule.span_le]
    intro a ha
    have hmem : a -ᵥ (0 : Matrix.SymmFrobenius (Fin 58)) ∈
        vectorSpan ℝ
          (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix) :=
      vsub_mem_vectorSpan ℝ ha h0
    simpa using hmem
  have haff :
      affineSpan ℝ (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix) =
        ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h0aff : (0 : Matrix.SymmFrobenius (Fin 58)) ∈
        affineSpan ℝ
          (Optimization.normalCone (kWayElliptope (Fin 58) 3) counterexample58Matrix) :=
      subset_affineSpan ℝ _ h0
    have hxdir : x -ᵥ (0 : Matrix.SymmFrobenius (Fin 58)) ∈
        (affineSpan ℝ
          (Optimization.normalCone
            (kWayElliptope (Fin 58) 3) counterexample58Matrix)).direction := by
      rw [hdir]; trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hxdir h0aff
  exact ⟨hZ, hcone_eq ▸ hconv.interior_nonempty_iff_affineSpan_eq_top.mpr haff⟩

/-- `counterexample58Matrix` is an extreme point of $\mathcal{L}_{58, 3}$. -/
theorem counterexample58Matrix_mem_extremePoints :
    counterexample58Matrix ∈ (kWayElliptope (Fin 58) 3).extremePoints ℝ :=
  counterexample58Matrix_isConvexVertex.mem_extremePoints

/-- Refutation of the $k = 3$ converse of Observation 3 (`main.tex:269--271`): there exists a
geometric vertex (hence extreme point, with full-dimensional normal cone) of
$\mathcal{L}_{58, 3}$ that is not a $3$-partition matrix in $\mathcal{Q}_{58, 3}$. -/
theorem exists_isConvexVertex_kWayElliptope_notMem_partitionMatrices_three :
    ∃ Z : Matrix.SymmFrobenius (Fin 58),
      Optimization.IsConvexVertex (kWayElliptope (Fin 58) 3) Z ∧
      Z ∈ (kWayElliptope (Fin 58) 3).extremePoints ℝ ∧
      Submodule.span ℝ (Optimization.normalCone (kWayElliptope (Fin 58) 3) Z) = ⊤ ∧
      Z ∉ partitionMatrices (Fin 58) 3 :=
  ⟨counterexample58Matrix,
    counterexample58Matrix_isConvexVertex,
    counterexample58Matrix_mem_extremePoints,
    counterexample58Matrix_normalCone_span_eq_top,
    counterexample58Matrix_notMem_partitionMatrices⟩

/-- Negated universal form of the $k = 3$ converse of Observation 3 (`main.tex:269--271`):
not every geometric vertex (or extreme point with full-dimensional normal cone) of
$\mathcal{L}_{V, 3}$ belongs to $\mathcal{Q}_{V, 3}$. -/
theorem not_forall_isConvexVertex_kWayElliptope_mem_partitionMatrices_three :
    ¬ (∀ (n : ℕ) (Z : Matrix.SymmFrobenius (Fin n)),
      Optimization.IsConvexVertex (kWayElliptope (Fin n) 3) Z →
        Z ∈ partitionMatrices (Fin n) 3) := by
  intro h
  exact counterexample58Matrix_notMem_partitionMatrices
    (h 58 counterexample58Matrix counterexample58Matrix_isConvexVertex)

end Counterexample58

end Papers.arxiv_2608_08499
