module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.SemiDiscreteConv
public import Papers.arxiv_2610_13355.TimeDiscretization

/-!
# Convergence of the Fully Discrete Peridynamic System

This module formalizes Section 4 (Theorem 4.4) of Lukas Pflug, Michael Stingl, and Max Zetzmann,
*On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model
with a Bond-Breakage Criterion* (`arXiv:2610.13355`), under the unit-density normalization
$\rho = 1$ (matching `fullDiscrSeq` and `fullDiscrReduced` in `TimeDiscretization.lean`), verified
under standard Lean axioms.

Combining the spatial semi-discrete $C^0$ convergence and linear $\mathcal{O}(\kappa_k)$ rate from
`SemiDiscreteConv.lean` with the temporal central-difference convergence and
$\mathcal{O}(1/N_k + \kappa_k)$ rate from `TimeDiscretization.lean`, we obtain convergence and
joint space-time error rates for the fully discrete scheme toward the continuum solution in both
first-order reduced and second-order displacement formulations.

## Main declarations

- `Papers.«arxiv-2610.13355».tendsto_fullDiscrReduced_c0`: Convergence of the reduced fully
  discrete states $\mathcal{K}_{\kappa_k}^2 \hat{u}_{\kappa_k}^{n, N_k}$ to the continuum reduced
  solution.
- `Papers.«arxiv-2610.13355».tendsto_fullDiscrSeq_c0`: Displacement-component convergence
  extracted from the reduced fully discrete convergence theorem.
- `Papers.«arxiv-2610.13355».tendsto_fullDiscrReduced_c0_of_secondOrder` and
  `Papers.«arxiv-2610.13355».tendsto_fullDiscrSeq_c0_of_secondOrder`: Second-order continuum
  counterparts for $u_{\mathrm{cont}} \in C^2([0, T], L^\infty(\Omega)^d)$.
- `Papers.«arxiv-2610.13355».isBigO_fullDiscrReduced_c0`,
  `Papers.«arxiv-2610.13355».isBigO_fullDiscrSeq_c0`,
  `Papers.«arxiv-2610.13355».isBigO_fullDiscrReduced_c0_of_secondOrder`, and
  `Papers.«arxiv-2610.13355».isBigO_fullDiscrSeq_c0_of_secondOrder`: Quantitative
  $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rates when the continuum forcing is time-Lipschitz
  and the discrete data converge at rate $\mathcal{O}(\kappa_k)$.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_13355

section TriangleAndProjection

private theorem norm_fullDiscrReduced_sub_embed_le {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 1 ≤ N)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (U_d : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) (n : ℕ) :
    ‖U_cont (gridTime hT.le hN n) -
        embedOpProd hΩ_meas hΩ_bdd hκ o
          (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖ ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
        ‖U_d (gridTime hT.le hN n) -
          fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n‖ := by
  let t := gridTime hT.le hN n
  let u_full := fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n
  have h1 : ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)‖ ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ := by
    have heq : embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) =
        (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap t := by
      rw [embedOpProdC1_apply, embedOpProd_apply]
    rw [heq]
    exact ContinuousMap.norm_coe_le_norm
      (U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap) t
  have h2 : ‖embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) - embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖ =
      ‖U_d t - u_full‖ := by
    rw [← map_sub, norm_embedOpProd]
  calc ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖
      = ‖(U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)) +
          (embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) -
            embedOpProd hΩ_meas hΩ_bdd hκ o u_full)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖U_cont t - embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t)‖ +
          ‖embedOpProd hΩ_meas hΩ_bdd hκ o (U_d t) -
            embedOpProd hΩ_meas hΩ_bdd hκ o u_full‖ := norm_add_le _ _
    _ ≤ ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
          ‖U_d t - u_full‖ := add_le_add h1 h2.le

private theorem sup_fullDiscrReduced_sub_embed_le {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 1 ≤ N)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (U_d : C1Space T (DiscrSpace hΩ_bdd hκ o × DiscrSpace hΩ_bdd hκ o)) :
    Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) -
          embedOpProd hΩ_meas hΩ_bdd hκ o
            (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖) ≤
      ‖U_cont.toContinuousMap - (embedOpProdC1 hΩ_meas hΩ_bdd hκ o T U_d).toContinuousMap‖ +
        Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
          ‖U_d (gridTime hT.le hN n) -
            fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n‖) :=
  Finset.sup'_le _ _ fun n hn ↦
    (norm_fullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd hκ o hN b_d u₀_d v₀_d U_cont
      U_d n).trans (add_le_add le_rfl (Finset.le_sup' (f := fun m ↦
        ‖U_d (gridTime hT.le hN m) -
          fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d m‖) hn))

private theorem sup_fullDiscrReduced_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 1 ≤ N)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    0 ≤ Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) -
          embedOpProd hΩ_meas hΩ_bdd hκ o
            (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖) :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun n ↦
    ‖U_cont (gridTime hT.le hN n) -
      embedOpProd hΩ_meas hΩ_bdd hκ o
        (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

private theorem sup_fullDiscrSeq_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 1 ≤ N)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    0 ≤ Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le hN n)).1 -
          embedOp hΩ_meas hΩ_bdd hκ o
            (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖) :=
  (norm_nonneg _).trans (Finset.le_sup' (f := fun n ↦
    ‖(U_cont (gridTime hT.le hN n)).1 -
      embedOp hΩ_meas hΩ_bdd hκ o
        (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N)))

private theorem sup_fullDiscrSeq_le_sup_fullDiscrReduced {d : ℕ} {T : ℝ} (hT : 0 < T)
    (th : StretchThresholds) (ω : ℝ → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω) {κ : ℝ} (hκ : 0 < κ)
    (o : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 1 ≤ N)
    (b_d : C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd hκ o))
    (u₀_d v₀_d : DiscrSpace hΩ_bdd hκ o) (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω)) :
    Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le hN n)).1 -
          embedOp hΩ_meas hΩ_bdd hκ o
            (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖) ≤
      Finset.sup' (Finset.range (N + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le hN n) -
          embedOpProd hΩ_meas hΩ_bdd hκ o
            (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖) := by
  refine Finset.sup'_le _ _ fun n hn ↦ ?_
  have hsub : (U_cont (gridTime hT.le hN n)).1 -
      embedOp hΩ_meas hΩ_bdd hκ o
        (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n) =
      (U_cont (gridTime hT.le hN n) -
        embedOpProd hΩ_meas hΩ_bdd hκ o
          (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)).1 := by
    rw [← fullDiscrReduced_fst hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n,
      Prod.fst_sub, embedOpProd_apply]
  have hfst : ‖(U_cont (gridTime hT.le hN n)).1 -
      embedOp hΩ_meas hΩ_bdd hκ o
        (fullDiscrSeq hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖ ≤
      ‖U_cont (gridTime hT.le hN n) -
        embedOpProd hΩ_meas hΩ_bdd hκ o
          (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d n)‖ := by
    rw [hsub]
    exact norm_fst_le _
  exact hfst.trans (Finset.le_sup' (f := fun m ↦
    ‖U_cont (gridTime hT.le hN m) -
      embedOpProd hΩ_meas hΩ_bdd hκ o
        (fullDiscrReduced hT.le th ω hΩ_bdd hκ o b_d hN u₀_d v₀_d m)‖) hn)

end TriangleAndProjection

section FullyDiscreteConvergence

variable {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {ω : ℝ → ℝ} (hω : IsConvergentKernel d δ ω)
  {T : ℝ} (hT : 0 < T) (th : StretchThresholds)
  {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_meas : MeasurableSet Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {κ_seq : ℕ → ℝ} (hκ_seq : ∀ k, 0 < κ_seq k)
  (hκ_tend : Tendsto κ_seq atTop (nhds 0))
  (o_seq : ℕ → EuclideanSpace ℝ (Fin d)) (N : ℕ → ℕ) (hN_pos : ∀ k, 1 ≤ N k)
  (hN_tendsto : Tendsto N atTop atTop)
  {b_cont : C(Set.Icc (0 : ℝ) T, SpatialLp d Ω)} {u₀_cont v₀_cont : SpatialLp d Ω}
  (b_d : ∀ k, C(Set.Icc (0 : ℝ) T, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k)))
  (u₀_d v₀_d : ∀ k, DiscrSpace hΩ_bdd (hκ_seq k) (o_seq k))

section QualitativeConvergence

include hd hω hΩ_meas hκ_tend hN_tendsto

/-- Convergence of the fully discrete first-order reduced scheme to the continuum reduced
peridynamic solution ($\rho = 1$) in the uniform discrete time norm over $[0, T]$ as
$N_k \to \infty$ and $\kappa_k \to 0^+$. -/
theorem tendsto_fullDiscrReduced_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont U_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) := by
  choose U_d hU_d using fun k ↦
    (existsUnique_semiDiscreteReducedSol hT one_pos th hω.toIsMonotoneKernel hΩ_meas hΩ_bdd
      (hκ_seq k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  have hsemi : Tendsto (fun k ↦ ‖U_cont.toContinuousMap -
      (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖)
      atTop (nhds 0) := by
    refine tendsto_semiDiscreteReducedSol_c0 hd hω hT one_pos th hΩ_meas hΩ_bdd hκ_seq o_seq
      b_cont u₀_cont v₀_cont b_d u₀_d v₀_d U_cont hU_cont U_d hU_d hκ_tend ?_ ?_ ?_
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hu₀).congr fun k ↦ norm_sub_rev _ _
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hv₀).congr fun k ↦ norm_sub_rev _ _
    · exact (tendsto_iff_norm_sub_tendsto_zero.mp hb).congr fun k ↦ norm_sub_rev _ _
  have hfull : Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
      ‖U_d k (gridTime hT.le (hN_pos k) n) -
        fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
          (hN_pos k) (u₀_d k) (v₀_d k) n‖))
      atTop (nhds 0) :=
    tendsto_semiDiscrete_sub_fullDiscr hT th hω.toIsMonotoneKernel hΩ_meas hΩ_bdd hκ_seq o_seq
      N hN_pos hN_tendsto u₀_d v₀_d b_d hu₀ hv₀ hb U_d hU_d
  have hsum : Tendsto (fun k ↦ ‖U_cont.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖ +
      Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_d k (gridTime hT.le (hN_pos k) n) -
          fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
            (hN_pos k) (u₀_d k) (v₀_d k) n‖))
      atTop (nhds 0) := by
    simpa only [add_zero] using hsemi.add hfull
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k ↦ sup_fullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (hN_pos k)
      (b_d k) (u₀_d k) (v₀_d k) U_cont)
    (fun k ↦ sup_fullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
      (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont (U_d k))

/-- Convergence of the fully discrete displacement sequence $\mathcal{K}_{\kappa_k}
\vec{u}_{\kappa_k}^{n, N_k}$ to the first component of the continuum reduced solution
($\rho = 1$). -/
theorem tendsto_fullDiscrSeq_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont U_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le (hN_pos k) n)).1 -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_fullDiscrReduced_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
      hN_tendsto b_d u₀_d v₀_d U_cont hU_cont hu₀ hv₀ hb)
    (fun k ↦ sup_fullDiscrSeq_nonneg hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (hN_pos k)
      (b_d k) (u₀_d k) (v₀_d k) U_cont)
    (fun k ↦ sup_fullDiscrSeq_le_sup_fullDiscrReduced hT th ω hΩ_meas hΩ_bdd (hκ_seq k)
      (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)

/-- Convergence of the fully discrete first-order reduced scheme to the reduced lift
`u_cont.toReduced` of a second-order continuum solution ($\rho = 1$). -/
theorem tendsto_fullDiscrReduced_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont.toReduced (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) :=
  tendsto_fullDiscrReduced_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont).mpr hu_cont)
    hu₀ hv₀ hb

/-- Convergence of the fully discrete displacement sequence $\mathcal{K}_{\kappa_k}
\vec{u}_{\kappa_k}^{n, N_k}$ to a second-order continuum solution ($\rho = 1$). -/
theorem tendsto_fullDiscrSeq_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont)
    (hu₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont))
    (hv₀ : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont))
    (hb : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont)) :
    Tendsto (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont (gridTime hT.le (hN_pos k) n) -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖))
      atTop (nhds 0) := by
  have h := tendsto_fullDiscrSeq_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont).mpr hu_cont)
    hu₀ hv₀ hb
  simpa only [C2Space.toReduced_apply] using h

end QualitativeConvergence

section ConvergenceRates

include hd hω hΩ_meas hκ_tend hN_tendsto

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
first-order reduced scheme toward the continuum reduced solution ($\rho = 1$) when the continuum
forcing is time-Lipschitz and the discrete input data converge at rate $\mathcal{O}(\kappa_k)$. -/
theorem isBigO_fullDiscrReduced_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont U_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_cont (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  choose U_d hU_d using fun k ↦
    (existsUnique_semiDiscreteReducedSol hT one_pos th hω.toIsMonotoneKernel hΩ_meas hΩ_bdd
      (hκ_seq k) (o_seq k) (b_d k) (u₀_d k) (v₀_d k)).exists
  have hu₀_tend : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k))
      atTop (nhds u₀_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hu₀_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hv₀_tend : Tendsto (fun k ↦ embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k))
      atTop (nhds v₀_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hv₀_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hb_tend : Tendsto (fun k ↦ embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k))
      atTop (nhds b_cont) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      ((hb_O.trans_tendsto hκ_tend).congr fun k ↦ norm_sub_rev _ _)
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖u₀_d k‖ + ‖v₀_d k‖ + ‖b_d k‖) :=
    bddAbove_range_semiDiscreteInput hΩ_bdd hκ_seq o_seq u₀_d v₀_d b_d hΩ_meas
      hu₀_tend hv₀_tend hb_tend
  have hκ_le : κ_seq =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    Asymptotics.isBigO_of_le atTop fun k ↦ by
      rw [Real.norm_of_nonneg (hκ_seq k).le,
        Real.norm_of_nonneg (add_nonneg (by positivity) (hκ_seq k).le)]
      exact le_add_of_nonneg_left (by positivity)
  have hsemi_O : (fun k ↦ ‖U_cont.toContinuousMap -
        (embedOpProdC1 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (U_d k)).toContinuousMap‖)
      =O[atTop] (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    (isBigO_semiDiscreteReducedSol_c0 hd hω hT one_pos th hΩ_meas hΩ_bdd hκ_seq o_seq
      b_cont u₀_cont v₀_cont b_d u₀_d v₀_d U_cont hU_cont U_d hU_d
      hu₀_O hv₀_O hb_O).trans hκ_le
  have hb_O' : (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k) - b_cont‖)
      =O[atTop] κ_seq :=
    (show (fun k ↦ ‖embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k) - b_cont‖) =
        (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖) from
      funext fun k ↦ norm_sub_rev _ _) ▸ hb_O
  have hfull_O : (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖U_d k (gridTime hT.le (hN_pos k) n) -
          fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
            (hN_pos k) (u₀_d k) (v₀_d k) n‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
    isBigO_semiDiscrete_sub_fullDiscr hT th hω.toIsMonotoneKernel hΩ_meas hΩ_bdd hκ_seq o_seq
      N hN_pos hN_tendsto u₀_d v₀_d b_d hbdd hb_lip
      (Eventually.of_forall fun k ↦ (hκ_seq k).le) hb_O' U_d hU_d
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_)
    (hsemi_O.add hfull_O)
  rw [Real.norm_of_nonneg (sup_fullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd (hκ_seq k)
      (o_seq k) (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (Finset.le_sup' (f := fun n ↦
      ‖U_d k (gridTime hT.le (hN_pos k) n) -
        fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
          (hN_pos k) (u₀_d k) (v₀_d k) n‖) (Finset.mem_range.mpr (Nat.zero_lt_succ (N k)))
        |>.trans' (norm_nonneg _)))]
  exact sup_fullDiscrReduced_sub_embed_le hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
    (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont (U_d k)

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
displacement sequence $\mathcal{K}_{\kappa_k} \vec{u}_{\kappa_k}^{n, N_k}$ toward the first
component of the continuum reduced solution ($\rho = 1$). -/
theorem isBigO_fullDiscrSeq_c0
    (U_cont : C1Space T (SpatialLp d Ω × SpatialLp d Ω))
    (hU_cont : IsReducedMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont U_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖(U_cont (gridTime hT.le (hN_pos k) n)).1 -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le atTop fun k ↦ ?_)
    (isBigO_fullDiscrReduced_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
      hN_tendsto b_d u₀_d v₀_d U_cont hU_cont hb_lip hu₀_O hv₀_O hb_O)
  rw [Real.norm_of_nonneg (sup_fullDiscrSeq_nonneg hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
      (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont),
    Real.norm_of_nonneg (sup_fullDiscrReduced_nonneg hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
      (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont)]
  exact sup_fullDiscrSeq_le_sup_fullDiscrReduced hT th ω hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
    (hN_pos k) (b_d k) (u₀_d k) (v₀_d k) U_cont

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
first-order reduced scheme toward the reduced lift `u_cont.toReduced` of a second-order
continuum solution ($\rho = 1$). -/
theorem isBigO_fullDiscrReduced_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont.toReduced (gridTime hT.le (hN_pos k) n) -
          embedOpProd hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrReduced hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) :=
  isBigO_fullDiscrReduced_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont).mpr hu_cont)
    hb_lip hu₀_O hv₀_O hb_O

/-- Quantitative $\mathcal{O}(1 / N_k + \kappa_k)$ convergence rate of the fully discrete
displacement sequence $\mathcal{K}_{\kappa_k} \vec{u}_{\kappa_k}^{n, N_k}$ toward a second-order
continuum solution ($\rho = 1$). -/
theorem isBigO_fullDiscrSeq_c0_of_secondOrder
    (u_cont : C2Space T (SpatialLp d Ω))
    (hu_cont : IsSecondOrderMemorySol hT.le 1
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont)
    {L_b : ℝ≥0} (hb_lip : LipschitzWith L_b b_cont)
    (hu₀_O : (fun k ↦ ‖u₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (u₀_d k)‖)
      =O[atTop] κ_seq)
    (hv₀_O : (fun k ↦ ‖v₀_cont - embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) (v₀_d k)‖)
      =O[atTop] κ_seq)
    (hb_O : (fun k ↦ ‖b_cont - embedOpC0 hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k) T (b_d k)‖)
      =O[atTop] κ_seq) :
    (fun k ↦ Finset.sup' (Finset.range (N k + 1)) (by simp) (fun n ↦
        ‖u_cont (gridTime hT.le (hN_pos k) n) -
          embedOp hΩ_meas hΩ_bdd (hκ_seq k) (o_seq k)
            (fullDiscrSeq hT.le th ω hΩ_bdd (hκ_seq k) (o_seq k) (b_d k)
              (hN_pos k) (u₀_d k) (v₀_d k) n)‖)) =O[atTop]
      (fun k ↦ 1 / (N k : ℝ) + κ_seq k) := by
  have h := isBigO_fullDiscrSeq_c0 hd hω hT th hΩ_meas hΩ_bdd hκ_seq hκ_tend o_seq N hN_pos
    hN_tendsto b_d u₀_d v₀_d u_cont.toReduced
    ((isReducedMemorySol_toReduced_iff hT.le one_pos
      (contOperator th hω.toIsAdmissibleKernel hT Ω) b_cont u₀_cont v₀_cont u_cont).mpr hu_cont)
    hb_lip hu₀_O hv₀_O hb_O
  simpa only [C2Space.toReduced_apply] using h

end ConvergenceRates

end FullyDiscreteConvergence

end Papers.arxiv_2610_13355
