module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandela B. Quashie, J. W. Burby, Andrew J.
   Christlieb, Qi Tang, "A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson
   System", arXiv:2605.21794, https://arxiv.org/abs/2605.21794v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21794.PhaseSpaceLiePoisson
public import Papers.arxiv_2605_21794.ScovelWeinsteinMap
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decorated Particle Initialization via Cluster Moment Expansion

This module formalizes Section 4 of Mandela B. Quashie, J. W. Burby, Andrew J. Christlieb, and
Qi Tang, *A Structure-Preserving Decorated Particle Method for the Vlasov-Poisson System*
(`arXiv:2605.21794v1`), under standard Lean axioms. Starting from an ensemble of $N_{\mathrm{PIC}}$
marker particles $\{(\overline{Q}_A, \overline{P}_A, \overline{\psi}^*_A)\}$ partitioned into
phase-space clusters $S_a$, we construct the monopole–dipole Scovel–Weinstein decorated particle
initial states $(Q_a, P_a, q^*_a, p^*_a, \psi^*_a) \in \mathcal{P}_2$ on both unbounded Euclidean
domains $\mathcal{Q} = \mathbb{R}^d$ and periodic torus domains $\mathcal{Q} = \mathbb{T}^d$.

## Main declarations

* `Papers.arxiv_2605_21794.clusterWeight`, `Papers.arxiv_2605_21794.clusterMeanQ`,
  `Papers.arxiv_2605_21794.clusterMeanP`, `Papers.arxiv_2605_21794.clusterSelectCentral`:
  cluster total weight, weighted phase-space mean $\overline{Z}_a$, and existence/selection of a
  central marker particle $A_0 \in S_a$ closest to $\overline{Z}_a$.
* `Papers.arxiv_2605_21794.euclideanClusterDisp`,
  `Papers.arxiv_2605_21794.initDecoratedCluster`, `Papers.arxiv_2605_21794.lumpingProcedure`:
  spatial and momentum dipole compression into `ReducedSWPhaseSpace d`, the decorated-particle
  clustering procedure, and global total weight conservation across partitioned clusters.
* `Papers.arxiv_2605_21794.clusterDecoratedPairing`,
  `Papers.arxiv_2605_21794.cluster_affine_moment_matching_iff`: first-order distributional
  pairing of a decorated particle and exact iff characterization of the monopole–dipole moments by
  matching all affine observables
  $h(q, p) = c + \langle \alpha, q \rangle + \langle \beta, p \rangle$.
* `Papers.arxiv_2605_21794.cluster_mean_placement_collapse`,
  `Papers.arxiv_2605_21794.cluster_zero_dipoles_iff_mean_placement`,
  `Papers.arxiv_2605_21794.cluster_two_particle_recovery`: collapse of $(p^*_a, q^*_a)$ to zero
  at the weighted cluster mean versus exact recovery of the second particle in a two-particle
  cluster anchored at the first particle.
* `Papers.arxiv_2605_21794.periodicClusterDisp`,
  `Papers.arxiv_2605_21794.periodicClusterDispTorus`,
  `Papers.arxiv_2605_21794.cluster_fourier_moment_matching_iff`,
  `Papers.arxiv_2605_21794.periodicClusterDisp_sub_euclidean_le`: periodic Fourier-moment
  displacement on $\mathbb{T}^d$, iff characterization via fundamental sine and momentum modes,
  manifest $L\mathbb{Z}^d$-periodicity and descent to $(\mathbb{R}/L\mathbb{Z})^d$, and cubic
  narrow-cluster error bound against `euclideanClusterDisp`.

## Source correspondence

* `main.tex`, lines 391–448: unbounded
  $\mathcal{Q} = \mathbb{R}^d$ initialization, affine Taylor moment matching, lumping procedure,
  mean-placement collapse, and two-particle recovery.
* `main.tex`, lines 451–473: periodic $\mathcal{Q} = \mathbb{T}^d$
  Fourier-moment initialization, periodicity, and narrow-cluster asymptotic consistency.

## Formalization notes

* In `main.tex`, line 447, the heuristic discussion of a two-particle cluster anchored at
  $(\overline{Q}_1, \overline{P}_1)$ writes $(\overline{Q}_2, \overline{P}_2) \approx
  (Q_a + p^*_a, P_a - q^*_a)$. Because `eq:moment-def` (`main.tex`, lines 413–417) defines
  $p^*_a = \overline{\psi}^*_2 (Q_a - \overline{Q}_2)$ and
  $q^*_a = -\overline{\psi}^*_2 (P_a - \overline{P}_2)$, even at unit weight
  $\overline{\psi}^*_2 = 1$ the signs are reversed ($(\overline{Q}_2, \overline{P}_2) =
  (Q_a - p^*_a, P_a + q^*_a)$, witnessed by
  `two_particle_recovery_sign_and_weight_counterexample`), and for general $\overline{\psi}^*_2 \ne
  0$ exact recovery divides by $\overline{\psi}^*_2$ (`cluster_two_particle_recovery`).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2605_21794

/-! ### Section 1: Cluster weights, weighted means, and central marker selection -/

/-- Total marker weight $\psi^*_a = \sum_{A \in S} \overline{\psi}^*_A$ of a cluster $S$. -/
def clusterWeight {ι : Type*} (ψBar : ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ A ∈ S, ψBar A

lemma clusterWeight_def {ι : Type*} (ψBar : ι → ℝ) (S : Finset ι) :
    clusterWeight ψBar S = ∑ A ∈ S, ψBar A := rfl

@[simp, grind =]
lemma clusterWeight_empty {ι : Type*} (ψBar : ι → ℝ) :
    clusterWeight ψBar (∅ : Finset ι) = 0 := by
  simp [clusterWeight]

@[simp, grind =]
lemma clusterWeight_singleton {ι : Type*} (ψBar : ι → ℝ) (A : ι) :
    clusterWeight ψBar {A} = ψBar A := by
  simp [clusterWeight]

lemma clusterWeight_insert {ι : Type*} [DecidableEq ι] (ψBar : ι → ℝ) {A : ι} {S : Finset ι}
    (hA : A ∉ S) :
    clusterWeight ψBar (insert A S) = ψBar A + clusterWeight ψBar S :=
  Finset.sum_insert hA

lemma clusterWeight_union_disjoint {ι : Type*} [DecidableEq ι] (ψBar : ι → ℝ) {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) :
    clusterWeight ψBar (S₁ ∪ S₂) = clusterWeight ψBar S₁ + clusterWeight ψBar S₂ :=
  Finset.sum_union hdisj

lemma clusterWeight_nonneg {ι : Type*} {ψBar : ι → ℝ} {S : Finset ι}
    (hψ : ∀ A ∈ S, 0 ≤ ψBar A) :
    0 ≤ clusterWeight ψBar S :=
  Finset.sum_nonneg hψ

lemma clusterWeight_pos {ι : Type*} {ψBar : ι → ℝ} {S : Finset ι}
    (hS : S.Nonempty) (hψ : ∀ A ∈ S, 0 < ψBar A) :
    0 < clusterWeight ψBar S :=
  Finset.sum_pos hψ hS

/-- Partition additivity of cluster weights over a pairwise-disjoint family of clusters. -/
theorem clusterWeight_biUnion {ι κ : Type*} [DecidableEq ι] (ψBar : ι → ℝ) (I : Finset κ)
    (S : κ → Finset ι) (hdisj : (I : Set κ).PairwiseDisjoint S) :
    ∑ a ∈ I, clusterWeight ψBar (S a) = clusterWeight ψBar (I.biUnion S) :=
  (Finset.sum_biUnion hdisj).symm

/-- Weighted spatial cluster mean
$\overline{Q}_S = (\sum_{A \in S} \overline{\psi}^*_A)^{-1} \sum_{A \in S} \overline{\psi}^*_A
\overline{Q}_A$. -/
def clusterMeanQ {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ)
    (S : Finset ι) : EuclideanSpace ℝ (Fin d) :=
  (clusterWeight ψBar S)⁻¹ • ∑ A ∈ S, ψBar A • QBar A

/-- Weighted momentum cluster mean
$\overline{P}_S = (\sum_{A \in S} \overline{\psi}^*_A)^{-1} \sum_{A \in S} \overline{\psi}^*_A
\overline{P}_A$. -/
def clusterMeanP {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ)
    (S : Finset ι) : EuclideanSpace ℝ (Fin d) :=
  (clusterWeight ψBar S)⁻¹ • ∑ A ∈ S, ψBar A • PBar A

/-- Combined weighted phase-space mean $\overline{Z}_S = (\overline{Q}_S, \overline{P}_S)$. -/
def clusterMeanZ {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ)
    (S : Finset ι) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (clusterMeanQ QBar ψBar S, clusterMeanP PBar ψBar S)

lemma clusterMeanQ_def {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ)
    (S : Finset ι) :
    clusterMeanQ QBar ψBar S = (clusterWeight ψBar S)⁻¹ • ∑ A ∈ S, ψBar A • QBar A := rfl

lemma clusterMeanP_def {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ)
    (S : Finset ι) :
    clusterMeanP PBar ψBar S = (clusterWeight ψBar S)⁻¹ • ∑ A ∈ S, ψBar A • PBar A := rfl

@[simp, grind =]
lemma clusterMeanZ_fst {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) :
    (clusterMeanZ QBar PBar ψBar S).1 = clusterMeanQ QBar ψBar S := rfl

@[simp, grind =]
lemma clusterMeanZ_snd {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) :
    (clusterMeanZ QBar PBar ψBar S).2 = clusterMeanP PBar ψBar S := rfl

lemma clusterWeight_smul_clusterMeanQ {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) {S : Finset ι} (hw : clusterWeight ψBar S ≠ 0) :
    clusterWeight ψBar S • clusterMeanQ QBar ψBar S = ∑ A ∈ S, ψBar A • QBar A := by
  rw [clusterMeanQ_def, smul_smul, mul_inv_cancel₀ hw, one_smul]

lemma clusterWeight_smul_clusterMeanP {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) {S : Finset ι} (hw : clusterWeight ψBar S ≠ 0) :
    clusterWeight ψBar S • clusterMeanP PBar ψBar S = ∑ A ∈ S, ψBar A • PBar A := by
  rw [clusterMeanP_def, smul_smul, mul_inv_cancel₀ hw, one_smul]

lemma clusterMeanQ_singleton {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d))
    {ψBar : ι → ℝ} {A : ι} (hA : ψBar A ≠ 0) :
    clusterMeanQ QBar ψBar {A} = QBar A := by
  rw [clusterMeanQ_def, clusterWeight_singleton, Finset.sum_singleton, smul_smul,
    inv_mul_cancel₀ hA, one_smul]

lemma clusterMeanP_singleton {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d))
    {ψBar : ι → ℝ} {A : ι} (hA : ψBar A ≠ 0) :
    clusterMeanP PBar ψBar {A} = PBar A :=
  clusterMeanQ_singleton PBar hA

/-- Translation equivariance of the weighted spatial cluster mean when total cluster weight is
nonzero. -/
theorem clusterMeanQ_add_const {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) {S : Finset ι} (hw : clusterWeight ψBar S ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    clusterMeanQ (fun A ↦ QBar A + v) ψBar S = clusterMeanQ QBar ψBar S + v := by
  simp only [clusterMeanQ_def, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← clusterWeight_def, smul_smul, inv_mul_cancel₀ hw, one_smul]

/-- Convex localization bound: if all cluster weights are nonnegative with positive sum and every
marker lies within radius $R$ of $q_0$, then `clusterMeanQ` also lies within radius $R$ of $q_0$. -/
theorem clusterMeanQ_dist_le {ι : Type*} {d : ℕ} (QBar : ι → EuclideanSpace ℝ (Fin d))
    {ψBar : ι → ℝ} {S : Finset ι} (hψ : ∀ A ∈ S, 0 ≤ ψBar A)
    (hw : 0 < clusterWeight ψBar S) {q₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : ∀ A ∈ S, ‖QBar A - q₀‖ ≤ R) :
    ‖clusterMeanQ QBar ψBar S - q₀‖ ≤ R := by
  have hdiff : clusterMeanQ QBar ψBar S - q₀ =
      (clusterWeight ψBar S)⁻¹ • ∑ A ∈ S, ψBar A • (QBar A - q₀) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← clusterWeight_def,
      smul_smul, inv_mul_cancel₀ hw.ne', one_smul, clusterMeanQ_def]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  calc (clusterWeight ψBar S)⁻¹ * ‖∑ A ∈ S, ψBar A • (QBar A - q₀)‖
      ≤ (clusterWeight ψBar S)⁻¹ * ∑ A ∈ S, ‖ψBar A • (QBar A - q₀)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le S _) (inv_nonneg.mpr hw.le)
    _ ≤ (clusterWeight ψBar S)⁻¹ * ∑ A ∈ S, ψBar A * R := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A hA ↦ ?_) (inv_nonneg.mpr hw.le)
        rw [norm_smul, Real.norm_of_nonneg (hψ A hA)]
        exact mul_le_mul_of_nonneg_left (hR A hA) (hψ A hA)
    _ = R := by
        rw [← Finset.sum_mul, ← clusterWeight_def, inv_mul_cancel_left₀ hw.ne']

/-- Squared Euclidean phase-space distance from marker $A$ to the cluster mean $\overline{Z}_S$. -/
def clusterMeanSqDist {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (A : ι) : ℝ :=
  ‖QBar A - clusterMeanQ QBar ψBar S‖ ^ 2 + ‖PBar A - clusterMeanP PBar ψBar S‖ ^ 2

/-- Euclidean phase-space distance from marker $A$ to the cluster mean $\overline{Z}_S$. -/
def clusterMeanDist {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (A : ι) : ℝ :=
  Real.sqrt (clusterMeanSqDist QBar PBar ψBar S A)

lemma clusterMeanSqDist_nonneg {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (A : ι) :
    0 ≤ clusterMeanSqDist QBar PBar ψBar S A :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Every nonempty cluster $S$ contains a marker particle $A_0 \in S$ minimizing the Euclidean
phase-space distance (and squared distance) to the weighted cluster mean $\overline{Z}_S$. -/
theorem cluster_exists_central_particle {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    ∃ A₀ ∈ S,
      (∀ A ∈ S, clusterMeanSqDist QBar PBar ψBar S A₀ ≤ clusterMeanSqDist QBar PBar ψBar S A) ∧
      (∀ A ∈ S, clusterMeanDist QBar PBar ψBar S A₀ ≤ clusterMeanDist QBar PBar ψBar S A) := by
  obtain ⟨A₀, hA₀, hmin⟩ :=
    Finset.exists_min_image S (clusterMeanSqDist QBar PBar ψBar S) hS
  exact ⟨A₀, hA₀, hmin, fun A hA ↦ Real.sqrt_le_sqrt (hmin A hA)⟩

/-- Canonical choice of a central marker particle $A_0 \in S$ closest to $\overline{Z}_S$ for a
nonempty cluster $S$. -/
def clusterSelectCentral {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) : ι :=
  (Finset.exists_min_image S (clusterMeanSqDist QBar PBar ψBar S) hS).choose

/-- The selected central marker `clusterSelectCentral` belongs to the cluster $S$. -/
theorem clusterSelectCentral_mem {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    clusterSelectCentral QBar PBar ψBar S hS ∈ S :=
  (Finset.exists_min_image S (clusterMeanSqDist QBar PBar ψBar S) hS).choose_spec.1

/-- Squared distance minimality of `clusterSelectCentral` among all markers in $S$. -/
theorem clusterSelectCentral_sqDist_le {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    {A : ι} (hA : A ∈ S) :
    clusterMeanSqDist QBar PBar ψBar S (clusterSelectCentral QBar PBar ψBar S hS) ≤
      clusterMeanSqDist QBar PBar ψBar S A :=
  (Finset.exists_min_image S (clusterMeanSqDist QBar PBar ψBar S) hS).choose_spec.2 A hA

/-- Euclidean distance minimality of `clusterSelectCentral` among all markers in $S$. -/
theorem clusterSelectCentral_dist_le {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι) (hS : S.Nonempty)
    {A : ι} (hA : A ∈ S) :
    clusterMeanDist QBar PBar ψBar S (clusterSelectCentral QBar PBar ψBar S hS) ≤
      clusterMeanDist QBar PBar ψBar S A :=
  Real.sqrt_le_sqrt (clusterSelectCentral_sqDist_le QBar PBar ψBar S hS hA)

/-! ### Section 2: Unbounded $\mathcal{Q} = \mathbb{R}^d$ moment compression and lumping -/

/-- Unbounded Euclidean spatial displacement $c(Q_a, \overline{Q}_A) = Q_a - \overline{Q}_A$ on
$\mathcal{Q} = \mathbb{R}^d$. -/
def euclideanClusterDisp {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Q_a - Q_A

lemma euclideanClusterDisp_def {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    euclideanClusterDisp Q_a Q_A = Q_a - Q_A := rfl

@[simp, grind =]
lemma euclideanClusterDisp_self {d : ℕ} (Q_a : EuclideanSpace ℝ (Fin d)) :
    euclideanClusterDisp Q_a Q_a = 0 :=
  sub_self Q_a

lemma euclideanClusterDisp_swap {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    euclideanClusterDisp Q_A Q_a = -euclideanClusterDisp Q_a Q_A :=
  (neg_sub Q_a Q_A).symm

/-- Spatial dipole moment $p^*_a = \sum_{A \in S} \overline{\psi}^*_A\,c(Q_a, \overline{Q}_A)$
carried by a decorated particle anchored at $Q_a$. -/
def clusterSpatialDipole {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ A ∈ S, ψBar A • disp Q_a (QBar A)

/-- Momentum dipole moment $q^*_a = -\sum_{A \in S} \overline{\psi}^*_A\,(P_a - \overline{P}_A)$
carried by a decorated particle anchored at $P_a$. -/
def clusterMomentumDipole {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (P_a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -∑ A ∈ S, ψBar A • (P_a - PBar A)

lemma clusterSpatialDipole_def {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a : EuclideanSpace ℝ (Fin d)) :
    clusterSpatialDipole disp QBar ψBar S Q_a = ∑ A ∈ S, ψBar A • disp Q_a (QBar A) := rfl

lemma clusterMomentumDipole_def {ι : Type*} {d : ℕ} (PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι) (P_a : EuclideanSpace ℝ (Fin d)) :
    clusterMomentumDipole PBar ψBar S P_a = -∑ A ∈ S, ψBar A • (P_a - PBar A) := rfl

/-- Monopole–dipole moment compression of a marker cluster $S$ about anchor $(Q_a, P_a)$ into a
single decorated particle $(Q_a, P_a, q^*_a, p^*_a, \psi^*_a) \in \mathcal{P}_2$. -/
def initDecoratedCluster {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) : ReducedSWPhaseSpace d :=
  ReducedSWPhaseSpace.mk Q_a P_a
    (clusterMomentumDipole PBar ψBar S P_a)
    (clusterSpatialDipole disp QBar ψBar S Q_a)
    (clusterWeight ψBar S)

lemma initDecoratedCluster_def {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    initDecoratedCluster disp QBar PBar ψBar S Q_a P_a =
      ReducedSWPhaseSpace.mk Q_a P_a
        (clusterMomentumDipole PBar ψBar S P_a)
        (clusterSpatialDipole disp QBar ψBar S Q_a)
        (clusterWeight ψBar S) := rfl

@[simp, grind =]
lemma initDecoratedCluster_Q {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (initDecoratedCluster disp QBar PBar ψBar S Q_a P_a).Q = Q_a := rfl

@[simp, grind =]
lemma initDecoratedCluster_P {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (initDecoratedCluster disp QBar PBar ψBar S Q_a P_a).P = P_a := rfl

@[simp, grind =]
lemma initDecoratedCluster_qStar {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (initDecoratedCluster disp QBar PBar ψBar S Q_a P_a).qStar =
      clusterMomentumDipole PBar ψBar S P_a := rfl

@[simp, grind =]
lemma initDecoratedCluster_pStar {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (initDecoratedCluster disp QBar PBar ψBar S Q_a P_a).pStar =
      clusterSpatialDipole disp QBar ψBar S Q_a := rfl

@[simp, grind =]
lemma initDecoratedCluster_ψStar {ι : Type*} {d : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (initDecoratedCluster disp QBar PBar ψBar S Q_a P_a).ψStar = clusterWeight ψBar S := rfl

/-- Decorated particle lumping procedure compressing $N_{\mathrm{PIC}}$ marker particles grouped
into $N_p$ clusters $S_a$, skipping empty clusters and anchoring each nonempty cluster at a
selected central marker $A_0 \in S_a$. -/
def lumpingProcedure {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC))
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC) :
    List (ReducedSWPhaseSpace d) :=
  (List.finRange N_p).filterMap fun a ↦
    if h : (S a).Nonempty then
      let A₀ := selectCentral a h
      some (initDecoratedCluster disp QBar PBar ψBar (S a) (QBar A₀) (PBar A₀))
    else
      none

/-- Specialization of `lumpingProcedure` using the closest-to-mean selector
`clusterSelectCentral` on every nonempty cluster. -/
def lumpingProcedureClosestMean {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC)) :
    List (ReducedSWPhaseSpace d) :=
  lumpingProcedure disp QBar PBar ψBar S
    (fun a h ↦ clusterSelectCentral QBar PBar ψBar (S a) h)

/-- Indexed $N_p$-decorated-particle initialization in `MultiParticleSWPhaseSpace N_p d` when all
$N_p$ clusters are nonempty. -/
def lumpingMultiParticle {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC)) (hS : ∀ a : Fin N_p, (S a).Nonempty)
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC) :
    MultiParticleSWPhaseSpace N_p d :=
  fun a ↦
    let A₀ := selectCentral a (hS a)
    initDecoratedCluster disp QBar PBar ψBar (S a) (QBar A₀) (PBar A₀)

/-- Characterization of decorated particles produced by `lumpingProcedure`. -/
theorem mem_lumpingProcedure_iff {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC))
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC)
    (ζ : ReducedSWPhaseSpace d) :
    ζ ∈ lumpingProcedure disp QBar PBar ψBar S selectCentral ↔
      ∃ (a : Fin N_p) (h : (S a).Nonempty),
        ζ = initDecoratedCluster disp QBar PBar ψBar (S a)
          (QBar (selectCentral a h)) (PBar (selectCentral a h)) := by
  simp only [lumpingProcedure, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, hEq⟩
    split_ifs at hEq with h
    simp only [Option.some.injEq] at hEq
    exact ⟨a, h, hEq.symm⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨a, by simp [h]⟩

/-- Upper bound on the number of decorated particles emitted by `lumpingProcedure`. -/
theorem lumpingProcedure_length_le {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC))
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC) :
    (lumpingProcedure disp QBar PBar ψBar S selectCentral).length ≤ N_p := by
  calc (lumpingProcedure disp QBar PBar ψBar S selectCentral).length
      ≤ (List.finRange N_p).length := List.length_filterMap_le _ _
    _ = N_p := List.length_finRange

/-- When every cluster $S_a$ is nonempty, `lumpingProcedure` agrees with `List.ofFn` applied to
`lumpingMultiParticle`. -/
theorem lumpingProcedure_eq_ofFn_of_forall_nonempty {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC)) (hS : ∀ a : Fin N_p, (S a).Nonempty)
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC) :
    lumpingProcedure disp QBar PBar ψBar S selectCentral =
      List.ofFn (lumpingMultiParticle disp QBar PBar ψBar S hS selectCentral) := by
  dsimp only [lumpingProcedure]
  have hfm : (List.finRange N_p).filterMap (fun a ↦
      if h : (S a).Nonempty then
        some (initDecoratedCluster disp QBar PBar ψBar (S a)
          (QBar (selectCentral a h)) (PBar (selectCentral a h)))
      else none) =
      (List.finRange N_p).map (fun a ↦
        initDecoratedCluster disp QBar PBar ψBar (S a)
          (QBar (selectCentral a (hS a))) (PBar (selectCentral a (hS a)))) := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun a _ ↦ ?_
    simp [hS a]
  rw [hfm, List.ofFn_eq_map]
  rfl

/-- Skipping empty clusters in `lumpingProcedure` preserves the sum of all cluster weights. -/
theorem lumpingProcedure_sum_ψStar_eq_sum_clusterWeight {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC))
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC) :
    ((lumpingProcedure disp QBar PBar ψBar S selectCentral).map ReducedSWPhaseSpace.ψStar).sum =
      ∑ a : Fin N_p, clusterWeight ψBar (S a) := by
  dsimp only [lumpingProcedure]
  rw [List.map_filterMap]
  let f : Fin N_p → Option ℝ := fun a ↦
    Option.map ReducedSWPhaseSpace.ψStar
      (if h : (S a).Nonempty then
        some (initDecoratedCluster disp QBar PBar ψBar (S a)
          (QBar (selectCentral a h)) (PBar (selectCentral a h)))
      else none)
  have hsum : ∀ l : List (Fin N_p),
      (l.filterMap f).sum = (l.map fun a ↦ clusterWeight ψBar (S a)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        by_cases h : (S a).Nonempty
        · have hfa : f a = some (clusterWeight ψBar (S a)) := by simp [f, h]
          rw [List.filterMap_cons_some hfa, List.map_cons, List.sum_cons, List.sum_cons, ih]
        · have hfa : f a = none := by simp [f, h]
          have hempty : S a = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          rw [List.filterMap_cons_none hfa, List.map_cons, List.sum_cons, hempty,
            clusterWeight_empty, zero_add, ih]
  rw [hsum, ← Fin.sum_univ_def]

/-- **Global total weight conservation** for `lumpingProcedure`: when the clusters $S_a$ partition
`Fin N_PIC`, the sum of decorated-particle weights equals the total PIC marker weight
$\sum_A \overline{\psi}^*_A$. -/
theorem lumpingProcedure_total_weight_conservation {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC))
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC)
    (hdisj : ((Finset.univ : Finset (Fin N_p)) : Set (Fin N_p)).PairwiseDisjoint S)
    (hcov : Finset.univ.biUnion S = Finset.univ) :
    ((lumpingProcedure disp QBar PBar ψBar S selectCentral).map ReducedSWPhaseSpace.ψStar).sum =
      ∑ A : Fin N_PIC, ψBar A := by
  rw [lumpingProcedure_sum_ψStar_eq_sum_clusterWeight, clusterWeight_biUnion ψBar _ S hdisj, hcov,
    clusterWeight_def]

/-- Global total weight conservation for `lumpingMultiParticle` on a partition into nonempty
clusters. -/
theorem lumpingMultiParticle_total_weight_conservation {d N_PIC N_p : ℕ}
    (disp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (QBar PBar : Fin N_PIC → EuclideanSpace ℝ (Fin d)) (ψBar : Fin N_PIC → ℝ)
    (S : Fin N_p → Finset (Fin N_PIC)) (hS : ∀ a : Fin N_p, (S a).Nonempty)
    (selectCentral : ∀ a : Fin N_p, (S a).Nonempty → Fin N_PIC)
    (hdisj : ((Finset.univ : Finset (Fin N_p)) : Set (Fin N_p)).PairwiseDisjoint S)
    (hcov : Finset.univ.biUnion S = Finset.univ) :
    ∑ a : Fin N_p, (lumpingMultiParticle disp QBar PBar ψBar S hS selectCentral a).ψStar =
      ∑ A : Fin N_PIC, ψBar A := by
  simp only [lumpingMultiParticle, initDecoratedCluster_ψStar]
  rw [clusterWeight_biUnion ψBar _ S hdisj, hcov, clusterWeight_def]

/-! ### Section 3: Distributional pairing, exact affine matching, mean collapse, and 2-particle
recovery -/

/-- Empirical cluster pairing $\sum_{A \in S} \overline{\psi}^*_A\,h(\overline{Q}_A,
\overline{P}_A)$ of a phase-space observable $h$. -/
def clusterEmpiricalPairing {ι : Type*} {d : ℕ} (QBar PBar : ι → EuclideanSpace ℝ (Fin d))
    (ψBar : ι → ℝ) (S : Finset ι)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ A ∈ S, ψBar A * h (QBar A, PBar A)

/-- Spatial gradient $\nabla_q h(q, p) \in \mathbb{R}^d$ of a phase-space observable (definitional
alias of `phaseGradQ`). -/
abbrev clusterObsGradQ {d : ℕ} (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phaseGradQ h z

/-- Momentum gradient $\nabla_p h(q, p) \in \mathbb{R}^d$ of a phase-space observable
(definitional alias of `phaseGradP`). -/
abbrev clusterObsGradP {d : ℕ} (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  phaseGradP h z

/-- Distributional pairing of a single monopole–dipole decorated particle
$\psi^* \delta_{(Q,P)} + p^* \cdot \nabla_q \delta_{(Q,P)} - q^* \cdot \nabla_p \delta_{(Q,P)}$
against a $C^1$ phase-space test function $h$:
$\psi^* h(Q, P) - \langle p^*, \nabla_q h(Q, P) \rangle + \langle q^*, \nabla_p h(Q, P) \rangle$. -/
def clusterDecoratedPairing {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ζ.ψStar * h (ζ.Q, ζ.P) -
    inner ℝ ζ.pStar (phaseGradQ h (ζ.Q, ζ.P)) +
    inner ℝ ζ.qStar (phaseGradP h (ζ.Q, ζ.P))

lemma clusterDecoratedPairing_def {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    clusterDecoratedPairing ζ h =
      ζ.ψStar * h (ζ.Q, ζ.P) -
        inner ℝ ζ.pStar (phaseGradQ h (ζ.Q, ζ.P)) +
        inner ℝ ζ.qStar (phaseGradP h (ζ.Q, ζ.P)) := rfl

/-- Exact agreement between `clusterDecoratedPairing` and `reducedSWGamma2` ($\Gamma_2 :
\mathcal{P}_2 \to \mathfrak{g}^*$) on smooth observables $h \in \mathfrak{g}$. -/
@[simp]
theorem clusterDecoratedPairing_eq_reducedSWGamma2 {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (h : PhaseSpaceObservable d) :
    clusterDecoratedPairing ζ h.val = reducedSWGamma2 ζ h := by
  rw [clusterDecoratedPairing_def, reducedSWGamma2_apply]

/-- General affine test observable $h(q, p) = c + \langle \alpha, q \rangle +
\langle \beta, p \rangle$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
def clusterAffineTest {d : ℕ} (c : ℝ) (α β : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  c + inner ℝ α z.1 + inner ℝ β z.2

@[simp, grind =]
lemma clusterAffineTest_apply {d : ℕ} (c : ℝ) (α β : EuclideanSpace ℝ (Fin d))
    (q p : EuclideanSpace ℝ (Fin d)) :
    clusterAffineTest c α β (q, p) = c + inner ℝ α q + inner ℝ β p := rfl

private lemma hasFDerivAt_clusterAffineTest {d : ℕ} (c : ℝ) (α β : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (clusterAffineTest c α β)
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) α).comp
          (ContinuousLinearMap.fst ℝ _ _)) +
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) β).comp
          (ContinuousLinearMap.snd ℝ _ _))) z := by
  let L₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) α).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) β).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have heq : clusterAffineTest c α β = fun w ↦ c + (L₁ + L₂) w := by
    funext w
    simp [clusterAffineTest, L₁, L₂, add_assoc]
  rw [heq]
  exact (L₁ + L₂).hasFDerivAt.const_add c

@[simp]
lemma clusterObsGradQ_affine {d : ℕ} (c : ℝ) (α β : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    clusterObsGradQ (clusterAffineTest c α β) z = α := by
  apply ext_inner_right ℝ
  intro v
  rw [clusterObsGradQ, inner_phaseGradQ_left,
    (hasFDerivAt_clusterAffineTest c α β z).fderiv]
  simp

@[simp]
lemma clusterObsGradP_affine {d : ℕ} (c : ℝ) (α β : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    clusterObsGradP (clusterAffineTest c α β) z = β := by
  apply ext_inner_right ℝ
  intro v
  rw [clusterObsGradP, inner_phaseGradP_left,
    (hasFDerivAt_clusterAffineTest c α β z).fderiv]
  simp

@[simp]
theorem clusterDecoratedPairing_affine {d : ℕ} (ζ : ReducedSWPhaseSpace d) (c : ℝ)
    (α β : EuclideanSpace ℝ (Fin d)) :
    clusterDecoratedPairing ζ (clusterAffineTest c α β) =
      ζ.ψStar * (c + inner ℝ α ζ.Q + inner ℝ β ζ.P) -
        inner ℝ ζ.pStar α + inner ℝ ζ.qStar β := by
  simp [clusterDecoratedPairing]

/-- **Exact affine moment matching characterization**: a decorated particle $\zeta \in
\mathcal{P}_2$ matches the empirical cluster sum on every affine test function
$h(q, p) = c + \langle \alpha, q \rangle + \langle \beta, p \rangle$ if and only if its monopole and
dipole moments $(\psi^*, p^*, q^*)$ are given by `clusterWeight`, `clusterSpatialDipole
euclideanClusterDisp`, and `clusterMomentumDipole`. -/
theorem cluster_affine_moment_matching_iff {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (ζ : ReducedSWPhaseSpace d) :
    (∀ (c : ℝ) (α β : EuclideanSpace ℝ (Fin d)),
        clusterEmpiricalPairing QBar PBar ψBar S (clusterAffineTest c α β) =
          clusterDecoratedPairing ζ (clusterAffineTest c α β)) ↔
      (ζ.ψStar = clusterWeight ψBar S ∧
        ζ.pStar = clusterSpatialDipole euclideanClusterDisp QBar ψBar S ζ.Q ∧
        ζ.qStar = clusterMomentumDipole PBar ψBar S ζ.P) := by
  constructor
  · intro hall
    have hψ : ζ.ψStar = clusterWeight ψBar S := by
      have h1 := hall 1 0 0
      simp only [clusterEmpiricalPairing, clusterDecoratedPairing_affine, clusterAffineTest_apply,
        inner_zero_left, inner_zero_right, add_zero, mul_one, sub_zero] at h1
      exact h1.symm
    have hp : ζ.pStar = clusterSpatialDipole euclideanClusterDisp QBar ψBar S ζ.Q := by
      apply ext_inner_right ℝ
      intro α
      have hα := hall 0 α 0
      simp only [clusterEmpiricalPairing, clusterDecoratedPairing_affine, clusterAffineTest_apply,
        zero_add, inner_zero_left, inner_zero_right, add_zero, hψ] at hα
      rw [clusterSpatialDipole_def, sum_inner]
      have hsum : (∑ A ∈ S, inner ℝ (ψBar A • euclideanClusterDisp ζ.Q (QBar A)) α) =
          clusterWeight ψBar S * inner ℝ α ζ.Q - ∑ A ∈ S, ψBar A * inner ℝ α (QBar A) := by
        calc (∑ A ∈ S, inner ℝ (ψBar A • euclideanClusterDisp ζ.Q (QBar A)) α)
            = ∑ A ∈ S, (ψBar A * inner ℝ α ζ.Q - ψBar A * inner ℝ α (QBar A)) := by
                refine Finset.sum_congr rfl fun A _ ↦ ?_
                rw [euclideanClusterDisp_def, real_inner_smul_left, inner_sub_left,
                  real_inner_comm ζ.Q α, real_inner_comm (QBar A) α, mul_sub]
          _ = clusterWeight ψBar S * inner ℝ α ζ.Q - ∑ A ∈ S, ψBar A * inner ℝ α (QBar A) := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, clusterWeight_def]
      linarith
    have hq : ζ.qStar = clusterMomentumDipole PBar ψBar S ζ.P := by
      apply ext_inner_right ℝ
      intro β
      have hβ := hall 0 0 β
      simp only [clusterEmpiricalPairing, clusterDecoratedPairing_affine, clusterAffineTest_apply,
        zero_add, inner_zero_left, inner_zero_right, sub_zero, hψ] at hβ
      rw [clusterMomentumDipole_def, inner_neg_left, sum_inner]
      have hsum : (∑ A ∈ S, inner ℝ (ψBar A • (ζ.P - PBar A)) β) =
          clusterWeight ψBar S * inner ℝ β ζ.P - ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
        calc (∑ A ∈ S, inner ℝ (ψBar A • (ζ.P - PBar A)) β)
            = ∑ A ∈ S, (ψBar A * inner ℝ β ζ.P - ψBar A * inner ℝ β (PBar A)) := by
                refine Finset.sum_congr rfl fun A _ ↦ ?_
                rw [real_inner_smul_left, inner_sub_left,
                  real_inner_comm ζ.P β, real_inner_comm (PBar A) β, mul_sub]
          _ = clusterWeight ψBar S * inner ℝ β ζ.P - ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, clusterWeight_def]
      linarith
    exact ⟨hψ, hp, hq⟩
  · rintro ⟨hψ, hp, hq⟩ c α β
    rw [clusterDecoratedPairing_affine, hψ, hp, hq, clusterEmpiricalPairing,
      clusterSpatialDipole_def, clusterMomentumDipole_def, inner_neg_left, sum_inner, sum_inner]
    have hsum1 : (∑ A ∈ S, inner ℝ (ψBar A • euclideanClusterDisp ζ.Q (QBar A)) α) =
        clusterWeight ψBar S * inner ℝ α ζ.Q - ∑ A ∈ S, ψBar A * inner ℝ α (QBar A) := by
      calc (∑ A ∈ S, inner ℝ (ψBar A • euclideanClusterDisp ζ.Q (QBar A)) α)
          = ∑ A ∈ S, (ψBar A * inner ℝ α ζ.Q - ψBar A * inner ℝ α (QBar A)) := by
              refine Finset.sum_congr rfl fun A _ ↦ ?_
              rw [euclideanClusterDisp_def, real_inner_smul_left, inner_sub_left,
                real_inner_comm ζ.Q α, real_inner_comm (QBar A) α, mul_sub]
        _ = clusterWeight ψBar S * inner ℝ α ζ.Q - ∑ A ∈ S, ψBar A * inner ℝ α (QBar A) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, clusterWeight_def]
    have hsum2 : (∑ A ∈ S, inner ℝ (ψBar A • (ζ.P - PBar A)) β) =
        clusterWeight ψBar S * inner ℝ β ζ.P - ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
      calc (∑ A ∈ S, inner ℝ (ψBar A • (ζ.P - PBar A)) β)
          = ∑ A ∈ S, (ψBar A * inner ℝ β ζ.P - ψBar A * inner ℝ β (PBar A)) := by
              refine Finset.sum_congr rfl fun A _ ↦ ?_
              rw [real_inner_smul_left, inner_sub_left,
                real_inner_comm ζ.P β, real_inner_comm (PBar A) β, mul_sub]
        _ = clusterWeight ψBar S * inner ℝ β ζ.P - ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, clusterWeight_def]
    have hlhs : (∑ A ∈ S, ψBar A * clusterAffineTest c α β (QBar A, PBar A)) =
        clusterWeight ψBar S * c + (∑ A ∈ S, ψBar A * inner ℝ α (QBar A)) +
          ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
      calc (∑ A ∈ S, ψBar A * clusterAffineTest c α β (QBar A, PBar A))
          = ∑ A ∈ S, (ψBar A * c + ψBar A * inner ℝ α (QBar A) +
              ψBar A * inner ℝ β (PBar A)) := by
                refine Finset.sum_congr rfl fun A _ ↦ ?_
                rw [clusterAffineTest_apply]
                ring
        _ = clusterWeight ψBar S * c + (∑ A ∈ S, ψBar A * inner ℝ α (QBar A)) +
              ∑ A ∈ S, ψBar A * inner ℝ β (PBar A) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                  clusterWeight_def]
    rw [hlhs, hsum1, hsum2]
    ring

/-- **Mean-placement collapse and iff characterization**: when `clusterWeight ψBar S ≠ 0`, both
dipole moments $(p^*_a, q^*_a)$ of `initDecoratedCluster euclideanClusterDisp` vanish if and only if
the anchor $(Q_a, P_a)$ coincides with the weighted cluster mean
$(\overline{Q}_S, \overline{P}_S)$. -/
theorem cluster_zero_dipoles_iff_mean_placement {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) {S : Finset ι}
    (hw : clusterWeight ψBar S ≠ 0) (Q_a P_a : EuclideanSpace ℝ (Fin d)) :
    (let ζ := initDecoratedCluster euclideanClusterDisp QBar PBar ψBar S Q_a P_a;
      ζ.pStar = 0 ∧ ζ.qStar = 0) ↔
      (Q_a = clusterMeanQ QBar ψBar S ∧ P_a = clusterMeanP PBar ψBar S) := by
  have hp_expand : clusterSpatialDipole euclideanClusterDisp QBar ψBar S Q_a =
      clusterWeight ψBar S • Q_a - ∑ A ∈ S, ψBar A • QBar A := by
    simp only [clusterSpatialDipole_def, euclideanClusterDisp_def, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, clusterWeight_def]
  have hq_expand : clusterMomentumDipole PBar ψBar S P_a =
      (∑ A ∈ S, ψBar A • PBar A) - clusterWeight ψBar S • P_a := by
    simp only [clusterMomentumDipole_def, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, clusterWeight_def, neg_sub]
  simp only [initDecoratedCluster_pStar, initDecoratedCluster_qStar, hp_expand, hq_expand,
    sub_eq_zero]
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨?_, ?_⟩
    · rw [clusterMeanQ_def, ← hp, smul_smul, inv_mul_cancel₀ hw, one_smul]
    · rw [clusterMeanP_def, hq, smul_smul, inv_mul_cancel₀ hw, one_smul]
  · rintro ⟨rfl, rfl⟩
    exact ⟨clusterWeight_smul_clusterMeanQ QBar ψBar hw,
      (clusterWeight_smul_clusterMeanP PBar ψBar hw).symm⟩

/-- Placing the cluster anchor at the weighted mean $(\overline{Q}_S, \overline{P}_S)$ collapses
both dipole moments to zero, reducing the Scovel–Weinstein ansatz to an ordinary PIC monopole. -/
theorem cluster_mean_placement_collapse {ι : Type*} {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) {S : Finset ι}
    (hw : clusterWeight ψBar S ≠ 0) :
    let ζ := initDecoratedCluster euclideanClusterDisp QBar PBar ψBar S
      (clusterMeanQ QBar ψBar S) (clusterMeanP PBar ψBar S)
    ζ.pStar = 0 ∧ ζ.qStar = 0 ∧
      ∀ h : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
        clusterDecoratedPairing ζ h = ζ.ψStar * h (ζ.Q, ζ.P) := by
  obtain ⟨hp0, hq0⟩ :=
    (cluster_zero_dipoles_iff_mean_placement QBar PBar ψBar hw _ _).mpr ⟨rfl, rfl⟩
  refine ⟨hp0, hq0, fun h ↦ ?_⟩
  simp [clusterDecoratedPairing, hp0, hq0]

/-- **Two-particle cluster recovery**: for a two-particle cluster $S = \{A_1, A_2\}$ ($A_1 \ne A_2$)
anchored at $(\overline{Q}_{A_1}, \overline{P}_{A_1})$ with $\overline{\psi}^*_{A_2} \ne 0$, the
second particle's exact phase-space position $(\overline{Q}_{A_2}, \overline{P}_{A_2})$ is recovered
from $(\zeta.Q, \zeta.P, \zeta.q^*, \zeta.p^*)$, and the dipole moments are nonzero whenever the two
particles are distinct in phase space. -/
theorem cluster_two_particle_recovery {ι : Type*} [DecidableEq ι] {d : ℕ}
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) {A₁ A₂ : ι} (hA : A₁ ≠ A₂)
    (hψ₂ : ψBar A₂ ≠ 0) :
    let ζ := initDecoratedCluster euclideanClusterDisp QBar PBar ψBar {A₁, A₂} (QBar A₁) (PBar A₁)
    (QBar A₂, PBar A₂) = (ζ.Q - (ψBar A₂)⁻¹ • ζ.pStar, ζ.P + (ψBar A₂)⁻¹ • ζ.qStar) ∧
      ((ζ.pStar, ζ.qStar) ≠ 0 ↔ (QBar A₁, PBar A₁) ≠ (QBar A₂, PBar A₂)) := by
  intro ζ
  have hp : ζ.pStar = ψBar A₂ • (QBar A₁ - QBar A₂) := by
    simp [ζ, clusterSpatialDipole_def, euclideanClusterDisp_def, Finset.sum_pair hA]
  have hq : ζ.qStar = ψBar A₂ • (PBar A₂ - PBar A₁) := by
    simp [ζ, clusterMomentumDipole_def, Finset.sum_pair hA, ← smul_neg, neg_sub]
  have hQ : ζ.Q = QBar A₁ := rfl
  have hP : ζ.P = PBar A₁ := rfl
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · rw [hQ, hp, smul_smul, inv_mul_cancel₀ hψ₂, one_smul, sub_sub_cancel]
  · rw [hP, hq, smul_smul, inv_mul_cancel₀ hψ₂, one_smul, add_sub_cancel]
  · rw [ne_eq, ne_eq, Prod.mk_eq_zero, hp, hq, smul_eq_zero, smul_eq_zero]
    simp only [hψ₂, false_or, sub_eq_zero, Prod.mk.injEq]
    tauto

/-- **Counterexample witness for two-particle recovery**:
for a 1D two-particle cluster $S = \{0, 1\}$ with unit marker weights $\overline{\psi}^*_0 =
\overline{\psi}^*_1 = 1$, particle $0$ at $(0, 0)$, and particle $1$ at $(1, 1)$, anchoring at
particle $0$ yields $p^*_a = -1$ and $q^*_a = 1$, so $(Q_a + p^*_a, P_a - q^*_a) = (-1, -1) \ne
(\overline{Q}_1, \overline{P}_1)$ whereas $(Q_a - p^*_a, P_a + q^*_a) = (\overline{Q}_1,
\overline{P}_1)$. -/
theorem two_particle_recovery_sign_and_weight_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let QBar : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, e₀]
    let PBar : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, e₀]
    let ψBar : Fin 2 → ℝ := fun _ ↦ 1
    let ζ := initDecoratedCluster euclideanClusterDisp QBar PBar ψBar {0, 1} (QBar 0) (PBar 0)
    (ζ.Q + ζ.pStar, ζ.P - ζ.qStar) ≠ (QBar 1, PBar 1) ∧
      (ζ.Q - (ψBar 1)⁻¹ • ζ.pStar, ζ.P + (ψBar 1)⁻¹ • ζ.qStar) = (QBar 1, PBar 1) := by
  intro e₀ QBar PBar ψBar ζ
  have hrec := (cluster_two_particle_recovery QBar PBar ψBar
    (by decide : (0 : Fin 2) ≠ 1) (by norm_num [ψBar])).1
  refine ⟨fun hbad ↦ ?_, hrec.symm⟩
  have hp : ζ.pStar = -e₀ := by
    simp [ζ, clusterSpatialDipole_def, euclideanClusterDisp_def,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), QBar, ψBar]
  have hQ0 : ζ.Q = 0 := rfl
  have hfst := congr_arg (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    p.1.ofLp 0) hbad
  rw [hQ0, hp] at hfst
  simp [QBar, e₀] at hfst
  linarith

/-! ### Section 4: Periodic $\mathcal{Q} = \mathbb{T}^d$ Fourier-moment initialization -/

/-- Periodic Fourier-moment spatial displacement
$c_L(Q_a, \overline{Q}_A)_i = \frac{L}{2\pi} \sin\bigl(\frac{2\pi}{L}(Q_{a,i} -
\overline{Q}_{A,i})\bigr)$ on $\mathcal{Q} = \mathbb{T}^d$. -/
def periodicClusterDisp (L : ℝ) {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i))

lemma periodicClusterDisp_def (L : ℝ) {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    periodicClusterDisp L Q_a Q_A =
      WithLp.toLp 2 fun i : Fin d ↦
        (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i)) := rfl

@[simp, grind =]
lemma periodicClusterDisp_ofLp (L : ℝ) {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (periodicClusterDisp L Q_a Q_A).ofLp i =
      (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i)) := rfl

@[simp]
lemma periodicClusterDisp_self (L : ℝ) {d : ℕ} (Q_a : EuclideanSpace ℝ (Fin d)) :
    periodicClusterDisp L Q_a Q_a = 0 := by
  ext i
  simp [periodicClusterDisp_ofLp]

lemma periodicClusterDisp_swap (L : ℝ) {d : ℕ} (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    periodicClusterDisp L Q_A Q_a = -periodicClusterDisp L Q_a Q_A := by
  ext i
  change (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_A.ofLp i - Q_a.ofLp i)) =
    -((L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i)))
  have harg : (2 * Real.pi / L) * (Q_A.ofLp i - Q_a.ofLp i) =
      -((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i)) := by ring
  rw [harg, Real.sin_neg, mul_neg]

/-- Fundamental spatial sine test function $f^i(q, p) = \sin\bigl(\frac{2\pi}{L}(q_i -
Q_{a,i})\bigr)$ for periodic Fourier-moment initialization. -/
def clusterFourierSinMode (L : ℝ) {d : ℕ} (Q_a : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sin ((2 * Real.pi / L) * (z.1.ofLp i - Q_a.ofLp i))

/-- Momentum coordinate test function $g^i(q, p) = p_i$ for periodic Fourier-moment
initialization. -/
def clusterMomentumCoordMode {d : ℕ} (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  z.2.ofLp i

@[simp, grind =]
lemma clusterFourierSinMode_apply (L : ℝ) {d : ℕ} (Q_a : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (q p : EuclideanSpace ℝ (Fin d)) :
    clusterFourierSinMode L Q_a i (q, p) =
      Real.sin ((2 * Real.pi / L) * (q.ofLp i - Q_a.ofLp i)) := rfl

@[simp, grind =]
lemma clusterMomentumCoordMode_apply {d : ℕ} (i : Fin d) (q p : EuclideanSpace ℝ (Fin d)) :
    clusterMomentumCoordMode i (q, p) = p.ofLp i := rfl

private lemma hasFDerivAt_clusterFourierSinMode (L : ℝ) {d : ℕ} (Q_a : EuclideanSpace ℝ (Fin d))
    (i : Fin d) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (clusterFourierSinMode L Q_a i)
      (((2 * Real.pi / L) * Real.cos ((2 * Real.pi / L) * (z.1.ofLp i - Q_a.ofLp i))) •
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _))) z := by
  let Lᵢ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let φ : ℝ → ℝ := fun t ↦ Real.sin ((2 * Real.pi / L) * (t - Q_a.ofLp i))
  have hφ : HasDerivAt φ
      (Real.cos ((2 * Real.pi / L) * (z.1.ofLp i - Q_a.ofLp i)) * (2 * Real.pi / L))
      (Lᵢ z) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi / L) * (t - Q_a.ofLp i))
        (2 * Real.pi / L) (Lᵢ z) := by
      simpa using ((hasDerivAt_id (Lᵢ z)).sub_const (Q_a.ofLp i)).const_mul (2 * Real.pi / L)
    exact (Real.hasDerivAt_sin _).comp (Lᵢ z) hlin
  have hcomp := hφ.comp_hasFDerivAt z Lᵢ.hasFDerivAt
  rw [mul_comm (Real.cos _)] at hcomp
  exact hcomp

private lemma hasFDerivAt_clusterMomentumCoordMode {d : ℕ} (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (clusterMomentumCoordMode i)
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)) z := by
  let Lᵢ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  exact Lᵢ.hasFDerivAt

/-- Pairing of a decorated particle $\zeta$ against the fundamental spatial sine mode
$f^i(q) = \sin\bigl(\frac{2\pi}{L}(q_i - \zeta.Q_i)\bigr)$. -/
theorem clusterDecoratedPairing_fourierSinMode (L : ℝ) {d : ℕ} (ζ : ReducedSWPhaseSpace d)
    (i : Fin d) :
    clusterDecoratedPairing ζ (clusterFourierSinMode L ζ.Q i) =
      -(2 * Real.pi / L) * ζ.pStar.ofLp i := by
  have hfderiv := (hasFDerivAt_clusterFourierSinMode L ζ.Q i (ζ.Q, ζ.P)).fderiv
  have hgQ : inner ℝ ζ.pStar (clusterObsGradQ (clusterFourierSinMode L ζ.Q i) (ζ.Q, ζ.P)) =
      (2 * Real.pi / L) * ζ.pStar.ofLp i := by
    rw [real_inner_comm, clusterObsGradQ, inner_phaseGradQ_left, hfderiv]
    simp
  have hgP : inner ℝ ζ.qStar (clusterObsGradP (clusterFourierSinMode L ζ.Q i) (ζ.Q, ζ.P)) = 0 := by
    rw [real_inner_comm, clusterObsGradP, inner_phaseGradP_left, hfderiv]
    simp
  rw [clusterDecoratedPairing_def, hgQ, hgP]
  simp [clusterFourierSinMode]

/-- Pairing of a decorated particle $\zeta$ against the momentum coordinate observable $p_i$. -/
theorem clusterDecoratedPairing_momentumCoordMode {d : ℕ} (ζ : ReducedSWPhaseSpace d) (i : Fin d) :
    clusterDecoratedPairing ζ (clusterMomentumCoordMode i) =
      ζ.ψStar * ζ.P.ofLp i + ζ.qStar.ofLp i := by
  have hfderiv := (hasFDerivAt_clusterMomentumCoordMode i (ζ.Q, ζ.P)).fderiv
  have hgQ : inner ℝ ζ.pStar (clusterObsGradQ (clusterMomentumCoordMode i) (ζ.Q, ζ.P)) = 0 := by
    rw [real_inner_comm, clusterObsGradQ, inner_phaseGradQ_left, hfderiv]
    simp
  have hgP : inner ℝ ζ.qStar (clusterObsGradP (clusterMomentumCoordMode i) (ζ.Q, ζ.P)) =
      ζ.qStar.ofLp i := by
    rw [real_inner_comm, clusterObsGradP, inner_phaseGradP_left, hfderiv]
    simp
  rw [clusterDecoratedPairing_def, hgQ, hgP]
  simp [clusterMomentumCoordMode]

/-- Pairing of a decorated particle $\zeta$ against the unit constant observable $1$. -/
theorem clusterDecoratedPairing_const_one {d : ℕ} (ζ : ReducedSWPhaseSpace d) :
    clusterDecoratedPairing ζ (fun _ ↦ 1) = ζ.ψStar := by
  have hconst : (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
      clusterAffineTest 1 0 0 := by
    funext z; simp [clusterAffineTest]
  rw [hconst, clusterDecoratedPairing_affine]
  simp

/-- **Periodic Fourier-moment matching characterization**: for $L > 0$, a decorated particle
$\zeta \in \mathcal{P}_2$ matches the empirical cluster sum on the constant mode $1$, all $d$
spatial sine modes $f^i(q) = \sin\bigl(\frac{2\pi}{L}(q_i - \zeta.Q_i)\bigr)$, and all $d$ momentum
coordinate modes $p_i$ if and only if its moments $(\psi^*, p^*, q^*)$ are given by `clusterWeight`,
`clusterSpatialDipole (periodicClusterDisp L)`, and `clusterMomentumDipole`. -/
theorem cluster_fourier_moment_matching_iff {ι : Type*} {d : ℕ} {L : ℝ} (hL : 0 < L)
    (QBar PBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (ζ : ReducedSWPhaseSpace d) :
    (clusterEmpiricalPairing QBar PBar ψBar S (fun _ ↦ 1) =
        clusterDecoratedPairing ζ (fun _ ↦ 1) ∧
      (∀ i : Fin d,
        clusterEmpiricalPairing QBar PBar ψBar S (clusterFourierSinMode L ζ.Q i) =
          clusterDecoratedPairing ζ (clusterFourierSinMode L ζ.Q i)) ∧
      (∀ i : Fin d,
        clusterEmpiricalPairing QBar PBar ψBar S (clusterMomentumCoordMode i) =
          clusterDecoratedPairing ζ (clusterMomentumCoordMode i))) ↔
      (ζ.ψStar = clusterWeight ψBar S ∧
        ζ.pStar = clusterSpatialDipole (periodicClusterDisp L) QBar ψBar S ζ.Q ∧
        ζ.qStar = clusterMomentumDipole PBar ψBar S ζ.P) := by
  have hpi_ne : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hκ_ne : (2 : ℝ) * Real.pi / L ≠ 0 := div_ne_zero hpi_ne hL.ne'
  have hp_coord : ∀ i : Fin d,
      (clusterSpatialDipole (periodicClusterDisp L) QBar ψBar S ζ.Q).ofLp i =
        -(L / (2 * Real.pi)) *
          clusterEmpiricalPairing QBar PBar ψBar S (clusterFourierSinMode L ζ.Q i) := by
    intro i
    rw [clusterSpatialDipole_def, clusterEmpiricalPairing]
    have hlhs : (∑ A ∈ S, ψBar A • periodicClusterDisp L ζ.Q (QBar A)).ofLp i =
        ∑ A ∈ S, ψBar A * (L / (2 * Real.pi)) *
          Real.sin ((2 * Real.pi / L) * (ζ.Q.ofLp i - (QBar A).ofLp i)) := by
      change EuclideanSpace.proj i (∑ A ∈ S, ψBar A • periodicClusterDisp L ζ.Q (QBar A)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp [EuclideanSpace.proj, periodicClusterDisp_ofLp, mul_assoc]
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hneg : (2 * Real.pi / L) * ((QBar A).ofLp i - ζ.Q.ofLp i) =
        -((2 * Real.pi / L) * (ζ.Q.ofLp i - (QBar A).ofLp i)) := by ring
    rw [clusterFourierSinMode_apply, hneg, Real.sin_neg]
    ring
  have hq_coord : ∀ i : Fin d,
      (clusterMomentumDipole PBar ψBar S ζ.P).ofLp i =
        clusterEmpiricalPairing QBar PBar ψBar S (clusterMomentumCoordMode i) -
          clusterWeight ψBar S * ζ.P.ofLp i := by
    intro i
    rw [clusterMomentumDipole_def, clusterEmpiricalPairing, clusterWeight_def, Finset.sum_mul]
    have hlhs : (-(∑ A ∈ S, ψBar A • (ζ.P - PBar A))).ofLp i =
        ∑ A ∈ S, (ψBar A * (PBar A).ofLp i - ψBar A * ζ.P.ofLp i) := by
      change EuclideanSpace.proj i (-(∑ A ∈ S, ψBar A • (ζ.P - PBar A))) = _
      rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp [EuclideanSpace.proj, mul_sub]
    rw [hlhs, Finset.sum_sub_distrib]
    rfl
  constructor
  · rintro ⟨h1, hsin, hmom⟩
    have hψ : ζ.ψStar = clusterWeight ψBar S := by
      rw [clusterDecoratedPairing_const_one, clusterEmpiricalPairing] at h1
      simpa [clusterWeight_def] using h1.symm
    refine ⟨hψ, ?_, ?_⟩
    · ext i
      have hi := hsin i
      rw [clusterDecoratedPairing_fourierSinMode] at hi
      rw [hp_coord i, hi]
      field_simp [hL.ne', hpi_ne]
    · ext i
      have hi := hmom i
      rw [clusterDecoratedPairing_momentumCoordMode, hψ] at hi
      rw [hq_coord i, hi]
      ring
  · rintro ⟨hψ, hp, hq⟩
    refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [clusterDecoratedPairing_const_one, hψ, clusterEmpiricalPairing, clusterWeight_def]
      simp
    · rw [clusterDecoratedPairing_fourierSinMode, hp, hp_coord i]
      field_simp [hL.ne', hpi_ne]
    · rw [clusterDecoratedPairing_momentumCoordMode, hψ, hq, hq_coord i]
      ring

/-- **Manifest periodicity** of `periodicClusterDisp L`: shifting each coordinate of $Q_a$ and
$Q_A$ independently by integer multiples of $L$ leaves `periodicClusterDisp L` unchanged. -/
theorem periodicClusterDisp_shift_int_mul {L : ℝ} (hL : L ≠ 0) {d : ℕ}
    (Q_a Q_A : EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin d → ℤ) :
    periodicClusterDisp L
        (Q_a + WithLp.toLp 2 fun i ↦ (k₁ i : ℝ) * L)
        (Q_A + WithLp.toLp 2 fun i ↦ (k₂ i : ℝ) * L) =
      periodicClusterDisp L Q_a Q_A := by
  ext i
  change (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) *
      ((Q_a.ofLp i + (k₁ i : ℝ) * L) - (Q_A.ofLp i + (k₂ i : ℝ) * L))) =
    (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i))
  have hshift : (2 * Real.pi / L) *
      ((Q_a.ofLp i + (k₁ i : ℝ) * L) - (Q_A.ofLp i + (k₂ i : ℝ) * L)) =
      (2 * Real.pi / L) * (Q_a.ofLp i - Q_A.ofLp i) + (k₁ i - k₂ i : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp [hL]
    ring
  rw [hshift, Real.sin_periodic.int_mul (k₁ i - k₂ i)]

/-- Quotient-lifted scalar periodic displacement $\mathbb{R}/L\mathbb{Z} \to \mathbb{R}$ sending
$x \bmod L\mathbb{Z} \mapsto \frac{L}{2\pi} \sin\bigl(\frac{2\pi}{L} x\bigr)$. -/
def periodicScalarDispTorus (L : ℝ) (hL : L ≠ 0) : AddCircle L → ℝ :=
  Quotient.lift (fun x : ℝ ↦ (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * x))
    fun x y hxy ↦ by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hxy)
      have hy : y = x + (m : ℝ) * L := by
        have hm' : (m : ℝ) * L = -x + y := by simpa [zsmul_eq_mul] using hm
        linarith
      have harg : (2 * Real.pi / L) * y = (2 * Real.pi / L) * x + m * (2 * Real.pi) := by
        rw [hy]
        field_simp [hL]
      rw [harg, Real.sin_periodic.int_mul m]

@[simp, grind =]
lemma periodicScalarDispTorus_coe (L : ℝ) (hL : L ≠ 0) (x : ℝ) :
    periodicScalarDispTorus L hL (x : AddCircle L) =
      (L / (2 * Real.pi)) * Real.sin ((2 * Real.pi / L) * x) := rfl

/-- Descended periodic Fourier-moment displacement on the $d$-torus $(\mathbb{R}/L\mathbb{Z})^d$. -/
def periodicClusterDispTorus (L : ℝ) (hL : L ≠ 0) {d : ℕ} (q_a q_A : Fin d → AddCircle L) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ periodicScalarDispTorus L hL (q_a i - q_A i)

/-- Compatibility of `periodicClusterDisp` with projection onto the $d$-torus
$(\mathbb{R}/L\mathbb{Z})^d$. -/
@[simp]
theorem periodicClusterDispTorus_coe (L : ℝ) (hL : L ≠ 0) {d : ℕ}
    (Q_a Q_A : EuclideanSpace ℝ (Fin d)) :
    periodicClusterDispTorus L hL
        (fun i ↦ (Q_a.ofLp i : AddCircle L))
        (fun i ↦ (Q_A.ofLp i : AddCircle L)) =
      periodicClusterDisp L Q_a Q_A := by
  ext i
  change periodicScalarDispTorus L hL ((Q_a.ofLp i : AddCircle L) - (Q_A.ofLp i : AddCircle L)) = _
  rw [← AddCircle.coe_sub, periodicScalarDispTorus_coe, periodicClusterDisp_ofLp]

/-- Global cubic Taylor remainder bound $|\sin x - x| \le |x|^3 / 6$ for all $x \in \mathbb{R}$. -/
private theorem abs_sin_sub_id_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
    intro t ht
    let g₀ : ℝ → ℝ := fun s ↦ s - Real.sin s
    have hg₀_mono : MonotoneOn g₀ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (by fun_prop) fun s _ ↦ ?_
      have hd : HasDerivAt g₀ (1 - Real.cos s) s := (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
      rw [hd.deriv]
      linarith [Real.cos_le_one s]
    have hg₀_nonneg : ∀ s ≥ 0, 0 ≤ g₀ s := fun s hs ↦ by
      have h0 : g₀ 0 = 0 := by simp [g₀]
      simpa [h0] using hg₀_mono h0_mem hs hs
    let g₁ : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - (1 - Real.cos s)
    have hg₁_mono : MonotoneOn g₁ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt g₁ (s - Real.sin s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          convert ((hasDerivAt_pow 2 s).div_const 2) using 1
          ring
        have hc : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := by
          simpa using (Real.hasDerivAt_cos s).const_sub 1
        exact hp.sub hc
      rw [hd.deriv]
      exact hg₀_nonneg s (interior_subset hs)
    have hg₁_nonneg : ∀ s ≥ 0, 0 ≤ g₁ s := fun s hs ↦ by
      have h0 : g₁ 0 = 0 := by simp [g₁]
      simpa [h0] using hg₁_mono h0_mem hs hs
    let g₂ : ℝ → ℝ := fun s ↦ s ^ 3 / 6 - (s - Real.sin s)
    have hg₂_mono : MonotoneOn g₂ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (by fun_prop) fun s hs ↦ ?_
      have hd : HasDerivAt g₂ (g₁ s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (s ^ 2 / 2) s := by
          convert ((hasDerivAt_pow 3 s).div_const 6) using 1
          ring
        have hs' : HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos s) s :=
          (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
        exact hp.sub hs'
      rw [hd.deriv]
      exact hg₁_nonneg s (interior_subset hs)
    have hg₂_t : 0 ≤ g₂ t := by
      have h0 : g₂ 0 = 0 := by simp [g₂]
      simpa [h0] using hg₂_mono h0_mem ht ht
    exact ⟨hg₀_nonneg t ht, sub_nonneg.mp hg₂_t⟩
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := hnonneg x hx
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg hx]
    exact h2
  · obtain ⟨h1, h2⟩ := hnonneg (-x) (by linarith)
    have hodd : |Real.sin x - x| = (-x) - Real.sin (-x) := by
      have heq : Real.sin x - x = ((-x) - Real.sin (-x)) := by
        rw [Real.sin_neg]; ring
      rw [heq, abs_of_nonneg h1]
    have habs : |-x| = |x| := abs_neg x
    rw [hodd, ← habs, abs_of_pos (neg_pos.mpr hx)]
    exact h2

/-- **Narrow-cluster asymptotic bound**: in every coordinate $i$, the periodic Fourier-moment
displacement approximates the Euclidean displacement $Q_{a,i} - \overline{Q}_{A,i}$ to third order:
$\bigl|c_L(Q_a, \overline{Q}_A)_i - (Q_{a,i} - \overline{Q}_{A,i})\bigr| \le
\frac{2\pi^2}{3 L^2} |Q_{a,i} - \overline{Q}_{A,i}|^3$. -/
theorem periodicClusterDisp_sub_euclidean_le {L : ℝ} (hL : 0 < L) {d : ℕ}
    (Q_a Q_A : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(periodicClusterDisp L Q_a Q_A).ofLp i - (Q_a.ofLp i - Q_A.ofLp i)| ≤
      (2 * Real.pi ^ 2 / (3 * L ^ 2)) * |Q_a.ofLp i - Q_A.ofLp i| ^ 3 := by
  set δ : ℝ := Q_a.ofLp i - Q_A.ofLp i
  set θ : ℝ := (2 * Real.pi / L) * δ
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hscale_pos : 0 < L / (2 * Real.pi) := div_pos hL hpi_pos
  have hκ_pos : 0 < 2 * Real.pi / L := div_pos hpi_pos hL
  have hrewrite : (periodicClusterDisp L Q_a Q_A).ofLp i - δ =
      (L / (2 * Real.pi)) * (Real.sin θ - θ) := by
    rw [periodicClusterDisp_ofLp]
    dsimp only [θ, δ]
    field_simp [hL.ne', hpi_pos.ne']
  have habs_θ : |θ| = (2 * Real.pi / L) * |δ| := by
    dsimp only [θ]
    rw [abs_mul, abs_of_pos hκ_pos]
  rw [hrewrite, abs_mul, abs_of_pos hscale_pos]
  calc (L / (2 * Real.pi)) * |Real.sin θ - θ|
      ≤ (L / (2 * Real.pi)) * (|θ| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (abs_sin_sub_id_le θ) hscale_pos.le
    _ = (2 * Real.pi ^ 2 / (3 * L ^ 2)) * |δ| ^ 3 := by
        rw [habs_θ]
        field_simp [hL.ne', hpi_pos.ne']
        ring

/-- Coordinatewise error bound between the periodic Fourier spatial dipole moment and the Euclidean
spatial dipole moment of any cluster $S$. -/
theorem cluster_periodic_spatialDipole_sub_euclidean_le {ι : Type*} {L : ℝ} (hL : 0 < L) {d : ℕ}
    (QBar : ι → EuclideanSpace ℝ (Fin d)) (ψBar : ι → ℝ) (S : Finset ι)
    (Q_a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(clusterSpatialDipole (periodicClusterDisp L) QBar ψBar S Q_a).ofLp i -
        (clusterSpatialDipole euclideanClusterDisp QBar ψBar S Q_a).ofLp i| ≤
      (2 * Real.pi ^ 2 / (3 * L ^ 2)) *
        ∑ A ∈ S, |ψBar A| * |Q_a.ofLp i - (QBar A).ofLp i| ^ 3 := by
  have hdiff : (clusterSpatialDipole (periodicClusterDisp L) QBar ψBar S Q_a).ofLp i -
      (clusterSpatialDipole euclideanClusterDisp QBar ψBar S Q_a).ofLp i =
      ∑ A ∈ S, ψBar A * ((periodicClusterDisp L Q_a (QBar A)).ofLp i -
        (Q_a.ofLp i - (QBar A).ofLp i)) := by
    change EuclideanSpace.proj i
        (clusterSpatialDipole (periodicClusterDisp L) QBar ψBar S Q_a -
          clusterSpatialDipole euclideanClusterDisp QBar ψBar S Q_a) = _
    rw [clusterSpatialDipole_def, clusterSpatialDipole_def, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [EuclideanSpace.proj, euclideanClusterDisp_def, mul_sub]
  rw [hdiff, Finset.mul_sum]
  calc |∑ A ∈ S, ψBar A * ((periodicClusterDisp L Q_a (QBar A)).ofLp i -
          (Q_a.ofLp i - (QBar A).ofLp i))|
      ≤ ∑ A ∈ S, |ψBar A * ((periodicClusterDisp L Q_a (QBar A)).ofLp i -
          (Q_a.ofLp i - (QBar A).ofLp i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ S, (2 * Real.pi ^ 2 / (3 * L ^ 2)) *
          (|ψBar A| * |Q_a.ofLp i - (QBar A).ofLp i| ^ 3) := by
        refine Finset.sum_le_sum fun A _ ↦ ?_
        rw [abs_mul]
        have hbound := periodicClusterDisp_sub_euclidean_le hL Q_a (QBar A) i
        calc |ψBar A| * |(periodicClusterDisp L Q_a (QBar A)).ofLp i -
                (Q_a.ofLp i - (QBar A).ofLp i)|
            ≤ |ψBar A| * ((2 * Real.pi ^ 2 / (3 * L ^ 2)) *
                |Q_a.ofLp i - (QBar A).ofLp i| ^ 3) :=
              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
          _ = (2 * Real.pi ^ 2 / (3 * L ^ 2)) *
                (|ψBar A| * |Q_a.ofLp i - (QBar A).ofLp i| ^ 3) := by ring

end Papers.arxiv_2605_21794

end
