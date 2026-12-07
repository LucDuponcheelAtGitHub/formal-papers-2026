module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Tom Needham, Nathan
   Willey, "Certifiably Correct Fréchet Means in Orbit Spaces", arXiv:2610.24191 (v2),
   https://arxiv.org/abs/2610.24191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.GeometricManifolds.RigidAction
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Geometry.Metric.FrechetMean
import PaperLib.Statistics.Estimation.FrechetMean.Basic

/-!
# Orbit-Space Metric and Fréchet/Karcher Mean Foundations

This file formalizes the foundational definitions and results from the introduction and shared
preliminaries of Mixon, Needham, and Willey, *Certifiably Correct Fréchet Means in Orbit Spaces*
(`arXiv:2610.24191v2`), under standard Lean axioms:

* General metric-space Fréchet functionals, Fréchet means, and Karcher means.
* Euclidean sample means and bias-variance / symmetrized mean-squared-displacement identities.
* Orthogonal group actions $G \le O(V)$, the quotient orbit space $V / G$ with quotient
  pseudometric / metric $d([x], [y]) = \inf_{g \in G} \|x - g y\|$, openness and $1$-Lipschitz
  continuity of the quotient map, and lifting of Fréchet and Karcher means to $V$.
* The sign-invariance subgroup $G = \{\pm I\}$ and the explicit quotient metric / Fréchet
  functional formulas.
* The orthogonal matrix group bridge $O(d) \to O(\mathbb{R}^d)$ and compactness attainment.
-/

public section

namespace Papers.arxiv_2610_24191

open scoped Matrix Topology

/-! ## General Metric-Space Fréchet and Karcher Means -/

/-- The Fréchet functional $F(m) = \frac{1}{n} \sum_{i=1}^n d(m, x_i)^2$ of a finite sample in a
pseudometric space. -/
noncomputable def frechetFunctionalMetric {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (m : X) : ℝ :=
  PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction x m

theorem frechetFunctionalMetric_def {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) :
    frechetFunctionalMetric x = fun m ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, dist m (x i) ^ 2 := by
  funext m
  simp [frechetFunctionalMetric, PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction_def]

@[grind =]
theorem frechetFunctionalMetric_apply {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (m : X) :
    frechetFunctionalMetric x m = (n : ℝ)⁻¹ * ∑ i : Fin n, dist m (x i) ^ 2 := by
  simp [frechetFunctionalMetric, PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction_def]

theorem frechetFunctionalMetric_nonneg {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (m : X) : 0 ≤ frechetFunctionalMetric x m :=
  PaperLib.ProbabilityTheory.empiricalFrechetMeanFunction_nonneg x m

/-- A point $\mu \in X$ is a Fréchet mean of $x_1, \dots, x_n$ if it globally minimizes the
Fréchet functional. -/
def IsFrechetMeanMetric {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (μ : X) : Prop :=
  μ ∈ PaperLib.ProbabilityTheory.empiricalFrechetMeanSet x

@[simp, grind =]
theorem isFrechetMeanMetric_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (μ : X) :
    IsFrechetMeanMetric x μ ↔
      ∀ m : X, frechetFunctionalMetric x μ ≤ frechetFunctionalMetric x m := by
  change μ ∈ PaperLib.ProbabilityTheory.empiricalFrechetMeanSet x ↔ _
  rw [PaperLib.ProbabilityTheory.mem_empiricalFrechetMeanSet_iff_forall_le]
  rfl

theorem isFrechetMeanMetric_def {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) :
    IsFrechetMeanMetric x =
      fun μ ↦ ∀ m : X, frechetFunctionalMetric x μ ≤ frechetFunctionalMetric x m := by
  funext μ
  exact propext (isFrechetMeanMetric_iff x μ)

/-- A point $\mu \in X$ is a Karcher mean of $x_1, \dots, x_n$ if it locally minimizes the
Fréchet functional. -/
def IsKarcherMeanMetric {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (μ : X) : Prop :=
  IsLocalMin (frechetFunctionalMetric x) μ

theorem isKarcherMeanMetric_def {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) :
    IsKarcherMeanMetric x = fun μ ↦ IsLocalMin (frechetFunctionalMetric x) μ := by rfl

@[simp, grind =]
theorem isKarcherMeanMetric_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (x : Fin n → X) (μ : X) :
    IsKarcherMeanMetric x μ ↔ IsLocalMin (frechetFunctionalMetric x) μ := by rfl

/-- Every global Fréchet mean is a local minimizer (Karcher mean). -/
theorem IsFrechetMeanMetric.isKarcherMeanMetric {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {x : Fin n → X} {μ : X} (h : IsFrechetMeanMetric x μ) : IsKarcherMeanMetric x μ := by
  rw [isKarcherMeanMetric_iff]
  exact Filter.Eventually.of_forall ((isFrechetMeanMetric_iff x μ).mp h)

/-! ## Euclidean Mean and Mean-Squared Displacement Identities -/

section EuclideanMean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Euclidean sample mean $\frac{1}{n} \sum_{i=1}^n x_i$ in a real inner product space. -/
noncomputable def euclideanMean {n : ℕ} (x : Fin n → V) : V :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

theorem euclideanMean_def {n : ℕ} :
    euclideanMean (V := V) (n := n) = fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by rfl

@[simp, grind =]
theorem euclideanMean_apply {n : ℕ} (x : Fin n → V) :
    euclideanMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by rfl

/-- Equivariance of `euclideanMean` under any $\mathbb{R}$-linear map. -/
theorem map_euclideanMean {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {F : Type*} [FunLike F V W] [LinearMapClass F ℝ V W] {n : ℕ} (f : F) (x : Fin n → V) :
    f (euclideanMean x) = euclideanMean (fun i ↦ f (x i)) := by
  simp [euclideanMean_apply, map_smul, map_sum]

/-- Equivariance of `euclideanMean` under orthogonal linear isometric equivalences. -/
theorem euclideanMean_smul_action {n : ℕ} (g : V ≃ₗᵢ[ℝ] V) (x : Fin n → V) :
    g (euclideanMean x) = euclideanMean (fun i ↦ g (x i)) :=
  map_euclideanMean g x

/-- Centered displacements from the Euclidean mean sum to zero when $n > 0$. -/
theorem sum_sub_euclideanMean {n : ℕ} (hn : 0 < n) (z : Fin n → V) :
    ∑ i : Fin n, (z i - euclideanMean z) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, euclideanMean_apply, smul_smul, mul_inv_cancel₀ hn', one_smul,
    sub_self]

/-- Bias-variance decomposition of mean squared Euclidean distance around `euclideanMean`. -/
theorem mean_sq_norm_sub_eq {n : ℕ} (hn : 0 < n) (z : Fin n → V) (m : V) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2 =
      ‖m - euclideanMean z‖ ^ 2 + (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hde := PaperLib.Metric.frechetEnergy_innerProductSpace_eq_add z hs m
  simp only [PaperLib.Metric.frechetEnergy_def, Finset.card_univ, Fintype.card_fin,
    dist_eq_norm] at hde
  have hmean : (n : ℝ)⁻¹ • ∑ i : Fin n, z i = euclideanMean z := rfl
  rw [hmean] at hde
  have hscaled := congrArg ((n : ℝ)⁻¹ * ·) hde
  have hrev : ∑ i : Fin n, ‖euclideanMean z - z i‖ ^ 2 =
      ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_rev]
  rw [hrev] at hscaled
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2
      = (n : ℝ)⁻¹ * ((n : ℝ) * ‖m - euclideanMean z‖ ^ 2 +
          ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2) := hscaled
    _ = ‖m - euclideanMean z‖ ^ 2 + (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- Variance identity at the Euclidean mean: mean squared deviation equals mean squared norm
minus the squared norm of the Euclidean mean. -/
theorem mean_sq_norm_sub_euclideanMean {n : ℕ} (hn : 0 < n) (z : Fin n → V) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2 =
      (n : ℝ)⁻¹ * (∑ i : Fin n, ‖z i‖ ^ 2) - ‖euclideanMean z‖ ^ 2 := by
  have h0 := mean_sq_norm_sub_eq hn z 0
  simp only [zero_sub, norm_neg] at h0
  linarith

/-- For $n > 0$, `euclideanMean z` is the unique global minimizer of the mean squared Euclidean
distance to $z_1, \dots, z_n$. -/
theorem forall_mean_sq_norm_sub_le_iff {n : ℕ} (hn : 0 < n) (z : Fin n → V) (m : V) :
    (∀ m' : V, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - z i‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m' - z i‖ ^ 2) ↔ m = euclideanMean z := by
  constructor
  · intro hm
    have hle := hm (euclideanMean z)
    rw [mean_sq_norm_sub_eq hn z m] at hle
    simp_rw [norm_sub_rev (euclideanMean z)] at hle
    have hsq : ‖m - euclideanMean z‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖m - euclideanMean z‖ ^ 2 = 0 :=
      le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl m'
    rw [mean_sq_norm_sub_eq hn z m']
    simp_rw [norm_sub_rev (euclideanMean z)]
    linarith [sq_nonneg ‖m' - euclideanMean z‖]

/-- Characterization of Euclidean Fréchet means: for $n > 0$, a point in $V$ is a Fréchet mean
of $z$ if and only if it equals `euclideanMean z`. -/
theorem isFrechetMeanMetric_euclidean_iff {n : ℕ} (hn : 0 < n) (z : Fin n → V) (m : V) :
    IsFrechetMeanMetric z m ↔ m = euclideanMean z := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  rw [isFrechetMeanMetric_iff]
  simp only [frechetFunctionalMetric_apply, mul_le_mul_iff_right₀ hn_pos]
  simp_rw [← PaperLib.Metric.frechetEnergy_def z Finset.univ]
  rw [← PaperLib.Metric.isFiniteFrechetMean_iff,
    PaperLib.Metric.isFiniteFrechetMean_innerProductSpace_iff z hs m]
  simp only [Finset.card_univ, Fintype.card_fin]
  rfl

/-- Symmetrized pairwise squared-distance form of the mean squared displacement around the
Euclidean mean. -/
theorem symmetrized_mean_sq_norm_sub {n : ℕ} (hn : 0 < n) (z : Fin n → V) :
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖z i - z j‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - euclideanMean z‖ ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ‖z i - z j‖ ^ 2 =
      (n : ℝ) * ‖z i - euclideanMean z‖ ^ 2 +
        ∑ j : Fin n, ‖z j - euclideanMean z‖ ^ 2 := by
    intro i
    have hi := mean_sq_norm_sub_eq hn z (z i)
    field_simp at hi
    linarith
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end EuclideanMean

/-! ## Orthogonal Group Actions and the Orbit Metric Space `V / G` -/

private instance instIsIsometricSMulSubgroupLinearIsometryEquiv {V : Type*}
    [SeminormedAddCommGroup V] [Module ℝ V] (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsIsometricSMul G V where
  isometry_smul g := Isometry.of_dist_eq fun x y ↦ LinearIsometryEquiv.dist_map g.1 x y

/-- The orbit space $V / G$ of a group action $G \curvearrowright V$, defined as a `def` wrapper
around `MulAction.orbitRel.Quotient G V` so that the quotient metric topology on orthogonal
orbit spaces creates no diamond with `instTopologicalSpaceQuotient`. -/
@[expose]
def OrbitSpace (G : Type*) (V : Type*) [Group G] [MulAction G V] : Type _ :=
  MulAction.orbitRel.Quotient G V

theorem orbitSpace_def (G : Type*) (V : Type*) [Group G] [MulAction G V] :
    OrbitSpace G V = Quotient (MulAction.orbitRel G V) := by rfl

section OrbitMetric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical quotient map $x \mapsto [x] = G \cdot x$ from $V$ onto `OrbitSpace G V`. -/
@[expose]
def orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) : OrbitSpace G V :=
  Quotient.mk (MulAction.orbitRel G V) x

theorem orbitMk_surjective (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    Function.Surjective (orbitMk G (V := V)) :=
  fun q ↦ @Quotient.ind V (MulAction.orbitRel G V)
    (fun q ↦ ∃ x : V, orbitMk G x = q) (fun x ↦ ⟨x, rfl⟩) q

@[simp, grind =]
theorem orbitMk_eq_orbitMk_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitMk G x = orbitMk G y ↔ ∃ g : G, (g : V ≃ₗᵢ[ℝ] V) y = x := by
  exact Quotient.eq''

theorem orbitMk_eq_orbitMk_iff_right (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitMk G x = orbitMk G y ↔ ∃ g : G, (g : V ≃ₗᵢ[ℝ] V) x = y := by
  rw [eq_comm, orbitMk_eq_orbitMk_iff]

theorem orbitMk_smul (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G) (x : V) :
    orbitMk G ((g : V ≃ₗᵢ[ℝ] V) x) = orbitMk G x :=
  (orbitMk_eq_orbitMk_iff G _ x).mpr ⟨g, rfl⟩

/-- Lift a $G$-invariant function on $V$ to `OrbitSpace G V`. -/
def orbitLift {α : Type*} (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (f : V → α)
    (hf : ∀ (g : G) (x : V), f ((g : V ≃ₗᵢ[ℝ] V) x) = f x) :
    OrbitSpace G V → α :=
  @Quotient.lift V α (MulAction.orbitRel G V) f fun _ _ hx ↦ by
    obtain ⟨g, hg⟩ := hx
    change (g : V ≃ₗᵢ[ℝ] V) _ = _ at hg
    rw [← hg, hf g]

@[simp, grind =]
theorem orbitLift_orbitMk {α : Type*} (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (f : V → α)
    (hf : ∀ (g : G) (x : V), f ((g : V ≃ₗᵢ[ℝ] V) x) = f x) (x : V) :
    orbitLift G f hf (orbitMk G x) = f x := by rfl

/-- Quotient orbital distance $d([x], [y]) = \inf_{g \in G} \|x - g y\|$ on representatives. -/
noncomputable def orbitDist (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) : ℝ :=
  PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G V) x)
    (Quotient.mk (MulAction.orbitRel G V) y)

@[grind =]
theorem orbitDist_apply (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitDist G x y = ⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ := by
  rw [orbitDist, PaperLib.MulAction.orbitDist_mk]
  have hfun : (fun g : G ↦ dist (g • x) y) =
      (fun g : G ↦ ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖) ∘ Equiv.inv G := by
    ext g
    simp only [Function.comp_apply, Equiv.inv_apply]
    rw [← dist_smul g⁻¹, inv_smul_smul, dist_eq_norm]
    rfl
  rw [hfun, (Equiv.inv G).surjective.range_comp]
  rfl

theorem orbitDist_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    orbitDist G (V := V) = fun x y ↦ ⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ := by
  funext x y
  exact orbitDist_apply G x y

theorem orbitDist_le_norm_sub_smul (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) (g : G) :
    orbitDist G x y ≤ ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ := by
  have hle := PaperLib.MulAction.orbitDist_mk_le_dist_smul (G := G) g y x
  rw [PaperLib.MulAction.orbitDist_comm, dist_comm, dist_eq_norm] at hle
  exact hle

theorem orbitDist_le_norm_sub (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitDist G x y ≤ ‖x - y‖ := by
  simpa only [orbitDist, dist_eq_norm] using
    PaperLib.MulAction.orbitDist_mk_le_dist (G := G) x y

theorem orbitDist_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) : 0 ≤ orbitDist G x y :=
  PaperLib.MulAction.orbitDist_nonneg (G := G) (Quotient.mk (MulAction.orbitRel G V) x)
    (Quotient.mk (MulAction.orbitRel G V) y)

@[simp, grind =]
theorem orbitDist_self (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) : orbitDist G x x = 0 :=
  PaperLib.MulAction.orbitDist_self (G := G) (Quotient.mk (MulAction.orbitRel G V) x)

theorem orbitDist_smul_left (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G) (x y : V) :
    orbitDist G ((g : V ≃ₗᵢ[ℝ] V) x) y = orbitDist G x y := by
  rw [orbitDist, orbitDist]
  have hmk : Quotient.mk (MulAction.orbitRel G V) ((g : V ≃ₗᵢ[ℝ] V) x) =
      Quotient.mk (MulAction.orbitRel G V) x :=
    orbitMk_smul G g x
  rw [hmk]

theorem orbitDist_smul_right (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : G) (x y : V) :
    orbitDist G x ((g : V ≃ₗᵢ[ℝ] V) y) = orbitDist G x y := by
  rw [orbitDist, orbitDist]
  have hmk : Quotient.mk (MulAction.orbitRel G V) ((g : V ≃ₗᵢ[ℝ] V) y) =
      Quotient.mk (MulAction.orbitRel G V) y :=
    orbitMk_smul G g y
  rw [hmk]

theorem orbitDist_comm (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitDist G x y = orbitDist G y x :=
  PaperLib.MulAction.orbitDist_comm (G := G) (Quotient.mk (MulAction.orbitRel G V) x)
    (Quotient.mk (MulAction.orbitRel G V) y)

theorem orbitDist_triangle (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y z : V) :
    orbitDist G x z ≤ orbitDist G x y + orbitDist G y z :=
  PaperLib.MulAction.orbitDist_triangle (G := G) (Quotient.mk (MulAction.orbitRel G V) x)
    (Quotient.mk (MulAction.orbitRel G V) y) (Quotient.mk (MulAction.orbitRel G V) z)

/-- Lift a $G$-bi-invariant binary function on $V$ to `OrbitSpace G V`. -/
def orbitLift₂ {α : Type*} (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (f : V → V → α)
    (hf₁ : ∀ (g : G) (x y : V), f ((g : V ≃ₗᵢ[ℝ] V) x) y = f x y)
    (hf₂ : ∀ (g : G) (x y : V), f x ((g : V ≃ₗᵢ[ℝ] V) y) = f x y) :
    OrbitSpace G V → OrbitSpace G V → α :=
  @Quotient.lift₂ V V α (MulAction.orbitRel G V) (MulAction.orbitRel G V) f
    fun _ _ _ _ hx hy ↦ by
      obtain ⟨g₁, hg₁⟩ := hx
      obtain ⟨g₂, hg₂⟩ := hy
      change (g₁ : V ≃ₗᵢ[ℝ] V) _ = _ at hg₁
      change (g₂ : V ≃ₗᵢ[ℝ] V) _ = _ at hg₂
      rw [← hg₁, ← hg₂]
      exact (hf₁ g₁ _ _).trans (hf₂ g₂ _ _)

@[simp, grind =]
theorem orbitLift₂_orbitMk {α : Type*} (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (f : V → V → α)
    (hf₁ : ∀ (g : G) (x y : V), f ((g : V ≃ₗᵢ[ℝ] V) x) y = f x y)
    (hf₂ : ∀ (g : G) (x y : V), f x ((g : V ≃ₗᵢ[ℝ] V) y) = f x y) (x y : V) :
    orbitLift₂ G f hf₁ hf₂ (orbitMk G x) (orbitMk G y) = f x y := by
  rfl

/-- Natural quotient pseudometric space structure on $V / G$ for any orthogonal subgroup
$G \le O(V)$. -/
noncomputable instance instPseudoMetricSpaceOrbitSpace (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    PseudoMetricSpace (OrbitSpace G V) :=
  let _ : IsIsometricSMul G V :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ LinearIsometryEquiv.dist_map g.1 x y }
  PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G V

@[simp, grind =]
theorem dist_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    dist (orbitMk G x) (orbitMk G y) = orbitDist G x y := by
  change @dist (MulAction.orbitRel.Quotient G V)
    (PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G V).toDist
    (Quotient.mk (MulAction.orbitRel G V) x) (Quotient.mk (MulAction.orbitRel G V) y) =
    orbitDist G x y
  exact PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace_dist
    (Quotient.mk (MulAction.orbitRel G V) x) (Quotient.mk (MulAction.orbitRel G V) y)

/-- When $G$ is finite, the infimum defining `orbitDist G x y` is attained by some $g \in G$. -/
theorem exists_orbitDist_eq (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] (x y : V) :
    ∃ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ = orbitDist G x y := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : CompactSpace G := Finite.compactSpace
  let _ : ContinuousSMul G V :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  obtain ⟨g, hg⟩ := PaperLib.MulAction.exists_dist_smul_eq_orbitDist (G := G) y x
  refine ⟨g, ?_⟩
  rw [← PaperLib.MulAction.orbitDist_comm, dist_comm, dist_eq_norm] at hg
  exact hg

/-- For finite $G$, the orbital distance vanishes if and only if the points lie in the same
$G$-orbit. -/
theorem orbitDist_eq_zero_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] (x y : V) :
    orbitDist G x y = 0 ↔ orbitMk G x = orbitMk G y := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : CompactSpace G := Finite.compactSpace
  let _ : ContinuousSMul G V :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  exact PaperLib.MulAction.orbitDist_eq_zero_iff (G := G)

theorem orbitDist_eq_zero_iff_exists (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] (x y : V) :
    orbitDist G x y = 0 ↔ ∃ g : G, (g : V ≃ₗᵢ[ℝ] V) y = x := by
  rw [orbitDist_eq_zero_iff, orbitMk_eq_orbitMk_iff]

/-- Natural quotient metric space structure on $V / G$ for any finite orthogonal subgroup
$G \le O(V)$. -/
noncomputable instance instMetricSpaceOrbitSpace (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] :
    MetricSpace (OrbitSpace G V) :=
  let _ : IsIsometricSMul G V :=
    { isometry_smul := fun g ↦ Isometry.of_dist_eq fun x y ↦ LinearIsometryEquiv.dist_map g.1 x y }
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let _ : CompactSpace G := Finite.compactSpace
  let _ : ContinuousSMul G V :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  PaperLib.MulAction.orbitRelQuotientMetricSpace G V

/-- The quotient map $x \mapsto [x]$ is $1$-Lipschitz. -/
theorem lipschitzWith_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    LipschitzWith 1 (orbitMk G (V := V)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_orbitMk, dist_eq_norm]
  exact orbitDist_le_norm_sub G x y

/-- The quotient map $x \mapsto [x]$ is continuous. -/
theorem continuous_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    Continuous (orbitMk G (V := V)) :=
  (lipschitzWith_orbitMk G).continuous

/-- The quotient map $x \mapsto [x]$ is an open map: the image of every open ball of radius
$\varepsilon$ around $x$ contains the metric ball of radius $\varepsilon$ around $[x]$. -/
theorem isOpenMap_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsOpenMap (orbitMk G (V := V)) := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  obtain ⟨y, rfl⟩ := orbitMk_surjective G q
  rw [Metric.mem_ball, dist_orbitMk] at hq
  have hmem : Quotient.mk (MulAction.orbitRel G V) y ∈
      Quotient.mk (MulAction.orbitRel G V) '' Metric.ball x ε := by
    rw [PaperLib.MulAction.image_quotientMk_ball (G := G) x ε]
    exact hq
  exact Set.image_mono hball hmem

/-- Squared orbital distance commutes with the infimum over $G$. -/
theorem orbitDist_sq (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x y : V) :
    orbitDist G x y ^ 2 = ⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2 := by
  have hbdd : BddBelow (Set.range fun g : G ↦ ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact sq_nonneg _⟩
  apply le_antisymm
  · refine le_ciInf fun g ↦ ?_
    exact pow_le_pow_left₀ (orbitDist_nonneg G x y) (orbitDist_le_norm_sub_smul G x y g) 2
  · have hnn : 0 ≤ ⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2 := le_ciInf fun _ ↦ sq_nonneg _
    have hsqrt : Real.sqrt (⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2) ≤ orbitDist G x y := by
      rw [orbitDist_apply]
      refine le_ciInf fun g ↦ ?_
      calc Real.sqrt (⨅ h : G, ‖x - (h : V ≃ₗᵢ[ℝ] V) y‖ ^ 2)
          ≤ Real.sqrt (‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2) :=
            Real.sqrt_le_sqrt (ciInf_le hbdd g)
        _ = ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ := Real.sqrt_sq (norm_nonneg _)
    calc (⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2)
        = Real.sqrt (⨅ g : G, ‖x - (g : V ≃ₗᵢ[ℝ] V) y‖ ^ 2) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ orbitDist G x y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- The $G$-invariant Fréchet functional lifted to $V$:
$F(m) = \frac{1}{n} \sum_{i=1}^n \inf_{g \in G} \|m - g x_i\|^2$. -/
noncomputable def frechetFunctional (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (m : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ⨅ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2

theorem frechetFunctional_def (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ} (x : Fin n → V) :
    frechetFunctional G x =
      fun m ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ⨅ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
  rfl

@[grind =]
theorem frechetFunctional_apply (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (m : V) :
    frechetFunctional G x m =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⨅ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
  rfl

/-- Compatibility between the metric Fréchet functional on $V / G$ and the lifted functional on
$V$. -/
@[simp]
theorem frechetFunctionalMetric_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (m : V) :
    frechetFunctionalMetric (fun i ↦ orbitMk G (x i)) (orbitMk G m) =
      frechetFunctional G x m := by
  simp only [frechetFunctionalMetric_apply, dist_orbitMk, orbitDist_sq, frechetFunctional_apply]

/-- $G$-invariance of the lifted Fréchet functional. -/
theorem frechetFunctional_smul (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (g : G) (m : V) :
    frechetFunctional G x ((g : V ≃ₗᵢ[ℝ] V) m) = frechetFunctional G x m := by
  rw [← frechetFunctionalMetric_orbitMk, orbitMk_smul, frechetFunctionalMetric_orbitMk]

/-- Equivalence between Fréchet means in $V / G$ and global minimizers of the lifted Fréchet
functional on $V$. -/
theorem isFrechetMeanMetric_orbitMk_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (y : V) :
    IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G y) ↔
      ∀ m : V, frechetFunctional G x y ≤ frechetFunctional G x m := by
  rw [isFrechetMeanMetric_iff, (orbitMk_surjective G).forall]
  simp only [frechetFunctionalMetric_orbitMk]

/-- Equivalence between Karcher means in $V / G$ and local minimizers of the lifted Fréchet
functional on $V$, using continuity and openness of `orbitMk`. -/
theorem isKarcherMeanMetric_orbitMk_iff (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (x : Fin n → V) (y : V) :
    IsKarcherMeanMetric (fun i ↦ orbitMk G (x i)) (orbitMk G y) ↔
      IsLocalMin (frechetFunctional G x) y := by
  rw [isKarcherMeanMetric_iff]
  constructor
  · intro h
    have hpre : (orbitMk G) ⁻¹' {q | frechetFunctionalMetric (fun i ↦ orbitMk G (x i))
        (orbitMk G y) ≤ frechetFunctionalMetric (fun i ↦ orbitMk G (x i)) q} ∈ 𝓝 y :=
      (continuous_orbitMk G).continuousAt.preimage_mem_nhds h
    refine Filter.mem_of_superset hpre fun m hm ↦ ?_
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, frechetFunctionalMetric_orbitMk] using hm
  · intro h
    obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp h
    have himg : orbitMk G '' U ∈ 𝓝 (orbitMk G y) :=
      (isOpenMap_orbitMk G U hUopen).mem_nhds ⟨y, hyU, rfl⟩
    refine Filter.mem_of_superset himg ?_
    rintro _ ⟨m, hmU, rfl⟩
    change frechetFunctionalMetric _ _ ≤ frechetFunctionalMetric _ _
    rw [frechetFunctionalMetric_orbitMk, frechetFunctionalMetric_orbitMk]
    exact hUsub hmU

/-- Norm induced on the orbit space $V / G$ by orthogonal invariance $\|g x\| = \|x\|$. -/
noncomputable def orbitNorm (G : Subgroup (V ≃ₗᵢ[ℝ] V)) : OrbitSpace G V → ℝ :=
  orbitLift G (fun x ↦ ‖x‖) fun g x ↦ LinearIsometryEquiv.norm_map g.1 x

@[simp, grind =]
theorem orbitNorm_orbitMk (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) :
    orbitNorm G (orbitMk G x) = ‖x‖ := by rfl

theorem orbitNorm_nonneg (G : Subgroup (V ≃ₗᵢ[ℝ] V)) (q : OrbitSpace G V) :
    0 ≤ orbitNorm G q := by
  obtain ⟨x, rfl⟩ := orbitMk_surjective G q
  rw [orbitNorm_orbitMk]; exact norm_nonneg x

private theorem isFrechetMeanMetric_of_min_tuple (G : Subgroup (V ≃ₗᵢ[ℝ] V)) {n : ℕ}
    (hn : 0 < n) (x : Fin n → V) (g₀ : Fin n → G)
    (hg₀ : ∀ g : Fin n → G,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(g₀ i : V ≃ₗᵢ[ℝ] V) (x i) - euclideanMean (fun j ↦ (g₀ j : V ≃ₗᵢ[ℝ] V) (x j))‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(g i : V ≃ₗᵢ[ℝ] V) (x i) - euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j))‖ ^ 2)
    (hatt : ∀ (m : V) (i : Fin n), ∃ g : G, ‖m - (g : V ≃ₗᵢ[ℝ] V) (x i)‖ = orbitDist G m (x i)) :
    IsFrechetMeanMetric (fun i ↦ orbitMk G (x i))
      (orbitMk G (euclideanMean (fun i ↦ (g₀ i : V ≃ₗᵢ[ℝ] V) (x i)))) := by
  refine (isFrechetMeanMetric_orbitMk_iff G x _).mpr fun m ↦ ?_
  let μ₀ := euclideanMean (fun j ↦ (g₀ j : V ≃ₗᵢ[ℝ] V) (x j))
  have hle₁ : frechetFunctional G x μ₀ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖(g₀ i : V ≃ₗᵢ[ℝ] V) (x i) - μ₀‖ ^ 2 := by
    rw [frechetFunctional_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← orbitDist_sq, norm_sub_rev]
    exact pow_le_pow_left₀ (orbitDist_nonneg G μ₀ (x i))
      (orbitDist_le_norm_sub_smul G μ₀ (x i) (g₀ i)) 2
  choose gm hgm using hatt m
  have hgm_eq : frechetFunctional G x m =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖m - (gm i : V ≃ₗᵢ[ℝ] V) (x i)‖ ^ 2 := by
    rw [frechetFunctional_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← orbitDist_sq, hgm i]
  refine hle₁.trans ?_
  rw [hgm_eq, mean_sq_norm_sub_eq hn (fun i ↦ (gm i : V ≃ₗᵢ[ℝ] V) (x i)) m]
  linarith [hg₀ gm, sq_nonneg ‖m - euclideanMean (fun i ↦ (gm i : V ≃ₗᵢ[ℝ] V) (x i))‖]

/-- For any finite $G \le O(V)$ and nonempty sample ($n > 0$), there exist orbit representatives
whose Euclidean mean projects to a global Fréchet mean in $V / G$. -/
theorem exists_frechetMean_euclideanMean (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) (x : Fin n → V) :
    ∃ g : Fin n → G,
      IsFrechetMeanMetric (fun i ↦ orbitMk G (x i))
        (orbitMk G (euclideanMean (fun i ↦ (g i : V ≃ₗᵢ[ℝ] V) (x i)))) := by
  let Φ : (Fin n → G) → ℝ := fun g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖(g i : V ≃ₗᵢ[ℝ] V) (x i) - euclideanMean (fun j ↦ (g j : V ≃ₗᵢ[ℝ] V) (x j))‖ ^ 2
  obtain ⟨g₀, -, hg₀⟩ := Set.exists_min_image Set.univ Φ Set.finite_univ
    ⟨fun _ ↦ 1, Set.mem_univ _⟩
  exact ⟨g₀, isFrechetMeanMetric_of_min_tuple G hn x g₀ (fun g ↦ hg₀ g (Set.mem_univ g))
    fun m i ↦ exists_orbitDist_eq G m (x i)⟩

/-- Existence of a global Fréchet mean in $V / G$ when $G$ is finite and $n > 0$. -/
theorem exists_isFrechetMeanMetric (G : Subgroup (V ≃ₗᵢ[ℝ] V)) [Finite G] {n : ℕ}
    (hn : 0 < n) (x : Fin n → V) :
    ∃ μ : OrbitSpace G V, IsFrechetMeanMetric (fun i ↦ orbitMk G (x i)) μ := by
  obtain ⟨g, hg⟩ := exists_frechetMean_euclideanMean G hn x
  exact ⟨_, hg⟩

end OrbitMetric

/-! ## Sign-Invariance Subgroup `G = ±` -/

section SignGroup

/-- The sign-invariance subgroup $\{\pm I\} \le O(V)$ generated by negation on $V$. -/
def signGroup (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {1, LinearIsometryEquiv.neg ℝ}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · left; ext x; simp
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · right; ext x; simp

theorem signGroup_def (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (signGroup V : Set (V ≃ₗᵢ[ℝ] V)) = {1, LinearIsometryEquiv.neg ℝ} := by
  rfl

@[simp, grind =]
theorem mem_signGroup_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : V ≃ₗᵢ[ℝ] V} :
    g ∈ signGroup V ↔ g = 1 ∨ g = LinearIsometryEquiv.neg ℝ := by
  rfl

instance instFiniteSignGroup (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Finite (signGroup V) := by
  have hfin : ({1, LinearIsometryEquiv.neg ℝ} : Set (V ≃ₗᵢ[ℝ] V)).Finite :=
    (Set.finite_singleton _).insert _
  exact hfin.to_subtype

noncomputable instance instFintypeSignGroup (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Fintype (signGroup V) :=
  Fintype.ofFinite (signGroup V)

/-- Quotient metric formula for sign invariance: $d([x], [y]) = \min\{\|x - y\|, \|x + y\|\}$. -/
theorem orbitDist_signGroup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) :
    orbitDist (signGroup V) x y = min ‖x - y‖ ‖x + y‖ := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · simpa using orbitDist_le_norm_sub_smul (signGroup V) x y ⟨1, Or.inl rfl⟩
    · simpa [sub_neg_eq_add] using
        orbitDist_le_norm_sub_smul (signGroup V) x y ⟨LinearIsometryEquiv.neg ℝ, Or.inr rfl⟩
  · rw [orbitDist_apply]
    refine le_ciInf ?_
    rintro ⟨g, rfl | rfl⟩
    · simp
    · simp [sub_neg_eq_add]

/-- Lifted Fréchet functional formula for sign invariance:
$F(m) = \frac{1}{n} \sum_{i=1}^n \min\{\|m - x_i\|^2, \|m + x_i\|^2\}$. -/
theorem frechetFunctional_signGroup {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (x : Fin n → V) (m : V) :
    frechetFunctional (signGroup V) x m =
      (n : ℝ)⁻¹ * ∑ i : Fin n, min (‖m - x i‖ ^ 2) (‖m + x i‖ ^ 2) := by
  rw [frechetFunctional_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← orbitDist_sq, orbitDist_signGroup]
  rcases le_total ‖m - x i‖ ‖m + x i‖ with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]

end SignGroup

/-! ## Matrix Orthogonal Group Bridge on `EuclideanSpace ℝ (Fin d)` -/

section OrthMatBridge

/-- Group homomorphism embedding
$O(d) = \mathrm{Matrix.orthogonalGroup}(\mathrm{Fin}\, d, \mathbb{R})$
into orthogonal linear isometric equivalences on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev orthMatToLIE {d : ℕ} :
    Matrix.orthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv

@[grind =]
theorem orthMatToLIE_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    orthMatToLIE g v = WithLp.toLp 2 (g.1 *ᵥ v.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply g v

@[grind =]
theorem orthMatToLIE_apply_ofLp {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (orthMatToLIE g v).ofLp = g.1 *ᵥ v.ofLp := by
  rw [orthMatToLIE_apply]

@[simp, grind =]
theorem orthMatToLIE_symm_apply_ofLp {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ((orthMatToLIE g).symm v).ofLp = g.1ᵀ *ᵥ v.ofLp := by
  dsimp only [orthMatToLIE]
  rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

theorem orthMatToLIE_inv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthMatToLIE g⁻¹ = (orthMatToLIE g).symm :=
  map_inv orthMatToLIE g

theorem orthMatToLIE_inv_apply_ofLp {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (orthMatToLIE g⁻¹ v).ofLp = g.1ᵀ *ᵥ v.ofLp := by
  rw [orthMatToLIE_inv, orthMatToLIE_symm_apply_ofLp]

theorem orthMatToLIE_injective {d : ℕ} :
    Function.Injective (orthMatToLIE (d := d)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_injective

/-- Image of a matrix orthogonal subgroup $G \le O(d)$ in
`Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))`. -/
noncomputable def orthMatSubgroup {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    Subgroup (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  G.map orthMatToLIE

theorem orthMatSubgroup_def {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    orthMatSubgroup G = G.map orthMatToLIE := by rfl

@[simp, grind =]
theorem mem_orthMatSubgroup_iff {d : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    {e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)} :
    e ∈ orthMatSubgroup G ↔ ∃ g ∈ G, orthMatToLIE g = e :=
  Subgroup.mem_map

/-- Multiplicative isomorphism between $G \le O(d)$ and `orthMatSubgroup G`. -/
noncomputable def orthMatSubgroupEquiv {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) :
    G ≃* orthMatSubgroup G :=
  G.equivMapOfInjective orthMatToLIE orthMatToLIE_injective

instance instFiniteOrthMatSubgroup {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Finite G] :
    Finite (orthMatSubgroup G) :=
  Finite.of_equiv G (orthMatSubgroupEquiv G).toEquiv

/-- Explicit `Fintype` bridge from `G` to `orthMatSubgroup G`. -/
@[instance_reducible]
noncomputable def fintypeOrthMatSubgroup {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) [Fintype G] :
    Fintype (orthMatSubgroup G) :=
  Fintype.ofEquiv G (orthMatSubgroupEquiv G).toEquiv

theorem orbitDist_orthMatSubgroup {d : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    orbitDist (orthMatSubgroup G) x y = ⨅ g : G, ‖x - orthMatToLIE g.1 y‖ := by
  apply le_antisymm
  · refine le_ciInf fun g ↦ ?_
    exact orbitDist_le_norm_sub_smul (orthMatSubgroup G) x y
      ⟨orthMatToLIE g.1, g.1, g.2, rfl⟩
  · rw [orbitDist_apply]
    refine le_ciInf ?_
    rintro ⟨e, g, hgG, rfl⟩
    have hbd : BddBelow (Set.range fun g : G ↦ ‖x - orthMatToLIE g.1 y‖) :=
      ⟨0, by rintro _ ⟨g, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbd ⟨g, hgG⟩

private theorem continuous_sum_univ {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] [Fintype ι] {f : ι → α → β}
    (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i : ι, f i a) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun a : α ↦ ∑ i ∈ s, f i a) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s his ih => simp only [Finset.sum_insert his]; exact (hf i).add ih

private theorem continuous_orthMatToLIE_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ orthMatToLIE g y) :=
  ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y
    |>.continuous.comp Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv

/-- When $G \le O(d)$ is compact, the orbital distance infimum is attained by an element of $G$. -/
theorem exists_orthMat_orbitDist_eq {d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ g ∈ G, ‖x - orthMatToLIE g y‖ = orbitDist (orthMatSubgroup G) x y := by
  have hcont : Continuous (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ ‖x - orthMatToLIE g y‖) :=
    (continuous_const.sub (continuous_orthMatToLIE_apply y)).norm
  obtain ⟨g, hgG, hgmin⟩ := hG.exists_isMinOn ⟨1, G.one_mem⟩ hcont.continuousOn
  refine ⟨g, hgG, le_antisymm ?_
    (orbitDist_le_norm_sub_smul (orthMatSubgroup G) x y ⟨orthMatToLIE g, g, hgG, rfl⟩)⟩
  rw [orbitDist_orthMatSubgroup]
  exact le_ciInf fun h ↦ hgmin h.2

/-- Metric separation for any compact matrix orthogonal subgroup $G \le O(d)$: orbital distance
vanishes if and only if the orbits coincide. -/
theorem orbitDist_orthMatSubgroup_eq_zero_iff {d : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (x y : EuclideanSpace ℝ (Fin d)) :
    orbitDist (orthMatSubgroup G) x y = 0 ↔
      orbitMk (orthMatSubgroup G) x = orbitMk (orthMatSubgroup G) y := by
  rw [orbitMk_eq_orbitMk_iff]
  constructor
  · intro h0
    obtain ⟨g, hgG, hg⟩ := exists_orthMat_orbitDist_eq hG x y
    rw [h0] at hg
    exact ⟨⟨orthMatToLIE g, g, hgG, rfl⟩, (sub_eq_zero.mp (norm_eq_zero.mp hg)).symm⟩
  · rintro ⟨⟨e, g, hgG, rfl⟩, rfl⟩
    have hle := orbitDist_le_norm_sub_smul (orthMatSubgroup G) (orthMatToLIE g y) y
      ⟨orthMatToLIE g, g, hgG, rfl⟩
    rw [sub_self, norm_zero] at hle
    exact le_antisymm hle (orbitDist_nonneg _ _ _)

/-- For any compact matrix orthogonal subgroup $G \le O(d)$ and nonempty sample ($n > 0$), there
exist $g_1, \dots, g_n \in G$ whose aligned Euclidean mean $\frac{1}{n} \sum_{i=1}^n g_i x_i$
represents a global Fréchet mean in $\mathbb{R}^d / G$. -/
theorem exists_orthMat_frechetMean_euclideanMean {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ g : Fin n → G,
      IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i))
        (orbitMk (orthMatSubgroup G)
          (euclideanMean (fun i ↦ orthMatToLIE (g i).1 (x i)))) := by
  have hKc : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let Φ : (Fin n → G) → ℝ := fun g ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖orthMatToLIE (g i).1 (x i) -
        euclideanMean (fun j ↦ orthMatToLIE (g j).1 (x j))‖ ^ 2
  have hcont_term : ∀ i : Fin n,
      Continuous (fun g : Fin n → G ↦ orthMatToLIE (g i).1 (x i)) := fun i ↦
    (continuous_orthMatToLIE_apply (x i)).comp (continuous_subtype_val.comp (continuous_apply i))
  have hcont_mean :
      Continuous (fun g : Fin n → G ↦ euclideanMean (fun j ↦ orthMatToLIE (g j).1 (x j))) := by
    simp only [euclideanMean_apply]
    exact (continuous_const (y := (n : ℝ)⁻¹)).smul (continuous_sum_univ fun j ↦ hcont_term j)
  have hcontΦ : Continuous Φ :=
    continuous_const.mul <| continuous_sum_univ fun i ↦
      ((hcont_term i).sub hcont_mean).norm.pow 2
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn ⟨fun _ ↦ 1, Set.mem_univ _⟩
    hcontΦ.continuousOn
  refine ⟨g₀, isFrechetMeanMetric_of_min_tuple (orthMatSubgroup G) hn x
    (fun i ↦ orthMatSubgroupEquiv G (g₀ i)) ?_ ?_⟩
  · intro g'
    have hcoe : ∀ j : Fin n,
        orthMatToLIE ((orthMatSubgroupEquiv G).symm (g' j)).1 = (g' j).1 := fun j ↦
      congrArg Subtype.val ((orthMatSubgroupEquiv G).apply_symm_apply (g' j))
    exact (hg₀ (Set.mem_univ fun i ↦ (orthMatSubgroupEquiv G).symm (g' i))).trans_eq <| by
      simp only [Φ, hcoe]
  · intro m i
    obtain ⟨g, hgG, hg⟩ := exists_orthMat_orbitDist_eq hG m (x i)
    exact ⟨⟨orthMatToLIE g, g, hgG, rfl⟩, hg⟩

/-- Existence of a global Fréchet mean in $\mathbb{R}^d / G$ for any compact matrix orthogonal
subgroup $G \le O(d)$ and nonempty sample ($n > 0$). -/
theorem exists_isFrechetMeanMetric_orthMatSubgroup {d n : ℕ}
    {G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)}
    (hG : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ μ : OrbitSpace (orthMatSubgroup G) (EuclideanSpace ℝ (Fin d)),
      IsFrechetMeanMetric (fun i ↦ orbitMk (orthMatSubgroup G) (x i)) μ := by
  obtain ⟨g, hg⟩ := exists_orthMat_frechetMean_euclideanMean hG hn x
  exact ⟨_, hg⟩

end OrthMatBridge

end Papers.arxiv_2610_24191
