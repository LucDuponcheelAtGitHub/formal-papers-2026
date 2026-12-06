module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "First integrals of dense
   hard-ball gases", arXiv:2608.29694v1, https://arxiv.org/abs/2608.29694v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29694.OrthogonalInvariants

import PaperLib.Geometry.Euclidean.ReflectionGroup
import Mathlib.Topology.Connected.LocallyConnected
import Papers.arxiv_2608_29694.PolynomialContinuation

/-!
# Boltzmann--Gibbs Hard-Ball Gas Dynamics, Trajectories, and First Integrals

Formalizes the Boltzmann--Gibbs hard-ball gas setup of Gleb Smirnov's *First integrals of dense
hard-ball gases* (`arXiv:2608.29694`): the rectangular box interior, collision-free configuration
space, connected components and collision graph, piecewise-linear hard-ball trajectories with
elastic wall and pair collisions, first integrals, and total and component kinetic energies. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29694».boxInterior`,
  `Papers.«arxiv-2608.29694».collisionFreeConfig`,
  `Papers.«arxiv-2608.29694».IsConnectedComponentIn`,
  `Papers.«arxiv-2608.29694».IsPurePairCollision`,
  `Papers.«arxiv-2608.29694».IsPureWallCollision`,
  `Papers.«arxiv-2608.29694».collisionGraph`: geometric setup and collision graph of a
  connected component of the collision-free configuration space.
* `Papers.«arxiv-2608.29694».wallNormal`,
  `Papers.«arxiv-2608.29694».ballWallAffineReflect`,
  `Papers.«arxiv-2608.29694».ballWallLinearReflect`,
  `Papers.«arxiv-2608.29694».pairCollisionVel`,
  `Papers.«arxiv-2608.29694».IsHardBallTrajectoryPartition`,
  `Papers.«arxiv-2608.29694».HardBallTrajectory`,
  `Papers.«arxiv-2608.29694».IsHardBallPolyInMomentum`,
  `Papers.«arxiv-2608.29694».IsHardBallFirstIntegral`: elastic collision laws, hard-ball
  trajectories, and polynomial-in-momentum first integrals.
* `Papers.«arxiv-2608.29694».totalKineticEnergy`,
  `Papers.«arxiv-2608.29694».componentKineticEnergy`,
  `Papers.«arxiv-2608.29694».isHardBallFirstIntegral_totalKineticEnergy`,
  `Papers.«arxiv-2608.29694».isHardBallFirstIntegral_componentKineticEnergy`,
  `Papers.«arxiv-2608.29694».not_exists_poly_totalKineticEnergy_of_componentKineticEnergy`:
  conservation of total and component kinetic energies and non-reducibility of proper component
  kinetic energies to polynomials in the total kinetic energy.

## Source correspondence

* `main.tex` (`arXiv:2608.29694`):
  - Section 1 (lines 162--215): `boxInterior`, `collisionFreeConfig`, `IsConnectedComponentIn`,
    `IsPurePairCollision`, `IsPureWallCollision`, `collisionGraph`, `totalKineticEnergy`,
    `componentKineticEnergy`, `isHardBallFirstIntegral_totalKineticEnergy`,
    `isHardBallFirstIntegral_componentKineticEnergy`,
    `not_exists_poly_totalKineticEnergy_of_componentKineticEnergy`.
  - Section 4 (lines 582--639, 668--692): `wallNormal`, `ballWallAffineReflect`,
    `ballWallLinearReflect`, `pairCollisionVel`, `HardBallTrajectory`,
    `IsHardBallPolyInMomentum`, `IsHardBallFirstIntegral`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2608_29694

/-! ### 1. Box, Configuration Space, Connected Components, and Collision Graph -/

section Setup

/-- The interior box `∏ k, (ρ, L k - ρ)` in which ball centers must remain. -/
@[expose]
def boxInterior (d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, ρ < x k ∧ x k < L k - ρ}

/-- Definitional unfolding of `boxInterior`. -/
theorem boxInterior_def (d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) :
    boxInterior d ρ L = {x | ∀ k : Fin d, ρ < x k ∧ x k < L k - ρ} :=
  rfl

/-- Membership characterization for `boxInterior`. -/
@[simp, grind =]
theorem mem_boxInterior (d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ boxInterior d ρ L ↔ ∀ k : Fin d, ρ < x k ∧ x k < L k - ρ :=
  Iff.rfl

/-- `boxInterior d ρ L` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_boxInterior (d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) : IsOpen (boxInterior d ρ L) := by
  have heq : boxInterior d ρ L =
      ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Ioo ρ (L k - ρ) := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_Ioo.preimage ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _))

/-- `boxInterior d ρ L` is convex. -/
theorem convex_boxInterior (d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) : Convex ℝ (boxInterior d ρ L) := by
  intro x hx y hy a b ha hb hab k
  have hxk := hx k
  have hyk := hy k
  change ρ < a * x k + b * y k ∧ a * x k + b * y k < L k - ρ
  have hρ_eq : ρ = a * ρ + b * ρ := by rw [← add_mul, hab, one_mul]
  have hL_eq : L k - ρ = a * (L k - ρ) + b * (L k - ρ) := by rw [← add_mul, hab, one_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hyk
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hxk
    · exact ⟨by nlinarith, by nlinarith⟩

/-- The collision-free configuration space of `N` hard balls of radius `ρ` inside the box `L`. -/
@[expose]
def collisionFreeConfig (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) : Set (ConfigSpace d N) :=
  {q | (∀ i : Fin N, q i ∈ boxInterior d ρ L) ∧ ∀ i j : Fin N, i ≠ j → 2 * ρ < ‖q i - q j‖}

/-- Definitional unfolding of `collisionFreeConfig`. -/
theorem collisionFreeConfig_def (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) :
    collisionFreeConfig N d ρ L =
      {q | (∀ i : Fin N, q i ∈ boxInterior d ρ L) ∧ ∀ i j : Fin N, i ≠ j → 2 * ρ < ‖q i - q j‖} :=
  rfl

/-- Membership characterization for `collisionFreeConfig`. -/
@[simp, grind =]
theorem mem_collisionFreeConfig (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (q : ConfigSpace d N) :
    q ∈ collisionFreeConfig N d ρ L ↔
      (∀ i : Fin N, q i ∈ boxInterior d ρ L) ∧ ∀ i j : Fin N, i ≠ j → 2 * ρ < ‖q i - q j‖ :=
  Iff.rfl

/-- Projection to the `i`-th ball center is continuous on `ConfigSpace d N`. -/
theorem continuous_configParticle {d N : ℕ} (i : Fin N) :
    Continuous (fun q : ConfigSpace d N ↦ q i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- Projection to the `k`-th coordinate of ball `i` is continuous on `ConfigSpace d N`. -/
theorem continuous_configCoord {N d : ℕ} (i : Fin N) (k : Fin d) :
    Continuous (fun x : ConfigSpace d N ↦ x i k) :=
  ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_configParticle i)

/-- The set of configurations with `c < ‖x a - x b‖` is open in `ConfigSpace d N`. -/
theorem isOpen_pairDist_gt {N d : ℕ} (a b : Fin N) (c : ℝ) :
    IsOpen {x : ConfigSpace d N | c < ‖x a - x b‖} :=
  isOpen_lt continuous_const ((continuous_configParticle a).sub (continuous_configParticle b)).norm

/-- `collisionFreeConfig N d ρ L` is open in `ConfigSpace d N`. -/
theorem isOpen_collisionFreeConfig (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) :
    IsOpen (collisionFreeConfig N d ρ L) := by
  have heq : collisionFreeConfig N d ρ L =
      (⋂ i : Fin N, (fun q : ConfigSpace d N ↦ q i) ⁻¹' boxInterior d ρ L) ∩
      ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2},
        {q : ConfigSpace d N | 2 * ρ < ‖q p.1.1 - q p.1.2‖} := by
    ext q
    simp only [mem_collisionFreeConfig, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦
      (isOpen_boxInterior d ρ L).preimage (continuous_configParticle i)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_pairDist_gt p.1.1 p.1.2 (2 * ρ))

/-- Predicate expressing that `S` is a connected component of `Ω`. -/
@[expose]
def IsConnectedComponentIn {α : Type*} [TopologicalSpace α] (Ω S : Set α) : Prop :=
  ∃ q₀ ∈ Ω, S = connectedComponentIn Ω q₀

/-- Definitional unfolding of `IsConnectedComponentIn`. -/
theorem isConnectedComponentIn_def {α : Type*} [TopologicalSpace α] (Ω S : Set α) :
    IsConnectedComponentIn Ω S ↔ ∃ q₀ ∈ Ω, S = connectedComponentIn Ω q₀ :=
  Iff.rfl

/-- Characterization of `IsConnectedComponentIn`. -/
theorem isConnectedComponentIn_iff {α : Type*} [TopologicalSpace α] (Ω S : Set α) :
    IsConnectedComponentIn Ω S ↔ ∃ q₀ ∈ Ω, S = connectedComponentIn Ω q₀ :=
  Iff.rfl

/-- Any connected component of `Ω` is nonempty. -/
theorem IsConnectedComponentIn.nonempty {α : Type*} [TopologicalSpace α] {Ω S : Set α}
    (h : IsConnectedComponentIn Ω S) : S.Nonempty := by
  rcases h with ⟨q₀, hq₀, rfl⟩
  exact ⟨q₀, mem_connectedComponentIn hq₀⟩

/-- Any connected component of `Ω` is a subset of `Ω`. -/
theorem IsConnectedComponentIn.subset {α : Type*} [TopologicalSpace α] {Ω S : Set α}
    (h : IsConnectedComponentIn Ω S) : S ⊆ Ω := by
  rcases h with ⟨q₀, _, rfl⟩
  exact connectedComponentIn_subset Ω q₀

/-- Any connected component of `Ω` is connected. -/
theorem IsConnectedComponentIn.isConnected {α : Type*} [TopologicalSpace α] {Ω S : Set α}
    (h : IsConnectedComponentIn Ω S) : IsConnected S := by
  rcases h with ⟨q₀, hq₀, rfl⟩
  exact ⟨⟨q₀, mem_connectedComponentIn hq₀⟩, isPreconnected_connectedComponentIn⟩

/-- Any connected component of an open set in a locally connected space is open. -/
theorem IsConnectedComponentIn.isOpen {α : Type*} [TopologicalSpace α] [LocallyConnectedSpace α]
    {Ω S : Set α} (hΩ : IsOpen Ω) (h : IsConnectedComponentIn Ω S) : IsOpen S := by
  rcases h with ⟨q₀, _, rfl⟩
  exact hΩ.connectedComponentIn

/-- Any connected subset `C ⊆ Ω` meeting a connected component `S` of `Ω` lies inside `S`. -/
theorem IsConnectedComponentIn.subset_of_isConnected {α : Type*} [TopologicalSpace α]
    {Ω S C : Set α} (hS : IsConnectedComponentIn Ω S) (hC_conn : IsConnected C)
    (hC_sub : C ⊆ Ω) (hmeet : (C ∩ S).Nonempty) : C ⊆ S := by
  rcases hS with ⟨q₀, _, rfl⟩
  rcases hmeet with ⟨y, hyC, hyS⟩
  rw [connectedComponentIn_eq hyS]
  exact hC_conn.isPreconnected.subset_connectedComponentIn hyC hC_sub

/-- A configuration `q` represents a pure pair collision between distinct balls `i` and `j` if all
ball centers lie in `boxInterior d ρ L`, `‖q i - q j‖ = 2 * ρ`, and all other pairs are strictly
separated beyond `2 * ρ`. -/
@[expose]
def IsPurePairCollision (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i j : Fin N)
    (q : ConfigSpace d N) : Prop :=
  i ≠ j ∧ (∀ a : Fin N, q a ∈ boxInterior d ρ L) ∧ ‖q i - q j‖ = 2 * ρ ∧
    ∀ a b : Fin N, a ≠ b → s(a, b) ≠ s(i, j) → 2 * ρ < ‖q a - q b‖

/-- Characterization of `IsPurePairCollision`. -/
theorem isPurePairCollision_iff (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i j : Fin N)
    (q : ConfigSpace d N) :
    IsPurePairCollision N d ρ L i j q ↔
      i ≠ j ∧ (∀ a : Fin N, q a ∈ boxInterior d ρ L) ∧ ‖q i - q j‖ = 2 * ρ ∧
        ∀ a b : Fin N, a ≠ b → s(a, b) ≠ s(i, j) → 2 * ρ < ‖q a - q b‖ :=
  Iff.rfl

/-- Pure pair collisions are symmetric in the colliding pair `(i, j)`. -/
theorem IsPurePairCollision.symm {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ} {i j : Fin N}
    {q : ConfigSpace d N} (h : IsPurePairCollision N d ρ L i j q) :
    IsPurePairCollision N d ρ L j i q :=
  ⟨h.1.symm, h.2.1, by rw [norm_sub_rev, h.2.2.1], fun a b hab hne ↦
    h.2.2.2 a b hab (by rwa [Sym2.eq_swap (a := i) (b := j)])⟩

/-- A configuration `q` represents a pure wall collision of ball `i` against the `k`-th coordinate
wall (`upper = true` for `L k - ρ`, `upper = false` for `ρ`) if all other coordinates of ball `i`,
all other balls, and all pairwise distances satisfy the strict interior inequalities. -/
@[expose]
def IsPureWallCollision (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) (q : ConfigSpace d N) : Prop :=
  (q i k = if upper then L k - ρ else ρ) ∧
    (∀ m : Fin d, m ≠ k → ρ < q i m ∧ q i m < L m - ρ) ∧
    (∀ a : Fin N, a ≠ i → q a ∈ boxInterior d ρ L) ∧
    (∀ a b : Fin N, a ≠ b → 2 * ρ < ‖q a - q b‖)

/-- Characterization of `IsPureWallCollision`. -/
theorem isPureWallCollision_iff (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) (q : ConfigSpace d N) :
    IsPureWallCollision N d ρ L i k upper q ↔
      (q i k = if upper then L k - ρ else ρ) ∧
        (∀ m : Fin d, m ≠ k → ρ < q i m ∧ q i m < L m - ρ) ∧
        (∀ a : Fin N, a ≠ i → q a ∈ boxInterior d ρ L) ∧
        (∀ a b : Fin N, a ≠ b → 2 * ρ < ‖q a - q b‖) :=
  Iff.rfl

/-- The collision graph on `Fin N` associated with a subset `Ω_γ`: distinct balls `i` and `j` are
adjacent when a continuous path in `Ω_γ` on `[0, 1)` ends in a pure `(i, j)` pair collision at
time `1`. -/
@[expose]
def collisionGraph (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (Ω_γ : Set (ConfigSpace d N)) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ γ : ℝ → ConfigSpace d N,
    ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Ico 0 1, γ t ∈ Ω_γ) ∧
      IsPurePairCollision N d ρ L i j (γ 1)
  symm := ⟨fun _ _ ⟨hne, γ, hcont, hmem, hcoll⟩ ↦ ⟨hne.symm, γ, hcont, hmem, hcoll.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `collisionGraph`. -/
@[simp, grind =]
theorem collisionGraph_adj_iff (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ)
    (Ω_γ : Set (ConfigSpace d N)) (i j : Fin N) :
    (collisionGraph N d ρ L Ω_γ).Adj i j ↔
      i ≠ j ∧ ∃ γ : ℝ → ConfigSpace d N,
        ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Ico 0 1, γ t ∈ Ω_γ) ∧
          IsPurePairCollision N d ρ L i j (γ 1) :=
  Iff.rfl

end Setup

/-! ### 2. Hard-Ball Reflections, Trajectories, First Integrals, and Kinetic Energies -/

section Dynamics

/-- Outward unit normal vector to the `k`-th coordinate wall (`upper = true` for `+e_k`,
`upper = false` for `-e_k`). -/
@[expose]
def wallNormal (d : ℕ) (k : Fin d) (upper : Bool) : EuclideanSpace ℝ (Fin d) :=
  (if upper then (1 : ℝ) else -1) • EuclideanSpace.single k (1 : ℝ)

/-- Definitional unfolding of `wallNormal`. -/
theorem wallNormal_def (d : ℕ) (k : Fin d) (upper : Bool) :
    wallNormal d k upper = (if upper then (1 : ℝ) else -1) • EuclideanSpace.single k (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `wallNormal`. -/
@[simp, grind =]
theorem wallNormal_apply (d : ℕ) (k : Fin d) (upper : Bool) (m : Fin d) :
    wallNormal d k upper m = if m = k then (if upper then (1 : ℝ) else -1) else 0 := by
  rw [wallNormal_def, PiLp.smul_apply, smul_eq_mul]
  change (if upper then (1 : ℝ) else -1) *
    (PiLp.single (2 : ENNReal) k (1 : ℝ) : PiLp 2 (fun _ : Fin d ↦ ℝ)) m = _
  rw [PiLp.single_apply]
  split_ifs <;> simp

/-- `wallNormal d k upper` has unit Euclidean norm. -/
@[simp]
theorem norm_wallNormal (d : ℕ) (k : Fin d) (upper : Bool) : ‖wallNormal d k upper‖ = 1 := by
  have he : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one k
  rw [wallNormal_def, norm_smul, he, mul_one]
  cases upper <;> norm_num

/-- Affine reflection of the `i`-th ball's position across the `k`-th coordinate wall. -/
@[expose]
def ballWallAffineReflect (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) (q : ConfigSpace d N) : ConfigSpace d N :=
  WithLp.toLp 2 (fun a ↦
    if a = i then
      WithLp.toLp 2 (fun m ↦
        if m = k then (if upper then 2 * (L k - ρ) - q i k else 2 * ρ - q i k) else q i m)
    else q a)

/-- Definitional unfolding of `ballWallAffineReflect`. -/
theorem ballWallAffineReflect_def (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) (q : ConfigSpace d N) :
    ballWallAffineReflect N d ρ L i k upper q =
      WithLp.toLp 2 (fun a ↦
        if a = i then
          WithLp.toLp 2 (fun m ↦
            if m = k then (if upper then 2 * (L k - ρ) - q i k else 2 * ρ - q i k) else q i m)
        else q a) :=
  rfl

/-- Particle evaluation of `ballWallAffineReflect`. -/
@[simp, grind =]
theorem ballWallAffineReflect_apply (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (i : Fin N) (k : Fin d)
    (upper : Bool) (q : ConfigSpace d N) (a : Fin N) :
    ballWallAffineReflect N d ρ L i k upper q a =
      if a = i then
        WithLp.toLp 2 (fun m ↦
          if m = k then (if upper then 2 * (L k - ρ) - q i k else 2 * ρ - q i k) else q i m)
      else q a :=
  rfl

/-- Linear reflection of the `i`-th ball's momentum across the `k`-th coordinate wall. -/
@[expose]
def ballWallLinearReflect (N d : ℕ) (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    ConfigSpace d N :=
  flipCoordConfig i k p

/-- Definitional unfolding of `ballWallLinearReflect`. -/
theorem ballWallLinearReflect_def (N d : ℕ) (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    ballWallLinearReflect N d i k p = flipCoordConfig i k p :=
  rfl

/-- Particle evaluation of `ballWallLinearReflect`. -/
@[simp, grind =]
theorem ballWallLinearReflect_apply (N d : ℕ) (i : Fin N) (k : Fin d) (p : ConfigSpace d N)
    (a : Fin N) :
    ballWallLinearReflect N d i k p a =
      if a = i then WithLp.toLp 2 (fun m ↦ if m = k then -p i k else p i m) else p a :=
  flipCoordConfig_apply i k p a

/-- `ballWallLinearReflect N d i k` is an involution. -/
@[simp]
theorem ballWallLinearReflect_involutive (N d : ℕ) (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    ballWallLinearReflect N d i k (ballWallLinearReflect N d i k p) = p := by
  ext a m
  by_cases ha : a = i <;> by_cases hm : m = k <;> simp [ha, hm]

/-- `ballWallLinearReflect` preserves the Euclidean norm of every ball's momentum. -/
theorem norm_ballWallLinearReflect_particle (N d : ℕ) (i : Fin N) (k : Fin d)
    (p : ConfigSpace d N) (a : Fin N) :
    ‖ballWallLinearReflect N d i k p a‖ = ‖p a‖ := by
  by_cases ha : a = i
  · subst ha
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m = k <;> simp [hm]
  · simp [ha]

/-- `ballWallLinearReflect` preserves the total Euclidean norm of `p : ConfigSpace d N`. -/
theorem norm_ballWallLinearReflect (N d : ℕ) (i : Fin N) (k : Fin d) (p : ConfigSpace d N) :
    ‖ballWallLinearReflect N d i k p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [norm_ballWallLinearReflect_particle]

/-- Elastic post-collision momenta for balls `i` and `j` at configuration `q` with radius `ρ`. -/
@[expose]
def pairCollisionVel (N d : ℕ) (ρ : ℝ) (i j : Fin N) (q p : ConfigSpace d N) :
    ConfigSpace d N :=
  pairCollideConfig i j ((1 / (2 * ρ)) • (q i - q j)) p

/-- Definitional unfolding of `pairCollisionVel`. -/
theorem pairCollisionVel_def (N d : ℕ) (ρ : ℝ) (i j : Fin N) (q p : ConfigSpace d N) :
    pairCollisionVel N d ρ i j q p =
      pairCollideConfig i j ((1 / (2 * ρ)) • (q i - q j)) p :=
  rfl

/-- Particle evaluation of `pairCollisionVel`. -/
@[simp, grind =]
theorem pairCollisionVel_apply (N d : ℕ) (ρ : ℝ) (i j : Fin N) (q p : ConfigSpace d N)
    (a : Fin N) :
    pairCollisionVel N d ρ i j q p a =
      if a = i then p i - ⟪p i - p j, (1 / (2 * ρ)) • (q i - q j)⟫_ℝ • ((1 / (2 * ρ)) • (q i - q j))
      else if a = j then
        p j + ⟪p i - p j, (1 / (2 * ρ)) • (q i - q j)⟫_ℝ • ((1 / (2 * ρ)) • (q i - q j))
      else p a :=
  pairCollideConfig_apply i j ((1 / (2 * ρ)) • (q i - q j)) p a

/-- Unit collision normal normalization when `0 < ρ` and `‖u‖ = 2 * ρ`. -/
theorem norm_pairUnit {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 2 * ρ) : ‖(1 / (2 * ρ)) • u‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hu, one_div,
    inv_mul_cancel₀ (by positivity)]

/-- `pairCollisionVel N d ρ i j q` is an involution whenever `i ≠ j`, `0 < ρ`, and
`‖q i - q j‖ = 2 * ρ`. -/
theorem pairCollisionVel_involutive {N d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {i j : Fin N} (hij : i ≠ j)
    {q : ConfigSpace d N} (hq : ‖q i - q j‖ = 2 * ρ) (p : ConfigSpace d N) :
    pairCollisionVel N d ρ i j q (pairCollisionVel N d ρ i j q p) = p := by
  set n : EuclideanSpace ℝ (Fin d) := (1 / (2 * ρ)) • (q i - q j)
  have hn : ‖n‖ = 1 := norm_pairUnit hρ hq
  have hi : pairCollisionVel N d ρ i j q p i = p i - ⟪p i - p j, n⟫_ℝ • n := by simp [n]
  have hj : pairCollisionVel N d ρ i j q p j = p j + ⟪p i - p j, n⟫_ℝ • n := by
    simp [n, hij.symm]
  have hdiff : pairCollisionVel N d ρ i j q p i - pairCollisionVel N d ρ i j q p j =
      (p i - p j) - (2 * ⟪p i - p j, n⟫_ℝ) • n := by
    rw [hi, hj]; module
  have hinner : ⟪pairCollisionVel N d ρ i j q p i - pairCollisionVel N d ρ i j q p j, n⟫_ℝ =
      -⟪p i - p j, n⟫_ℝ := by
    rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  ext a m
  by_cases hai : a = i
  · subst hai
    have hstep : pairCollisionVel N d ρ a j q (pairCollisionVel N d ρ a j q p) a = p a := by
      have hself : pairCollisionVel N d ρ a j q (pairCollisionVel N d ρ a j q p) a =
          pairCollisionVel N d ρ a j q p a -
            ⟪pairCollisionVel N d ρ a j q p a - pairCollisionVel N d ρ a j q p j, n⟫_ℝ • n := by
        simp [n]
      rw [hself, hinner, hi]
      module
    rw [hstep]
  · by_cases haj : a = j
    · subst haj
      have hstep : pairCollisionVel N d ρ i a q (pairCollisionVel N d ρ i a q p) a = p a := by
        have hself : pairCollisionVel N d ρ i a q (pairCollisionVel N d ρ i a q p) a =
            pairCollisionVel N d ρ i a q p a +
              ⟪pairCollisionVel N d ρ i a q p i - pairCollisionVel N d ρ i a q p a, n⟫_ℝ • n := by
          simp [n, hij.symm]
        rw [hself, hinner, hj]
        module
      rw [hstep]
    · simp [hai, haj]

/-- Elastic pair collision preserves the sum of the two colliding particles' squared norms whenever
`i ≠ j` and either `‖q i - q j‖ = 2 * ρ` (for `ρ > 0`) or `ρ = 0`. -/
theorem pairCollisionVel_sq_norm_add {N d : ℕ} {ρ : ℝ} {i j : Fin N} (hij : i ≠ j)
    {q : ConfigSpace d N} (hq : ‖q i - q j‖ = 2 * ρ) (p : ConfigSpace d N) :
    ‖pairCollisionVel N d ρ i j q p i‖ ^ 2 + ‖pairCollisionVel N d ρ i j q p j‖ ^ 2 =
      ‖p i‖ ^ 2 + ‖p j‖ ^ 2 := by
  set n : EuclideanSpace ℝ (Fin d) := (1 / (2 * ρ)) • (q i - q j)
  have hi : pairCollisionVel N d ρ i j q p i = p i - ⟪p i - p j, n⟫_ℝ • n := by simp [n]
  have hj : pairCollisionVel N d ρ i j q p j = p j + ⟪p i - p j, n⟫_ℝ • n := by
    simp [n, hij.symm]
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · linarith [norm_nonneg (q i - q j)]
  · have hn0 : n = 0 := by simp [n]
    rw [hi, hj, hn0]; simp
  · have hn : ‖n‖ = 1 := norm_pairUnit hpos hq
    set c : ℝ := ⟪p i - p j, n⟫_ℝ
    have hnorm_cn : ‖c • n‖ = |c| := by
      rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
    have hpi : ‖p i - c • n‖ ^ 2 = ‖p i‖ ^ 2 - 2 * (c * ⟪p i, n⟫_ℝ) + c ^ 2 := by
      rw [norm_sub_sq_real, hnorm_cn, sq_abs, real_inner_smul_right]
    have hpj : ‖p j + c • n‖ ^ 2 = ‖p j‖ ^ 2 + 2 * (c * ⟪p j, n⟫_ℝ) + c ^ 2 := by
      rw [norm_add_sq_real, hnorm_cn, sq_abs, real_inner_smul_right]
    have hdiff : ⟪p i, n⟫_ℝ - ⟪p j, n⟫_ℝ = c := by rw [← inner_sub_left]
    rw [hi, hj, hpi, hpj]
    have hcancel : -2 * (c * ⟪p i, n⟫_ℝ) + 2 * (c * ⟪p j, n⟫_ℝ) + 2 * c ^ 2 = 0 := by
      calc
        -2 * (c * ⟪p i, n⟫_ℝ) + 2 * (c * ⟪p j, n⟫_ℝ) + 2 * c ^ 2
            = -2 * c * (⟪p i, n⟫_ℝ - ⟪p j, n⟫_ℝ) + 2 * c ^ 2 := by ring
        _ = -2 * c * c + 2 * c ^ 2 := by rw [hdiff]
        _ = 0 := by ring
    linarith [hcancel]

/-- Partition witness for a piecewise-linear hard-ball trajectory `(q, p)` on `[a, b]` inside
`Ω_γ` with `k ≥ 1` free-flight segments and pure wall or pure pair collisions at each interior
node. -/
@[expose]
def IsHardBallTrajectoryPartition (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ)
    (Ω_γ : Set (ConfigSpace d N)) (a b : ℝ) (q p : ℝ → ConfigSpace d N)
    (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → ConfigSpace d N) : Prop :=
  1 ≤ k ∧ StrictMono t ∧ t 0 = a ∧ t (Fin.last k) = b ∧ ContinuousOn q (Set.Icc a b) ∧
    (∀ r : Fin k,
      (∀ s ∈ Set.Ioo (t r.castSucc) (t r.succ), q s ∈ Ω_γ ∧ p s = v r) ∧
      (∀ s ∈ Set.Icc (t r.castSucc) (t r.succ),
        q s = q (t r.castSucc) + (s - t r.castSucc) • v r)) ∧
    (∀ r : Fin (k - 1),
      let r₀ : Fin k := ⟨r.val, by omega⟩
      let r₁ : Fin k := ⟨r.val + 1, by omega⟩
      let node : Fin (k + 1) := ⟨r.val + 1, by omega⟩
      (∃ (i : Fin N) (m : Fin d) (upper : Bool),
        IsPureWallCollision N d ρ L i m upper (q (t node)) ∧
          v r₁ = ballWallLinearReflect N d i m (v r₀)) ∨
      (∃ i j : Fin N,
        IsPurePairCollision N d ρ L i j (q (t node)) ∧
          v r₁ = pairCollisionVel N d ρ i j (q (t node)) (v r₀)))

/-- A curve `(q, p)` on `[a, b]` is a hard-ball trajectory in `Ω_γ` if it admits a finite partition
into free-flight segments separated by pure wall or pure pair collisions. -/
@[expose]
def HardBallTrajectory (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (Ω_γ : Set (ConfigSpace d N))
    (a b : ℝ) (q p : ℝ → ConfigSpace d N) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → ConfigSpace d N),
    IsHardBallTrajectoryPartition N d ρ L Ω_γ a b q p k t v

/-- Characterization of `HardBallTrajectory`. -/
theorem hardBallTrajectory_iff (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (Ω_γ : Set (ConfigSpace d N))
    (a b : ℝ) (q p : ℝ → ConfigSpace d N) :
    HardBallTrajectory N d ρ L Ω_γ a b q p ↔
      ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (v : Fin k → ConfigSpace d N),
        IsHardBallTrajectoryPartition N d ρ L Ω_γ a b q p k t v :=
  Iff.rfl

/-- A phase-space function `f(q, p)` is polynomial in momentum on `U` with uniformly bounded degree
if there exist `r : ℕ` and `P : ConfigSpace d N → MvPolynomial (Fin N × Fin d) ℝ` with
`(P q).totalDegree ≤ r` and `f q p = evalConfigPoly (P q) p` on `U`. -/
@[expose]
def IsHardBallPolyInMomentum (N d : ℕ) (U : Set (ConfigSpace d N))
    (f : ConfigSpace d N → ConfigSpace d N → ℝ) : Prop :=
  ∃ (r : ℕ) (P : ConfigSpace d N → MvPolynomial (Fin N × Fin d) ℝ),
    (∀ q ∈ U, (P q).totalDegree ≤ r) ∧ ∀ q ∈ U, ∀ p, f q p = evalConfigPoly (P q) p

/-- Characterization of `IsHardBallPolyInMomentum`. -/
theorem isHardBallPolyInMomentum_iff (N d : ℕ) (U : Set (ConfigSpace d N))
    (f : ConfigSpace d N → ConfigSpace d N → ℝ) :
    IsHardBallPolyInMomentum N d U f ↔
      ∃ (r : ℕ) (P : ConfigSpace d N → MvPolynomial (Fin N × Fin d) ℝ),
        (∀ q ∈ U, (P q).totalDegree ≤ r) ∧ ∀ q ∈ U, ∀ p, f q p = evalConfigPoly (P q) p :=
  Iff.rfl

/-- A phase-space function `f` is a hard-ball first integral on `Ω_γ` if it is constant on the
union of open free-flight intervals along every `HardBallTrajectory`. -/
@[expose]
def IsHardBallFirstIntegral (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ) (Ω_γ : Set (ConfigSpace d N))
    (f : ConfigSpace d N → ConfigSpace d N → ℝ) : Prop :=
  ∀ (a b : ℝ) (q p : ℝ → ConfigSpace d N) (k : ℕ) (t : Fin (k + 1) → ℝ)
    (v : Fin k → ConfigSpace d N),
    IsHardBallTrajectoryPartition N d ρ L Ω_γ a b q p k t v →
      ∀ s₁ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
        ∀ s₂ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
          f (q s₁) (p s₁) = f (q s₂) (p s₂)

/-- Characterization of `IsHardBallFirstIntegral`. -/
theorem isHardBallFirstIntegral_iff (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ)
    (Ω_γ : Set (ConfigSpace d N)) (f : ConfigSpace d N → ConfigSpace d N → ℝ) :
    IsHardBallFirstIntegral N d ρ L Ω_γ f ↔
      ∀ (a b : ℝ) (q p : ℝ → ConfigSpace d N) (k : ℕ) (t : Fin (k + 1) → ℝ)
        (v : Fin k → ConfigSpace d N),
        IsHardBallTrajectoryPartition N d ρ L Ω_γ a b q p k t v →
          ∀ s₁ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
            ∀ s₂ ∈ (⋃ r : Fin k, Set.Ioo (t r.castSucc) (t r.succ)),
              f (q s₁) (p s₁) = f (q s₂) (p s₂) :=
  Iff.rfl

/-- Total kinetic energy `(1 / 2) * ∑ i, ‖p i‖^2` of the `N`-ball system. -/
@[expose]
def totalKineticEnergy {d N : ℕ} (p : ConfigSpace d N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ‖p i‖ ^ 2

/-- Definitional unfolding of `totalKineticEnergy`. -/
theorem totalKineticEnergy_def {d N : ℕ} (p : ConfigSpace d N) :
    totalKineticEnergy p = (1 / 2 : ℝ) * ∑ i : Fin N, ‖p i‖ ^ 2 :=
  rfl

/-- Partial kinetic energy `(1 / 2) * ∑ i ∈ C, ‖p i‖^2` of a subset `C ⊆ Fin N` of balls. -/
@[expose]
def componentKineticEnergy {d N : ℕ} (C : Set (Fin N)) [DecidablePred (· ∈ C)]
    (p : ConfigSpace d N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (· ∈ C), ‖p i‖ ^ 2

/-- Definitional unfolding of `componentKineticEnergy`. -/
theorem componentKineticEnergy_def {d N : ℕ} (C : Set (Fin N)) [DecidablePred (· ∈ C)]
    (p : ConfigSpace d N) :
    componentKineticEnergy C p = (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (· ∈ C), ‖p i‖ ^ 2 :=
  rfl

/-- Elastic pair collision preserves the sum of squared norms over any subset `S` containing both
colliding particles `i` and `j`. -/
theorem sum_sq_norm_pairCollisionVel {N d : ℕ} {ρ : ℝ} {i j : Fin N} (hij : i ≠ j)
    {q : ConfigSpace d N} (hq : ‖q i - q j‖ = 2 * ρ) (p : ConfigSpace d N)
    (S : Finset (Fin N)) (hiS : i ∈ S) (hjS : j ∈ S) :
    ∑ a ∈ S, ‖pairCollisionVel N d ρ i j q p a‖ ^ 2 = ∑ a ∈ S, ‖p a‖ ^ 2 := by
  have hj_er : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
  rw [← Finset.add_sum_erase S _ hiS, ← Finset.add_sum_erase (S.erase i) _ hj_er,
    ← Finset.add_sum_erase S (fun a ↦ ‖p a‖ ^ 2) hiS,
    ← Finset.add_sum_erase (S.erase i) (fun a ↦ ‖p a‖ ^ 2) hj_er,
    ← add_assoc, ← add_assoc, pairCollisionVel_sq_norm_add hij hq p]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_j : a ≠ j := (Finset.mem_erase.mp ha).1
  have ha_i : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  simp [ha_i, ha_j]

private lemma adj_of_pairCollision_node {N d : ℕ} {ρ : ℝ} {L : Fin d → ℝ}
    {Ω_γ : Set (ConfigSpace d N)} {a b : ℝ} {q p : ℝ → ConfigSpace d N} {k : ℕ}
    {t : Fin (k + 1) → ℝ} {v : Fin k → ConfigSpace d N}
    (htraj : IsHardBallTrajectoryPartition N d ρ L Ω_γ a b q p k t v)
    (r : Fin (k - 1)) {i j : Fin N}
    (hcoll : IsPurePairCollision N d ρ L i j (q (t ⟨r.val + 1, by omega⟩))) :
    (collisionGraph N d ρ L Ω_γ).Adj i j := by
  rcases htraj with ⟨hk, hmono, hta, htb, hcont, hseg, _⟩
  let r₀ : Fin k := ⟨r.val, by omega⟩
  let node : Fin (k + 1) := ⟨r.val + 1, by omega⟩
  have hlt : t r₀.castSucc < t node := hmono (show r₀.castSucc < node by simp [r₀, node])
  let m₀ : ℝ := (t r₀.castSucc + t node) / 2
  have hm₀_lt : m₀ < t node := by dsimp [m₀]; linarith
  have hm₀_gt : t r₀.castSucc < m₀ := by dsimp [m₀]; linarith
  let φ : ℝ → ℝ := fun u ↦ (1 - u) * m₀ + u * t node
  have hφ_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ∈ Set.Icc a b := fun u hu ↦ by
    have h0 : t 0 ≤ t r₀.castSucc := hmono.monotone (Fin.zero_le _)
    have h1 : t node ≤ t (Fin.last k) := hmono.monotone (Fin.le_last _)
    exact ⟨by dsimp [φ]; nlinarith [hu.1, hu.2, hm₀_lt, hta],
      by dsimp [φ]; nlinarith [hu.1, hu.2, hm₀_lt, htb]⟩
  refine ⟨hcoll.1, q ∘ φ, hcont.comp (by fun_prop) hφ_Icc, fun u hu ↦ ?_, by simpa [φ] using hcoll⟩
  have hφ_gt : t r₀.castSucc < φ u := by dsimp [φ]; nlinarith [hu.1, hu.2, hm₀_lt, hm₀_gt]
  have hφ_lt : φ u < t node := by
    dsimp [φ]
    rw [show (1 - u) * m₀ + u * t node = t node - (1 - u) * (t node - m₀) by ring]
    nlinarith [hu.1, hu.2, hm₀_lt]
  exact ((hseg r₀).1 (φ u) ⟨hφ_gt, by simpa [r₀, node] using hφ_lt⟩).1

/-- Total kinetic energy is a hard-ball first integral for every configuration region `Ω_γ`. -/
theorem isHardBallFirstIntegral_totalKineticEnergy (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ)
    (Ω_γ : Set (ConfigSpace d N)) :
    IsHardBallFirstIntegral N d ρ L Ω_γ (fun _ p ↦ totalKineticEnergy p) := by
  intro a b q p k t v htraj s₁ hs₁ s₂ hs₂
  rcases Set.mem_iUnion.mp hs₁ with ⟨r₁, hr₁⟩
  rcases Set.mem_iUnion.mp hs₂ with ⟨r₂, hr₂⟩
  have hstep : ∀ (r : ℕ) (hr : r < k),
      totalKineticEnergy (v ⟨r, hr⟩) = totalKineticEnergy (v ⟨0, htraj.1⟩) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < k := by omega
      rw [← ih hr']
      rcases htraj.2.2.2.2.2.2 ⟨r, by omega⟩ with ⟨i, m, upper, _, hv⟩ | ⟨i, j, hcoll, hv⟩
      · simp only [totalKineticEnergy, hv]
        exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by
          rw [norm_ballWallLinearReflect_particle])
      · simp only [totalKineticEnergy, hv]
        exact congrArg _ (sum_sq_norm_pairCollisionVel hcoll.1 hcoll.2.2.1 (v ⟨r, hr'⟩)
          Finset.univ (Finset.mem_univ i) (Finset.mem_univ j))
  dsimp only
  rw [(htraj.2.2.2.2.2.1 r₁).1 s₁ hr₁ |>.2, (htraj.2.2.2.2.2.1 r₂).1 s₂ hr₂ |>.2]
  have h1 := hstep r₁.val r₁.isLt
  have h2 := hstep r₂.val r₂.isLt
  simp only [Fin.eta] at h1 h2
  rw [h1, h2]

/-- The partial kinetic energy of any union `C` of connected components of `collisionGraph` is a
hard-ball first integral. -/
theorem isHardBallFirstIntegral_componentKineticEnergy (N d : ℕ) (ρ : ℝ) (L : Fin d → ℝ)
    (Ω_γ : Set (ConfigSpace d N)) (C : Set (Fin N)) [DecidablePred (· ∈ C)]
    (hC : ∀ i j : Fin N, (collisionGraph N d ρ L Ω_γ).Adj i j → (i ∈ C ↔ j ∈ C)) :
    IsHardBallFirstIntegral N d ρ L Ω_γ (fun _ p ↦ componentKineticEnergy C p) := by
  intro a b q p k t v htraj s₁ hs₁ s₂ hs₂
  rcases Set.mem_iUnion.mp hs₁ with ⟨r₁, hr₁⟩
  rcases Set.mem_iUnion.mp hs₂ with ⟨r₂, hr₂⟩
  have hstep : ∀ (r : ℕ) (hr : r < k),
      componentKineticEnergy C (v ⟨r, hr⟩) = componentKineticEnergy C (v ⟨0, htraj.1⟩) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < k := by omega
      rw [← ih hr']
      rcases htraj.2.2.2.2.2.2 ⟨r, by omega⟩ with ⟨i, m, upper, _, hv⟩ | ⟨i, j, hcoll, hv⟩
      · simp only [componentKineticEnergy, hv]
        exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by
          rw [norm_ballWallLinearReflect_particle])
      · have hijC : i ∈ C ↔ j ∈ C := hC i j (adj_of_pairCollision_node htraj ⟨r, by omega⟩ hcoll)
        simp only [componentKineticEnergy, hv]
        congr 1
        by_cases hiC : i ∈ C
        · exact sum_sq_norm_pairCollisionVel hcoll.1 hcoll.2.2.1 (v ⟨r, hr'⟩)
            (Finset.univ.filter (· ∈ C)) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiC⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hijC.mp hiC⟩)
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hcC : c ∈ C := (Finset.mem_filter.mp hc).2
          have hci : c ≠ i := fun h ↦ hiC (h ▸ hcC)
          have hcj : c ≠ j := fun h ↦ hiC (hijC.mpr (h ▸ hcC))
          simp [hci, hcj]
  dsimp only
  rw [(htraj.2.2.2.2.2.1 r₁).1 s₁ hr₁ |>.2, (htraj.2.2.2.2.2.1 r₂).1 s₂ hr₂ |>.2]
  have h1 := hstep r₁.val r₁.isLt
  have h2 := hstep r₂.val r₂.isLt
  simp only [Fin.eta] at h1 h2
  rw [h1, h2]

/-- For `d ≥ 1` and a proper nonempty subset `C` of `Fin N`, `componentKineticEnergy C` cannot
be expressed as a polynomial in `totalKineticEnergy`. -/
theorem not_exists_poly_totalKineticEnergy_of_componentKineticEnergy {d N : ℕ}
    (hd : 1 ≤ d) {C : Set (Fin N)} [DecidablePred (· ∈ C)]
    (hC_ne : C.Nonempty) (hC_univ : C ≠ Set.univ) :
    ¬ ∃ Φ : Polynomial ℝ, ∀ p : ConfigSpace d N,
      componentKineticEnergy C p = Φ.eval (totalKineticEnergy p) := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨i₀, hi₀⟩ := hC_ne
  have hj₀_ex : ∃ j₀ : Fin N, j₀ ∉ C := by
    by_contra hall
    push Not at hall
    exact hC_univ (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  let k₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one k₀
  let p₁ : ConfigSpace d N := WithLp.toLp 2 (fun i ↦ if i = i₀ then e₀ else 0)
  let p₂ : ConfigSpace d N := WithLp.toLp 2 (fun i ↦ if i = j₀ then e₀ else 0)
  have htke₁ : totalKineticEnergy p₁ = 1 / 2 := by
    simp only [totalKineticEnergy, p₁]
    rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [he₀]
  have htke₂ : totalKineticEnergy p₂ = 1 / 2 := by
    simp only [totalKineticEnergy, p₂]
    rw [Finset.sum_eq_single j₀ (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [he₀]
  have hcke₁ : componentKineticEnergy C p₁ = 1 / 2 := by
    simp only [componentKineticEnergy, p₁]
    rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩) h)]
    simp [he₀]
  have hcke₂ : componentKineticEnergy C p₂ = 0 := by
    simp only [componentKineticEnergy, p₂]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb ↦ by
      have hbj : b ≠ j₀ := fun h ↦ hj₀ (h ▸ (Finset.mem_filter.mp hb).2)
      simp [hbj])
  have h1 := hΦ p₁
  have h2 := hΦ p₂
  rw [htke₁, hcke₁] at h1
  rw [htke₂, hcke₂] at h2
  linarith

end Dynamics

end Papers.arxiv_2608_29694
