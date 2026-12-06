/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Cauchy Problems and Hessian-Type PDEs (`arXiv:2601.05550`)

Defines the singular/degenerate radial Cauchy problem (1.1), the Keller–Osserman integral
conditions (1.2) and (1.3), second-order Sobolev membership predicates built directly on
`TauCeti.Wkp`, and the $p$-$k$-Hessian and $p$-$\Pi_k$-Hessian differential operators and
admissibility cones on `EuclideanSpace ℝ (Fin n)`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2601_05550

/-! ### 1. Cauchy Problem (1.1) and Keller–Osserman Conditions -/

/-- The right-hand side operator of the Cauchy problem (1.1):
$$G(r, v) = C r^{-q} \left(\int_0^r s^{\tau - 1} g(v(s))\,ds\right)^{1/\theta}.$$ -/
def cauchyRHS (C q τ θ : ℝ) (g v : ℝ → ℝ) (r : ℝ) : ℝ :=
  C * r ^ (-q) * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ)

/-- Definitional unfolding of `cauchyRHS`. -/
theorem cauchyRHS_def (C q τ θ : ℝ) (g v : ℝ → ℝ) (r : ℝ) :
    cauchyRHS C q τ θ g v r =
      C * r ^ (-q) * (∫ s in (0 : ℝ)..r, s ^ (τ - 1) * g (v s)) ^ (1 / θ) := by
  rw [cauchyRHS]

/-- `v` is a local solution of the Cauchy problem (1.1) on `[0, R)` with initial value `a`:
`v ∈ C^1[0, R) ∩ C^2(0, R)`, `v(0) = a`, `v'(0) = 0`, `v'(r) = cauchyRHS C q τ θ g v r` on
`(0, R)`, and `v'(r) > 0`, `v''(r) > 0` for all `r ∈ (0, R)`. -/
def IsCauchySolOn (C q τ θ a : ℝ) (g v : ℝ → ℝ) (R : ℝ) : Prop :=
  0 < R ∧
    ContDiffOn ℝ 1 v (Ico 0 R) ∧
    ContDiffOn ℝ 2 v (Ioo 0 R) ∧
    v 0 = a ∧
    derivWithin v (Ico 0 R) 0 = 0 ∧
    ∀ r ∈ Ioo 0 R,
      deriv v r = cauchyRHS C q τ θ g v r ∧
      0 < deriv v r ∧
      0 < deriv (deriv v) r

/-- Definitional unfolding of `IsCauchySolOn`. -/
theorem isCauchySolOn_def (C q τ θ a : ℝ) (g v : ℝ → ℝ) (R : ℝ) :
    IsCauchySolOn C q τ θ a g v R =
      (0 < R ∧
        ContDiffOn ℝ 1 v (Ico 0 R) ∧
        ContDiffOn ℝ 2 v (Ioo 0 R) ∧
        v 0 = a ∧
        derivWithin v (Ico 0 R) 0 = 0 ∧
        ∀ r ∈ Ioo 0 R,
          deriv v r = cauchyRHS C q τ θ g v r ∧
          0 < deriv v r ∧
          0 < deriv (deriv v) r) := by
  rw [IsCauchySolOn]

/-- `v` is an entire solution of the Cauchy problem (1.1) on `[0, +∞)` with initial value `a`:
`v ∈ C^1[0, +∞) ∩ C^2(0, +∞)`, `v(0) = a`, `v'(0) = 0`, and `v'(r) = cauchyRHS C q τ θ g v r`,
`v'(r) > 0`, `v''(r) > 0` for all `r > 0`. -/
def IsEntireCauchySol (C q τ θ a : ℝ) (g v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 v (Ici 0) ∧
    ContDiffOn ℝ 2 v (Ioi 0) ∧
    v 0 = a ∧
    derivWithin v (Ici 0) 0 = 0 ∧
    ∀ r ∈ Ioi (0 : ℝ),
      deriv v r = cauchyRHS C q τ θ g v r ∧
      0 < deriv v r ∧
      0 < deriv (deriv v) r

/-- Definitional unfolding of `IsEntireCauchySol`. -/
theorem isEntireCauchySol_def (C q τ θ a : ℝ) (g v : ℝ → ℝ) :
    IsEntireCauchySol C q τ θ a g v =
      (ContDiffOn ℝ 1 v (Ici 0) ∧
        ContDiffOn ℝ 2 v (Ioi 0) ∧
        v 0 = a ∧
        derivWithin v (Ici 0) 0 = 0 ∧
        ∀ r ∈ Ioi (0 : ℝ),
          deriv v r = cauchyRHS C q τ θ g v r ∧
          0 < deriv v r ∧
          0 < deriv (deriv v) r) := by
  rw [IsEntireCauchySol]

/-- The Keller–Osserman integrand `t ↦ (∫ s in 0..t, g s) ^ (-(1 / (θ + 1)))`. -/
def koIntegrand (θ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, g s) ^ (-(1 / (θ + 1)))

/-- Definitional unfolding of `koIntegrand`. -/
theorem koIntegrand_def (θ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    koIntegrand θ g t = (∫ s in (0 : ℝ)..t, g s) ^ (-(1 / (θ + 1))) := by
  rw [koIntegrand]

/-- The Keller–Osserman condition (1.2):
$$\int^{+\infty} \left(\int_0^t g(s)\,ds\right)^{-\frac{1}{\theta+1}} dt = +\infty,$$
expressed as divergence of the improper integral on `[t₀, +∞)` for every `t₀ > 0`. -/
def SatisfiesKO (θ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 < t₀ →
    Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, koIntegrand θ g t) atTop atTop

/-- Definitional unfolding of `SatisfiesKO`. -/
theorem satisfiesKO_def (θ : ℝ) (g : ℝ → ℝ) :
    SatisfiesKO θ g =
      (∀ t₀ : ℝ, 0 < t₀ →
        Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, koIntegrand θ g t) atTop atTop) := by
  rw [SatisfiesKO]

/-- The weighted Keller–Osserman condition (1.3) for `θ * q < τ < θ * q + 1`:
$$\int^{+\infty} \left(\int_0^t g^\kappa(s)\,ds\right)^{-\frac{1}{\kappa\theta+1}} dt = +\infty.$$
-/
def SatisfiesKOWeighted (θ κ : ℝ) (g : ℝ → ℝ) : Prop :=
  SatisfiesKO (κ * θ) (fun s ↦ (g s) ^ κ)

/-- Definitional unfolding of `SatisfiesKOWeighted`. -/
theorem satisfiesKOWeighted_def (θ κ : ℝ) (g : ℝ → ℝ) :
    SatisfiesKOWeighted θ κ g = SatisfiesKO (κ * θ) (fun s ↦ (g s) ^ κ) := by
  rw [SatisfiesKOWeighted]

/-! ### 2. Sobolev Space Membership Built on `TauCeti.Wkp` -/

/-- `v ∈ W^{2, δ}(0, R)` via the canonical `TauCeti.Wkp` Sobolev space on `(0, R)`. -/
def MemW2pIoo (R δ : ℝ) (hδ : 1 ≤ δ) (v : ℝ → ℝ) : Prop :=
  have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ⟩
  ∃ u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 R, isOpen_Ioo⟩ (ENNReal.ofReal δ) 2,
    (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 R)] v

/-- Definitional unfolding of `MemW2pIoo`. -/
theorem memW2pIoo_def (R δ : ℝ) (hδ : 1 ≤ δ) (v : ℝ → ℝ) :
    MemW2pIoo R δ hδ v =
      (have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ⟩
       ∃ u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 R, isOpen_Ioo⟩ (ENNReal.ofReal δ) 2,
         (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 R)] v) := by
  rw [MemW2pIoo]

/-- `v ∈ W^{2, δ}_{loc}(0, +∞)` (in fact `W^{2, δ}(0, R)` for every `R > 0`, capturing
integrability of `v''` near `0` as well as on every bounded subinterval). -/
def MemW2pLocPos (δ : ℝ) (hδ : 1 ≤ δ) (v : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → MemW2pIoo R δ hδ v

/-- Definitional unfolding of `MemW2pLocPos`. -/
theorem memW2pLocPos_def (δ : ℝ) (hδ : 1 ≤ δ) (v : ℝ → ℝ) :
    MemW2pLocPos δ hδ v = (∀ R : ℝ, 0 < R → MemW2pIoo R δ hδ v) := by
  rw [MemW2pLocPos]

/-- `u ∈ W^{2, δ}_{loc}(ℝⁿ)` via the canonical `TauCeti.Wkp` space on every open ball `B_R(0)`. -/
def MemW2pLocRn {n : ℕ} (δ : ℝ) (hδ : 1 ≤ δ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ⟩
  ∀ R : ℝ, 0 < R →
    ∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (ENNReal.ofReal δ) 2,
      (TauCeti.Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Metric.ball 0 R)] u

/-- Definitional unfolding of `MemW2pLocRn`. -/
theorem memW2pLocRn_def {n : ℕ} (δ : ℝ) (hδ : 1 ≤ δ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemW2pLocRn δ hδ u =
      (have : Fact (1 ≤ ENNReal.ofReal δ) := ⟨by simpa using ENNReal.ofReal_le_ofReal hδ⟩
       ∀ R : ℝ, 0 < R →
         ∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
           ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ (ENNReal.ofReal δ) 2,
           (TauCeti.Wkp.value 2 w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
             volume.restrict (Metric.ball 0 R)] u) := by
  rw [MemW2pLocRn]

/-! ### 3. $p$-Hessian Matrix, $S_k$ and $\Pi_k$ Operators, and Admissibility Cones -/

/-- The vector field `|Du|^{p - 2} Du` on `ℝⁿ` (defined as `0` when `Du = 0`). -/
def pGrad {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if gradient u x = 0 then 0 else ‖gradient u x‖ ^ (p - 2) • gradient u x

/-- Definitional unfolding of `pGrad`. -/
theorem pGrad_def {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pGrad p u x =
      if gradient u x = 0 then 0 else ‖gradient u x‖ ^ (p - 2) • gradient u x := by
  rw [pGrad]

/-- At `p = 2`, `pGrad 2 u x = gradient u x`. -/
@[simp]
theorem pGrad_two {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : pGrad 2 u x = gradient u x := by
  rw [pGrad_def]
  split_ifs with h
  · exact h.symm
  · simp

/-- The $p$-Hessian matrix `D(|Du|^{p - 2} Du)(x)` in standard Euclidean coordinates. -/
def pHessianMatrix {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (pGrad p u) x (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `pHessianMatrix`. -/
theorem pHessianMatrix_def {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pHessianMatrix p u x =
      Matrix.of fun i j ↦ fderiv ℝ (pGrad p u) x (EuclideanSpace.single j 1) i := by
  rw [pHessianMatrix]

/-- Entrywise evaluation of `pHessianMatrix`. -/
@[simp]
theorem pHessianMatrix_apply {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pHessianMatrix p u x i j = fderiv ℝ (pGrad p u) x (EuclideanSpace.single j 1) i := by
  rw [pHessianMatrix_def]; rfl

/-- A matrix `M` has real eigenvalue tuple `lam : Fin n → ℝ` when its characteristic polynomial
splits as `∏ i, (X - C (lam i))`. -/
def HasRealEigenvalues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))

/-- Definitional unfolding of `HasRealEigenvalues`. -/
theorem hasRealEigenvalues_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    HasRealEigenvalues M lam =
      (M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) := by
  rw [HasRealEigenvalues]

/-- The $j$-th elementary symmetric function `S_j(λ) = ∑_{|s|=j} ∏_{i ∈ s} λ_i`. -/
def elemSymmVec {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ s, lam i

/-- Definitional unfolding of `elemSymmVec`. -/
theorem elemSymmVec_def {n : ℕ} (j : ℕ) (lam : Fin n → ℝ) :
    elemSymmVec j lam =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∏ i ∈ s, lam i := by
  rw [elemSymmVec]

/-- The open Gårding cone `Γ_k = {λ ∈ ℝⁿ | S_j(λ) > 0 for all 1 ≤ j ≤ k}` (equation (4.3)). -/
def GardingVecCone (n k : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∀ j ∈ Finset.Icc 1 k, 0 < elemSymmVec j lam}

/-- Membership characterization of `GardingVecCone`. -/
@[simp]
theorem mem_gardingVecCone_iff {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ GardingVecCone n k ↔ ∀ j ∈ Finset.Icc 1 k, 0 < elemSymmVec j lam := by
  rw [GardingVecCone]; rfl

/-- The $\Pi_k$ function on eigenvalue tuples (equation (5.2)):
$$\Pi_k(\lambda) = \prod_{|s| = k} \left(\sum_{i \in s} \lambda_i\right).$$ -/
def piKVec {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  ∏ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ s, lam i

/-- Definitional unfolding of `piKVec`. -/
theorem piKVec_def {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) :
    piKVec k lam =
      ∏ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ s, lam i := by
  rw [piKVec]

/-- The open $\Pi_k$-elliptic cone `𝒫_k = {λ ∈ ℝⁿ | ∑_{i ∈ s} λ_i > 0 for all |s| = k}`
(equation (5.3)). -/
def PiKVecCone (n k : ℕ) : Set (Fin n → ℝ) :=
  {lam | ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, 0 < ∑ i ∈ s, lam i}

/-- Membership characterization of `PiKVecCone`. -/
@[simp]
theorem mem_piKVecCone_iff {n k : ℕ} {lam : Fin n → ℝ} :
    lam ∈ PiKVecCone n k ↔
      ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, 0 < ∑ i ∈ s, lam i := by
  rw [PiKVecCone]; rfl

/-- Normalized $k$-Hessian operator `S_k^{1/k}(M)` defined via `TauCeti.PDE.elemSymmMatrix`. -/
def normalizedSK {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (TauCeti.PDE.elemSymmMatrix k M) ^ ((1 : ℝ) / (k : ℝ))

/-- Definitional unfolding of `normalizedSK`. -/
theorem normalizedSK_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    normalizedSK k M = (TauCeti.PDE.elemSymmMatrix k M) ^ ((1 : ℝ) / (k : ℝ)) := by
  rw [normalizedSK]

/-- Normalized $\Pi_k$-Hessian operator `Π_k(λ)^{1/C_n^k}` on eigenvalue tuples. -/
def normalizedPiKVec {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  (piKVec k lam) ^ ((1 : ℝ) / (Nat.choose n k : ℝ))

/-- Definitional unfolding of `normalizedPiKVec`. -/
theorem normalizedPiKVec_def {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) :
    normalizedPiKVec k lam = (piKVec k lam) ^ ((1 : ℝ) / (Nat.choose n k : ℝ)) := by
  rw [normalizedPiKVec]

/-- `u` is an entire nontrivial $\Gamma_k$-admissible subsolution of the $p$-$k$-Hessian
equation (1.5) in regularity class `C^2(ℝⁿ)` (for `p ≤ α + β + 2`). -/
def IsEntireKHessianSubsolC2 {n : ℕ} (k : ℕ) (p α β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∃ x y, u x ≠ u y) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)

/-- Definitional unfolding of `IsEntireKHessianSubsolC2`. -/
theorem isEntireKHessianSubsolC2_def {n : ℕ} (k : ℕ) (p α β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntireKHessianSubsolC2 k p α β f u =
      (ContDiff ℝ 2 u ∧
        (∃ x y, u x ≠ u y) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          (∃ lam : Fin n → ℝ,
            HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
          ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) := by
  rw [IsEntireKHessianSubsolC2]

/-- `u` is an entire nontrivial $\Gamma_k$-admissible subsolution of (1.5) in the singular class
`C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0}) ∩ W^{2, δ}_{loc}(ℝⁿ)` (for `p > α + β + 2`, `(p-1)α + β ≥ 0`). -/
def IsEntireKHessianSubsolW2 {n : ℕ} (k : ℕ) (p α β δ : ℝ) (hδ : 1 ≤ δ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ContDiffOn ℝ 2 u ({0}ᶜ) ∧
    MemW2pLocRn δ hδ u ∧
    (∃ x y, u x ≠ u y) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      (∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
      ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)

/-- Definitional unfolding of `IsEntireKHessianSubsolW2`. -/
theorem isEntireKHessianSubsolW2_def {n : ℕ} (k : ℕ) (p α β δ : ℝ) (hδ : 1 ≤ δ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntireKHessianSubsolW2 k p α β δ hδ f u =
      (ContDiff ℝ 1 u ∧
        ContDiffOn ℝ 2 u ({0}ᶜ) ∧
        MemW2pLocRn δ hδ u ∧
        (∃ x y, u x ≠ u y) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          (∃ lam : Fin n → ℝ,
            HasRealEigenvalues (pHessianMatrix p u x) lam ∧ lam ∈ GardingVecCone n k) ∧
          ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedSK k (pHessianMatrix p u x)) := by
  rw [IsEntireKHessianSubsolW2]

/-- `u` is an entire nontrivial $\mathcal{P}_k$-admissible subsolution of the
$p$-$\Pi_k$-Hessian equation (1.6) in `C^2(ℝⁿ)` (for `p ≤ α + β + 2`). -/
def IsEntirePiKHessianSubsolC2 {n : ℕ} (k : ℕ) (p α β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∃ x y, u x ≠ u y) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam

/-- Definitional unfolding of `IsEntirePiKHessianSubsolC2`. -/
theorem isEntirePiKHessianSubsolC2_def {n : ℕ} (k : ℕ) (p α β : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntirePiKHessianSubsolC2 k p α β f u =
      (ContDiff ℝ 2 u ∧
        (∃ x y, u x ≠ u y) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          ∃ lam : Fin n → ℝ,
            HasRealEigenvalues (pHessianMatrix p u x) lam ∧
            lam ∈ PiKVecCone n k ∧
            ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) := by
  rw [IsEntirePiKHessianSubsolC2]

/-- `u` is an entire nontrivial $\mathcal{P}_k$-admissible subsolution of (1.6) in the singular
class `C^1(ℝⁿ) ∩ C^2(ℝⁿ \ {0}) ∩ W^{2, δ}_{loc}(ℝⁿ)`. -/
def IsEntirePiKHessianSubsolW2 {n : ℕ} (k : ℕ) (p α β δ : ℝ) (hδ : 1 ≤ δ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ContDiffOn ℝ 2 u ({0}ᶜ) ∧
    MemW2pLocRn δ hδ u ∧
    (∃ x y, u x ≠ u y) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      DifferentiableAt ℝ (pGrad p u) x ∧
      ∃ lam : Fin n → ℝ,
        HasRealEigenvalues (pHessianMatrix p u x) lam ∧
        lam ∈ PiKVecCone n k ∧
        ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam

/-- Definitional unfolding of `IsEntirePiKHessianSubsolW2`. -/
theorem isEntirePiKHessianSubsolW2_def {n : ℕ} (k : ℕ) (p α β δ : ℝ) (hδ : 1 ≤ δ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntirePiKHessianSubsolW2 k p α β δ hδ f u =
      (ContDiff ℝ 1 u ∧
        ContDiffOn ℝ 2 u ({0}ᶜ) ∧
        MemW2pLocRn δ hδ u ∧
        (∃ x y, u x ≠ u y) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          DifferentiableAt ℝ (pGrad p u) x ∧
          ∃ lam : Fin n → ℝ,
            HasRealEigenvalues (pHessianMatrix p u x) lam ∧
            lam ∈ PiKVecCone n k ∧
            ‖x‖ ^ α * ‖gradient u x‖ ^ β * f (u x) ≤ normalizedPiKVec k lam) := by
  rw [IsEntirePiKHessianSubsolW2]

end Papers.arxiv_2601_05550
