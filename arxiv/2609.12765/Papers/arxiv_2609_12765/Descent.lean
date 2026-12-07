

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra
   Mitra, "High-Probability Convergence of SGD via Batched Updates", arXiv:2609.12765,
   https://arxiv.org/abs/2609.12765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stochastic Gradient Descent, Batched Variants, and Deterministic Descent Bounds

Algorithms, prefix trajectory factorizations, measurability, Polyak–Łojasiewicz gradient
dominance, one-step smooth descent inequalities, and deterministic contraction and telescoping
bounds for standard SGD, `Batched SGD`, and `Batched FL` from Feng Zhu, Robert W. Heath Jr., and
Aritra Mitra, *High-Probability Convergence of SGD via Batched Updates* (`arXiv:2609.12765v1`,
`main_v4.tex`).

## Main declarations

* **Standard and batched SGD iterates**: `Optimization.sgdIter`, `Optimization.sgdIter_def`,
  `Optimization.sgdIter_zero`, `Optimization.sgdIter_succ`, `Optimization.batchedRefinedGrad`,
  `Optimization.batchedRefinedGrad_def`, `Optimization.batchedRefinedGrad_zero`,
  `Optimization.batchedRefinedGrad_one`, `Optimization.batchedSgdIter`,
  `Optimization.batchedSgdIter_def`, `Optimization.batchedSgdIter_zero`,
  `Optimization.batchedSgdIter_succ`, `Optimization.batchedSgdIter_one_eq_sgdIter`.
* **Federated objectives and `Batched FL` iterates**: `Optimization.flGlobalObj`,
  `Optimization.flGlobalObj_def`, `Optimization.flGlobalObj_zero`, `Optimization.flGlobalObj_one`,
  `Optimization.flGlobalGrad`, `Optimization.flGlobalGrad_def`, `Optimization.flGlobalGrad_zero`,
  `Optimization.flGlobalGrad_one`, `Optimization.hasFDerivAt_flGlobalObj`,
  `Optimization.batchedFlLocalGrad`, `Optimization.batchedFlLocalGrad_def`,
  `Optimization.batchedFlLocalGrad_eq_batchedRefinedGrad`, `Optimization.batchedFlGlobalIter`,
  `Optimization.batchedFlGlobalIter_def`, `Optimization.batchedFlGlobalIter_zero`,
  `Optimization.batchedFlGlobalIter_succ`, `Optimization.batchedFlLocalIter`,
  `Optimization.batchedFlLocalIter_def`, `Optimization.batchedFlGlobalIter_succ_eq`.
* **Prefix trajectory factorizations and measurability**: `Optimization.batchedSgdTraj`,
  `Optimization.batchedSgdTraj_def`, `Optimization.batchedSgdTraj_zero`,
  `Optimization.batchedSgdTraj_succ`, `Optimization.batchedSgdIter_eq_traj`,
  `Optimization.batchedFlGlobalTraj`, `Optimization.batchedFlGlobalTraj_def`,
  `Optimization.batchedFlGlobalTraj_zero`, `Optimization.batchedFlGlobalTraj_succ`,
  `Optimization.batchedFlGlobalIter_eq_traj`, `Optimization.measurable_sgdIter`,
  `Optimization.measurable_batchedSgdTraj`, `Optimization.measurable_batchedSgdIter`,
  `Optimization.measurable_batchedFlGlobalTraj`, `Optimization.measurable_batchedFlGlobalIter`.
* **Polyak–Łojasiewicz bridge, one-step descent, and deterministic bounds**:
  `Optimization.isPolyakLojasiewicz_of_strongConvexOn`, `Optimization.inexact_one_step_descent`,
  `Optimization.sgd_one_step_descent`, `Optimization.inexact_one_step_young_descent`,
  `Optimization.batchedSgd_one_step_descent`, `Optimization.batchedFl_one_step_descent`,
  `Optimization.strongly_convex_inexact_recursion_bound`,
  `Optimization.strongly_convex_inexact_recursion_exp_bound`,
  `Optimization.nonconvex_inexact_telescoping_bound`.

## Source correspondence

From `main_v4.tex` (`arXiv:2609.12765v1`):

* Eq. (2) (`main_v4.tex:283–285`): `Optimization.sgdIter`.
* Lemma 1 / Eq. (7) (`main_v4.tex:326–332`): `Optimization.sgd_one_step_descent`.
* Eq. (13), Eq. (14), Algorithm 1 (`main_v4.tex:403–432`):
  `Optimization.batchedRefinedGrad`, `Optimization.batchedSgdIter`.
* Eq. (24), Eq. (27) (`main_v4.tex:533–541, 560–562`):
  `Optimization.inexact_one_step_young_descent`, `Optimization.batchedSgd_one_step_descent`,
  `Optimization.strongly_convex_inexact_recursion_bound`,
  `Optimization.nonconvex_inexact_telescoping_bound`.
* Eq. (29), Eq. (33), Eq. (34), Eq. (35), Algorithm 2, Eq. (37)
  (`main_v4.tex:580–582, 615–650, 663–665`):
  `Optimization.flGlobalObj`, `Optimization.flGlobalGrad`, `Optimization.hasFDerivAt_flGlobalObj`,
  `Optimization.batchedFlLocalGrad`, `Optimization.batchedFlLocalIter`,
  `Optimization.batchedFlGlobalIter`, `Optimization.batchedFlGlobalIter_succ_eq`,
  `Optimization.batchedFl_one_step_descent`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2609_12765.Optimization

/-! ### Standard and batched SGD algorithms -/

section SgdAndBatched

/-- Online stochastic gradient descent iterate sequence `x_{t + 1} = x_t - α • g (x_t) (ξ_t)`
starting from `x₀`. -/
@[expose] def sgdIter {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (x₀ : E) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω ↦ sgdIter g ξ α x₀ t ω - α • g (sgdIter g ξ α x₀ t ω) (ξ t ω)

/-- Recursive characterization of `Optimization.sgdIter`. -/
theorem sgdIter_def {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (x₀ : E) (t : ℕ) (ω : Ω) :
    sgdIter g ξ α x₀ t ω =
      Nat.casesOn t x₀ (fun m ↦
        sgdIter g ξ α x₀ m ω - α • g (sgdIter g ξ α x₀ m ω) (ξ m ω)) := by
  cases t <;> rfl

/-- Initial iterate `sgdIter g ξ α x₀ 0 ω = x₀`. -/
@[simp, grind =]
theorem sgdIter_zero {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (x₀ : E) (ω : Ω) : sgdIter g ξ α x₀ 0 ω = x₀ := rfl

/-- One-step recurrence `sgdIter g ξ α x₀ (t + 1) ω = x_t - α • g (x_t) (ξ_t)`. -/
@[simp, grind =]
theorem sgdIter_succ {E Ξ Ω : Type*} [Sub E] [SMul ℝ E] (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ)
    (α : ℝ) (x₀ : E) (t : ℕ) (ω : Ω) :
    sgdIter g ξ α x₀ (t + 1) ω =
      sgdIter g ξ α x₀ t ω - α • g (sgdIter g ξ α x₀ t ω) (ξ t ω) := rfl

/-- Refined stochastic gradient over batch `k` of size `H`:
`H⁻¹ • ∑ ℓ : Fin H, g x (ξ (k * H + ℓ) ω)`. -/
@[expose] def batchedRefinedGrad {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (H : ℕ) (x : E) (k : ℕ) (ω : Ω) : E :=
  (H : ℝ)⁻¹ • ∑ ℓ : Fin H, g x (ξ (k * H + ℓ) ω)

/-- Defining formula for `Optimization.batchedRefinedGrad`. -/
theorem batchedRefinedGrad_def {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (H : ℕ) (x : E) (k : ℕ) (ω : Ω) :
    batchedRefinedGrad g ξ H x k ω = (H : ℝ)⁻¹ • ∑ ℓ : Fin H, g x (ξ (k * H + ℓ) ω) := rfl

/-- Degenerate batch size `H = 0` yields zero refined gradient. -/
@[simp, grind =]
theorem batchedRefinedGrad_zero {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x : E) (k : ℕ) (ω : Ω) :
    batchedRefinedGrad g ξ 0 x k ω = 0 := by
  simp [batchedRefinedGrad_def]

/-- Unit batch size `H = 1` recovers the single-sample stochastic gradient `g x (ξ k ω)`. -/
@[simp, grind =]
theorem batchedRefinedGrad_one {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x : E) (k : ℕ) (ω : Ω) :
    batchedRefinedGrad g ξ 1 x k ω = g x (ξ k ω) := by
  simp [batchedRefinedGrad_def]

/-- Batched SGD iterate sequence updating once per batch of size `H` via
`x^{(k + 1)} = x^{(k)} - α • batchedRefinedGrad g ξ H (x^{(k)}) k ω`. -/
@[expose] def batchedSgdIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (H : ℕ) (x₀ : E) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
    batchedSgdIter g ξ α H x₀ k ω -
      α • batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω

/-- Recursive characterization of `Optimization.batchedSgdIter`. -/
theorem batchedSgdIter_def {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdIter g ξ α H x₀ k ω =
      Nat.casesOn k x₀ (fun m ↦
        batchedSgdIter g ξ α H x₀ m ω -
          α • batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ m ω) m ω) := by
  cases k <;> rfl

/-- Initial iterate `batchedSgdIter g ξ α H x₀ 0 ω = x₀`. -/
@[simp, grind =]
theorem batchedSgdIter_zero {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (H : ℕ) (x₀ : E) (ω : Ω) :
    batchedSgdIter g ξ α H x₀ 0 ω = x₀ := rfl

/-- Batch-step recurrence for `Optimization.batchedSgdIter`. -/
@[simp, grind =]
theorem batchedSgdIter_succ {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdIter g ξ α H x₀ (k + 1) ω =
      batchedSgdIter g ξ α H x₀ k ω -
        α • batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω := rfl

/-- With unit batch size `H = 1`, `batchedSgdIter` coincides with standard `sgdIter`. -/
theorem batchedSgdIter_one_eq_sgdIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdIter g ξ α 1 x₀ k ω = sgdIter g ξ α x₀ k ω := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

end SgdAndBatched

/-! ### Federated global objectives and Batched FL -/

section Federated

/-- Federated global objective `f x = M⁻¹ * ∑ i : Fin M, f i x`. -/
@[expose] def flGlobalObj {E : Type*} (M : ℕ) (f : Fin M → E → ℝ) (x : E) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, f i x

/-- Defining formula for `Optimization.flGlobalObj`. -/
theorem flGlobalObj_def {E : Type*} (M : ℕ) (f : Fin M → E → ℝ) (x : E) :
    flGlobalObj M f x = (M : ℝ)⁻¹ * ∑ i : Fin M, f i x := rfl

/-- With zero agents `M = 0`, `flGlobalObj 0 f x = 0`. -/
@[simp, grind =]
theorem flGlobalObj_zero {E : Type*} (f : Fin 0 → E → ℝ) (x : E) :
    flGlobalObj 0 f x = 0 := by
  simp [flGlobalObj_def]

/-- With a single agent `M = 1`, `flGlobalObj 1 f x = f 0 x`. -/
@[simp, grind =]
theorem flGlobalObj_one {E : Type*} (f : Fin 1 → E → ℝ) (x : E) :
    flGlobalObj 1 f x = f 0 x := by
  simp [flGlobalObj_def]

/-- Federated average gradient `gradF x = M⁻¹ • ∑ i : Fin M, gradF i x`. -/
@[expose] def flGlobalGrad {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (gradF : Fin M → E → E) (x : E) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, gradF i x

/-- Defining formula for `Optimization.flGlobalGrad`. -/
theorem flGlobalGrad_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (gradF : Fin M → E → E) (x : E) :
    flGlobalGrad M gradF x = (M : ℝ)⁻¹ • ∑ i : Fin M, gradF i x := rfl

/-- With zero agents `M = 0`, `flGlobalGrad 0 gradF x = 0`. -/
@[simp, grind =]
theorem flGlobalGrad_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin 0 → E → E) (x : E) :
    flGlobalGrad 0 gradF x = 0 := by
  simp [flGlobalGrad_def]

/-- With a single agent `M = 1`, `flGlobalGrad 1 gradF x = gradF 0 x`. -/
@[simp, grind =]
theorem flGlobalGrad_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin 1 → E → E) (x : E) :
    flGlobalGrad 1 gradF x = gradF 0 x := by
  simp [flGlobalGrad_def]

/-- Fréchet differentiability of `flGlobalObj` assuming only local Fréchet differentiability
`HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x` for every agent `i` and point `x` (with no
smoothness or convexity assumptions on local objectives `f i`). -/
theorem hasFDerivAt_flGlobalObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℕ) (f : Fin M → E → ℝ) (gradF : Fin M → E → E)
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x) (x : E) :
    HasFDerivAt (flGlobalObj M f) (innerSL ℝ (flGlobalGrad M gradF x)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin M, f i y) (∑ i : Fin M, innerSL ℝ (gradF i x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hderiv i x
  have hsmul : HasFDerivAt (flGlobalObj M f)
      ((M : ℝ)⁻¹ • ∑ i : Fin M, innerSL ℝ (gradF i x)) x :=
    hsum.const_mul (M : ℝ)⁻¹
  refine hsmul.congr_fderiv ?_
  ext v
  simp [flGlobalGrad_def, Finset.mul_sum]

/-- Local refined stochastic gradient of agent `i` in communication round `k` of `Batched FL`:
`H⁻¹ • ∑ ℓ : Fin H, g i x (ξ i (k * H + ℓ) ω)`. -/
@[expose] def batchedFlLocalGrad {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ) (H : ℕ)
    (i : Fin M) (x : E) (k : ℕ) (ω : Ω) : E :=
  (H : ℝ)⁻¹ • ∑ ℓ : Fin H, g i x (ξ i (k * H + ℓ) ω)

/-- Defining formula for `Optimization.batchedFlLocalGrad`. -/
theorem batchedFlLocalGrad_def {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ) (H : ℕ)
    (i : Fin M) (x : E) (k : ℕ) (ω : Ω) :
    batchedFlLocalGrad M g ξ H i x k ω = (H : ℝ)⁻¹ • ∑ ℓ : Fin H, g i x (ξ i (k * H + ℓ) ω) :=
  rfl

/-- Agent `i`'s `Batched FL` refined gradient equals single-agent `batchedRefinedGrad` on
`(g i)` and `(ξ i)`. -/
theorem batchedFlLocalGrad_eq_batchedRefinedGrad {E Ξ Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ) (H : ℕ)
    (i : Fin M) (x : E) (k : ℕ) (ω : Ω) :
    batchedFlLocalGrad M g ξ H i x k ω = batchedRefinedGrad (g i) (ξ i) H x k ω := rfl

/-- Global aggregated iterate sequence of `Batched FL`: initialized at `x₀`, each round forms
local one-step updates from the current global iterate and averages them across the `M` agents. -/
@[expose] def batchedFlGlobalIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) : ℕ → Ω → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
    (M : ℝ)⁻¹ • ∑ i : Fin M,
      (batchedFlGlobalIter M g ξ α H x₀ k ω -
        α • batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω)

/-- Local model of agent `i` at the end of round `k` in `Batched FL`:
`batchedFlGlobalIter M g ξ α H x₀ k ω - α • g_{i, k}`. -/
@[expose] def batchedFlLocalIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) (i : Fin M) : E :=
  batchedFlGlobalIter M g ξ α H x₀ k ω -
    α • batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω

/-- Defining formula for `Optimization.batchedFlLocalIter`. -/
theorem batchedFlLocalIter_def {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) (i : Fin M) :
    batchedFlLocalIter M g ξ α H x₀ k ω i =
      batchedFlGlobalIter M g ξ α H x₀ k ω -
        α • batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω := rfl

/-- Recursive characterization of `Optimization.batchedFlGlobalIter`. -/
theorem batchedFlGlobalIter_def {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlGlobalIter M g ξ α H x₀ k ω =
      Nat.casesOn k x₀ (fun m ↦
        (M : ℝ)⁻¹ • ∑ i : Fin M, batchedFlLocalIter M g ξ α H x₀ m ω i) := by
  cases k <;> rfl

/-- Initial global iterate `batchedFlGlobalIter M g ξ α H x₀ 0 ω = x₀`. -/
@[simp, grind =]
theorem batchedFlGlobalIter_zero {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (ω : Ω) :
    batchedFlGlobalIter M g ξ α H x₀ 0 ω = x₀ := rfl

/-- Aggregation recurrence `batchedFlGlobalIter M g ξ α H x₀ (k + 1) ω =
M⁻¹ • ∑ i : Fin M, batchedFlLocalIter M g ξ α H x₀ k ω i`. -/
@[simp, grind =]
theorem batchedFlGlobalIter_succ {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlGlobalIter M g ξ α H x₀ (k + 1) ω =
      (M : ℝ)⁻¹ • ∑ i : Fin M, batchedFlLocalIter M g ξ α H x₀ k ω i := rfl

/-- Synchronization identity for `Batched FL`: when `1 ≤ M`, averaging the `M` synchronized
local updates equals a single global step using the averaged refined gradient
`M⁻¹ • ∑ i : Fin M, batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω`. -/
theorem batchedFlGlobalIter_succ_eq {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (hM : 1 ≤ M) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlGlobalIter M g ξ α H x₀ (k + 1) ω =
      batchedFlGlobalIter M g ξ α H x₀ k ω -
        α • ((M : ℝ)⁻¹ • ∑ i : Fin M,
          batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [batchedFlGlobalIter_succ]
  simp_rw [batchedFlLocalIter_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, inv_mul_cancel₀ hM0, one_smul,
    smul_comm (M : ℝ)⁻¹ α]

end Federated

/-! ### Deterministic prefix trajectories and measurability -/

section PrefixTrajectoriesAndMeasurability

/-- Deterministic prefix trajectory map for `Batched SGD`: evaluates the `k`-th iterate as a
function of the first `k * H` samples `Fin (k * H) → Ξ`. -/
@[expose] def batchedSgdTraj {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) : ∀ k : ℕ, (Fin (k * H) → Ξ) → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun z ↦
    batchedSgdTraj g α H x₀ k
        (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)) -
      α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
        g (batchedSgdTraj g α H x₀ k
          (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)))
          (z (Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))))

/-- Recursive characterization of `Optimization.batchedSgdTraj`. -/
theorem batchedSgdTraj_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (z : Fin (k * H) → Ξ) :
    batchedSgdTraj g α H x₀ k z =
      Nat.casesOn (motive := fun n ↦ (Fin (n * H) → Ξ) → E) k (fun _ ↦ x₀)
        (fun m w ↦
          batchedSgdTraj g α H x₀ m
              (fun i ↦ w (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ m)) i)) -
            α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
              g (batchedSgdTraj g α H x₀ m
                (fun i ↦ w (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ m)) i)))
                (w (Fin.cast (Nat.succ_mul m H).symm (Fin.natAdd (m * H) ℓ)))))
        z := by
  cases k <;> rfl

/-- Initial value `batchedSgdTraj g α H x₀ 0 z = x₀`. -/
@[simp, grind =]
theorem batchedSgdTraj_zero {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) (z : Fin (0 * H) → Ξ) :
    batchedSgdTraj g α H x₀ 0 z = x₀ := rfl

/-- Step formula for `Optimization.batchedSgdTraj`. -/
@[simp, grind =]
theorem batchedSgdTraj_succ {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (z : Fin ((k + 1) * H) → Ξ) :
    batchedSgdTraj g α H x₀ (k + 1) z =
      batchedSgdTraj g α H x₀ k
          (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)) -
        α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
          g (batchedSgdTraj g α H x₀ k
            (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)))
            (z (Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ)))) := rfl

/-- Factorization of `batchedSgdIter` at round `k` through the deterministic prefix map
`batchedSgdTraj` applied to the first `k * H` noise samples. -/
theorem batchedSgdIter_eq_traj {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedSgdIter g ξ α H x₀ k ω = batchedSgdTraj g α H x₀ k (fun i ↦ ξ i ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [batchedSgdIter_succ, batchedRefinedGrad_def, batchedSgdTraj_succ,
      Fin.val_castLE, Fin.val_cast, Fin.val_natAdd, ih]

/-- Deterministic prefix trajectory map for `Batched FL`: evaluates the `k`-th global iterate
as a function of the first `k * H` samples across all `M` agents. -/
@[expose] def batchedFlGlobalTraj {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) :
    ∀ k : ℕ, (Fin M × Fin (k * H) → Ξ) → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun z ↦
    (M : ℝ)⁻¹ • ∑ i : Fin M,
      (batchedFlGlobalTraj M g α H x₀ k
          (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) -
        α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
          g i (batchedFlGlobalTraj M g α H x₀ k
            (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)))
            (z (i, Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ)))))

/-- Recursive characterization of `Optimization.batchedFlGlobalTraj`. -/
theorem batchedFlGlobalTraj_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ)
    (z : Fin M × Fin (k * H) → Ξ) :
    batchedFlGlobalTraj M g α H x₀ k z =
      Nat.casesOn (motive := fun n ↦ (Fin M × Fin (n * H) → Ξ) → E) k (fun _ ↦ x₀)
        (fun m w ↦
          (M : ℝ)⁻¹ • ∑ i : Fin M,
            (batchedFlGlobalTraj M g α H x₀ m
                (fun p ↦ w (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ m)) p.2)) -
              α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
                g i (batchedFlGlobalTraj M g α H x₀ m
                  (fun p ↦ w (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ m)) p.2)))
                  (w (i, Fin.cast (Nat.succ_mul m H).symm (Fin.natAdd (m * H) ℓ))))))
        z := by
  cases k <;> rfl

/-- Initial value `batchedFlGlobalTraj M g α H x₀ 0 z = x₀`. -/
@[simp, grind =]
theorem batchedFlGlobalTraj_zero {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E)
    (z : Fin M × Fin (0 * H) → Ξ) :
    batchedFlGlobalTraj M g α H x₀ 0 z = x₀ := rfl

/-- Round-step formula for `Optimization.batchedFlGlobalTraj`. -/
@[simp, grind =]
theorem batchedFlGlobalTraj_succ {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ)
    (z : Fin M × Fin ((k + 1) * H) → Ξ) :
    batchedFlGlobalTraj M g α H x₀ (k + 1) z =
      (M : ℝ)⁻¹ • ∑ i : Fin M,
        (batchedFlGlobalTraj M g α H x₀ k
            (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) -
          α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
            g i (batchedFlGlobalTraj M g α H x₀ k
              (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)))
              (z (i, Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))))) := rfl

/-- Factorization of `batchedFlGlobalIter` at round `k` through the deterministic prefix map
`batchedFlGlobalTraj` applied to the first `k * H` samples across all `M` agents. -/
theorem batchedFlGlobalIter_eq_traj {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ)
    (α : ℝ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) :
    batchedFlGlobalIter M g ξ α H x₀ k ω =
      batchedFlGlobalTraj M g α H x₀ k (fun p ↦ ξ p.1 p.2 ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [batchedFlGlobalIter_succ, batchedFlLocalIter_def, batchedFlLocalGrad_def,
      batchedFlGlobalTraj_succ, Fin.val_castLE, Fin.val_cast, Fin.val_natAdd, ih]

/-- Measurability of standard SGD iterates `sgdIter g ξ α x₀ t` when `Function.uncurry g` and
every `ξ t` are measurable. -/
theorem measurable_sgdIter {E Ξ Ω : Type*} [Sub E] [SMul ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ} (α : ℝ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (sgdIter g ξ α x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    change Measurable fun ω ↦ sgdIter g ξ α x₀ t ω - α • g (sgdIter g ξ α x₀ t ω) (ξ t ω)
    have hgrad : Measurable fun ω ↦ g (sgdIter g ξ α x₀ t ω) (ξ t ω) :=
      hg.comp (ih.prodMk (hξ t))
    exact ih.sub (hgrad.const_smul α)

/-- Measurability of the deterministic `Batched SGD` prefix trajectory map `batchedSgdTraj`. -/
theorem measurable_batchedSgdTraj {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {g : E → Ξ → E} (α : ℝ) (H : ℕ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (k : ℕ) :
    Measurable (batchedSgdTraj g α H x₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpref : Measurable (fun (z : Fin ((k + 1) * H) → Ξ) (i : Fin (k * H)) ↦
        z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
    have hxk : Measurable fun z : Fin ((k + 1) * H) → Ξ ↦
        batchedSgdTraj g α H x₀ k
          (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)) :=
      ih.comp hpref
    have hsum : Measurable fun z : Fin ((k + 1) * H) → Ξ ↦
        ∑ ℓ : Fin H,
          g (batchedSgdTraj g α H x₀ k
            (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)))
            (z (Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))) :=
      Finset.measurable_sum Finset.univ fun ℓ _ ↦ hg.comp (hxk.prodMk (measurable_pi_apply _))
    have hfn : batchedSgdTraj g α H x₀ (k + 1) = fun z ↦
        batchedSgdTraj g α H x₀ k
            (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)) -
          α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
            g (batchedSgdTraj g α H x₀ k
              (fun i ↦ z (Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) i)))
              (z (Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ)))) :=
      funext (batchedSgdTraj_succ g α H x₀ k)
    rw [hfn]
    exact hxk.sub ((hsum.const_smul (H : ℝ)⁻¹).const_smul α)

/-- Measurability of `Batched SGD` iterates `batchedSgdIter g ξ α H x₀ k`. -/
theorem measurable_batchedSgdIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {g : E → Ξ → E} {ξ : ℕ → Ω → Ξ} (α : ℝ) (H : ℕ) (x₀ : E)
    (hg : Measurable (Function.uncurry g)) (hξ : ∀ t, Measurable (ξ t)) (k : ℕ) :
    Measurable (batchedSgdIter g ξ α H x₀ k) := by
  have heq : batchedSgdIter g ξ α H x₀ k =
      fun ω ↦ batchedSgdTraj g α H x₀ k (fun i ↦ ξ i ω) :=
    funext (batchedSgdIter_eq_traj g ξ α H x₀ k)
  rw [heq]
  exact (measurable_batchedSgdTraj α H x₀ hg k).comp (measurable_pi_iff.mpr fun i ↦ hξ i)

/-- Measurability of the deterministic `Batched FL` prefix trajectory map `batchedFlGlobalTraj`. -/
theorem measurable_batchedFlGlobalTraj {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {M : ℕ} {g : Fin M → E → Ξ → E} (α : ℝ) (H : ℕ) (x₀ : E)
    (hg : ∀ i, Measurable (Function.uncurry (g i))) (k : ℕ) :
    Measurable (batchedFlGlobalTraj M g α H x₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hpref : Measurable (fun (z : Fin M × Fin ((k + 1) * H) → Ξ)
        (p : Fin M × Fin (k * H)) ↦
        z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) :=
      measurable_pi_iff.mpr fun p ↦ measurable_pi_apply _
    have hxk : Measurable fun z : Fin M × Fin ((k + 1) * H) → Ξ ↦
        batchedFlGlobalTraj M g α H x₀ k
          (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) :=
      ih.comp hpref
    have hsum : Measurable fun z : Fin M × Fin ((k + 1) * H) → Ξ ↦
        ∑ i : Fin M,
          (batchedFlGlobalTraj M g α H x₀ k
              (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) -
            α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
              g i (batchedFlGlobalTraj M g α H x₀ k
                (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)))
                (z (i, Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))))) := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hloc : Measurable fun z : Fin M × Fin ((k + 1) * H) → Ξ ↦
          ∑ ℓ : Fin H,
            g i (batchedFlGlobalTraj M g α H x₀ k
              (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)))
              (z (i, Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))) :=
        Finset.measurable_sum Finset.univ fun ℓ _ ↦
          (hg i).comp (hxk.prodMk (measurable_pi_apply _))
      exact hxk.sub ((hloc.const_smul (H : ℝ)⁻¹).const_smul α)
    have hfn : batchedFlGlobalTraj M g α H x₀ (k + 1) = fun z ↦
        (M : ℝ)⁻¹ • ∑ i : Fin M,
          (batchedFlGlobalTraj M g α H x₀ k
              (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)) -
            α • ((H : ℝ)⁻¹ • ∑ ℓ : Fin H,
              g i (batchedFlGlobalTraj M g α H x₀ k
                (fun p ↦ z (p.1, Fin.castLE (Nat.mul_le_mul_right H (Nat.le_succ k)) p.2)))
                (z (i, Fin.cast (Nat.succ_mul k H).symm (Fin.natAdd (k * H) ℓ))))) :=
      funext (batchedFlGlobalTraj_succ M g α H x₀ k)
    rw [hfn]
    exact hsum.const_smul (M : ℝ)⁻¹

/-- Measurability of `Batched FL` global iterates `batchedFlGlobalIter M g ξ α H x₀ k`. -/
theorem measurable_batchedFlGlobalIter {E Ξ Ω : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableAdd₂ E] [MeasurableSub₂ E] [MeasurableConstSMul ℝ E]
    {M : ℕ} {g : Fin M → E → Ξ → E} {ξ : Fin M → ℕ → Ω → Ξ} (α : ℝ) (H : ℕ) (x₀ : E)
    (hg : ∀ i, Measurable (Function.uncurry (g i))) (hξ : ∀ i t, Measurable (ξ i t)) (k : ℕ) :
    Measurable (batchedFlGlobalIter M g ξ α H x₀ k) := by
  have heq : batchedFlGlobalIter M g ξ α H x₀ k =
      fun ω ↦ batchedFlGlobalTraj M g α H x₀ k (fun p ↦ ξ p.1 p.2 ω) :=
    funext (batchedFlGlobalIter_eq_traj M g ξ α H x₀ k)
  rw [heq]
  exact (measurable_batchedFlGlobalTraj α H x₀ hg k).comp
    (measurable_pi_iff.mpr fun p ↦ hξ p.1 p.2)

end PrefixTrajectoriesAndMeasurability

/-! ### Polyak–Łojasiewicz dominance, one-step descent, and deterministic bounds -/

section DescentAndRates

/-- A Fréchet-differentiable `μ`-strongly convex function (`0 < μ`) with global minimizer `xStar`
satisfies the Polyak–Łojasiewicz condition `TauCeti.IsPolyakLojasiewicz μ (f xStar) f gradF`
(in particular `2 * μ * (f x - f xStar) ≤ ‖gradF x‖ ^ 2` for every `x`). -/
theorem isPolyakLojasiewicz_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ} {gradF : E → E} {xStar : E}
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ f)
    (hderiv : ∀ x : E, HasFDerivAt f (innerSL ℝ (gradF x)) x)
    (hmin : IsMinOn f univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (f xStar) f gradF := by
  refine ⟨hμ, fun x ↦ ⟨hmin (mem_univ x), ?_⟩⟩
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hderiv x) xStar
  have hcs : ⟪gradF x, x - xStar⟫_ℝ ≤ ‖gradF x‖ * ‖x - xStar‖ := real_inner_le_norm _ _
  have hin : ⟪gradF x, xStar - x⟫_ℝ = -⟪gradF x, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  rw [hin, norm_sub_rev xStar x] at hsc
  have hsq : 0 ≤ (‖gradF x‖ - μ * ‖x - xStar‖) ^ 2 := sq_nonneg _
  nlinarith

/-- General deterministic one-step smooth descent for an arbitrary update `x - α • gHat`
under `TauCeti.HasLipschitzGrad L f gradF`, `0 ≤ α`, and `α * L ≤ 1 / 2`. -/
theorem inexact_one_step_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L α : ℝ} {f : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hα0 : 0 ≤ α) (hαL : α * L ≤ 1 / 2) (x gHat xStar : E) :
    f (x - α • gHat) - f xStar ≤
      (f x - f xStar) - (α / 2) * ‖gradF x‖ ^ 2 -
        α * ⟪gradF x, gHat - gradF x⟫_ℝ + L * α ^ 2 * ‖gHat - gradF x‖ ^ 2 := by
  set e : E := gHat - gradF x
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - α • gHat)
  have hdiff : (x - α • gHat) - x = -(α • gHat) := by abel
  have hsplit : gHat = gradF x + e := by dsimp only [e]; abel
  have hin : ⟪gradF x, (x - α • gHat) - x⟫_ℝ =
      -α * ‖gradF x‖ ^ 2 - α * ⟪gradF x, e⟫_ℝ := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, hsplit, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnorm_split : ‖gHat‖ ^ 2 ≤ 2 * ‖gradF x‖ ^ 2 + 2 * ‖e‖ ^ 2 := by
    have hpar := parallelogram_law_with_norm ℝ (gradF x) e
    rw [← hsplit] at hpar
    linarith [sq_nonneg ‖gradF x - e‖]
  have hnorm_step : ‖(x - α • gHat) - x‖ ^ 2 = α ^ 2 * ‖gHat‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα0, mul_pow]
  have hquad : L / 2 * ‖(x - α • gHat) - x‖ ^ 2 ≤
      L * α ^ 2 * ‖gradF x‖ ^ 2 + L * α ^ 2 * ‖e‖ ^ 2 := by
    rw [hnorm_step]
    have hcoeff : 0 ≤ (L / 2) * α ^ 2 := mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two)
      (sq_nonneg α)
    have hmul := mul_le_mul_of_nonneg_left hnorm_split hcoeff
    linarith
  have hgood : L * α ^ 2 * ‖gradF x‖ ^ 2 ≤ (α / 2) * ‖gradF x‖ ^ 2 := by
    have hLα : L * α ^ 2 ≤ α / 2 := by
      have : α * (α * L) ≤ α * (1 / 2) := mul_le_mul_of_nonneg_left hαL hα0
      linarith
    exact mul_le_mul_of_nonneg_right hLα (sq_nonneg _)
  linarith

/-- One-step smooth descent for online SGD (`sgdIter`) when `0 ≤ α` and `α * L ≤ 1 / 2`. -/
theorem sgd_one_step_descent {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L α : ℝ} {f : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hα0 : 0 ≤ α) (hαL : α * L ≤ 1 / 2) (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (x₀ : E)
    (t : ℕ) (ω : Ω) (xStar : E) :
    f (sgdIter g ξ α x₀ (t + 1) ω) - f xStar ≤
      (f (sgdIter g ξ α x₀ t ω) - f xStar) -
        (α / 2) * ‖gradF (sgdIter g ξ α x₀ t ω)‖ ^ 2 -
        α * ⟪gradF (sgdIter g ξ α x₀ t ω),
          g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω)⟫_ℝ +
        L * α ^ 2 * ‖g (sgdIter g ξ α x₀ t ω) (ξ t ω) - gradF (sgdIter g ξ α x₀ t ω)‖ ^ 2 := by
  rw [sgdIter_succ]
  exact inexact_one_step_descent hsmooth hα0 hαL
    (sgdIter g ξ α x₀ t ω) (g (sgdIter g ξ α x₀ t ω) (ξ t ω)) xStar

/-- Young-decoupled inexact one-step smooth descent: under `TauCeti.HasLipschitzGrad L f gradF`,
`0 ≤ α`, and `α * L ≤ 1 / 2`,
`f (x - α • gHat) - f xStar ≤ (f x - f xStar) - (α / 4) * ‖gradF x‖ ^ 2 +
2 * α * ‖gHat - gradF x‖ ^ 2`. -/
theorem inexact_one_step_young_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L α : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hα0 : 0 ≤ α) (hαL : α * L ≤ 1 / 2)
    (x gHat xStar : E) :
    f (x - α • gHat) - f xStar ≤
      (f x - f xStar) - (α / 4) * ‖gradF x‖ ^ 2 + 2 * α * ‖gHat - gradF x‖ ^ 2 := by
  have hone := inexact_one_step_descent hsmooth hα0 hαL x gHat xStar
  have hcs : -⟪gradF x, gHat - gradF x⟫_ℝ ≤ ‖gradF x‖ * ‖gHat - gradF x‖ := by
    have h := real_inner_le_norm (-gradF x) (gHat - gradF x)
    rwa [inner_neg_left, norm_neg] at h
  have hyoung : -⟪gradF x, gHat - gradF x⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖gradF x‖ ^ 2 + ‖gHat - gradF x‖ ^ 2 := by
    have hsq : 0 ≤ (‖gradF x‖ / 2 - ‖gHat - gradF x‖) ^ 2 := sq_nonneg _
    linarith
  have hcross : -(α * ⟪gradF x, gHat - gradF x⟫_ℝ) ≤
      (α / 4) * ‖gradF x‖ ^ 2 + α * ‖gHat - gradF x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hα0
    linarith
  have hLα : L * α ^ 2 * ‖gHat - gradF x‖ ^ 2 ≤ α * ‖gHat - gradF x‖ ^ 2 := by
    have h1 : α * (α * L) ≤ α * 1 := mul_le_mul_of_nonneg_left (by linarith) hα0
    have h2 : L * α ^ 2 ≤ α := by linarith
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  linarith

/-- One-step Young descent specialized to `batchedSgdIter`. -/
theorem batchedSgd_one_step_descent {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L α : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hα0 : 0 ≤ α) (hαL : α * L ≤ 1 / 2)
    (g : E → Ξ → E) (ξ : ℕ → Ω → Ξ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω) (xStar : E) :
    f (batchedSgdIter g ξ α H x₀ (k + 1) ω) - f xStar ≤
      (f (batchedSgdIter g ξ α H x₀ k ω) - f xStar) -
        (α / 4) * ‖gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 +
        2 * α * ‖batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω -
          gradF (batchedSgdIter g ξ α H x₀ k ω)‖ ^ 2 := by
  rw [batchedSgdIter_succ]
  exact inexact_one_step_young_descent hsmooth hα0 hαL
    (batchedSgdIter g ξ α H x₀ k ω)
    (batchedRefinedGrad g ξ H (batchedSgdIter g ξ α H x₀ k ω) k ω) xStar

/-- One-step Young descent specialized to `batchedFlGlobalIter` for `1 ≤ M`. -/
theorem batchedFl_one_step_descent {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L α : ℝ} {f : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) {M : ℕ} (hM : 1 ≤ M)
    (hα0 : 0 ≤ α) (hαL : α * L ≤ 1 / 2)
    (g : Fin M → E → Ξ → E) (ξ : Fin M → ℕ → Ω → Ξ) (H : ℕ) (x₀ : E) (k : ℕ) (ω : Ω)
    (xStar : E) :
    f (batchedFlGlobalIter M g ξ α H x₀ (k + 1) ω) - f xStar ≤
      (f (batchedFlGlobalIter M g ξ α H x₀ k ω) - f xStar) -
        (α / 4) * ‖gradF (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 +
        2 * α * ‖(M : ℝ)⁻¹ • ∑ i : Fin M,
            batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω -
          gradF (batchedFlGlobalIter M g ξ α H x₀ k ω)‖ ^ 2 := by
  rw [batchedFlGlobalIter_succ_eq hM]
  exact inexact_one_step_young_descent hsmooth hα0 hαL
    (batchedFlGlobalIter M g ξ α H x₀ k ω)
    ((M : ℝ)⁻¹ • ∑ i : Fin M,
      batchedFlLocalGrad M g ξ H i (batchedFlGlobalIter M g ξ α H x₀ k ω) k ω)
    xStar

/-- Deterministic contraction bound for an inexact strongly-convex recursion:
if `0 < μ`, `0 ≤ α`, `α * μ ≤ 1 / 2`, `0 ≤ B`, and
`r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B` for all `k < K`, then
`r K ≤ (1 - α * μ / 2) ^ K * r 0 + (4 / μ) * B`. -/
theorem strongly_convex_inexact_recursion_bound {r : ℕ → ℝ} {μ α B : ℝ} {K : ℕ}
    (hμ : 0 < μ) (hα0 : 0 ≤ α) (hαμ : α * μ ≤ 1 / 2) (hB : 0 ≤ B)
    (hrec : ∀ k < K, r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B) :
    r K ≤ (1 - α * μ / 2) ^ K * r 0 + (4 / μ) * B := by
  set ρ : ℝ := 1 - α * μ / 2
  have hrho_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith
  have hunroll : ∀ n ≤ K,
      r n ≤ ρ ^ n * r 0 + (∑ j ∈ Finset.range n, ρ ^ j) * (2 * α * B) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hrec n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
      have ihn := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn))
      have hmul := mul_le_mul_of_nonneg_left ihn hrho_nn
      have hsum_succ : ∑ j ∈ Finset.range (n + 1), ρ ^ j =
          ρ * (∑ j ∈ Finset.range n, ρ ^ j) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [pow_succ']
      rw [hsum_succ, pow_succ']
      linarith
  have hgeom_le : (∑ j ∈ Finset.range K, ρ ^ j) * (2 * α * B) ≤ (4 / μ) * B := by
    rcases hα0.eq_or_lt with rfl | hα_pos
    · have h0 : 0 ≤ (4 / μ) * B := mul_nonneg (div_nonneg zero_le_four hμ.le) hB
      simpa using h0
    · have hgap : 0 < 1 - ρ := by dsimp only [ρ]; linarith [mul_pos hα_pos hμ]
      have hsum_id : (1 - ρ) * ∑ j ∈ Finset.range K, ρ ^ j = 1 - ρ ^ K := by
        rw [Finset.mul_sum]
        have hcongr : ∑ x ∈ Finset.range K, (1 - ρ) * ρ ^ x =
            ∑ x ∈ Finset.range K, (ρ ^ x - ρ ^ (x + 1)) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']; ring
        rw [hcongr, Finset.sum_range_sub' (fun j ↦ ρ ^ j) K, pow_zero]
      have hsum_le : ∑ j ∈ Finset.range K, ρ ^ j ≤ 2 / (α * μ) := by
        have h1 : (1 - ρ) * ∑ j ∈ Finset.range K, ρ ^ j ≤ 1 := by
          linarith [pow_nonneg hrho_nn K]
        have hdiv := (le_div_iff₀' hgap).2 h1
        have heq : 1 / (1 - ρ) = 2 / (α * μ) := by
          dsimp only [ρ]
          have hα0' : α ≠ 0 := hα_pos.ne'
          have hμ0 : μ ≠ 0 := hμ.ne'
          field_simp
          ring
        rwa [heq] at hdiv
      have hmul := mul_le_mul_of_nonneg_right hsum_le
        (mul_nonneg (mul_nonneg zero_le_two hα_pos.le) hB)
      have heqB : 2 / (α * μ) * (2 * α * B) = (4 / μ) * B := by
        have hα0' : α ≠ 0 := hα_pos.ne'
        have hμ0 : μ ≠ 0 := hμ.ne'
        field_simp
        ring
      rwa [heqB] at hmul
  linarith [hunroll K le_rfl]

/-- Exponential-damping contraction bound for an inexact strongly-convex recursion:
if `0 ≤ r 0`, `0 < μ`, `0 ≤ α`, `α * μ ≤ 1 / 2`, `0 ≤ B`, and
`r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B` for all `k < K`, then
`r K ≤ Real.exp (-(α * μ / 2) * K) * r 0 + (4 / μ) * B`. -/
theorem strongly_convex_inexact_recursion_exp_bound {r : ℕ → ℝ} {μ α B : ℝ} {K : ℕ}
    (hr0 : 0 ≤ r 0) (hμ : 0 < μ) (hα0 : 0 ≤ α) (hαμ : α * μ ≤ 1 / 2) (hB : 0 ≤ B)
    (hrec : ∀ k < K, r (k + 1) ≤ (1 - α * μ / 2) * r k + 2 * α * B) :
    r K ≤ Real.exp (-(α * μ / 2) * K) * r 0 + (4 / μ) * B := by
  have hpow := strongly_convex_inexact_recursion_bound hμ hα0 hαμ hB hrec
  have hrho_nn : 0 ≤ 1 - α * μ / 2 := by linarith
  have hexp1 : 1 - α * μ / 2 ≤ Real.exp (-(α * μ / 2)) := by
    linarith [Real.add_one_le_exp (-(α * μ / 2))]
  have hexpK : (1 - α * μ / 2) ^ K ≤ Real.exp (-(α * μ / 2) * K) := by
    calc (1 - α * μ / 2) ^ K ≤ (Real.exp (-(α * μ / 2))) ^ K :=
          pow_le_pow_left₀ hrho_nn hexp1 K
      _ = Real.exp (-(α * μ / 2) * K) := by
          rw [← Real.exp_nat_mul, mul_comm]
  have hr0_mul := mul_le_mul_of_nonneg_right hexpK hr0
  linarith

/-- Deterministic telescoping bound for an inexact nonconvex descent recursion:
if `1 ≤ K`, `0 < α`, `0 ≤ r K`, and `r (k + 1) ≤ r k - (α / 4) * gSq k + 2 * α * B` for all
`k < K`, then `(K : ℝ)⁻¹ * ∑ k : Fin K, gSq k ≤ 4 * r 0 / (α * K) + 8 * B`. -/
theorem nonconvex_inexact_telescoping_bound {r gSq : ℕ → ℝ} {α B : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hα : 0 < α) (hrK : 0 ≤ r K)
    (hrec : ∀ k < K, r (k + 1) ≤ r k - (α / 4) * gSq k + 2 * α * B) :
    (K : ℝ)⁻¹ * ∑ k : Fin K, gSq k ≤ 4 * r 0 / (α * K) + 8 * B := by
  have hsum_le : ∑ k ∈ Finset.range K, (α / 4) * gSq k ≤
      ∑ k ∈ Finset.range K, ((r k - r (k + 1)) + 2 * α * B) :=
    Finset.sum_le_sum fun k hk ↦ by linarith [hrec k (Finset.mem_range.mp hk)]
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, Finset.sum_add_distrib,
    Finset.sum_range_sub' r K, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hcoeff : 0 < 4 / (α * K) := div_pos zero_lt_four (mul_pos hα hKpos)
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (α / 4) * ∑ k : Fin K, gSq k ≤ r 0 + (K : ℝ) * (2 * α * B)) hcoeff.le
  have hlhs : 4 / (α * K) * ((α / 4) * ∑ k : Fin K, gSq k) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, gSq k := by
    have hα0 : α ≠ 0 := hα.ne'
    have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
    field_simp
  have hrhs : 4 / (α * K) * (r 0 + (K : ℝ) * (2 * α * B)) = 4 * r 0 / (α * K) + 8 * B := by
    have hα0 : α ≠ 0 := hα.ne'
    have hK0 : (K : ℝ) ≠ 0 := hKpos.ne'
    field_simp
    ring
  linarith

end DescentAndRates

end Papers.arxiv_2609_12765.Optimization

end

end
