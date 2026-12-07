module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Core Definitions for Task-Information--State Frontiers

Defines the Euclidean task-family framework of Katende (arXiv:2609.21523v2): stacked task
operators on finite-dimensional Euclidean spaces, continuous encoder/decoder recovery protocols,
the exact and approximate retained-state frontiers $p^*(K)$ and $p^*_{K,\varepsilon}$, dual
advice-cardinality and bit frontiers $\kappa(p)$ and $b^*(p)$, numerical rank $r_\tau(L)$,
common-core subspaces, quotient innovations, weighted $K$-cell makespan $M_K(g)$, and
partition-to-assignment equivalence lemmas.

## Main declarations

- **Stacked operators & ranks**: `StackedCodomain`, `stackedOp`, `stackedOp_apply`,
  `norm_sq_stackedOp`, `taskRank`, `stackedRank`, `numericalRank`.
- **Width & error measures**: `continuousWidth`, `cellMaxError`.
- **Exact & approximate frontiers**: `HasExactRecovery`, `exactFrontier`, `bitExactFrontier`,
  `minAdviceCard`, `minAdviceBits`, `HasApproxRecovery`, `approxFrontier`, `bitApproxFrontier`.
- **Subspace geometry & makespan**: `rowSpace`, `commonCore`, `quotientInnovation`,
  `makespan`, `overlapDeficit`, `partitionOfAdvice`, `exists_advice_of_finpartition`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Section 1 (L71–93) and
  Section 2 definitions (L98–291).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module

/-! ### Section 1: Stacked Operators, Ranks, and Numerical Ranks -/

section Operators

/-- Stacked Euclidean codomain $\bigoplus_{u \in C} \mathbb{R}^{r_u}$ equipped with the
Euclidean product ($\ell_2$) norm. -/
abbrev StackedCodomain {ι : Type*} (r : ι → ℕ) (C : Finset ι) : Type _ :=
  PiLp 2 (fun u : C ↦ EuclideanSpace ℝ (Fin (r u.1)))

/-- Stacked linear operator $T_C x = (T_u x)_{u \in C}$ mapping $\mathbb{R}^n$ into the product
Euclidean space $\bigoplus_{u \in C} \mathbb{R}^{r_u}$. -/
noncomputable def stackedOp {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] StackedCodomain r C where
  toFun x := WithLp.toLp 2 (fun u : C ↦ T u.1 x)
  map_add' x y := by ext u i; simp
  map_smul' c x := by ext u i; simp

@[simp]
lemma stackedOp_apply {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (x : EuclideanSpace ℝ (Fin n)) (u : C) :
    stackedOp T C x u = T u.1 x := by
  rfl

lemma stackedOp_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (x : EuclideanSpace ℝ (Fin n)) :
    stackedOp T C x = WithLp.toLp 2 (fun u : C ↦ T u.1 x) := by
  rfl

/-- Squared Euclidean norm of the stacked output $T_C x$ equals $\sum_{u \in C} \|T_u x\|_2^2$. -/
theorem norm_sq_stackedOp {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (x : EuclideanSpace ℝ (Fin n)) :
    ‖stackedOp T C x‖ ^ 2 = ∑ u ∈ C, ‖T u x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [stackedOp_apply]
  exact Finset.sum_coe_sort C (fun u ↦ ‖T u x‖ ^ 2)

/-- Branchwise norm bound on $T_C x$ relative to the stacked Euclidean norm. -/
theorem norm_apply_le_norm_stackedOp {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (x : EuclideanSpace ℝ (Fin n)) {u : ι} (hu : u ∈ C) :
    ‖T u x‖ ≤ ‖stackedOp T C x‖ := by
  have hsq : ‖T u x‖ ^ 2 ≤ ‖stackedOp T C x‖ ^ 2 := by
    rw [norm_sq_stackedOp]
    exact Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖T v x‖) hu
  nlinarith [norm_nonneg (T u x), norm_nonneg (stackedOp T C x)]

/-- Rank of a finite-dimensional linear operator as a natural number. -/
noncomputable def taskRank {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) : ℕ :=
  Module.finrank ℝ (LinearMap.range L)

lemma taskRank_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) :
    taskRank L = Module.finrank ℝ (LinearMap.range L) := by
  rfl

/-- Rank of the stacked operator $T_C$ as a natural number. -/
noncomputable def stackedRank {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) : ℕ :=
  taskRank (stackedOp T C)

lemma stackedRank_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) :
    stackedRank T C = taskRank (stackedOp T C) := by
  rfl

@[simp]
theorem stackedRank_empty {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) :
    stackedRank T ∅ = 0 := by
  rw [stackedRank_def, taskRank_def]
  have hsub : Subsingleton (StackedCodomain r ∅) := by
    refine ⟨fun a b ↦ ?_⟩
    ext u
    exact Finset.notMem_empty u.1 u.2 |>.elim
  exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)

/-- Numerical rank $r_\tau(L) = \#\{j : \sigma_j(L) > \tau\}$ for $\tau \ge 0$. -/
noncomputable def numericalRank {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (τ : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ τ < L.singularValues j)).card

lemma numericalRank_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (τ : ℝ) :
    numericalRank L τ =
      (Finset.univ.filter (fun j : Fin (Module.finrank ℝ E) ↦ τ < L.singularValues j)).card := by
  rfl

end Operators

/-! ### Section 2: Continuous Width and Branchwise Cell Error -/

section Width

/-- Continuous recovery error achievable for a linear operator $L : \mathbb{R}^n \to \mathbb{R}^q$
through a $p$-dimensional bottleneck:
$\inf_{\phi,\psi} \sup_{\|x\|_2 \le 1} \|Lx - \psi(\phi(x))\|_2$. -/
noncomputable def continuousWidth {n q : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (p : ℕ) : ℝ :=
  sInf { e : ℝ | 0 ≤ e ∧
    ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
      Continuous φ ∧ Continuous ψ ∧ ∀ x, ‖L x.1 - ψ (φ x)‖ ≤ e }

lemma continuousWidth_def {n q : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q)) (p : ℕ) :
    continuousWidth L p = sInf { e : ℝ | 0 ≤ e ∧
      ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
        (ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)),
        Continuous φ ∧ Continuous ψ ∧ ∀ x, ‖L x.1 - ψ (φ x)‖ ≤ e } := by
  rfl

/-- Optimal branchwise error $E_p^{\max}(C)$ over continuous encoders
$\phi_C : \mathbb{B}_2^n \to \mathbb{R}^p$ and continuous branch decoders
$\psi_u : \mathbb{R}^p \to \mathbb{R}^{r_u}$ for $u \in C$. -/
noncomputable def cellMaxError {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (p : ℕ) : ℝ :=
  sInf { e : ℝ | 0 ≤ e ∧
    ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
      (ψ : ∀ u ∈ C, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
      Continuous φ ∧ (∀ u (hu : u ∈ C), Continuous (ψ u hu)) ∧
        ∀ u (hu : u ∈ C) x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e }

lemma cellMaxError_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (C : Finset ι) (p : ℕ) :
    cellMaxError T C p = sInf { e : ℝ | 0 ≤ e ∧
      ∃ (φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
        (ψ : ∀ u ∈ C, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
        Continuous φ ∧ (∀ u (hu : u ∈ C), Continuous (ψ u hu)) ∧
          ∀ u (hu : u ∈ C) x, ‖T u x.1 - ψ u hu (φ x)‖ ≤ e } := by
  rfl

end Width

/-! ### Section 3: Exact and Approximate Recovery Protocols and Frontiers -/

section Frontiers

/-- Exact task recovery with advice alphabet of size $K$ and retained state dimension $p$. -/
def HasExactRecovery {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) : Prop :=
  ∃ (a : ι → Fin K)
    (φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
    (ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
    (∀ j, Continuous (φ j)) ∧
    (∀ u, Continuous (ψ u)) ∧
    ∀ u (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ψ u (φ (a u) x) = T u x.1

lemma hasExactRecovery_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) :
    HasExactRecovery T K p =
      ∃ (a : ι → Fin K)
        (φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
        (ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
        (∀ j, Continuous (φ j)) ∧
        (∀ u, Continuous (ψ u)) ∧
        ∀ u (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
          ψ u (φ (a u) x) = T u x.1 := by
  rfl

/-- Approximate task recovery with branchwise tolerance $\varepsilon$, advice alphabet size $K$, and
retained dimension $p$. -/
def HasApproxRecovery {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
  ∃ (a : ι → Fin K)
    (φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
    (ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
    (∀ j, Continuous (φ j)) ∧
    (∀ u, Continuous (ψ u)) ∧
    ∀ u (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ‖T u x.1 - ψ u (φ (a u) x)‖ ≤ ε

lemma hasApproxRecovery_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) (ε : ℝ) :
    HasApproxRecovery T K p ε = (0 ≤ ε ∧
      ∃ (a : ι → Fin K)
        (φ : Fin K → Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin p))
        (ψ : ∀ u : ι, EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (r u))),
        (∀ j, Continuous (φ j)) ∧
        (∀ u, Continuous (ψ u)) ∧
        ∀ u (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
          ‖T u x.1 - ψ u (φ (a u) x)‖ ≤ ε) := by
  rfl

@[simp]
theorem hasApproxRecovery_zero_iff {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K p : ℕ) :
    HasApproxRecovery T K p 0 ↔ HasExactRecovery T K p := by
  simp only [hasApproxRecovery_def, hasExactRecovery_def, le_refl, true_and]
  constructor
  · rintro ⟨a, φ, ψ, hφ, hψ, h⟩
    refine ⟨a, φ, ψ, hφ, hψ, fun u x ↦ ?_⟩
    have h0 := le_antisymm (h u x) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  · rintro ⟨a, φ, ψ, hφ, hψ, h⟩
    refine ⟨a, φ, ψ, hφ, hψ, fun u x ↦ ?_⟩
    rw [h u x, sub_self, norm_zero]

/-- For $1 \le K$, retaining the full ambient dimension $n$ always achieves exact recovery. -/
theorem hasExactRecovery_ambient {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    HasExactRecovery T K n := by
  refine ⟨fun _ ↦ ⟨0, hK⟩, fun _ x ↦ x.1, fun u y ↦ T u y,
    fun _ ↦ continuous_subtype_val, fun u ↦ (T u).continuous_of_finiteDimensional,
    fun _ _ ↦ rfl⟩

/-- For $1 \le K$ and $\varepsilon \ge 0$, retaining dimension $n$ achieves approximate recovery. -/
theorem hasApproxRecovery_ambient {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    HasApproxRecovery T K n ε := by
  obtain ⟨a, φ, ψ, hφ, hψ, h⟩ := hasExactRecovery_ambient T hK
  exact ⟨hε, a, φ, ψ, hφ, hψ, fun u x ↦ by rw [h u x, sub_self, norm_zero]; exact hε⟩

/-- Monotonicity of exact recovery in the advice budget $K$. -/
theorem HasExactRecovery.mono_advice {ι : Type*} {n : ℕ} {r : ι → ℕ}
    {T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))}
    {K₁ K₂ p : ℕ} (hK : K₁ ≤ K₂) (h : HasExactRecovery T K₁ p) :
    HasExactRecovery T K₂ p := by
  obtain ⟨a, φ, ψ, hφ, hψ, hex⟩ := h
  refine ⟨fun u ↦ Fin.castLE hK (a u),
    fun j x ↦ if hj : j.1 < K₁ then φ ⟨j.1, hj⟩ x else 0, ψ, ?_, hψ, ?_⟩
  · intro j
    by_cases hj : j.1 < K₁
    · simp only [hj, ↓reduceDIte]; exact hφ ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]; exact continuous_const
  · intro u x
    simp only [Fin.val_castLE, (a u).isLt, ↓reduceDIte, Fin.eta]
    exact hex u x

/-- Monotonicity of approximate recovery in the advice budget $K$. -/
theorem HasApproxRecovery.mono_advice {ι : Type*} {n : ℕ} {r : ι → ℕ}
    {T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))}
    {K₁ K₂ p : ℕ} {ε : ℝ} (hK : K₁ ≤ K₂) (h : HasApproxRecovery T K₁ p ε) :
    HasApproxRecovery T K₂ p ε := by
  obtain ⟨hε, a, φ, ψ, hφ, hψ, hex⟩ := h
  refine ⟨hε, fun u ↦ Fin.castLE hK (a u),
    fun j x ↦ if hj : j.1 < K₁ then φ ⟨j.1, hj⟩ x else 0, ψ, ?_, hψ, ?_⟩
  · intro j
    by_cases hj : j.1 < K₁
    · simp only [hj, ↓reduceDIte]; exact hφ ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]; exact continuous_const
  · intro u x
    simp only [Fin.val_castLE, (a u).isLt, ↓reduceDIte, Fin.eta]
    exact hex u x

/-- Exact task-information--state frontier $p^*(K)$ for $K \ge 1$ (totalized to $0$ at $K = 0$). -/
noncomputable def exactFrontier {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K : ℕ) : ℕ :=
  if hK : 1 ≤ K then
    @Nat.find (fun p ↦ HasExactRecovery T K p) (Classical.decPred _)
      ⟨n, hasExactRecovery_ambient T hK⟩
  else 0

lemma exactFrontier_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K =
      @Nat.find (fun p ↦ HasExactRecovery T K p) (Classical.decPred _)
        ⟨n, hasExactRecovery_ambient T hK⟩ := by
  rw [exactFrontier]
  split_ifs
  rfl

theorem exactFrontier_spec {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} (hK : 1 ≤ K) :
    HasExactRecovery T K (exactFrontier T K) := by
  classical
  rw [exactFrontier_def T hK]
  exact @Nat.find_spec (fun p ↦ HasExactRecovery T K p) (Classical.decPred _) _

theorem exactFrontier_le_iff {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K p : ℕ} (hK : 1 ≤ K) :
    exactFrontier T K ≤ p ↔ HasExactRecovery T K p := by
  classical
  constructor
  · intro h
    obtain ⟨a, φ, ψ, hφ, hψ, hex⟩ := exactFrontier_spec T hK
    let inj : EuclideanSpace ℝ (Fin (exactFrontier T K)) → EuclideanSpace ℝ (Fin p) :=
      fun y ↦ WithLp.toLp 2 (fun i : Fin p ↦
        if hi : i.1 < exactFrontier T K then y ⟨i.1, hi⟩ else 0)
    let proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (exactFrontier T K)) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin (exactFrontier T K) ↦ z ⟨i.1, lt_of_lt_of_le i.2 h⟩)
    have hinj : Continuous inj := by
      dsimp only [inj]
      refine (PiLp.continuous_toLp (p := 2)
        (β := fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i.1 < exactFrontier T K
      · simp only [hi, ↓reduceDIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin (exactFrontier T K) ↦ ℝ) ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact continuous_const
    have hproj : Continuous proj := by
      dsimp only [proj]
      refine (PiLp.continuous_toLp (p := 2)
        (β := fun _ : Fin (exactFrontier T K) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      exact PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) ⟨i.1, lt_of_lt_of_le i.2 h⟩
    have hpi : ∀ y, proj (inj y) = y := fun y ↦ by
      ext i
      simp [proj, inj, i.2]
    refine ⟨a, fun j x ↦ inj (φ j x), fun u z ↦ ψ u (proj z),
      fun j ↦ hinj.comp (hφ j), fun u ↦ (hψ u).comp hproj, fun u x ↦ ?_⟩
    simp only [hpi]
    exact hex u x
  · intro hp
    rw [exactFrontier_def T hK]
    exact @Nat.find_min' (fun q ↦ HasExactRecovery T K q) (Classical.decPred _) _ _ hp

/-- $b$-bit exact frontier $p_b^* = p^*(\min\{2^b, m\})$. -/
noncomputable def bitExactFrontier {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (b : ℕ) : ℕ :=
  exactFrontier T (min (2 ^ b) (Fintype.card ι))

lemma bitExactFrontier_def {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (b : ℕ) :
    bitExactFrontier T b = exactFrontier T (min (2 ^ b) (Fintype.card ι)) := by
  rfl

/-- Approximate task-information--state frontier $p^*_{K,\varepsilon}$ for $K \ge 1$ and
$\varepsilon \ge 0$ (totalized to $0$ outside the domain). -/
noncomputable def approxFrontier {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K : ℕ) (ε : ℝ) : ℕ :=
  if h : 1 ≤ K ∧ 0 ≤ ε then
    @Nat.find (fun p ↦ HasApproxRecovery T K p ε) (Classical.decPred _)
      ⟨n, hasApproxRecovery_ambient T h.1 h.2⟩
  else 0

lemma approxFrontier_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) :
    approxFrontier T K ε =
      @Nat.find (fun p ↦ HasApproxRecovery T K p ε) (Classical.decPred _)
        ⟨n, hasApproxRecovery_ambient T hK hε⟩ := by
  rw [approxFrontier]
  split_ifs with h
  · rfl
  · exact absurd ⟨hK, hε⟩ h

theorem approxFrontier_spec {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) :
    HasApproxRecovery T K (approxFrontier T K ε) ε := by
  classical
  rw [approxFrontier_def T hK hε]
  exact @Nat.find_spec (fun p ↦ HasApproxRecovery T K p ε) (Classical.decPred _) _

theorem approxFrontier_le_iff {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    {K p : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) :
    approxFrontier T K ε ≤ p ↔ HasApproxRecovery T K p ε := by
  classical
  constructor
  · intro h
    obtain ⟨_, a, φ, ψ, hφ, hψ, hex⟩ := approxFrontier_spec T hK hε
    let inj : EuclideanSpace ℝ (Fin (approxFrontier T K ε)) → EuclideanSpace ℝ (Fin p) :=
      fun y ↦ WithLp.toLp 2 (fun i : Fin p ↦
        if hi : i.1 < approxFrontier T K ε then y ⟨i.1, hi⟩ else 0)
    let proj : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin (approxFrontier T K ε)) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin (approxFrontier T K ε) ↦ z ⟨i.1, lt_of_lt_of_le i.2 h⟩)
    have hinj : Continuous inj := by
      dsimp only [inj]
      refine (PiLp.continuous_toLp (p := 2)
        (β := fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i.1 < approxFrontier T K ε
      · simp only [hi, ↓reduceDIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin (approxFrontier T K ε) ↦ ℝ) ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact continuous_const
    have hproj : Continuous proj := by
      dsimp only [proj]
      refine (PiLp.continuous_toLp (p := 2)
        (β := fun _ : Fin (approxFrontier T K ε) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      exact PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) ⟨i.1, lt_of_lt_of_le i.2 h⟩
    have hpi : ∀ y, proj (inj y) = y := fun y ↦ by
      ext i
      simp [proj, inj, i.2]
    refine ⟨hε, a, fun j x ↦ inj (φ j x), fun u z ↦ ψ u (proj z),
      fun j ↦ hinj.comp (hφ j), fun u ↦ (hψ u).comp hproj, fun u x ↦ ?_⟩
    simp only [hpi]
    exact hex u x
  · intro hp
    rw [approxFrontier_def T hK hε]
    exact @Nat.find_min' (fun q ↦ HasApproxRecovery T K q ε) (Classical.decPred _) _ _ hp

@[simp]
theorem approxFrontier_zero {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (K : ℕ) :
    approxFrontier T K 0 = exactFrontier T K := by
  by_cases hK : 1 ≤ K
  · refine le_antisymm ?_ ?_
    · rw [approxFrontier_le_iff T hK le_rfl, hasApproxRecovery_zero_iff]
      exact exactFrontier_spec T hK
    · rw [exactFrontier_le_iff T hK, ← hasApproxRecovery_zero_iff]
      exact approxFrontier_spec T hK le_rfl
  · simp [approxFrontier, exactFrontier, hK]

/-- $b$-bit approximate frontier $p^*_{\min(2^b, m), \varepsilon}$. -/
noncomputable def bitApproxFrontier {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (b : ℕ) (ε : ℝ) : ℕ :=
  approxFrontier T (min (2 ^ b) (Fintype.card ι)) ε

lemma bitApproxFrontier_def {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (b : ℕ) (ε : ℝ) :
    bitApproxFrontier T b ε = approxFrontier T (min (2 ^ b) (Fintype.card ι)) ε := by
  rfl

/-- Dual advice-cardinality frontier $\kappa(p)$: minimum number of partition cells of $\mathcal{U}$
whose stacked ranks are at most $p$ (totalized to $0$ when no partition achieves rank $\le p$). -/
noncomputable def adviceCardinality {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ P : Finpartition (Finset.univ : Finset ι),
      ∀ C ∈ P.parts, stackedRank T C ≤ p then
    @Nat.find (fun K ↦ ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p) (Classical.decPred _)
      (let ⟨P, hP⟩ := h; ⟨P.parts.card, P, le_rfl, hP⟩)
  else 0

lemma adviceCardinality_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) (h : ∃ P : Finpartition (Finset.univ : Finset ι),
      ∀ C ∈ P.parts, stackedRank T C ≤ p) :
    adviceCardinality T p =
      @Nat.find (fun K ↦ ∃ P : Finpartition (Finset.univ : Finset ι),
        P.parts.card ≤ K ∧ ∀ C ∈ P.parts, stackedRank T C ≤ p) (Classical.decPred _)
        (let ⟨P, hP⟩ := h; ⟨P.parts.card, P, le_rfl, hP⟩) := by
  classical
  rw [adviceCardinality]
  split_ifs
  rfl

lemma adviceCardinality_eq_zero_of_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) (h : ¬ ∃ P : Finpartition (Finset.univ : Finset ι),
      ∀ C ∈ P.parts, stackedRank T C ≤ p) :
    adviceCardinality T p = 0 := by
  classical
  rw [adviceCardinality]
  split_ifs
  rfl

/-- Minimum number of task-advice bits $b^*(p)$ permitting exact $p$-dimensional recovery
(totalized to $0$ when infeasible). -/
noncomputable def minAdviceBits {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ b : ℕ, HasExactRecovery T (2 ^ b) p then Nat.find h else 0

lemma minAdviceBits_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) (h : ∃ b : ℕ, HasExactRecovery T (2 ^ b) p) :
    minAdviceBits T p =
      @Nat.find (fun b ↦ HasExactRecovery T (2 ^ b) p) (Classical.decPred _) h := by
  classical
  rw [minAdviceBits]
  split_ifs
  rfl

lemma minAdviceBits_eq_zero_of_not {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (p : ℕ) (h : ¬ ∃ b : ℕ, HasExactRecovery T (2 ^ b) p) :
    minAdviceBits T p = 0 := by
  classical
  rw [minAdviceBits]
  split_ifs
  rfl

end Frontiers

/-! ### Section 4: Row Spaces, Common Core, Quotient Innovations, and Makespan -/

section Subspaces

/-- Row space $W_u = (\ker T_u)^\perp \le \mathbb{R}^n$ of a linear operator $L$. -/
noncomputable def rowSpace {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) : Submodule ℝ E :=
  (LinearMap.ker L)ᗮ

lemma rowSpace_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) :
    rowSpace L = (LinearMap.ker L)ᗮ := by
  rfl

/-- Common core $V = \bigcap_{u \in \mathcal{U}} W_u \le \mathbb{R}^n$. -/
noncomputable def commonCore {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ u : ι, rowSpace (T u)

lemma commonCore_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) :
    commonCore T = ⨅ u : ι, rowSpace (T u) := by
  rfl

/-- Task-specific quotient innovation $\overline{W}_u = W_u / V \le \mathbb{R}^n / V$. -/
noncomputable def quotientInnovation {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (u : ι) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) ⧸ commonCore T) :=
  (rowSpace (T u)).map (commonCore T).mkQ

lemma quotientInnovation_def {ι : Type*} {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) (u : ι) :
    quotientInnovation T u = (rowSpace (T u)).map (commonCore T).mkQ := by
  rfl

/-- Weighted $K$-cell makespan $M_K(g) = \min_{|\mathcal{P}| \le K} \max_{C \in \mathcal{P}}
\sum_{u \in C} g_u$ for $1 \le K$ (totalized to $0$ at $K = 0$). -/
noncomputable def makespan {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) (K : ℕ) : ℕ := by
  classical
  exact if hK : 1 ≤ K then
    sInf { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) = m }
  else 0

lemma makespan_def {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    makespan g K = sInf { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
      P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) = m } := by
  classical
  rw [makespan]
  split_ifs
  rfl

/-- Cumulative overlap deficit $\Delta = \max_{C \subseteq \mathcal{U}}
\bigl(\sum_{u \in C} \dim \overline{W}_u - \dim \sum_{u \in C} \overline{W}_u\bigr)$. -/
noncomputable def overlapDeficit {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) : ℕ :=
  (Finset.univ : Finset (Finset ι)).sup fun C : Finset ι ↦
    (∑ u ∈ C, Module.finrank ℝ (quotientInnovation T u)) -
      Module.finrank ℝ
        (↥(⨆ u ∈ C, quotientInnovation T u :
          Submodule ℝ (EuclideanSpace ℝ (Fin n) ⧸ commonCore T)))

lemma overlapDeficit_def {ι : Type*} [Fintype ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u))) :
    overlapDeficit T = (Finset.univ : Finset (Finset ι)).sup fun C : Finset ι ↦
      (∑ u ∈ C, Module.finrank ℝ (quotientInnovation T u)) -
        Module.finrank ℝ
          (↥(⨆ u ∈ C, quotientInnovation T u :
            Submodule ℝ (EuclideanSpace ℝ (Fin n) ⧸ commonCore T))) := by
  rfl

end Subspaces

/-! ### Section 5: Advice Maps and Partitions -/

section Partitions

private def adviceParts {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (a : ι → Fin K) : Finset (Finset ι) :=
  (Finset.univ.image (fun j : Fin K ↦ Finset.univ.filter (fun u ↦ a u = j))).erase ∅

/-- The partition of `Finset.univ : Finset ι` induced by an advice map `a : ι → Fin K` via its
nonempty fibers. -/
noncomputable def partitionOfAdvice {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (a : ι → Fin K) : Finpartition (Finset.univ : Finset ι) where
  parts := adviceParts a
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hne
    rw [Finset.mem_coe, adviceParts, Finset.mem_erase, Finset.mem_image] at hs ht
    rcases hs.2 with ⟨j₁, _, rfl⟩
    rcases ht.2 with ⟨j₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [id_eq, Finset.mem_filter] at hu₁ hu₂
    exact hne (by rw [← hu₁.2, ← hu₂.2])
  sup_parts := by
    ext u
    simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
    refine ⟨Finset.univ.filter (fun v ↦ a v = a u), ?_, by simp⟩
    rw [adviceParts, Finset.mem_erase, Finset.mem_image]
    refine ⟨Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩),
      a u, Finset.mem_univ _, rfl⟩
  bot_notMem := Finset.notMem_erase ∅ _

theorem card_partitionOfAdvice_le {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (a : ι → Fin K) : (partitionOfAdvice a).parts.card ≤ K := by
  have hsub : (partitionOfAdvice a).parts ⊆
      Finset.univ.image (fun j : Fin K ↦ Finset.univ.filter (fun u ↦ a u = j)) := by
    change adviceParts a ⊆ _
    exact Finset.erase_subset _ _
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans (by simp))

theorem mem_parts_partitionOfAdvice_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (a : ι → Fin K) (C : Finset ι) :
    C ∈ (partitionOfAdvice a).parts ↔
      C.Nonempty ∧ ∃ j : Fin K, C = Finset.univ.filter (fun u ↦ a u = j) := by
  change C ∈ adviceParts a ↔ _
  rw [adviceParts, Finset.mem_erase, Finset.mem_image, Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hne, j, _, hj⟩
    exact ⟨hne, j, hj.symm⟩
  · rintro ⟨hne, j, hj⟩
    exact ⟨hne, j, Finset.mem_univ _, hj.symm⟩

/-- Given a partition `P` of `Finset.univ` with at most `K` parts, there exists an advice
map `a : ι → Fin K` whose nonempty fibers are exactly the parts of `P`. -/
theorem exists_advice_of_finpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) {K : ℕ} (hcard : P.parts.card ≤ K) :
    ∃ a : ι → Fin K, (∀ C ∈ P.parts, ∃ j : Fin K, C = Finset.univ.filter (fun u ↦ a u = j)) ∧
      (∀ j : Fin K, (Finset.univ.filter (fun u ↦ a u = j)).Nonempty →
        Finset.univ.filter (fun u ↦ a u = j) ∈ P.parts) := by
  classical
  let e : P.parts ↪ Fin K :=
    (Fintype.equivFin P.parts).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_coe] using hcard))
  have hmem : ∀ u : ι, ∃ C ∈ P.parts, u ∈ C := fun u ↦ P.exists_mem (Finset.mem_univ u)
  let partOf : ι → P.parts :=
    fun u ↦ ⟨Classical.choose (hmem u), (Classical.choose_spec (hmem u)).1⟩
  have hu_mem : ∀ u : ι, u ∈ (partOf u).1 := fun u ↦ (Classical.choose_spec (hmem u)).2
  have hpart_eq : ∀ {u : ι} {C : Finset ι} (hC : C ∈ P.parts), u ∈ C → partOf u = ⟨C, hC⟩ := by
    intro u C hC huC
    ext1
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint (partOf u).2 hC hne) (hu_mem u) huC
  refine ⟨fun u ↦ e (partOf u), fun C hC ↦ ⟨e ⟨C, hC⟩, ?_⟩, fun j hj ↦ ?_⟩
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huC; rw [hpart_eq hC huC]
    · intro heq
      have hpeq := congrArg Subtype.val (e.injective heq)
      change (partOf u).1 = C at hpeq
      rw [← hpeq]; exact hu_mem u
  · obtain ⟨u₀, hu₀⟩ := hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    have hfib : Finset.univ.filter (fun u ↦ e (partOf u) = j) = (partOf u₀).1 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        have hpeq := congrArg Subtype.val (e.injective (hu.trans hu₀.symm))
        rw [← hpeq]; exact hu_mem u
      · intro hu
        rw [hpart_eq (partOf u₀).2 hu, hu₀]
    rw [hfib]
    exact (partOf u₀).2

end Partitions

end Papers.arxiv_2609_21523
