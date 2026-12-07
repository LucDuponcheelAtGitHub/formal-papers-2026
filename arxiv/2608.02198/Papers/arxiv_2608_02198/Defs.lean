/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.C2DistanceFunction
public import PaperLib.Analysis.Viscosity.EllipticComparison
public import PaperLib.Analysis.Viscosity.OrderedEigenvalue
public import PaperLib.Analysis.Viscosity.Perron
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Core Definitions, Operators, and Structural Properties (`arXiv:2608.02198`)

Shared definitions, canonical operators, boundary conditions, constants, and structural invariance
properties for the formalization of Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii,
*Balance between degenerate elliptic operators and coercive Hamiltonians* (`arXiv:2608.02198`).

## Main declarations

* `eigVal`, `eigOp`, `scaledEigOp`, `generalOp`, `weightedSubTopOp`: the degenerate elliptic
  operators $-\lambda_i(D^2 u) + |Du|^p + \gamma u - f(x)$ and their generalizations on
  `EuclideanSpace ℝ (Fin N)`.
* `IsAdmissibleOperator`: positively $1$-homogeneous, degenerate elliptic, Lipschitz operators
  satisfying conditions (F0)–(F2).
* `IsDirichletSolution`, `TendsToInfinityOnBoundary`, `IsBlowUpSolution`, `HasInteriorSphereAt`,
  `IsRadialOn`: boundary-value problem formulations and geometric conditions.
* `radialGamma`, `radialGammaMin`, `radialGammaArgmin`, `radEigOp`: one-dimensional radial
  reductions and algebraic thresholds.
* `integralConst`, `ergodicThreshold`, `blowUpExp`, `blowUpRateFn`, `blowUpRateConst`:
  the integral constant $\int_0^\infty (1 + t^p)^{-1}\,dt$, generalized ergodic threshold
  $\mu_i^*(\Omega, f)$, and exact boundary blow-up profile constants.
* `comparison_eigOp_proper`, `comparison_eigOp_strict`,
  `existsUnique_dirichlet_eigOp_of_barriers`: specializations of elliptic comparison and Perron
  existence to `eigOp`.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`):
* Section 1 (*Notations and preliminaries*, Eqs. (1.7)–(1.9)): `eigOp`,
  `IsAdmissibleOperator`,
  `IsDirichletSolution`, `TendsToInfinityOnBoundary`, `IsBlowUpSolution`, `HasInteriorSphereAt`.
* Section 3:
  `radialGamma`, `radialGammaMin`, `weightedSubTopOp`, `radEigOp`.
* Section 5:
  `integralConst`, `ergodicThreshold`, `blowUpExp`, `blowUpRateFn`, `blowUpRateConst`,
  `radialGammaMin_lt_integralConst_pow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### Section 1: Ordered-Eigenvalue Operators and Structural Properties -/

section Operators

variable {N : ℕ}

/-- The $i$-th nondecreasingly ordered eigenvalue of a linear operator on
`EuclideanSpace ℝ (Fin N)`. -/
def eigVal (i : Fin N)
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  Viscosity.orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i X

/-- Unfolding equality for `eigVal`. -/
theorem eigVal_def (i : Fin N)
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    eigVal i X = Viscosity.orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i X := by
  rw [eigVal]

/-- The main degenerate elliptic operator
$F(x, r, q, X) = -\lambda_i(X) + |q|^p + \gamma r - f(x)$ on `EuclideanSpace ℝ (Fin N)`. -/
def eigOp (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -eigVal i X + ‖q‖ ^ p + γ * r - f x

/-- Unfolding equality for `eigOp`. -/
theorem eigOp_def (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    eigOp i p γ f = fun x r q X ↦ -eigVal i X + ‖q‖ ^ p + γ * r - f x := by
  funext x r q X; rw [eigOp]

/-- Pointwise evaluation of `eigOp`. -/
@[simp, grind =]
theorem eigOp_apply (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    eigOp i p γ f x r q X = -eigVal i X + ‖q‖ ^ p + γ * r - f x := by
  rw [eigOp]

/-- The general operator $F_{\mathrm{gen}}(x, r, q, X) = -F(X) + b |q|^p + \gamma r - f(x)$. -/
def generalOp
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -F X + b * ‖q‖ ^ p + γ * r - f x

/-- Unfolding equality for `generalOp`. -/
theorem generalOp_def
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    generalOp F b p γ f = fun x r q X ↦ -F X + b * ‖q‖ ^ p + γ * r - f x := by
  funext x r q X; rw [generalOp]

/-- Pointwise evaluation of `generalOp`. -/
@[simp, grind =]
theorem generalOp_apply
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    generalOp F b p γ f x r q X = -F X + b * ‖q‖ ^ p + γ * r - f x := by
  rw [generalOp]

/-- The scaled eigenvalue operator $-a \lambda_i(X) + b |q|^p + \gamma r - f(x)$. -/
def scaledEigOp (i : Fin N) (a b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  generalOp (fun X ↦ a * eigVal i X) b p γ f x r q X

/-- Pointwise evaluation of `scaledEigOp`. -/
@[simp, grind =]
theorem scaledEigOp_apply (i : Fin N) (a b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    scaledEigOp i a b p γ f x r q X = -(a * eigVal i X) + b * ‖q‖ ^ p + γ * r - f x := by
  rw [scaledEigOp, generalOp_apply]

/-- `eigOp` is the unit-coefficient special case of `scaledEigOp`. -/
theorem scaledEigOp_one_one (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    scaledEigOp i 1 1 p γ f = eigOp i p γ f := by
  funext x r q X; simp

/-- Weighted partial sum of the sub-top eigenvalues $-\sum_{j < N - 1} a_j \lambda_j(X)
+ |q|^p - f(x)$. -/
def weightedSubTopOp (a : Fin N → ℝ) (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (_r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X) + ‖q‖ ^ p - f x

/-- Pointwise evaluation of `weightedSubTopOp`. -/
@[simp, grind =]
theorem weightedSubTopOp_apply (a : Fin N → ℝ) (p : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) (q : EuclideanSpace ℝ (Fin N))
    (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    weightedSubTopOp a p f x r q X =
      -(∑ j : Fin N with j.1 + 1 < N, a j * eigVal j X) + ‖q‖ ^ p - f x := by
  rw [weightedSubTopOp]

/-- An operator $F$ on linear endomorphisms of $\mathbb{R}^N$ is admissible with Lipschitz constant
$a$ if on symmetric operators it is positively $1$-homogeneous, degenerate elliptic (monotone in
the Loewner order), and $a$-Lipschitz in the operator norm. -/
def IsAdmissibleOperator (a : ℝ)
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → F (t • X) = t * F X) ∧
  (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → Y.IsSymmetric →
    (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y) ∧
  (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
    X.IsSymmetric → Y.IsSymmetric → |F X - F Y| ≤ a * ‖X - Y‖)

/-- Unfolding equivalence for `IsAdmissibleOperator`. -/
@[simp, grind =]
theorem isAdmissibleOperator_iff (a : ℝ)
    (F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ) :
    IsAdmissibleOperator a F ↔
      (∀ t : ℝ, 0 ≤ t → ∀ X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → F (t • X) = t * F X) ∧
      (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → Y.IsSymmetric →
        (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y) ∧
      (∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
        X.IsSymmetric → Y.IsSymmetric → |F X - F Y| ≤ a * ‖X - Y‖) := by
  rw [IsAdmissibleOperator]

/-- For any $a \ge 0$ and $i \in \mathrm{Fin}\,N$, the scaled ordered-eigenvalue operator
$X \mapsto a \lambda_i(X)$ is admissible with Lipschitz constant $a$. -/
theorem isAdmissibleOperator_scaled_eigVal {a : ℝ} (ha : 0 ≤ a) (i : Fin N) :
    IsAdmissibleOperator a (fun X ↦ a * eigVal i X) := by
  rw [isAdmissibleOperator_iff]
  refine ⟨fun t ht X _ ↦ ?_, fun X Y _ _ hle ↦ ?_, fun X Y _ _ ↦ ?_⟩
  · rw [eigVal_def, eigVal_def, Viscosity.orderedEig_smul_nonneg _ i ht]; ring
  · exact mul_le_mul_of_nonneg_left
      (by rw [eigVal_def, eigVal_def]; exact Viscosity.orderedEig_mono _ i hle) ha
  · rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left
      (by rw [eigVal_def, eigVal_def]; exact Viscosity.abs_orderedEig_sub_le_norm _ i X Y) ha

/-- `eigOp i p γ f` is degenerate elliptic in the sense of `TauCeti.PDE.IsDegenerateElliptic`. -/
theorem isDegenerateElliptic_eigOp (i : Fin N) (p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (eigOp i p γ f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro x r q X Y _ _ hle
  simp only [eigOp_apply]
  have h := Viscosity.orderedEig_mono (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i hle
  linarith [eigVal_def i X, eigVal_def i Y]

/-- `generalOp F b p γ f` is degenerate elliptic whenever `F` is monotone on symmetric
operators. -/
theorem isDegenerateElliptic_generalOp
    {F : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ}
    (hF : ∀ X Y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N),
      X.IsSymmetric → Y.IsSymmetric →
      (∀ v, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F X ≤ F Y)
    (b p γ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    TauCeti.PDE.IsDegenerateElliptic (generalOp F b p γ f) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro x r q X Y hX hY hle
  simp only [generalOp_apply]
  linarith [hF X Y hX hY hle]

/-- `eigOp i p γ f` is continuous on $\Omega \times \mathbb{R} \times \mathbb{R}^N \times
\mathcal{L}(\mathbb{R}^N)$ whenever $p > 0$ and $f$ is continuous on $\Omega$. -/
theorem continuousOn_eigOp {Ω : Set (EuclideanSpace ℝ (Fin N))} (i : Fin N) {p : ℝ} (hp : 0 < p)
    (γ : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        eigOp i p γ f q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Ω ×ˢ Set.univ) := by
  have h1 : Continuous
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        -eigVal i q.2.2.2 + ‖q.2.2.1‖ ^ p + γ * q.2.1) := by
    have heig : Continuous (fun X ↦ eigVal i X) := by
      simpa [eigVal] using
        Viscosity.continuous_orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i
    have hpow : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ p) :=
      Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le
    exact ((heig.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).neg.add
      (hpow.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))
  have h2 : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin N) × ℝ × EuclideanSpace ℝ (Fin N) ×
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦ f q.1)
      (Ω ×ˢ Set.univ) :=
    hf.comp continuous_fst.continuousOn (fun _ h ↦ h.1)
  have hsub := h1.continuousOn.sub h2
  exact hsub.congr fun q _ ↦ by simp [eigOp_apply]

/-- The principal part $(q, X) \mapsto -\lambda_i(X) + |q|^p$ is continuous for $p > 0$. -/
theorem continuous_eigPrincipal (i : Fin N) {p : ℝ} (hp : 0 < p) :
    Continuous (fun q : EuclideanSpace ℝ (Fin N) ×
        (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
      -eigVal i q.2 + ‖q.1‖ ^ p) := by
  have heig : Continuous (fun X ↦ eigVal i X) := by
    simpa [eigVal] using
      Viscosity.continuous_orderedEig (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i
  have hpow : Continuous (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖ ^ p) :=
    Continuous.rpow_const continuous_norm fun _ ↦ Or.inr hp.le
  exact (heig.comp continuous_snd).neg.add (hpow.comp continuous_fst)

/-- The principal part $(q, X) \mapsto -\lambda_i(X) + |q|^p$ is degenerate elliptic. -/
theorem isDegenerateElliptic_eigPrincipal (i : Fin N) (p : ℝ) :
    TauCeti.PDE.IsDegenerateElliptic
      (fun (_ : EuclideanSpace ℝ (Fin N)) (_ : ℝ) (q : EuclideanSpace ℝ (Fin N))
          (X : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ↦
        -eigVal i X + ‖q‖ ^ p) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  intro _ _ q X Y _ _ hle
  have h := Viscosity.orderedEig_mono (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)) i hle
  linarith [eigVal_def i X, eigVal_def i Y]

end Operators

/-! ### Section 2: Boundary Value Problems, Blow-Up, and Geometric Conditions -/

section BoundaryProblems

variable {N : ℕ}

/-- A continuous viscosity solution $u \in C(\overline\Omega)$ to the homogeneous Dirichlet problem
$-\lambda_i(D^2 u) + |Du|^p + \gamma u = f(x)$ in $\Omega$, $u = 0$ on $\partial\Omega$. -/
def IsDirichletSolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (i : Fin N) (p γ : ℝ)
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧
    Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
    ∀ x ∈ frontier Ω, u x = 0

/-- Unfolding equivalence for `IsDirichletSolution`. -/
@[simp, grind =]
theorem isDirichletSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin N))} {i : Fin N} {p γ : ℝ}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsDirichletSolution Ω i p γ f u ↔
      ContinuousOn u (closure Ω) ∧
        Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
        ∀ x ∈ frontier Ω, u x = 0 := by
  rw [IsDirichletSolution]

/-- A function $u$ blows up uniformly on $\partial\Omega$: $\lim_{d(x) \to 0} u(x) = +\infty$. -/
def TendsToInfinityOnBoundary (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → M ≤ u x

/-- Unfolding equivalence for `TendsToInfinityOnBoundary`. -/
@[simp, grind =]
theorem tendsToInfinityOnBoundary_iff {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    TendsToInfinityOnBoundary Ω u ↔
      ∀ M : ℝ, ∃ δ > 0, ∀ x ∈ Ω, Metric.infDist x (frontier Ω) < δ → M ≤ u x := by
  rw [TendsToInfinityOnBoundary]

/-- Filter characterization of `TendsToInfinityOnBoundary`: if $u$ blows up on $\partial\Omega$,
then $u(x) \to +\infty$ as $x \to x_0$ inside $\Omega$ for every $x_0 \in \partial\Omega$. -/
theorem TendsToInfinityOnBoundary.tendsto_atTop_of_mem_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : TendsToInfinityOnBoundary Ω u) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) :
    Tendsto u (𝓝[Ω] x₀) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨δ, hδ, hM⟩ := h M
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ), self_mem_nhdsWithin] with
    x hxb hxΩ
  refine hM x hxΩ ?_
  calc Metric.infDist x (frontier Ω) ≤ dist x x₀ := Metric.infDist_le_dist_of_mem hx₀
    _ < δ := by simpa [Metric.mem_ball] using hxb

/-- A continuous viscosity solution $u \in C(\Omega)$ to the boundary blow-up problem
$-\lambda_i(D^2 u) + |Du|^p + \gamma u = f(x)$ in $\Omega$, $u = +\infty$ on $\partial\Omega$. -/
def IsBlowUpSolution (Ω : Set (EuclideanSpace ℝ (Fin N))) (i : Fin N) (p γ : ℝ)
    (f u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
    TendsToInfinityOnBoundary Ω u

/-- Unfolding equivalence for `IsBlowUpSolution`. -/
@[simp, grind =]
theorem isBlowUpSolution_iff {Ω : Set (EuclideanSpace ℝ (Fin N))} {i : Fin N} {p γ : ℝ}
    {f u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsBlowUpSolution Ω i p γ f u ↔
      ContinuousOn u Ω ∧
        Viscosity.IsSolutionOn Ω (eigOp i p γ f) u ∧
        TendsToInfinityOnBoundary Ω u := by
  rw [IsBlowUpSolution]

/-- An open set $\Omega \subseteq \mathbb{R}^N$ satisfies the interior sphere condition at
$x_0 \in \partial\Omega$ if there exists an open ball $B_R(y_0) \subseteq \Omega$ with
$x_0 \in \partial B_R(y_0)$. -/
def HasInteriorSphereAt (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  x₀ ∈ frontier Ω ∧
    ∃ (y₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ),
      0 < R ∧ Metric.ball y₀ R ⊆ Ω ∧ x₀ ∈ Metric.sphere y₀ R

/-- Unfolding equivalence for `HasInteriorSphereAt`. -/
@[simp, grind =]
theorem hasInteriorSphereAt_iff {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} :
    HasInteriorSphereAt Ω x₀ ↔
      x₀ ∈ frontier Ω ∧
        ∃ (y₀ : EuclideanSpace ℝ (Fin N)) (R : ℝ),
          0 < R ∧ Metric.ball y₀ R ⊆ Ω ∧ x₀ ∈ Metric.sphere y₀ R := by
  rw [HasInteriorSphereAt]

/-- A function $u$ is radial around $y_0$ on $\Omega$ if $u(x) = U(\|x - y_0\|)$ for some profile
$U : \mathbb{R} \to \mathbb{R}$ and all $x \in \Omega$. -/
def IsRadialOn (y₀ : EuclideanSpace ℝ (Fin N)) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ U : ℝ → ℝ, ∀ x ∈ Ω, u x = U ‖x - y₀‖

/-- Unfolding equivalence for `IsRadialOn`. -/
@[simp, grind =]
theorem isRadialOn_iff {y₀ : EuclideanSpace ℝ (Fin N)} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsRadialOn y₀ Ω u ↔ ∃ U : ℝ → ℝ, ∀ x ∈ Ω, u x = U ‖x - y₀‖ := by
  rw [IsRadialOn]

end BoundaryProblems

/-! ### Section 3: Radial Reductions, Integral Constant, and Thresholds -/

section Thresholds

/-- The radial auxiliary function $\gamma(r, z) = -z / r + |z|^p$. -/
def radialGamma (p r z : ℝ) : ℝ :=
  -z / r + |z| ^ p

/-- Unfolding equality for `radialGamma`. -/
@[simp, grind =]
theorem radialGamma_def (p r z : ℝ) : radialGamma p r z = -z / r + |z| ^ p := by
  rw [radialGamma]

/-- The sharp minimum value $\min_{z \in \mathbb{R}} \gamma(r, z) = -(p - 1) / (p r)^{p/(p-1)}$. -/
def radialGammaMin (p r : ℝ) : ℝ :=
  -(p - 1) / (p * r) ^ (p / (p - 1))

/-- Unfolding equality for `radialGammaMin`. -/
theorem radialGammaMin_def (p r : ℝ) :
    radialGammaMin p r = -(p - 1) / (p * r) ^ (p / (p - 1)) := by
  rw [radialGammaMin]

/-- The minimizing slope $z_{\min}(r) = (p r)^{-1/(p-1)}$. -/
def radialGammaArgmin (p r : ℝ) : ℝ :=
  (1 / (p * r)) ^ (1 / (p - 1))

/-- Unfolding equality for `radialGammaArgmin`. -/
theorem radialGammaArgmin_def (p r : ℝ) :
    radialGammaArgmin p r = (1 / (p * r)) ^ (1 / (p - 1)) := by
  rw [radialGammaArgmin]

/-- Evaluation of `radialGamma` at `radialGammaArgmin`. -/
theorem radialGamma_argmin {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    radialGamma p r (radialGammaArgmin p r) = radialGammaMin p r := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpr : 0 < p * r := mul_pos hp0 hr
  have hz_pos : 0 < radialGammaArgmin p r := by
    rw [radialGammaArgmin_def]; positivity
  rw [radialGamma_def, abs_of_pos hz_pos, radialGammaMin_def]
  have hz_eq : radialGammaArgmin p r = (p * r) ^ (-(1 / (p - 1))) := by
    rw [radialGammaArgmin_def, one_div, Real.inv_rpow hpr.le, ← Real.rpow_neg hpr.le]
  have hz_pow : (radialGammaArgmin p r) ^ p = (p * r) ^ (-(p / (p - 1))) := by
    rw [hz_eq, ← Real.rpow_mul hpr.le]
    congr 1; ring
  have hz_div : radialGammaArgmin p r / r = p * (p * r) ^ (-(p / (p - 1))) := by
    rw [hz_eq]
    calc (p * r) ^ (-(1 / (p - 1))) / r
        = p * ((p * r) ^ (-(1 / (p - 1))) / (p * r)) := by field_simp [hp0.ne', hr.ne']
      _ = p * ((p * r) ^ (-(1 / (p - 1))) * (p * r) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ = p * (p * r) ^ (-(1 / (p - 1)) + (-1 : ℝ)) := by
          rw [← Real.rpow_add hpr]
      _ = p * (p * r) ^ (-(p / (p - 1))) := by
          congr 2; field_simp [hp1.ne']; ring
  have hneg : (p * r) ^ (-(p / (p - 1))) = ((p * r) ^ (p / (p - 1)))⁻¹ :=
    Real.rpow_neg hpr.le _
  rw [neg_div, hz_div, hz_pow, hneg]
  ring

/-- Global lower bound $\gamma(r, z) \ge -(p - 1) / (p r)^{p/(p-1)}$ for all $z \in \mathbb{R}$,
$p > 1$, $r > 0$ (by Young's inequality). -/
theorem radialGammaMin_le_radialGamma {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (z : ℝ) :
    radialGammaMin p r ≤ radialGamma p r z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hconj : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    field_simp [hp0.ne', hp1.ne']
    ring
  set a : ℝ := p ^ (1 / p) * |z|
  set b : ℝ := p ^ (-(1 / p)) / r
  have ha : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hp0.le _) (abs_nonneg z)
  have hb : 0 ≤ b := div_nonneg (Real.rpow_nonneg hp0.le _) hr.le
  have hy := Real.young_inequality_of_nonneg ha hb hconj
  have hab : a * b = |z| / r := by
    simp only [a, b]
    calc p ^ (1 / p) * |z| * (p ^ (-(1 / p)) / r)
        = (p ^ (1 / p) * p ^ (-(1 / p))) * (|z| / r) := by ring
      _ = p ^ (1 / p + -(1 / p)) * (|z| / r) := by rw [← Real.rpow_add hp0]
      _ = |z| / r := by simp
  have hap : a ^ p / p = |z| ^ p := by
    simp only [a]
    rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (abs_nonneg z), ← Real.rpow_mul hp0.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, mul_div_cancel_left₀ _ hp0.ne']
  have hbq : b ^ (p / (p - 1)) / (p / (p - 1)) = (p - 1) / (p * r) ^ (p / (p - 1)) := by
    simp only [b]
    rw [Real.div_rpow (Real.rpow_nonneg hp0.le _) hr.le, ← Real.rpow_mul hp0.le,
      Real.mul_rpow hp0.le hr.le]
    have hexp : -(1 / p) * (p / (p - 1)) = -(1 / (p - 1)) := by field_simp [hp0.ne', hp1.ne']
    have hexp2 : p * p ^ (1 / (p - 1)) = p ^ (p / (p - 1)) := by
      conv_rhs => rw [show p / (p - 1) = 1 + 1 / (p - 1) by field_simp [hp1.ne']; ring]
      rw [Real.rpow_add hp0, Real.rpow_one]
    rw [hexp, Real.rpow_neg hp0.le, ← hexp2]
    have h1p : 0 < p ^ (1 / (p - 1)) := Real.rpow_pos_of_pos hp0 _
    have h2r : 0 < r ^ (p / (p - 1)) := Real.rpow_pos_of_pos hr _
    field_simp [hp0.ne', hp1.ne', h1p.ne', h2r.ne']
  rw [hab, hap, hbq] at hy
  have hz_le : z / r ≤ |z| / r := div_le_div_of_nonneg_right (le_abs_self z) hr.le
  rw [radialGammaMin_def, radialGamma_def, neg_div, neg_div]
  linarith

/-- One-dimensional radial eigenvalue operator $\bar\lambda_i(r, x, y)$. -/
def radEigOp {N : ℕ} (i : Fin N) (r x y : ℝ) : ℝ :=
  if 1 < N then
    if i.1 = 0 then min x (y / r)
    else if i.1 + 1 = N then max x (y / r)
    else y / r
  else x

/-- Unfolding equality for `radEigOp`. -/
theorem radEigOp_def {N : ℕ} (i : Fin N) (r x y : ℝ) :
    radEigOp i r x y =
      if 1 < N then
        if i.1 = 0 then min x (y / r)
        else if i.1 + 1 = N then max x (y / r)
        else y / r
      else x := by
  rw [radEigOp]

/-- For $N \ge 2$ and $i = 0$ ($\lambda_1$), `radEigOp` equals $\min(x, y/r)$. -/
@[simp]
theorem radEigOp_first {N : ℕ} (hN : 1 < N) (r x y : ℝ) :
    radEigOp (⟨0, by omega⟩ : Fin N) r x y = min x (y / r) := by
  simp [radEigOp_def, hN]

/-- For $N \ge 2$ and $i = N - 1$ ($\lambda_N$), `radEigOp` equals $\max(x, y/r)$. -/
@[simp]
theorem radEigOp_last {N : ℕ} (hN : 1 < N) (r x y : ℝ) :
    radEigOp (⟨N - 1, by omega⟩ : Fin N) r x y = max x (y / r) := by
  have h1 : N - 1 ≠ 0 := by omega
  have h2 : N - 1 + 1 = N := by omega
  simp [radEigOp_def, hN, h1, h2]

/-- For $1 < i_{\mathrm{paper}} < N$ (i.e. `0 < i.1 ∧ i.1 + 1 < N`), `radEigOp` equals $y / r$. -/
theorem radEigOp_middle {N : ℕ} {i : Fin N} (h0 : 0 < i.1) (hN : i.1 + 1 < N) (r x y : ℝ) :
    radEigOp i r x y = y / r := by
  have h1 : 1 < N := by omega
  have h2 : i.1 ≠ 0 := by omega
  have h3 : i.1 + 1 ≠ N := by omega
  simp [radEigOp_def, h1, h2, h3]

/-- For any sub-top index `i.1 + 1 < N`, `radEigOp i r x y ≤ y / r`. -/
theorem radEigOp_le_div {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) (r x y : ℝ) :
    radEigOp i r x y ≤ y / r := by
  have h1 : 1 < N := by omega
  have h3 : i.1 + 1 ≠ N := by omega
  by_cases h0 : i.1 = 0
  · simp [radEigOp_def, h1, h0]
  · simp [radEigOp_def, h1, h0, h3]

/-- The integral constant $I_p = \int_0^{+\infty} \frac{dt}{1 + t^p}$ for $p > 1$. -/
def integralConst (p : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ p)⁻¹

/-- Unfolding equality for `integralConst`. -/
theorem integralConst_def (p : ℝ) :
    integralConst p = ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ p)⁻¹ := by
  rw [integralConst]

/-- Integrability of $(1 + t^p)^{-1}$ on $(0, \infty)$ for $p > 1$. -/
theorem integrableOn_inv_one_add_rpow {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ (1 + t ^ p)⁻¹) (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t ^ p)⁻¹) (Set.Icc 0 1) := by
      refine ContinuousOn.inv₀ (continuousOn_const.add ?_) fun t ht ↦ ?_
      · exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).continuousOn
      · linarith [Real.rpow_nonneg ht.1 p]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.inv₀ (continuousOn_const.add ?_) fun t ht ↦ ?_
      · exact (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by linarith)).continuousOn
      · linarith [Real.rpow_nonneg (le_trans zero_le_one (le_of_lt ht)) p]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hpos : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), Real.rpow_neg ht0.le]
      exact inv_anti₀ hpos (by linarith)

/-- Positivity of `integralConst p` for $p > 1$. -/
theorem integralConst_pos {p : ℝ} (hp : 1 < p) : 0 < integralConst p := by
  have hint := integrableOn_inv_one_add_rpow hp
  have hsub : (1 / 2 : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := by
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ (1 + t ^ p)⁻¹ := fun t ht ↦ by
      have htp : t ^ p ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
      have hpos : 0 < 1 + t ^ p := by linarith [Real.rpow_nonneg ht.1.le p]
      rw [one_div]; exact inv_anti₀ hpos (by linarith)
    calc (1 / 2 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by simp
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint.mono_set (fun t ht ↦ ht.1)) measurableSet_Ioc hle
  have hmono : ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ ≤ integralConst p := by
    rw [integralConst_def]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun t ht ↦ ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (by linarith [Real.rpow_nonneg ht.le p])
  linarith

/-- For $1 < p \le 2$, $\int_0^{+\infty} (1 + t^p)^{-1}\,dt \ge \frac{2 + \pi}{4} > 1$. -/
theorem one_lt_integralConst_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    1 < integralConst p := by
  have hint := integrableOn_inv_one_add_rpow hp1
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hadd : integralConst p =
      (∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹) +
      (∫ t in Set.Ioi (1 : ℝ), (1 + t ^ p)⁻¹) := by
    rw [integralConst_def, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set fun _ h ↦ h.1) (hint.mono_set fun _ h ↦ lt_trans zero_lt_one h)]
  have hpart1 : (1 / 2 : ℝ) ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ := by
    calc (1 / 2 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 2 : ℝ) := by simp
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (1 + t ^ p)⁻¹ :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint.mono_set fun _ h ↦ h.1) measurableSet_Ioc fun t ht ↦ by
            have htp : t ^ p ≤ 1 := Real.rpow_le_one ht.1.le ht.2 (by linarith)
            rw [one_div]; exact inv_anti₀ (by linarith [Real.rpow_nonneg ht.1.le p]) (by linarith)
  have hint2 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ (2 : ℕ))⁻¹) (Set.Ioi 1) volume := by
    have h := integrableOn_inv_one_add_rpow (by norm_num : (1 : ℝ) < 2)
    refine (h.mono_set fun _ ht ↦ lt_trans zero_lt_one ht).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp
  have hpart2 : (∫ t in Set.Ioi (1 : ℝ), (1 + t ^ (2 : ℕ))⁻¹) ≤
      ∫ t in Set.Ioi (1 : ℝ), (1 + t ^ p)⁻¹ := by
    refine setIntegral_mono_on hint2 (hint.mono_set fun _ h ↦ lt_trans zero_lt_one h)
      measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have hpow : t ^ p ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 hp2
    rw [Real.rpow_two] at hpow
    exact inv_anti₀ (by linarith [Real.rpow_nonneg (le_trans zero_le_one ht1) p]) (by linarith)
  have harctan : ∫ t in Set.Ioi (1 : ℝ), (1 + t ^ (2 : ℕ))⁻¹ = Real.pi / 4 := by
    have hlim : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (1 : ℝ)) (f := Real.arctan) (f' := fun t ↦ (1 + t ^ (2 : ℕ))⁻¹)
      (fun t _ ↦ by simpa only [one_div] using Real.hasDerivAt_arctan t) hint2 hlim
    rw [hftc, Real.arctan_one]; ring
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-- Strict sharpness inequality for the integral constant:
$(p - 1) / p^{p/(p-1)} < I_p^{p/(p-1)}$ for $p \in (1, 2]$. -/
theorem radialGammaMin_lt_integralConst_pow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (p - 1) / p ^ (p / (p - 1)) < (integralConst p) ^ (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1' : 0 < p - 1 := by linarith
  have hI : 1 < integralConst p := one_lt_integralConst_of_le_two hp1 hp2
  have hbase : (p - 1) ^ ((p - 1) / p) / p < 1 := by
    have h1 : (p - 1) ^ ((p - 1) / p) ≤ 1 :=
      Real.rpow_le_one hp1'.le (by linarith) (by positivity)
    rw [div_lt_one hp0]; linarith
  have hlt : (p - 1) ^ ((p - 1) / p) / p < integralConst p := lt_trans hbase hI
  have hpos_lhs : 0 ≤ (p - 1) ^ ((p - 1) / p) / p := by positivity
  have hpow := Real.rpow_lt_rpow hpos_lhs hlt (by positivity : 0 < p / (p - 1))
  have hlhs : ((p - 1) ^ ((p - 1) / p) / p) ^ (p / (p - 1)) =
      (p - 1) / p ^ (p / (p - 1)) := by
    rw [Real.div_rpow (Real.rpow_nonneg hp1'.le _) hp0.le, ← Real.rpow_mul hp1'.le]
    have hmul : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1'.ne']
    rw [hmul, Real.rpow_one]
  rwa [hlhs] at hpow

/-- The generalized ergodic threshold $\mu_i^*(\Omega, f)$ defined as the infimum of
$\mu \in \mathbb{R}$ admitting a continuous viscosity subsolution $\varphi \in C(\overline\Omega)$
to $-\lambda_i(D^2 \varphi) + |D\varphi|^p \le f + \mu$ in $\Omega$. -/
def ergodicThreshold {N : ℕ} (i : Fin N) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContinuousOn φ (closure Ω) ∧
      Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ}

/-- Unfolding equality for `ergodicThreshold`. -/
theorem ergodicThreshold_def {N : ℕ} (i : Fin N) (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    ergodicThreshold i p Ω f =
      sInf {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
        ContinuousOn φ (closure Ω) ∧
          Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x + μ)) φ} := by
  rw [ergodicThreshold]

/-- The boundary blow-up exponent $\gamma(p) = (2 - p) / (p - 1)$ for $p \in (1, 2]$. -/
def blowUpExp (p : ℝ) : ℝ :=
  (2 - p) / (p - 1)

/-- Unfolding equality for `blowUpExp`. -/
theorem blowUpExp_def (p : ℝ) : blowUpExp p = (2 - p) / (p - 1) := by
  rw [blowUpExp]

/-- The algebraic blow-up profile function $h_\gamma(t)$ associated with $p \in (1, 2]$. -/
def blowUpRateFn (p t : ℝ) : ℝ :=
  let γ := blowUpExp p
  if γ > 0 then -γ * (γ + 1) * t + (γ * |t|) ^ p else -t + t ^ 2

/-- Unfolding equality for `blowUpRateFn`. -/
theorem blowUpRateFn_def (p t : ℝ) :
    blowUpRateFn p t =
      let γ := blowUpExp p
      if γ > 0 then -γ * (γ + 1) * t + (γ * |t|) ^ p else -t + t ^ 2 := by
  rw [blowUpRateFn]

/-- The minimizer $t_{\min}(p)$ of $h_\gamma(t)$ on $\mathbb{R}$. -/
def blowUpRateMinArg (p : ℝ) : ℝ :=
  let γ := blowUpExp p
  if γ > 0 then γ⁻¹ * ((γ + 1) / p) ^ (1 / (p - 1)) else 1 / 2

/-- Unfolding equality for `blowUpRateMinArg`. -/
theorem blowUpRateMinArg_def (p : ℝ) :
    blowUpRateMinArg p =
      let γ := blowUpExp p
      if γ > 0 then γ⁻¹ * ((γ + 1) / p) ^ (1 / (p - 1)) else 1 / 2 := by
  rw [blowUpRateMinArg]

/-- The unique blow-up rate constant $C_L > t_{\min}(p)$ solving $h_\gamma(C_L) = L$
for $L \ge 0$. -/
def blowUpRateConst (p L : ℝ) : ℝ :=
  sSup {t : ℝ | blowUpRateMinArg p < t ∧ blowUpRateFn p t ≤ L}

/-- Unfolding equality for `blowUpRateConst`. -/
theorem blowUpRateConst_def (p L : ℝ) :
    blowUpRateConst p L = sSup {t : ℝ | blowUpRateMinArg p < t ∧ blowUpRateFn p t ≤ L} := by
  rw [blowUpRateConst]

end Thresholds

/-! ### Section 4: Invariance, Comparison, and Perron Specializations for `eigOp` -/

section Specializations

variable {N : ℕ}

/-- Translation invariance for viscosity subsolutions of `eigOp`. -/
theorem isSubsolutionOn_eigOp_comp_add {Ω : Set (EuclideanSpace ℝ (Fin N))} (i : Fin N)
    (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (a : EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSubsolutionOn ((· + a) ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (x + a)))
      (fun x ↦ u (x + a)) :=
  (Viscosity.isSubsolutionOn_comp_add (F := eigOp i p γ f) a).mpr hsub

/-- Orthogonal invariance for viscosity subsolutions of `eigOp`. -/
theorem isSubsolutionOn_eigOp_comp_linearIsometryEquiv {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (i : Fin N) (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSubsolutionOn (U ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (U x))) (fun x ↦ u (U x)) := by
  have h := (Viscosity.isSubsolutionOn_comp_linearIsometryEquiv (F := eigOp i p γ f) U).mpr hsub
  refine h.congr (fun x _ r q X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [eigOp_apply, eigVal_def, LinearIsometryEquiv.norm_map]
  have hU :
      ((U.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L X ∘L
        (U.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =
      U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    ext v; rfl
  rw [hU, Viscosity.orderedEig_conj_linearIsometryEquiv]

/-- Orthogonal invariance for viscosity solutions of `eigOp`. -/
theorem isSolutionOn_eigOp_comp_linearIsometryEquiv {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (i : Fin N) (p γ : ℝ) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : Viscosity.IsSolutionOn Ω (eigOp i p γ f) u)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    Viscosity.IsSolutionOn (U ⁻¹' Ω) (eigOp i p γ (fun x ↦ f (U x))) (fun x ↦ u (U x)) := by
  refine ⟨isSubsolutionOn_eigOp_comp_linearIsometryEquiv i p γ hsol.1 U, ?_⟩
  have h := (Viscosity.isSupersolutionOn_comp_linearIsometryEquiv (F := eigOp i p γ f) U).mpr
    hsol.2
  refine h.congr (fun x _ r q X ↦ ?_) (fun _ _ ↦ rfl)
  simp only [eigOp_apply, eigVal_def, LinearIsometryEquiv.norm_map]
  have hU :
      ((U.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L X ∘L
        (U.symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) =
      U.toLinearIsometry.toContinuousLinearMap ∘L X ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
    ext v; rfl
  rw [hU, Viscosity.orderedEig_conj_linearIsometryEquiv]

/-- Comparison principle for proper `eigOp` ($\gamma > 0$) between USC subsolutions and
LSC supersolutions on a bounded open domain $\Omega \subseteq \mathbb{R}^N$. -/
theorem comparison_eigOp_proper {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {f u v : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u)
    (hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  Viscosity.comparison_of_proper_elliptic hΩ_open hΩ_bdd
    (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
    (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
    hγ hf hu_usc hv_lsc hu_sub hv_sup hbdry

/-- Strict comparison principle for `eigOp` ($\gamma = 0$) between a strict USC subsolution
and an LSC supersolution on a bounded open domain $\Omega \subseteq \mathbb{R}^N$. -/
theorem comparison_eigOp_strict {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    {f u v : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hu_usc : UpperSemicontinuousOn u (closure Ω)) (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 (fun x ↦ f x - η)) u)
    (hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p 0 f) v)
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  have hu' : Viscosity.IsSubsolutionOn Ω
      (fun x _ q X ↦ (-eigVal i X + ‖q‖ ^ p) - f x + η) u :=
    hu_sub.congr (fun x _ r q X ↦ by simp [eigOp_apply]; ring) (fun _ _ ↦ rfl)
  have hv' : Viscosity.IsSupersolutionOn Ω
      (fun x _ q X ↦ (-eigVal i X + ‖q‖ ^ p) - f x) v :=
    hv_sup.congr (fun x _ r q X ↦ by simp [eigOp_apply]) (fun _ _ ↦ rfl)
  exact Viscosity.comparison_of_strict_subsolution hΩ_open hΩ_bdd
    (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
    (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
    hf hη hu_usc hv_lsc hu' hv' hbdry

/-- Perron existence and uniqueness for the Dirichlet problem for `eigOp` ($\gamma > 0$) given
continuous sub- and supersolution barriers vanishing on $\partial\Omega$. -/
theorem existsUnique_dirichlet_eigOp_of_barriers {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {f uLow uHigh : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f Ω)
    (hLow_cont : ContinuousOn uLow (closure Ω)) (hHigh_cont : ContinuousOn uHigh (closure Ω))
    (hle : ∀ x ∈ closure Ω, uLow x ≤ uHigh x)
    (hLow_sub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) uLow)
    (hHigh_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) uHigh)
    (hLow_bdry : ∀ x ∈ frontier Ω, uLow x = 0) (hHigh_bdry : ∀ x ∈ frontier Ω, uHigh x = 0) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDirichletSolution Ω i p γ f u ∧
      (∀ x ∈ closure Ω, uLow x ≤ u x ∧ u x ≤ uHigh x) ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsDirichletSolution Ω i p γ f v → ∀ x ∈ closure Ω, v x = u x := by
  obtain ⟨u, hu_cont, hu_sol, hu_bdry, hu_sand, hu_uniq⟩ :=
    Viscosity.existsUnique_dirichlet_solution_of_proper hΩ_open hΩ_bdd
      (G := fun q X ↦ -eigVal i X + ‖q‖ ^ p)
      (continuous_eigPrincipal i hp) (isDegenerateElliptic_eigPrincipal i p)
      hγ (g := fun _ ↦ 0) hf hLow_cont hHigh_cont hle hLow_bdry hHigh_bdry hLow_sub hHigh_sup
  exact ⟨u, ⟨hu_cont, hu_sol, hu_bdry⟩, hu_sand, fun v hv ↦ hu_uniq v hv.1 hv.2.1 hv.2.2⟩

end Specializations

section RadialMinorant

private lemma hasDerivAt_hermiteClamp {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    let q : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 2 * t ^ 3
    let q' : ℝ → ℝ := fun t ↦ 6 * t * (1 - t)
    let cl : ℝ → ℝ := fun s ↦ max 0 (min 1 ((s - δ / 2) / (δ / 2)))
    HasDerivAt (fun s ↦ q (cl s)) ((2 / δ) * q' (cl r)) r := by
  intro q q' cl
  have hcl_01 : ∀ s, 0 ≤ cl s ∧ cl s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hq_d : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
    refine h1.congr_deriv ?_; dsimp [q']; ring
  by_cases hlt1 : r < δ / 2
  · have hev : (fun s ↦ q (cl s)) =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlt1] with s hs
      have hle : (s - δ / 2) / (δ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iio.mp hs]) (by positivity)
      have hmin : min 1 ((s - δ / 2) / (δ / 2)) ≤ 0 := min_le_of_right_le hle
      simp [cl, max_eq_left hmin, q]
    have hcl_r : cl r = 0 := by
      have hle : (r - δ / 2) / (δ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      simp [cl, max_eq_left (min_le_of_right_le hle)]
    rw [hcl_r]; simpa [q'] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt2 : δ < r
    · have hev : (fun s ↦ q (cl s)) =ᶠ[𝓝 r] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hgt2] with s hs
        have hge : 1 ≤ (s - δ / 2) / (δ / 2) :=
          (one_le_div (by positivity)).mpr (by linarith [mem_Ioi.mp hs])
        have hmin : min 1 ((s - δ / 2) / (δ / 2)) = 1 := min_eq_left hge
        simp [cl, hmin, q]; norm_num
      have hcl_r : cl r = 1 := by
        have hge : 1 ≤ (r - δ / 2) / (δ / 2) := (one_le_div (by positivity)).mpr (by linarith)
        simp [cl, min_eq_left hge]
      rw [hcl_r]; simpa [q'] using (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
    · push Not at hlt1 hgt2
      rcases eq_or_lt_of_le hlt1 with hr_eq1 | hgt1
      · rw [← hr_eq1]
        have hcl_r : cl (δ / 2) = 0 := by simp [cl]
        rw [hcl_r]; simp only [q', zero_mul, mul_zero]
        rw [hasDerivAt_iff_isLittleO]
        refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
        have hmin_r : 0 < ε * δ ^ 2 / 12 := by positivity
        filter_upwards [Metric.ball_mem_nhds (δ / 2) hmin_r] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h0 : q (cl (δ / 2)) = 0 := by rw [hcl_r]; simp [q]
        rw [h0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
        have hq_bd : |q (cl s)| ≤ 3 * (cl s) ^ 2 := by
          obtain ⟨hc0, hc1⟩ := hcl_01 s
          have h1 : 0 ≤ q (cl s) := by
            dsimp [q]; nlinarith [sq_nonneg (cl s)]
          have h2 : q (cl s) ≤ 3 * (cl s) ^ 2 := by
            dsimp [q]; nlinarith [pow_nonneg hc0 3]
          rw [abs_of_nonneg h1]; exact h2
        have hcl_le : cl s ≤ 2 / δ * |s - δ / 2| := by
          by_cases hle : (s - δ / 2) / (δ / 2) ≤ 0
          · rw [show cl s = 0 from max_eq_left (min_le_of_right_le hle)]; positivity
          · push Not at hle
            have hcs : cl s ≤ (s - δ / 2) / (δ / 2) := max_le hle.le (min_le_right _ _)
            calc cl s ≤ (s - δ / 2) / (δ / 2) := hcs
              _ = 2 / δ * (s - δ / 2) := by field_simp [hδ.ne']
              _ ≤ 2 / δ * |s - δ / 2| := by gcongr; exact le_abs_self _
        calc |q (cl s)| ≤ 3 * (cl s) ^ 2 := hq_bd
          _ ≤ 3 * (2 / δ * |s - δ / 2|) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hcl_01 s).1 hcl_le 2) (by norm_num)
          _ = (12 / δ ^ 2 * |s - δ / 2|) * |s - δ / 2| := by ring
          _ ≤ ε * |s - δ / 2| := by
              gcongr
              have : 12 / δ ^ 2 * |s - δ / 2| < ε := by
                rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < 12 / δ ^ 2)]
                simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hs
              exact this.le
      · rcases eq_or_lt_of_le hgt2 with hr_eq2 | hlt2
        · rw [hr_eq2]
          have hcl_r : cl δ = 1 := by
            have hge : 1 ≤ (δ - δ / 2) / (δ / 2) := by
              rw [one_le_div (by positivity)]; linarith
            simp [cl, min_eq_left hge]
          rw [hcl_r]; simp only [q', sub_self, mul_zero]
          rw [hasDerivAt_iff_isLittleO]
          refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
          have hmin_r : 0 < ε * δ ^ 2 / 12 := by positivity
          filter_upwards [Metric.ball_mem_nhds δ hmin_r] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have h1 : q (cl δ) = 1 := by rw [hcl_r]; simp [q]; norm_num
          rw [h1, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
          have hq_bd : |q (cl s) - 1| ≤ 3 * (1 - cl s) ^ 2 := by
            obtain ⟨hc0, hc1⟩ := hcl_01 s
            have h_eq : 1 - q (cl s) = (1 - cl s) ^ 2 * (1 + 2 * cl s) := by dsimp [q]; ring
            have hle1 : q (cl s) ≤ 1 := by
              linarith [mul_nonneg (sq_nonneg (1 - cl s)) (by linarith : 0 ≤ 1 + 2 * cl s)]
            rw [abs_sub_comm, abs_of_nonneg (by linarith), h_eq]
            nlinarith [sq_nonneg (1 - cl s)]
          have h1m_le : 1 - cl s ≤ 2 / δ * |s - δ| := by
            by_cases hge : 1 ≤ (s - δ / 2) / (δ / 2)
            · rw [show cl s = 1 by simp [cl, min_eq_left hge], sub_self]; positivity
            · push Not at hge
              have hcl_ge : max 0 ((s - δ / 2) / (δ / 2)) ≤ cl s :=
                max_le_max_left 0 (le_min hge.le le_rfl)
              have hcl_ge2 : (s - δ / 2) / (δ / 2) ≤ cl s := (le_max_right _ _).trans hcl_ge
              have hsub : 1 - cl s ≤ (δ - s) / (δ / 2) := by
                have heq : 1 - (s - δ / 2) / (δ / 2) = (δ - s) / (δ / 2) := by
                  field_simp [hδ.ne']; ring
                linarith
              calc 1 - cl s ≤ (δ - s) / (δ / 2) := hsub
                _ = 2 / δ * (δ - s) := by field_simp [hδ.ne']
                _ ≤ 2 / δ * |s - δ| := by gcongr; rw [abs_sub_comm]; exact le_abs_self _
          calc |q (cl s) - 1| ≤ 3 * (1 - cl s) ^ 2 := hq_bd
            _ ≤ 3 * (2 / δ * |s - δ|) ^ 2 := by gcongr; linarith [(hcl_01 s).2]
            _ = (12 / δ ^ 2 * |s - δ|) * |s - δ| := by ring
            _ ≤ ε * |s - δ| := by
                gcongr
                have : 12 / δ ^ 2 * |s - δ| < ε := by
                  rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < 12 / δ ^ 2)]
                  simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hs
                exact this.le
        · have hev : (fun s ↦ q (cl s)) =ᶠ[𝓝 r] fun s ↦ q ((s - δ / 2) / (δ / 2)) := by
            filter_upwards [Ioo_mem_nhds hgt1 hlt2] with s hs
            have h0 : 0 ≤ (s - δ / 2) / (δ / 2) := div_nonneg (by linarith [hs.1]) (by positivity)
            have h1 : (s - δ / 2) / (δ / 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith [hs.2])
            simp [cl, min_eq_right h1, max_eq_right h0]
          have hlin : HasDerivAt (fun s ↦ (s - δ / 2) / (δ / 2)) (2 / δ) r := by
            have := ((hasDerivAt_id' r).sub_const (δ / 2)).div_const (δ / 2)
            refine this.congr_deriv ?_; field_simp [hδ.ne']
          have hchain := (hq_d ((r - δ / 2) / (δ / 2))).comp r hlin
          have hclr : cl r = (r - δ / 2) / (δ / 2) := by
            have h0 : 0 ≤ (r - δ / 2) / (δ / 2) := div_nonneg (by linarith) (by positivity)
            have h1 : (r - δ / 2) / (δ / 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            simp [cl, min_eq_right h1, max_eq_right h0]
          rw [hclr]
          exact (hchain.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_posPart_sq_inv {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 (1 - s / t)) ^ 2)
      ((-2 / t) * max 0 (1 - r / t)) r := by
  by_cases hlt : r < t
  · have hev : (fun s ↦ (max 0 (1 - s / t)) ^ 2) =ᶠ[𝓝 r] fun s ↦ (1 - s / t) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have h0 : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hs.le)
      rw [max_eq_right h0]
    have h0r : 0 ≤ 1 - r / t := sub_nonneg.mpr ((div_le_one ht).mpr hlt.le)
    rw [max_eq_right h0r]
    have hd : HasDerivAt (fun s ↦ (1 - s / t) ^ 2)
        (2 * (1 - r / t) ^ 1 * (-(1 / t))) r := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / t) (-(1 / t)) r := by
        have h1 := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).div_const t)
        exact h1.congr_deriv (by ring)
      have hcomp := (hasDerivAt_pow 2 (1 - r / t)).comp r hlin
      exact hcomp.congr_deriv (by simp)
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · push Not at hlt
    rcases eq_or_lt_of_le hlt with hr_eq | hgt
    · rw [← hr_eq, div_self ht.ne', sub_self, max_self, mul_zero]
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
      filter_upwards [Metric.ball_mem_nhds t (mul_pos hε (sq_pos_of_pos ht))] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [div_self ht.ne', sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0),
        sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      have hle : max 0 (1 - s / t) ≤ |s - t| / t := by
        rw [max_le_iff]; refine ⟨by positivity, ?_⟩
        rw [show 1 - s / t = (t - s) / t by field_simp [ht.ne']]
        gcongr; rw [abs_sub_comm]; exact le_abs_self _
      have hsq : |max 0 (1 - s / t) ^ 2| ≤ (|s - t| / t) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_left _ _) hle 2
      calc |max 0 (1 - s / t) ^ 2| ≤ (|s - t| / t) ^ 2 := hsq
        _ = (|s - t| / t ^ 2) * |s - t| := by ring
        _ ≤ ε * |s - t| := by
            gcongr; rw [div_le_iff₀ (sq_pos_of_pos ht)]; exact hs.le
    · have hev : (fun s ↦ (max 0 (1 - s / t)) ^ 2) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        have h0 : 1 - s / t ≤ 0 := sub_nonpos.mpr ((one_le_div ht).mpr hs.le)
        rw [max_eq_left h0]; simp
      have h0r : 1 - r / t ≤ 0 := sub_nonpos.mpr ((one_le_div ht).mpr hlt)
      rw [max_eq_left h0r, mul_zero]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- Every continuous function $f \in C([0, R])$ satisfying
$-\frac{p - 1}{(p r)^{p/(p-1)}} < f(r)$ on $(0, R)$ admits a $C^1([0, R])$ minorant $g \le f$
satisfying the same strict lower bound on $(0, R)$. -/
theorem radialGammaMin_exists_contDiff1_minorant {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 R))
    (hmin : ∀ r ∈ Ioo 0 R, radialGammaMin p r < f r) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 R) ∧
      (∀ r ∈ Ioo 0 R, radialGammaMin p r < g r) ∧
      (∀ r ∈ Icc 0 R, g r ≤ f r) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hcont_gam : ∀ r > 0, ContinuousAt (radialGammaMin p) r := fun r hr ↦ by
    rw [show radialGammaMin p = fun t ↦ -(p - 1) / (p * t) ^ (p / (p - 1)) from
      funext fun t ↦ radialGammaMin_def p t]
    exact continuousAt_const.div ((continuousAt_const.mul continuousAt_id).rpow_const
      (Or.inl (mul_pos hp0 hr).ne')) (Real.rpow_pos_of_pos (mul_pos hp0 hr) _).ne'
  obtain ⟨r_m, _, hr_m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR.le) hf
  set m : ℝ := f r_m
  set c₀ : ℝ := m - 1
  set B : ℝ := |m| + 2
  set δ : ℝ := min (R / 2) (((p - 1) / B) ^ ((p - 1) / p) / p)
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (by positivity)
  have hδ_le_half : δ ≤ R / 2 := min_le_left _ _
  have hδ_lt_R : δ < R := lt_of_le_of_lt hδ_le_half (half_lt_self hR)
  have hc₀_le : ∀ r ∈ Icc 0 R, c₀ ≤ f r - 1 := fun r hr ↦ by
    have hm_le : m ≤ f r := hr_m hr
    dsimp [c₀]; linarith
  have hgam_lt_c₀ : ∀ r ∈ Ioc 0 δ, radialGammaMin p r < c₀ := fun r hr ↦ by
    have hr_lt : r ≤ ((p - 1) / B) ^ ((p - 1) / p) / p := hr.2.trans (min_le_right _ _)
    have h1 : p * r ≤ ((p - 1) / B) ^ ((p - 1) / p) := by
      calc p * r ≤ p * (((p - 1) / B) ^ ((p - 1) / p) / p) := mul_le_mul_of_nonneg_left hr_lt hp0.le
        _ = ((p - 1) / B) ^ ((p - 1) / p) := mul_div_cancel₀ _ hp0.ne'
    have hpr_le : (p * r) ^ (p / (p - 1)) ≤ (p - 1) / B :=
      (Real.rpow_le_rpow (mul_pos hp0 hr.1).le h1 (div_pos hp0 hp1).le).trans_eq (by
        rw [← Real.rpow_mul (by positivity),
          show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one])
    have hgam_le : radialGammaMin p r ≤ -B := by
      rw [radialGammaMin_def, neg_div, neg_le_neg_iff]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos hp0 hr.1) _),
        ← le_div_iff₀' (by positivity : 0 < B)]
      exact hpr_le
    have : -B < c₀ := by dsimp [B, c₀]; linarith [neg_abs_le m]
    exact hgam_le.trans_lt this
  let q : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 2 * t ^ 3
  let q' : ℝ → ℝ := fun t ↦ 6 * t * (1 - t)
  let cl : ℝ → ℝ := fun s ↦ max 0 (min 1 ((s - δ / 2) / (δ / 2)))
  let χ : ℝ → ℝ := fun s ↦ q (cl s)
  let χ' : ℝ → ℝ := fun s ↦ (2 / δ) * q' (cl s)
  have hχ_01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 := fun s ↦ by
    have hc0 : 0 ≤ cl s := le_max_left _ _
    have hc1 : cl s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    refine ⟨by dsimp [χ, q]; nlinarith [sq_nonneg (cl s)], ?_⟩
    have : 1 - q (cl s) = (1 - cl s) ^ 2 * (1 + 2 * cl s) := by dsimp [q]; ring
    nlinarith [mul_nonneg (sq_nonneg (1 - cl s)) (by linarith : 0 ≤ 1 + 2 * cl s)]
  have hχ_zero : ∀ s ≤ δ / 2, χ s = 0 := fun s hs ↦ by
    have hcl0 : cl s = 0 := max_eq_left (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    simp [χ, hcl0, q]
  have hχ_one : ∀ s, δ ≤ s → χ s = 1 := fun s hs ↦ by
    have hcl1 : cl s = 1 := by
      have : 1 ≤ (s - δ / 2) / (δ / 2) := (one_le_div (by positivity)).mpr (by linarith)
      simp [cl, min_eq_left this]
    simp [χ, hcl1, q]; norm_num
  have hχ_cd : ContDiff ℝ 1 χ := by
    have hcl_cont : Continuous cl :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
    have hχ'_cont : Continuous χ' :=
      continuous_const.mul ((continuous_const.mul hcl_cont).mul (continuous_const.sub hcl_cont))
    have h_univ : UniqueDiffOn ℝ (univ : Set ℝ) := isOpen_univ.uniqueDiffOn
    rw [← contDiffOn_univ]
    exact (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) h_univ).mpr
      ⟨fun s _ ↦ (hasDerivAt_hermiteClamp hδ_pos s).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr (hχ'_cont.continuousOn.congr fun s _ ↦
          (hasDerivAt_hermiteClamp hδ_pos s).hasDerivWithinAt.derivWithin
            (h_univ s (mem_univ s)))⟩
  let g₀ : ℝ → ℝ := fun r ↦ (1 - χ r) * c₀ + χ r * (if r ≤ δ / 3 then c₀ else radialGammaMin p r)
  have hgam_cd : ContDiffOn ℝ 1 (radialGammaMin p) (Ioi 0) := by
    let g' : ℝ → ℝ := fun r ↦
      -(-(p - 1) * ((p / (p - 1)) * (p * r) ^ (p / (p - 1) - 1) * p)) /
        ((p * r) ^ (p / (p - 1))) ^ 2
    have hgd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (radialGammaMin p) (g' r) r := fun r hr ↦ by
      have hpow_d : HasDerivAt (fun t : ℝ ↦ (p * t) ^ (p / (p - 1)))
          ((p / (p - 1)) * (p * r) ^ (p / (p - 1) - 1) * p) r := by
        have hlin : HasDerivAt (fun t : ℝ ↦ p * t) p r := by
          simpa using (hasDerivAt_id' r).const_mul p
        have h1 := (Real.hasDerivAt_rpow_const (x := p * r) (p := p / (p - 1))
          (Or.inl (mul_pos hp0 hr).ne')).comp r hlin
        exact h1.congr_deriv (by ring)
      have heq : radialGammaMin p = fun t ↦ -(p - 1) / (p * t) ^ (p / (p - 1)) :=
        funext fun t ↦ radialGammaMin_def p t
      rw [heq]
      have hdiv := (hasDerivAt_const r (-(p - 1))).div hpow_d
        (Real.rpow_pos_of_pos (mul_pos hp0 hr) _).ne'
      exact hdiv.congr_deriv (by dsimp [g']; ring)
    have hg'_cont : ContinuousOn g' (Ioi 0) := fun r hr ↦ by
      have hden_pos : (0 : ℝ) < ((p * r) ^ (p / (p - 1))) ^ 2 :=
        sq_pos_of_pos (Real.rpow_pos_of_pos (mul_pos hp0 hr) _)
      refine ContinuousAt.continuousWithinAt ?_
      refine ((continuousAt_const.neg.mul
        ((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).rpow_const
          (Or.inl (mul_pos hp0 hr).ne'))).mul continuousAt_const)).neg).div
        (((continuousAt_const.mul continuousAt_id).rpow_const
          (Or.inl (mul_pos hp0 hr).ne')).pow 2) hden_pos.ne'
    exact (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun r hr ↦ (hgd r hr).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hg'_cont.congr fun r hr ↦
          (hgd r hr).hasDerivWithinAt.derivWithin (isOpen_Ioi.uniqueDiffOn r hr))⟩
  have hg₀_cd : ContDiffOn ℝ 1 g₀ (Icc 0 R) := fun r _ ↦ by
    by_cases hr_lt : r < δ / 2
    · have hev : g₀ =ᶠ[𝓝 r] fun _ ↦ c₀ := by
        filter_upwards [Iio_mem_nhds hr_lt] with s hs
        simp [g₀, hχ_zero s hs.le]
      exact ((contDiffAt_const (c := c₀)).congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hr_lt
      have hr_gt : δ / 3 < r := by linarith
      have hev : g₀ =ᶠ[𝓝 r] fun s ↦ (1 - χ s) * c₀ + χ s * radialGammaMin p s := by
        filter_upwards [Ioi_mem_nhds hr_gt] with s hs
        have hnot : ¬ s ≤ δ / 3 := not_le.mpr hs
        simp [g₀, hnot]
      have hgam_at : ContDiffAt ℝ 1 (radialGammaMin p) r :=
        hgam_cd.contDiffAt (Ioi_mem_nhds (by linarith : 0 < r))
      have hsm : ContDiffAt ℝ 1 (fun s ↦ (1 - χ s) * c₀ + χ s * radialGammaMin p s) r :=
        (((contDiffAt_const.sub hχ_cd.contDiffAt).mul contDiffAt_const).add
          (hχ_cd.contDiffAt.mul hgam_at))
      exact (hsm.congr_of_eventuallyEq hev).contDiffWithinAt
  let φ : ℝ → ℝ := fun r ↦ f r - g₀ r
  have hφ_cont : ContinuousOn φ (Icc 0 R) := hf.sub hg₀_cd.continuousOn
  have hφ_pos : ∀ r ∈ Ico 0 R, 0 < φ r := fun r hr ↦ by
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : g₀ 0 = c₀ := by simp [g₀, hχ_zero 0 (by positivity)]
      dsimp [φ]; rw [h0]; linarith [hc₀_le 0 (left_mem_Icc.mpr hR.le)]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      by_cases hrδ : r ≤ δ
      · have hval_le : (if r ≤ δ / 3 then c₀ else radialGammaMin p r) ≤ c₀ := by
          split_ifs
          · exact le_rfl
          · exact (hgam_lt_c₀ r ⟨hr_pos, hrδ⟩).le
        obtain ⟨hc0, hc1⟩ := hχ_01 r
        have hg₀_le : g₀ r ≤ c₀ := by dsimp [g₀]; nlinarith
        dsimp [φ]; linarith [hc₀_le r (Ico_subset_Icc_self hr)]
      · push Not at hrδ
        have hg₀_eq : g₀ r = radialGammaMin p r := by
          have hnot : ¬ r ≤ δ / 3 := not_le.mpr (by linarith)
          simp [g₀, hχ_one r hrδ.le, hnot]
        dsimp [φ]; rw [hg₀_eq]; exact sub_pos.mpr (hmin r ⟨hr_pos, hr.2⟩)
  have hφ_nn : 0 ≤ φ R := by
    have hg₀_R : g₀ R = radialGammaMin p R := by
      have hnot : ¬ R ≤ δ / 3 := not_le.mpr (by linarith)
      simp [g₀, hχ_one R hδ_lt_R.le, hnot]
    have hne : (𝓝[Ioo (0 : ℝ) R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hR.ne]; exact right_mem_Icc.mpr hR.le)
    have hge := ge_of_tendsto (((hf R (right_mem_Icc.mpr hR.le)).mono Ioo_subset_Icc_self).sub
      (hcont_gam R hR).continuousWithinAt)
      (eventually_nhdsWithin_of_forall fun r hr ↦ sub_nonneg.mpr (hmin r hr).le)
    simp only [Pi.sub_apply] at hge
    dsimp [φ]; rw [hg₀_R]; exact hge
  let t : ℕ → ℝ := fun n ↦ R * (1 - 1 / (n + 2 : ℝ))
  have ht_ge_half : ∀ n, R / 2 ≤ t n := fun n ↦ by
    have hn : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ n + 2)
    dsimp [t]; nlinarith
  have ht_pos : ∀ n, 0 < t n := fun n ↦ lt_of_lt_of_le (half_pos hR) (ht_ge_half n)
  have ht_lt : ∀ n, t n < R := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    dsimp [t]; nlinarith
  let u : ℕ → ℝ → ℝ := fun n r ↦ (max 0 (1 - r / t (n + 1))) ^ 2
  let u' : ℕ → ℝ → ℝ := fun n r ↦ (-2 / t (n + 1)) * max 0 (1 - r / t (n + 1))
  have hu_nn : ∀ n r, 0 ≤ u n r := fun n r ↦ sq_nonneg _
  have hu_le1 : ∀ n, ∀ r ≥ 0, u n r ≤ 1 := fun n r hr ↦ by
    have h1 : 1 - r / t (n + 1) ≤ 1 := sub_le_self _ (div_nonneg hr (ht_pos (n + 1)).le)
    have h2 : max 0 (1 - r / t (n + 1)) ≤ 1 := max_le zero_le_one h1
    dsimp [u]; nlinarith [le_max_left 0 (1 - r / t (n + 1))]
  have hu'_lip : ∀ n r s, |u' n s - u' n r| ≤ (8 / R ^ 2) * |s - r| := fun n r s ↦ by
    have ht1 := ht_pos (n + 1)
    have ht_half := ht_ge_half (n + 1)
    have hmax_lip : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
        exact le_trans (by linarith) (le_abs_self (a - b))
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self (b - a))
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    have hdiv_eq : (-2 / t (n + 1)) * max 0 (1 - s / t (n + 1)) -
        (-2 / t (n + 1)) * max 0 (1 - r / t (n + 1)) =
        (-2 / t (n + 1)) * (max 0 (1 - s / t (n + 1)) - max 0 (1 - r / t (n + 1))) := by ring
    dsimp [u']
    rw [hdiv_eq, abs_mul, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) ht1), neg_div, neg_neg]
    have hsub_eq : (1 - s / t (n + 1)) - (1 - r / t (n + 1)) = (r - s) / t (n + 1) := by
      field_simp [ht1.ne']; ring
    have h1 : |max 0 (1 - s / t (n + 1)) - max 0 (1 - r / t (n + 1))| ≤
        |s - r| / t (n + 1) := by
      calc |max 0 (1 - s / t (n + 1)) - max 0 (1 - r / t (n + 1))|
          ≤ |(1 - s / t (n + 1)) - (1 - r / t (n + 1))| := hmax_lip _ _
        _ = |s - r| / t (n + 1) := by
            rw [hsub_eq, abs_div, abs_of_pos ht1, abs_sub_comm]
    have h2 : 2 / t (n + 1) ^ 2 ≤ 8 / R ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos ht1) (sq_pos_of_pos hR)]
      nlinarith
    calc (2 / t (n + 1)) * |max 0 (1 - s / t (n + 1)) - max 0 (1 - r / t (n + 1))|
        ≤ (2 / t (n + 1)) * (|s - r| / t (n + 1)) := by gcongr
      _ = (2 / t (n + 1) ^ 2) * |s - r| := by ring_nf
      _ ≤ (8 / R ^ 2) * |s - r| := by gcongr
  have hu_taylor : ∀ n r s, |u n s - u n r - u' n r * (s - r)| ≤ (8 / R ^ 2) * |s - r| ^ 2 := by
    intro n r s
    let ψ : ℝ → ℝ := fun ξ ↦ u n ξ - u' n r * ξ
    have hψ_d : ∀ ξ : ℝ, HasDerivAt ψ (u' n ξ - u' n r) ξ := fun ξ ↦
      (hasDerivAt_posPart_sq_inv (ht_pos (n + 1)) ξ).sub
        (by simpa using (hasDerivAt_id' ξ).const_mul (u' n r))
    have hψ_lip : ∀ ξ ∈ segment ℝ r s, ‖u' n ξ - u' n r‖ ≤ (8 / R ^ 2) * |s - r| := fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]
      have hseg : |ξ - r| ≤ |s - r| := by
        rw [segment_eq_image] at hξ
        rcases hξ with ⟨θ, hθ, rfl⟩
        have heq : ((1 - θ) • r + θ • s) - r = θ * (s - r) := by simp [smul_eq_mul]; ring
        rw [heq, abs_mul, abs_of_nonneg hθ.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
      exact (hu'_lip n r ξ).trans (by gcongr)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun ξ ↦ u' n ξ - u' n r)
      (fun ξ _ ↦ (hψ_d ξ).hasDerivWithinAt) hψ_lip (convex_segment r s)
      (left_mem_segment ℝ r s) (right_mem_segment ℝ r s)
    have hψ_eq : ψ s - ψ r = u n s - u n r - u' n r * (s - r) := by dsimp [ψ]; ring
    rw [Real.norm_eq_abs, hψ_eq, Real.norm_eq_abs] at hmvt
    linarith [show (8 / R ^ 2) * |s - r| * |s - r| = (8 / R ^ 2) * |s - r| ^ 2 by ring]
  let c : ℕ → ℝ := fun n ↦ (1 / 2) ^ (n + 1) * min 1 (sInf (φ '' Icc 0 (t (n + 1))))
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    have hsub : Icc 0 (t (n + 1)) ⊆ Icc 0 R := Icc_subset_Icc_right (ht_lt (n + 1)).le
    have hne : (Icc 0 (t (n + 1))).Nonempty := nonempty_Icc.mpr (ht_pos (n + 1)).le
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn hne (hφ_cont.mono hsub)
    have hsInf : sInf (φ '' Icc 0 (t (n + 1))) = φ r₀ := le_antisymm
      (csInf_le ⟨φ r₀, by rintro _ ⟨y, hy, rfl⟩; exact hr₀_min hy⟩ (mem_image_of_mem _ hr₀_mem))
      (le_csInf (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hr₀_min hy))
    have hφ_r₀ : 0 < φ r₀ := hφ_pos r₀ ⟨hr₀_mem.1, hr₀_mem.2.trans_lt (ht_lt (n + 1))⟩
    dsimp [c]; rw [hsInf]; positivity
  have hc_le : ∀ n, c n ≤ (1 / 2) ^ (n + 1) := fun n ↦ by
    dsimp [c]; exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n ↦ by ring
  have hgeom_tsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; ring
    rw [heq, tsum_mul_left, tsum_geometric_two]; norm_num
  have hc_sum : Summable c :=
    Summable.of_nonneg_of_le (fun n ↦ (hc_pos n).le) hc_le hgeom_sum
  have hc_tsum_le : ∑' n : ℕ, c n ≤ 1 :=
    (hc_sum.tsum_le_tsum hc_le hgeom_sum).trans_eq hgeom_tsum
  have hc_le_φ : ∀ n, ∀ r ∈ Icc 0 R, c n * u n r ≤ (1 / 2) ^ (n + 1) * φ r := fun n r hr ↦ by
    by_cases hrt : r ≤ t (n + 1)
    · have hu1 := hu_le1 n r hr.1
      have hmin_le : min 1 (sInf (φ '' Icc 0 (t (n + 1)))) ≤ φ r := by
        refine (min_le_right _ _).trans (csInf_le ?_ (mem_image_of_mem _ ⟨hr.1, hrt⟩))
        exact (isCompact_Icc.image_of_continuousOn
          (hφ_cont.mono (Icc_subset_Icc_right (ht_lt (n + 1)).le))).bddBelow
      have hφ_nn' : 0 ≤ φ r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact hφ_nn
        · exact (hφ_pos r ⟨hr.1, hlt⟩).le
      calc c n * u n r ≤ c n * 1 := by gcongr; exact (hc_pos n).le
        _ = (1 / 2) ^ (n + 1) * min 1 (sInf (φ '' Icc 0 (t (n + 1)))) := by rw [mul_one]
        _ ≤ (1 / 2) ^ (n + 1) * φ r := by gcongr
    · push Not at hrt
      have h0 : 1 - r / t (n + 1) ≤ 0 := sub_nonpos.mpr ((one_le_div (ht_pos (n + 1))).mpr hrt.le)
      have hu0 : u n r = 0 := by simp [u, max_eq_left h0]
      rw [hu0, mul_zero]
      have hφ_nn' : 0 ≤ φ r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact hφ_nn
        · exact (hφ_pos r ⟨hr.1, hlt⟩).le
      positivity
  let η : ℝ → ℝ := fun r ↦ ∑' n : ℕ, c n * u n r
  let η' : ℝ → ℝ := fun r ↦ ∑' n : ℕ, c n * u' n r
  have hη_sum : ∀ r ∈ Icc 0 R, Summable (fun n ↦ c n * u n r) := fun r hr ↦
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hc_pos n).le (hu_nn n r))
      (fun n ↦ mul_le_of_le_one_right (hc_pos n).le (hu_le1 n r hr.1)) hc_sum
  have hη'_sum : ∀ r ∈ Icc 0 R, Summable (fun n ↦ c n * u' n r) := fun r hr ↦ by
    refine Summable.of_norm_bounded (g := fun n ↦ c n * (4 / R)) (hc_sum.mul_right (4 / R)) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc_pos n)]
    have ht1 := ht_pos (n + 1); have ht_half := ht_ge_half (n + 1)
    have hm1 : max 0 (1 - r / t (n + 1)) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (div_nonneg hr.1 ht1.le))
    have h2t : 2 / t (n + 1) ≤ 4 / R := by rw [div_le_div_iff₀ ht1 hR]; linarith
    dsimp [u']
    rw [abs_mul, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) ht1), neg_div, neg_neg,
      abs_of_nonneg (le_max_left _ _)]
    calc c n * (2 / t (n + 1) * max 0 (1 - r / t (n + 1)))
        ≤ c n * (4 / R * 1) := by gcongr; exact (hc_pos n).le
      _ = c n * (4 / R) := by ring
  have hη_taylor : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R,
      |η s - η r - η' r * (s - r)| ≤ (8 / R ^ 2) * |s - r| ^ 2 := fun r hr s hs ↦ by
    have hsum_diff : Summable (fun n ↦ c n * (u n s - u n r - u' n r * (s - r))) := by
      refine ((hη_sum s hs).sub (hη_sum r hr)).sub ((hη'_sum r hr).mul_right (s - r)) |>.congr ?_
      intro n; ring
    have heq : η s - η r - η' r * (s - r) =
        ∑' n : ℕ, c n * (u n s - u n r - u' n r * (s - r)) := by
      dsimp [η, η']
      rw [← tsum_mul_right, ← (hη_sum s hs).tsum_sub (hη_sum r hr),
        ← ((hη_sum s hs).sub (hη_sum r hr)).tsum_sub ((hη'_sum r hr).mul_right (s - r))]
      congr 1 with n; ring
    have hbd_sum : Summable (fun n ↦ c n * ((8 / R ^ 2) * |s - r| ^ 2)) :=
      hc_sum.mul_right _
    have hle_term : ∀ n, |c n * (u n s - u n r - u' n r * (s - r))| ≤
        c n * ((8 / R ^ 2) * |s - r| ^ 2) := fun n ↦ by
      rw [abs_mul, abs_of_pos (hc_pos n)]
      exact mul_le_mul_of_nonneg_left (hu_taylor n r s) (hc_pos n).le
    rw [heq, abs_le]
    constructor
    · have hneg : -∑' n, c n * ((8 / R ^ 2) * |s - r| ^ 2) ≤
          ∑' n, c n * (u n s - u n r - u' n r * (s - r)) := by
        rw [← tsum_neg]
        exact hbd_sum.neg.tsum_le_tsum (fun n ↦ by linarith [(abs_le.mp (hle_term n)).1]) hsum_diff
      have htsum_eq : ∑' n : ℕ, c n * ((8 / R ^ 2) * |s - r| ^ 2) ≤ (8 / R ^ 2) * |s - r| ^ 2 := by
        rw [tsum_mul_right]
        exact mul_le_of_le_one_left (by positivity) hc_tsum_le
      linarith
    · have hpos : ∑' n, c n * (u n s - u n r - u' n r * (s - r)) ≤
          ∑' n, c n * ((8 / R ^ 2) * |s - r| ^ 2) :=
        hsum_diff.tsum_le_tsum (fun n ↦ (abs_le.mp (hle_term n)).2) hbd_sum
      have htsum_eq : ∑' n : ℕ, c n * ((8 / R ^ 2) * |s - r| ^ 2) ≤ (8 / R ^ 2) * |s - r| ^ 2 := by
        rw [tsum_mul_right]
        exact mul_le_of_le_one_left (by positivity) hc_tsum_le
      linarith
  have hη'_lip : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R,
      |η' s - η' r| ≤ (8 / R ^ 2) * |s - r| := fun r hr s hs ↦ by
    have hsum_diff : Summable (fun n ↦ c n * (u' n s - u' n r)) :=
      ((hη'_sum s hs).sub (hη'_sum r hr)).congr fun n ↦ by ring
    have heq : η' s - η' r = ∑' n : ℕ, c n * (u' n s - u' n r) := by
      dsimp [η']; rw [← (hη'_sum s hs).tsum_sub (hη'_sum r hr)]
      congr 1 with n; ring
    have hbd_sum : Summable (fun n ↦ c n * ((8 / R ^ 2) * |s - r|)) := hc_sum.mul_right _
    have hle_term : ∀ n, |c n * (u' n s - u' n r)| ≤ c n * ((8 / R ^ 2) * |s - r|) := fun n ↦ by
      rw [abs_mul, abs_of_pos (hc_pos n)]
      exact mul_le_mul_of_nonneg_left (hu'_lip n r s) (hc_pos n).le
    rw [heq, abs_le]
    have htsum_eq : ∑' n : ℕ, c n * ((8 / R ^ 2) * |s - r|) ≤ (8 / R ^ 2) * |s - r| := by
      rw [tsum_mul_right]; exact mul_le_of_le_one_left (by positivity) hc_tsum_le
    constructor
    · have := hbd_sum.neg.tsum_le_tsum (fun n ↦ by linarith [(abs_le.mp (hle_term n)).1]) hsum_diff
      rw [tsum_neg] at this; linarith
    · exact (hsum_diff.tsum_le_tsum (fun n ↦ (abs_le.mp (hle_term n)).2) hbd_sum).trans htsum_eq
  have hη_hd : ∀ r ∈ Icc 0 R, HasDerivWithinAt η (η' r) (Icc 0 R) r := fun r hr ↦ by
    rw [hasDerivWithinAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hrad : 0 < ε * R ^ 2 / 8 := by positivity
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds r hrad), self_mem_nhdsWithin] with
      s hs_ball hs_mem
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (s - r) (η' r)]
    calc |η s - η r - η' r * (s - r)| ≤ (8 / R ^ 2) * |s - r| ^ 2 := hη_taylor r hr s hs_mem
      _ = (8 / R ^ 2 * |s - r|) * |s - r| := by ring
      _ ≤ ε * |s - r| := by
          gcongr
          have : 8 / R ^ 2 * |s - r| < ε := by
            rw [mul_comm, ← lt_div_iff₀ (by positivity : 0 < 8 / R ^ 2)]
            simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hs_ball
          exact this.le
  have hη'_cont : ContinuousOn η' (Icc 0 R) := fun r hr ↦ by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε * R ^ 2 / 8, by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |η' s - η' r| ≤ (8 / R ^ 2) * |s - r| := hη'_lip r hr s hs
      _ < (8 / R ^ 2) * (ε * R ^ 2 / 8) := by gcongr
      _ = ε := by field_simp [hR.ne']
  have hS : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR
  have hη_cd : ContDiffOn ℝ 1 η (Icc 0 R) :=
    (contDiffOn_succ_iff_derivWithin hS).mpr ⟨fun r hr ↦ (hη_hd r hr).differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (hη'_cont.congr fun r hr ↦ (hη_hd r hr).derivWithin (hS r hr))⟩
  have hη_pos : ∀ r ∈ Ico 0 R, 0 < η r := fun r hr ↦ by
    have hdiv_pos : 0 < 1 - r / R := sub_pos.mpr ((div_lt_one hR).mpr hr.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiv_pos
    have hlt_t : r < t (n + 1) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1 + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : (1 : ℝ) / (↑(n + 1) + 2 : ℝ) < 1 - r / R := by push_cast; linarith
      dsimp [t]; rw [lt_sub_iff_add_lt] at h2
      have h3 : r / R < 1 - 1 / (↑(n + 1) + 2 : ℝ) := by linarith
      calc r = R * (r / R) := by field_simp [hR.ne']
        _ < R * (1 - 1 / (↑(n + 1) + 2 : ℝ)) := by gcongr
    have hu_pos : 0 < u n r := by
      have : 0 < 1 - r / t (n + 1) := sub_pos.mpr ((div_lt_one (ht_pos (n + 1))).mpr hlt_t)
      dsimp [u]; positivity
    have hterm_pos : 0 < c n * u n r := mul_pos (hc_pos n) hu_pos
    exact hterm_pos.trans_le ((hη_sum r (Ico_subset_Icc_self hr)).le_tsum n
      fun k _ ↦ mul_nonneg (hc_pos k).le (hu_nn k r))
  have hη_le : ∀ r ∈ Icc 0 R, η r ≤ φ r := fun r hr ↦ by
    have h1 := (hη_sum r hr).tsum_le_tsum (fun n ↦ hc_le_φ n r hr) (hgeom_sum.mul_right (φ r))
    have h2 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * φ r = φ r := by
      rw [tsum_mul_right, hgeom_tsum, one_mul]
    exact h1.trans_eq h2
  refine ⟨fun r ↦ g₀ r + η r, hg₀_cd.add hη_cd, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hrδ : r ≤ δ
    · have hg₀_ge : radialGammaMin p r ≤ g₀ r := by
        have hmin_r : radialGammaMin p r < c₀ := hgam_lt_c₀ r ⟨hr.1, hrδ⟩
        have hval_ge : radialGammaMin p r ≤ (if r ≤ δ / 3 then c₀ else radialGammaMin p r) := by
          split_ifs
          · exact hmin_r.le
          · exact le_rfl
        obtain ⟨hc0, hc1⟩ := hχ_01 r
        dsimp [g₀]; nlinarith
      linarith [hη_pos r ⟨hr.1.le, hr.2⟩]
    · push Not at hrδ
      have hg₀_eq : g₀ r = radialGammaMin p r := by
        have hnot : ¬ r ≤ δ / 3 := not_le.mpr (by linarith)
        simp [g₀, hχ_one r hrδ.le, hnot]
      dsimp only; rw [hg₀_eq]; linarith [hη_pos r ⟨hr.1.le, hr.2⟩]
  · linarith [hη_le r hr]

end RadialMinorant

end Papers.arxiv_2608_02198
