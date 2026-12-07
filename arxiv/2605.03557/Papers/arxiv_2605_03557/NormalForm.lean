module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ashwin, Claire Postlethwaite, Jan
   Sieber, "Local interaction of two systems with saddle-node bifurcations: mutualistic and
   mixed cases", arXiv:2605.03557 (v1), https://arxiv.org/abs/2605.03557, DOI:
   https://doi.org/10.1088/1361-6544/ae788a. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Normal Form and Trace-Zero Curve for Coupled Saddle-Node Bifurcations

Core definitions, motivating scalar and circle normal forms, double-zero eigenvalue multiplicity
dichotomy, smoothness, linearization, case classification, and trace-zero curve parameterization
for the planar normal form of two interacting saddle-node bifurcations in `arXiv:2605.03557v1`
(`main-new.tex` in `arXiv:2605.03557`).

## Main declarations

- `Papers.arxiv_2605_03557.scalarSaddleNodeField`,
  `Papers.arxiv_2605_03557.circleSNICField`,
  `Papers.arxiv_2605_03557.double_zero_eigenvalue_dichotomy`: motivating scalar saddle-node
  normal form `x^2 + λ`, circle SNIC normal form `(cos x + 1) + λ`, and `2 × 2` algebraic vs.
  geometric multiplicity-two zero-eigenvalue dichotomy (`J = 0` vs. Takens–Bogdanov Jordan block).
- `Papers.arxiv_2605_03557.vectorField`, `Papers.arxiv_2605_03557.perturbedVectorField`,
  `Papers.arxiv_2605_03557.vectorFieldMu`: planar truncated normal form Eq. (4),
  Baesens–MacKay normal form with higher-order terms Eq. (3), and shifted
  parameter form Eq. (6) / Eq. (14).
- `Papers.arxiv_2605_03557.jacobian`, `Papers.arxiv_2605_03557.hasFDerivAt_vectorField`,
  `Papers.arxiv_2605_03557.contDiff_vectorField`,
  `Papers.arxiv_2605_03557.locallyLipschitzOn_vectorField`: smooth regularity and exact
  Jacobian `J(x, y)`.
- `Papers.arxiv_2605_03557.IsMutualistic`, `Papers.arxiv_2605_03557.IsExcitatory`,
  `Papers.arxiv_2605_03557.IsInhibitory`, `Papers.arxiv_2605_03557.IsMixed`,
  `Papers.arxiv_2605_03557.IsDegenerate`,
  `Papers.arxiv_2605_03557.couplingRegime_trichotomy`: mutualistic, mixed, and degenerate
  parameter regimes.
- `Papers.arxiv_2605_03557.lambdaTr0`, `Papers.arxiv_2605_03557.muParam`,
  `Papers.arxiv_2605_03557.isEquilibrium_and_trace_zero_iff`,
  `Papers.arxiv_2605_03557.isEquilibrium_mu_and_trace_zero_iff`,
  `Papers.arxiv_2605_03557.hasDerivAt_trace_along_branch`: exact trace-zero equilibrium curve
  and transversal trace derivative `-4 * (α + β) / det J`.

## Source correspondence

- Introduction normal forms and double-zero eigenvalue multiplicity (`main-new.tex`, lines 97–115):
  `scalarSaddleNodeField`, `scalarSaddleNodeField_trichotomy`, `circleSNICField`,
  `circleSNICField_equilibrium_iff`, `double_zero_eigenvalue_dichotomy`.
- Eq. (3) (`main-new.tex`, line 134): `perturbedVectorField`.
- Coupling regimes (`main-new.tex`, lines 140–143): `IsMutualistic`, `IsExcitatory`,
  `IsInhibitory`, `IsMixed`, `IsDegenerate`, `couplingRegime_trichotomy`.
- Eq. (4) (`main-new.tex`, line 152): `vectorField`, `hasFDerivAt_vectorField`,
  `contDiff_vectorField`, `locallyLipschitzOn_vectorField`.
- Eq. (5), Eq. (6), Eq. (12), Eq. (14)
  (`main-new.tex`, lines 159–168, 268, 725): `lambdaTr0`, `muParam`, `vectorFieldMu`,
  `isEquilibrium_and_trace_zero_iff`, `isEquilibrium_mu_and_trace_zero_iff`,
  `hasDerivAt_trace_along_branch`.

## Formalization Notes

- Line 162 (Eq. (5)): the statement that Eq. (4) has a trace-zero
  equilibrium precisely when `\lambda = \lambda_{\mathrm{Tr}0}` requires `\alpha + \beta \ne 0`
  (see `README.md#formalization-notes`).
-/

public section

open Asymptotics Filter Matrix Set Topology
open scoped ContDiff

namespace Papers.arxiv_2605_03557

/-! ### 1. Planar Vector Fields and Normal Form -/

/-- Truncated quadratic normal form vector field for two interacting saddle-node bifurcations
`(x, y) ↦ (x ^ 2 - lam - gam + 2 * α * y, y ^ 2 - lam + gam + 2 * β * x)`. -/
def vectorField (α β lam gam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 - lam - gam + 2 * α * p.2, p.2 ^ 2 - lam + gam + 2 * β * p.1)

theorem vectorField_def (α β lam gam : ℝ) :
    vectorField α β lam gam =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 - lam - gam + 2 * α * p.2, p.2 ^ 2 - lam + gam + 2 * β * p.1) := by
  rfl

@[simp, grind =] theorem vectorField_apply (α β lam gam x y : ℝ) :
    vectorField α β lam gam (x, y) =
      (x ^ 2 - lam - gam + 2 * α * y, y ^ 2 - lam + gam + 2 * β * x) := by
  rfl

/-- Full Baesens–MacKay local normal form including the cross-quadratic coefficients `eps₁, eps₂`
and arbitrary higher-order terms `hot : ℝ × ℝ → ℝ × ℝ`. -/
def perturbedVectorField (α β lam gam eps₁ eps₂ : ℝ) (hot : ℝ × ℝ → ℝ × ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 - lam - gam + 2 * α * p.2 + eps₁ * p.2 ^ 2 + (hot p).1,
    p.2 ^ 2 - lam + gam + 2 * β * p.1 + eps₂ * p.1 ^ 2 + (hot p).2)

theorem perturbedVectorField_def (α β lam gam eps₁ eps₂ : ℝ) (hot : ℝ × ℝ → ℝ × ℝ) :
    perturbedVectorField α β lam gam eps₁ eps₂ hot = fun p : ℝ × ℝ ↦
      (p.1 ^ 2 - lam - gam + 2 * α * p.2 + eps₁ * p.2 ^ 2 + (hot p).1,
        p.2 ^ 2 - lam + gam + 2 * β * p.1 + eps₂ * p.1 ^ 2 + (hot p).2) := by
  rfl

@[simp, grind =] theorem perturbedVectorField_apply (α β lam gam eps₁ eps₂ : ℝ)
    (hot : ℝ × ℝ → ℝ × ℝ) (x y : ℝ) :
    perturbedVectorField α β lam gam eps₁ eps₂ hot (x, y) =
      (x ^ 2 - lam - gam + 2 * α * y + eps₁ * y ^ 2 + (hot (x, y)).1,
        y ^ 2 - lam + gam + 2 * β * x + eps₂ * x ^ 2 + (hot (x, y)).2) := by
  rfl

@[simp, grind =] theorem perturbedVectorField_zero_hot (α β lam gam : ℝ) :
    perturbedVectorField α β lam gam 0 0 0 = vectorField α β lam gam := by
  funext p
  rw [perturbedVectorField_def, vectorField_def]
  ext <;> simp

/-- A point `p : ℝ × ℝ` is an **equilibrium** of `vectorField α β lam gam` if
`vectorField α β lam gam p = 0`. -/
def IsEquilibrium (α β lam gam : ℝ) (p : ℝ × ℝ) : Prop :=
  vectorField α β lam gam p = 0

theorem isEquilibrium_def (α β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p = (vectorField α β lam gam p = 0) := by
  rfl

@[grind =] theorem isEquilibrium_iff {α β lam gam : ℝ} {p : ℝ × ℝ} :
    IsEquilibrium α β lam gam p ↔
      p.1 ^ 2 - lam - gam + 2 * α * p.2 = 0 ∧ p.2 ^ 2 - lam + gam + 2 * β * p.1 = 0 := by
  rw [isEquilibrium_def, vectorField_def]
  simp [Prod.ext_iff]

/-! ### 2. Coupling Regimes -/

/-- The **mutualistic** regime `0 < α * β`. -/
def IsMutualistic (α β : ℝ) : Prop := 0 < α * β

/-- The **mutualistic excitatory** regime `0 < α ∧ 0 < β`. -/
def IsExcitatory (α β : ℝ) : Prop := 0 < α ∧ 0 < β

/-- The **mutualistic inhibitory** regime `α < 0 ∧ β < 0`. -/
def IsInhibitory (α β : ℝ) : Prop := α < 0 ∧ β < 0

/-- The **mixed** regime `α * β < 0`. -/
def IsMixed (α β : ℝ) : Prop := α * β < 0

/-- The **degenerate** coupling regime `α * β = 0`. -/
def IsDegenerate (α β : ℝ) : Prop := α * β = 0

theorem isMutualistic_def (α β : ℝ) : IsMutualistic α β = (0 < α * β) := by rfl
theorem isExcitatory_def (α β : ℝ) : IsExcitatory α β = (0 < α ∧ 0 < β) := by rfl
theorem isInhibitory_def (α β : ℝ) : IsInhibitory α β = (α < 0 ∧ β < 0) := by rfl
theorem isMixed_def (α β : ℝ) : IsMixed α β = (α * β < 0) := by rfl
theorem isDegenerate_def (α β : ℝ) : IsDegenerate α β = (α * β = 0) := by rfl

@[simp, grind =] theorem isMutualistic_iff {α β : ℝ} : IsMutualistic α β ↔ 0 < α * β := by rfl
@[grind =] theorem isExcitatory_iff {α β : ℝ} : IsExcitatory α β ↔ 0 < α ∧ 0 < β := by
  rfl
@[grind =] theorem isInhibitory_iff {α β : ℝ} : IsInhibitory α β ↔ α < 0 ∧ β < 0 := by
  rfl
@[simp, grind =] theorem isMixed_iff {α β : ℝ} : IsMixed α β ↔ α * β < 0 := by rfl
@[simp, grind =] theorem isDegenerate_iff {α β : ℝ} : IsDegenerate α β ↔ α * β = 0 := by rfl

/-- Mutualistic parameters split into excitatory (`α, β > 0`) and inhibitory (`α, β < 0`). -/
theorem isMutualistic_iff_excitatory_or_inhibitory {α β : ℝ} :
    IsMutualistic α β ↔ IsExcitatory α β ∨ IsInhibitory α β := by
  simp only [isMutualistic_iff, isExcitatory_iff, isInhibitory_iff, mul_pos_iff]

/-- Every pair `(α, β)` falls into one of three mutually exclusive regimes: mutualistic, mixed, or
degenerate. -/
theorem couplingRegime_trichotomy (α β : ℝ) :
    (IsMutualistic α β ∧ ¬ IsMixed α β ∧ ¬ IsDegenerate α β) ∨
    (IsMixed α β ∧ ¬ IsMutualistic α β ∧ ¬ IsDegenerate α β) ∨
    (IsDegenerate α β ∧ ¬ IsMutualistic α β ∧ ¬ IsMixed α β) := by
  rcases lt_trichotomy (α * β) 0 with h | h | h
  · right; left; simp [h, h.not_gt, h.ne]
  · right; right; simp [h]
  · left; simp [h, h.not_gt, h.ne']

/-! ### 3. Jacobian Matrix, Fréchet Derivative, and Regularity -/

/-- Exact `2 × 2` Jacobian matrix `[[2 * x, 2 * α], [2 * β, 2 * y]]` of
`vectorField α β lam gam` at `(x, y)`. -/
def jacobian (α β x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 * x else 2 * α)
    else (if j = 0 then 2 * β else 2 * y)

theorem jacobian_def (α β x y : ℝ) :
    jacobian α β x y = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 * x else 2 * α)
      else (if j = 0 then 2 * β else 2 * y) := by
  rfl

@[simp, grind =] theorem jacobian_zero_zero (α β x y : ℝ) : jacobian α β x y 0 0 = 2 * x := by rfl
@[simp, grind =] theorem jacobian_zero_one (α β x y : ℝ) : jacobian α β x y 0 1 = 2 * α := by rfl
@[simp, grind =] theorem jacobian_one_zero (α β x y : ℝ) : jacobian α β x y 1 0 = 2 * β := by rfl
@[simp, grind =] theorem jacobian_one_one (α β x y : ℝ) : jacobian α β x y 1 1 = 2 * y := by rfl

@[simp, grind =] theorem jacobian_trace (α β x y : ℝ) :
    (jacobian α β x y).trace = 2 * (x + y) := by
  rw [Matrix.trace_fin_two]
  simp only [jacobian_zero_zero, jacobian_one_one]
  ring

@[simp, grind =] theorem jacobian_det (α β x y : ℝ) :
    (jacobian α β x y).det = 4 * (x * y - α * β) := by
  rw [Matrix.det_fin_two]
  simp only [jacobian_zero_zero, jacobian_zero_one, jacobian_one_zero, jacobian_one_one]
  ring

/-- The truncated normal form vector field `vectorField α β lam gam` is smooth (`C^∞`) on `ℝ × ℝ`.
-/
theorem contDiff_vectorField (α β lam gam : ℝ) :
    ContDiff ℝ ⊤ (vectorField α β lam gam) := by
  rw [vectorField_def]
  exact (((contDiff_fst.pow 2).sub contDiff_const).sub contDiff_const |>.add
    (contDiff_const.mul contDiff_snd)).prodMk
    (((contDiff_snd.pow 2).sub contDiff_const).add contDiff_const |>.add
      (contDiff_const.mul contDiff_fst))

/-- On every subset `U ⊆ ℝ × ℝ`, `vectorField α β lam gam` is locally Lipschitz. -/
theorem locallyLipschitzOn_vectorField (α β lam gam : ℝ) (U : Set (ℝ × ℝ)) :
    LocallyLipschitzOn U (vectorField α β lam gam) := fun _ _ ↦
  let ⟨K, V, hV, hK⟩ :=
    ((contDiff_vectorField α β lam gam).of_le le_top).contDiffAt.exists_lipschitzOnWith
  ⟨K, V, nhdsWithin_le_nhds hV, hK⟩

/-- Exact Fréchet derivative of `vectorField α β lam gam` at `p : ℝ × ℝ` via `ODE.prodMatrixCLM`.
-/
theorem hasFDerivAt_vectorField (α β lam gam : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (vectorField α β lam gam) (ODE.prodMatrixCLM (jacobian α β p.1 p.2)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 - lam - gam + 2 * α * q.2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * α) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hsq1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.1) p.1 := by
      simpa using hasDerivAt_pow 2 p.1
    have hp1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hsq1.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [mul_comm])
    exact ((hp1.sub_const lam).sub_const gam).add (hs.const_mul (2 * α))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 - lam + gam + 2 * β * q.1)
      ((2 * β) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hsq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.2) p.2 := by
      simpa using hasDerivAt_pow 2 p.2
    have hp2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hsq2.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [mul_comm])
    exact (((hp2.sub_const lam).add_const gam).add (hf.const_mul (2 * β))).congr_fderiv
      (add_comm _ _)
  rw [show ODE.prodMatrixCLM (jacobian α β p.1 p.2) =
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * α) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((2 * β) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      from ContinuousLinearMap.ext fun q ↦ by simp]
  exact h1.prodMk h2

/-- When `hot = o(‖p‖ ^ 2)` at `0`, `perturbedVectorField` has the same linear part at the origin as
`vectorField` when `(lam, gam)` place `(0, 0)` at equilibrium. -/
theorem isLittleO_perturbedVectorField_sub (α β lam gam eps₁ eps₂ : ℝ)
    {hot : ℝ × ℝ → ℝ × ℝ} (hhot : hot =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :
    (fun p : ℝ × ℝ ↦ perturbedVectorField α β lam gam eps₁ eps₂ hot p -
      vectorField α β lam gam p) =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ ↦ p := by
  have hdiff : ∀ p : ℝ × ℝ,
      perturbedVectorField α β lam gam eps₁ eps₂ hot p - vectorField α β lam gam p =
        (eps₁ * p.2 ^ 2, eps₂ * p.1 ^ 2) + hot p := fun p ↦ by
    rw [perturbedVectorField_def, vectorField_def]
    ext <;> simp <;> ring
  simp_rw [hdiff]
  have hsq : (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ ↦ p := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with p hp
    rw [mem_ball_zero_iff] at hp
    rw [norm_pow, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg p)
  have hquad : (fun p : ℝ × ℝ ↦ (eps₁ * p.2 ^ 2, eps₂ * p.1 ^ 2)) =o[𝓝 (0 : ℝ × ℝ)]
      fun p : ℝ × ℝ ↦ p := by
    refine IsBigO.trans_isLittleO ?_ hsq
    refine IsBigO.of_bound (max |eps₁| |eps₂|) (.of_forall fun p ↦ ?_)
    have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
    have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
    rw [norm_pow, norm_norm, Prod.norm_def, max_le_iff]
    simp only [Real.norm_eq_abs, sq]
    constructor
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (le_max_left _ _)
        (mul_le_mul h2 h2 (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
    · rw [abs_mul, abs_mul]
      exact mul_le_mul (le_max_right _ _)
        (mul_le_mul h1 h1 (abs_nonneg _) (norm_nonneg _)) (by positivity) (by positivity)
  exact hquad.add (hhot.trans hsq)

/-! ### 4. Trace-Zero Curve `lambdaTr0` and Shifted Parameter `muParam` -/

/-- Parameter value `\lambda_{\mathrm{Tr}0}(\gamma, \alpha, \beta)` along which a trace-zero
equilibrium exists when `α + β ≠ 0`. -/
noncomputable def lambdaTr0 (gam α β : ℝ) : ℝ :=
  gam * (gam + α ^ 2 - β ^ 2) / (α + β) ^ 2

theorem lambdaTr0_def (gam α β : ℝ) :
    lambdaTr0 gam α β = gam * (gam + α ^ 2 - β ^ 2) / (α + β) ^ 2 := by rfl

theorem lambdaTr0_zero {α β : ℝ} (hab : α + β ≠ 0) : lambdaTr0 0 α β = 0 := by
  rw [lambdaTr0_def]
  field_simp [hab]
  ring

/-- Shifted bifurcation parameter `μ = lam - lambdaTr0 gam α β` measuring distance from the
trace-zero locus. -/
noncomputable def muParam (α β lam gam : ℝ) : ℝ :=
  lam - lambdaTr0 gam α β

theorem muParam_def (α β lam gam : ℝ) : muParam α β lam gam = lam - lambdaTr0 gam α β := by rfl

@[simp, grind =] theorem muParam_lambdaTr0 (α β gam : ℝ) :
    muParam α β (lambdaTr0 gam α β) gam = 0 := by
  simp [muParam_def]

/-- Shifted-parameter normal form Eq. (6) / Eq. (14) using `μ` in place of
`lam = μ + lambdaTr0 gam α β`. -/
noncomputable def vectorFieldMu (α β mu gam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  vectorField α β (mu + lambdaTr0 gam α β) gam p

theorem vectorFieldMu_def (α β mu gam : ℝ) :
    vectorFieldMu α β mu gam = vectorField α β (mu + lambdaTr0 gam α β) gam := by rfl

@[simp, grind =] theorem vectorFieldMu_apply (α β mu gam x y : ℝ) :
    vectorFieldMu α β mu gam (x, y) =
      (x ^ 2 - mu - lambdaTr0 gam α β - gam + 2 * α * y,
        y ^ 2 - mu - lambdaTr0 gam α β + gam + 2 * β * x) := by
  rw [vectorFieldMu_def, vectorField_apply]
  ext <;> ring

theorem vectorFieldMu_muParam (α β lam gam : ℝ) :
    vectorFieldMu α β (muParam α β lam gam) gam = vectorField α β lam gam := by
  rw [vectorFieldMu_def, muParam_def, sub_add_cancel]

/-- Division-free algebraic characterization of trace-zero equilibria of `vectorField`:
`p` is an equilibrium with zero Jacobian trace if and only if `y = -x`,
`(α + β) * x = -gam`, and `x ^ 2 - 2 * α * x - lam - gam = 0`. -/
theorem isEquilibrium_and_trace_zero_algebraic_iff (α β lam gam : ℝ) (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0 ↔
      p.2 = -p.1 ∧ (α + β) * p.1 = -gam ∧ p.1 ^ 2 - 2 * α * p.1 - lam - gam = 0 := by
  rw [isEquilibrium_iff, jacobian_trace]
  constructor
  · rintro ⟨⟨h1, h2⟩, htr⟩
    have hy : p.2 = -p.1 := by linarith
    refine ⟨hy, ?_, ?_⟩
    · rw [hy] at h1 h2
      linear_combination (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h1
    · rw [hy] at h1
      linarith
  · rintro ⟨hy, hlin, hquad⟩
    have hp2 : p.2 ^ 2 = p.1 ^ 2 := by rw [hy]; ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linear_combination hquad + 2 * α * hy
    · linear_combination hquad + hp2 + 2 * hlin
    · linarith

/-- **Trace-zero locus characterization (Eq. (5))**: when `α + β ≠ 0`, `p` is an
equilibrium of `vectorField α β lam gam` with zero Jacobian trace if and only if
`p = (-gam / (α + β), gam / (α + β))` and `lam = lambdaTr0 gam α β`. -/
theorem isEquilibrium_and_trace_zero_iff {α β : ℝ} (hab : α + β ≠ 0) (lam gam : ℝ)
    (p : ℝ × ℝ) :
    IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0 ↔
      p = (-gam / (α + β), gam / (α + β)) ∧ lam = lambdaTr0 gam α β := by
  rw [isEquilibrium_and_trace_zero_algebraic_iff, Prod.ext_iff]
  constructor
  · rintro ⟨hy, hlin, hquad⟩
    have hx : p.1 = -gam / (α + β) := (eq_div_iff hab).mpr (by linarith)
    have hy' : p.2 = gam / (α + β) := by rw [hy, hx]; ring
    have hlam₀ : lam = p.1 ^ 2 - 2 * α * p.1 - gam := by linarith
    have hlam : lam = lambdaTr0 gam α β := by
      rw [hlam₀, lambdaTr0_def, hx]
      field_simp [hab]
      ring
    exact ⟨⟨hx, hy'⟩, hlam⟩
  · rintro ⟨⟨hx, hy⟩, hlam⟩
    refine ⟨by rw [hx, hy]; ring, by rw [hx]; field_simp [hab], ?_⟩
    rw [hx, hlam, lambdaTr0_def]
    field_simp [hab]
    ring

/-- **Existence of a trace-zero equilibrium (Eq. (5))**: when `α + β ≠ 0`,
`vectorField α β lam gam` possesses an equilibrium with zero Jacobian trace if and only if
`lam = lambdaTr0 gam α β`. -/
theorem exists_isEquilibrium_and_trace_zero_iff {α β : ℝ} (hab : α + β ≠ 0) (lam gam : ℝ) :
    (∃ p : ℝ × ℝ, IsEquilibrium α β lam gam p ∧ (jacobian α β p.1 p.2).trace = 0) ↔
      lam = lambdaTr0 gam α β := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((isEquilibrium_and_trace_zero_iff hab lam gam p).mp hp).2
  · intro hlam
    exact ⟨(-gam / (α + β), gam / (α + β)),
      (isEquilibrium_and_trace_zero_iff hab lam gam _).mpr ⟨rfl, hlam⟩⟩

/-- In shifted parameters Eq. (6), when `α + β ≠ 0`, `p` is an equilibrium of
`vectorFieldMu α β mu gam` with zero Jacobian trace if and only if
`p = (-gam / (α + β), gam / (α + β))` and `mu = 0`. -/
theorem isEquilibrium_mu_and_trace_zero_iff {α β : ℝ} (hab : α + β ≠ 0) (mu gam : ℝ)
    (p : ℝ × ℝ) :
    vectorFieldMu α β mu gam p = 0 ∧ (jacobian α β p.1 p.2).trace = 0 ↔
      p = (-gam / (α + β), gam / (α + β)) ∧ mu = 0 := by
  change IsEquilibrium α β (mu + lambdaTr0 gam α β) gam p ∧ (jacobian α β p.1 p.2).trace = 0 ↔ _
  rw [isEquilibrium_and_trace_zero_iff hab (mu + lambdaTr0 gam α β) gam p]
  constructor
  · rintro ⟨hp, hmu⟩
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hmu⟩
    exact ⟨hp, by linarith⟩

/-- **Trace crossing speed along an equilibrium branch at `μ = 0`**: along any differentiable curve
`m ↦ (x m, y m)` of equilibria of `vectorFieldMu α β m gam` with `(x 0, y 0)` at trace zero,
where `det J(x 0, y 0) ≠ 0`, the Jacobian trace satisfies
`d/dm Tr J(x m, y m)|_{m=0} = -4 * (α + β) / det J(x 0, y 0)`. -/
theorem hasDerivAt_trace_along_branch {α β gam : ℝ} (_hab : α + β ≠ 0) {x y : ℝ → ℝ}
    {dx dy : ℝ} (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0)
    (heq : ∀ᶠ m in 𝓝 (0 : ℝ), vectorFieldMu α β m gam (x m, y m) = 0)
    (htr0 : (jacobian α β (x 0) (y 0)).trace = 0)
    (hdet : (jacobian α β (x 0) (y 0)).det ≠ 0) :
    HasDerivAt (fun m ↦ (jacobian α β (x m) (y m)).trace)
      (-4 * (α + β) / (jacobian α β (x 0) (y 0)).det) 0 := by
  have heq1 :
      (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        fun m ↦ x m ^ 2 - m - lambdaTr0 gam α β - gam + 2 * α * y m := by
    filter_upwards [heq] with m hm
    have hfst := congrArg Prod.fst hm
    rw [vectorFieldMu_apply] at hfst
    exact hfst.symm
  have heq2 :
      (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 (0 : ℝ)]
        fun m ↦ y m ^ 2 - m - lambdaTr0 gam α β + gam + 2 * β * x m := by
    filter_upwards [heq] with m hm
    have hsnd := congrArg Prod.snd hm
    rw [vectorFieldMu_apply] at hsnd
    exact hsnd.symm
  have hd1 : HasDerivAt (fun m ↦ x m ^ 2 - m - lambdaTr0 gam α β - gam + 2 * α * y m)
      (2 * x 0 * dx - 1 + 2 * α * dy) 0 := by
    have hpow : HasDerivAt (fun m ↦ x m ^ 2) (2 * x 0 * dx) 0 := by
      simpa [mul_assoc] using (hx.fun_pow 2).congr_deriv (by ring)
    have hsub := ((hpow.fun_sub (hasDerivAt_id 0)).sub_const (lambdaTr0 gam α β)).sub_const gam
    exact hsub.fun_add (hy.const_mul (2 * α))
  have hd2 : HasDerivAt (fun m ↦ y m ^ 2 - m - lambdaTr0 gam α β + gam + 2 * β * x m)
      (2 * y 0 * dy - 1 + 2 * β * dx) 0 := by
    have hpow : HasDerivAt (fun m ↦ y m ^ 2) (2 * y 0 * dy) 0 := by
      simpa [mul_assoc] using (hy.fun_pow 2).congr_deriv (by ring)
    have hsub := ((hpow.fun_sub (hasDerivAt_id 0)).sub_const (lambdaTr0 gam α β)).add_const gam
    exact hsub.fun_add (hx.const_mul (2 * β))
  have hz1 : 2 * x 0 * dx - 1 + 2 * α * dy = 0 :=
    (hd1.congr_of_eventuallyEq heq1).unique (hasDerivAt_const 0 (0 : ℝ))
  have hz2 : 2 * y 0 * dy - 1 + 2 * β * dx = 0 :=
    (hd2.congr_of_eventuallyEq heq2).unique (hasDerivAt_const 0 (0 : ℝ))
  have hy0 : y 0 = -x 0 := by
    rw [jacobian_trace] at htr0
    linarith
  have hdet_eq : (jacobian α β (x 0) (y 0)).det = -4 * (x 0 ^ 2 + α * β) := by
    rw [jacobian_det, hy0]
    ring
  have htr_deriv : 2 * (dx + dy) = -4 * (α + β) / (jacobian α β (x 0) (y 0)).det := by
    rw [eq_div_iff hdet, hdet_eq]
    rw [hy0] at hz2
    linear_combination 4 * (-x 0 - β) * hz1 + 4 * (x 0 - α) * hz2
  have hcomb : HasDerivAt (fun m ↦ 2 * (x m + y m)) (2 * (dx + dy)) 0 :=
    (hx.fun_add hy).const_mul 2
  simpa only [jacobian_trace] using hcomb.congr_deriv htr_deriv

/-! ### 5. Introduction Scalar/Circle Normal Forms and Double-Zero Multiplicity Dichotomy -/

/-- One-dimensional topological normal form `x ↦ x ^ 2 + lam` of a saddle-node bifurcation. -/
def scalarSaddleNodeField (lam x : ℝ) : ℝ := x ^ 2 + lam

theorem scalarSaddleNodeField_def (lam : ℝ) :
    scalarSaddleNodeField lam = fun x : ℝ ↦ x ^ 2 + lam := by rfl

@[simp, grind =] theorem scalarSaddleNodeField_apply (lam x : ℝ) :
    scalarSaddleNodeField lam x = x ^ 2 + lam := by rfl

/-- **Scalar saddle-node bifurcation trichotomy**: `scalarSaddleNodeField lam` has two hyperbolic
equilibria `∓√(-lam)` of opposite linearizations when `lam < 0`, a unique non-hyperbolic equilibrium
`0` when `lam = 0`, and strictly positive velocity everywhere (no equilibria) when `0 < lam`. -/
theorem scalarSaddleNodeField_trichotomy (lam : ℝ) :
    (lam < 0 ∧ ∃ x₁ x₂ : ℝ, x₁ < 0 ∧ 0 < x₂ ∧
      {x : ℝ | scalarSaddleNodeField lam x = 0} = {x₁, x₂} ∧
      deriv (scalarSaddleNodeField lam) x₁ < 0 ∧ 0 < deriv (scalarSaddleNodeField lam) x₂) ∨
    (lam = 0 ∧ {x : ℝ | scalarSaddleNodeField lam x = 0} = {0} ∧
      deriv (scalarSaddleNodeField 0) 0 = 0) ∨
    (0 < lam ∧ ∀ x : ℝ, 0 < scalarSaddleNodeField lam x) := by
  have hderiv : ∀ μ x : ℝ, deriv (scalarSaddleNodeField μ) x = 2 * x := fun μ x ↦ by
    rw [scalarSaddleNodeField_def]
    exact (((hasDerivAt_pow 2 x).add_const μ).congr_deriv (by ring)).deriv
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · left
    refine ⟨hneg, -Real.sqrt (-lam), Real.sqrt (-lam),
      neg_lt_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg)),
      Real.sqrt_pos.mpr (neg_pos.mpr hneg), ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_ofPred_eq, scalarSaddleNodeField_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hx
        have hsq : x ^ 2 = (-lam) := by linarith
        rcases (abs_eq (Real.sqrt_nonneg (-lam))).mp (by rw [← Real.sqrt_sq_eq_abs, hsq]) with
          h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (rfl | rfl) <;> simp [Real.sq_sqrt (neg_nonneg.mpr hneg.le)]
    · rw [hderiv]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr hneg)]
    · rw [hderiv]; linarith [Real.sqrt_pos.mpr (neg_pos.mpr hneg)]
  · right; left
    refine ⟨rfl, ?_, by rw [hderiv]; ring⟩
    ext x
    simp [scalarSaddleNodeField_apply]
  · right; right
    exact ⟨hpos, fun x ↦ by rw [scalarSaddleNodeField_apply]; nlinarith [sq_nonneg x]⟩

/-- Periodic-domain SNIC normal form `x ↦ (cos x + 1) + lam` on `ℝ` (`2π`-periodic). -/
noncomputable def circleSNICField (lam x : ℝ) : ℝ := (Real.cos x + 1) + lam

theorem circleSNICField_def (lam : ℝ) :
    circleSNICField lam = fun x : ℝ ↦ (Real.cos x + 1) + lam := by rfl

@[simp, grind =] theorem circleSNICField_apply (lam x : ℝ) :
    circleSNICField lam x = (Real.cos x + 1) + lam := by rfl

/-- `circleSNICField lam` is `2π`-periodic. -/
theorem periodic_circleSNICField (lam : ℝ) :
    Function.Periodic (circleSNICField lam) (2 * Real.pi) := fun x ↦ by
  simp [circleSNICField_apply, Real.cos_add_two_pi]

/-- **Circle SNIC equilibrium criterion**: `circleSNICField lam` has equilibria if and only if
`lam ∈ [-2, 0]`, has a degenerate equilibrium at `x = π` when `lam = 0`, and satisfies
`lam ≤ circleSNICField lam x` (strictly positive drift, hence no equilibria) whenever `0 < lam`. -/
theorem circleSNICField_equilibrium_iff (lam : ℝ) :
    ((∃ x : ℝ, circleSNICField lam x = 0) ↔ lam ∈ Icc (-2 : ℝ) 0) ∧
    (circleSNICField 0 Real.pi = 0 ∧ deriv (circleSNICField 0) Real.pi = 0) ∧
    (0 < lam → ∀ x : ℝ, lam ≤ circleSNICField lam x) := by
  refine ⟨?_, ⟨by simp [circleSNICField_apply], ?_⟩, fun _ x ↦ ?_⟩
  · constructor
    · rintro ⟨x, hx⟩
      rw [circleSNICField_apply] at hx
      exact ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨Real.arccos (-1 - lam), ?_⟩
      rw [circleSNICField_apply, Real.cos_arccos (by linarith) (by linarith)]
      ring
  · rw [circleSNICField_def]
    have hd : HasDerivAt (fun x : ℝ ↦ (Real.cos x + 1) + 0) (-Real.sin Real.pi) Real.pi := by
      simpa using ((Real.hasDerivAt_cos Real.pi).add_const 1).add_const 0
    rw [hd.deriv, Real.sin_pi, neg_zero]
  · rw [circleSNICField_apply]
    linarith [Real.neg_one_le_cos x]

/-- **Double-zero eigenvalue multiplicity dichotomy**: for any `2 × 2` real matrix `J`,
`J.trace = 0 ∧ J.det = 0` (algebraic multiplicity two at eigenvalue `0`) is equivalent to
nilpotency `J ^ 2 = 0`, and splits into either geometric multiplicity two (`J = 0`, requiring all
four matrix entries to vanish) or geometric multiplicity one (Takens–Bogdanov nontrivial Jordan
block `J ≠ 0`, `J ^ 2 = 0`, possessing a nonzero nullvector while not identically zero on `ℝ²`). -/
theorem double_zero_eigenvalue_dichotomy (J : Matrix (Fin 2) (Fin 2) ℝ) :
    (J.trace = 0 ∧ J.det = 0 ↔ J ^ 2 = 0) ∧
    (J = 0 ↔ ∀ v : Fin 2 → ℝ, J *ᵥ v = 0) ∧
    (J.trace = 0 ∧ J.det = 0 →
      (J = 0 ∧ J 0 0 = 0 ∧ J 0 1 = 0 ∧ J 1 0 = 0 ∧ J 1 1 = 0) ∨
      (J ≠ 0 ∧ J ^ 2 = 0 ∧ (∃ w : Fin 2 → ℝ, J *ᵥ w ≠ 0) ∧
        ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ J *ᵥ v = 0)) := by
  have hnil : J.trace = 0 ∧ J.det = 0 ↔ J ^ 2 = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two, sq, ← Matrix.ext_iff]
    constructor
    · rintro ⟨htr, hdet⟩ i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.zero_apply]
      · linear_combination J 0 0 * htr - hdet
      · linear_combination J 0 1 * htr
      · linear_combination J 1 0 * htr
      · linear_combination J 1 1 * htr - hdet
    · intro hsq
      have h00 := hsq 0 0
      have h01 := hsq 0 1
      have h10 := hsq 1 0
      have h11 := hsq 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.zero_apply] at h00 h01
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.zero_apply] at h10 h11
      have htr_sq : (J 0 0 + J 1 1) ^ 2 = 0 := by
        by_cases h01z : J 0 1 = 0
        · rw [h01z] at h00 h11; nlinarith
        · have htr0 : J 0 0 + J 1 1 = 0 :=
            mul_left_cancel₀ h01z (by linear_combination h01)
          rw [htr0]; ring
      have htr : J 0 0 + J 1 1 = 0 := sq_eq_zero_iff.mp htr_sq
      exact ⟨htr, by linear_combination J 0 0 * htr - h00⟩
  have hker : J = 0 ↔ ∀ v : Fin 2 → ℝ, J *ᵥ v = 0 := by
    constructor
    · rintro rfl _; simp
    · intro hv
      ext i j
      have hj := congrFun (hv (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using hj
  refine ⟨hnil, hker, fun htd ↦ ?_⟩
  have hsq : J ^ 2 = 0 := hnil.mp htd
  by_cases hJ : J = 0
  · exact Or.inl ⟨hJ, by simp [hJ], by simp [hJ], by simp [hJ], by simp [hJ]⟩
  · refine Or.inr ⟨hJ, hsq, ?_⟩
    have hexw : ∃ w : Fin 2 → ℝ, J *ᵥ w ≠ 0 := by
      by_contra hall; push Not at hall; exact hJ (hker.mpr hall)
    obtain ⟨w, hw⟩ := hexw
    refine ⟨⟨w, hw⟩, J *ᵥ w, hw, ?_⟩
    rw [Matrix.mulVec_mulVec, ← sq, hsq, Matrix.zero_mulVec]

end Papers.arxiv_2605_03557

end
