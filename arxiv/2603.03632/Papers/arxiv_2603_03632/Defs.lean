/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.Analysis.NormedSpace.DefiniteSeminorm
public import PaperLib.Analysis.ODE.ComparisonGronwall
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ConvexContraction
public import PaperLib.Analysis.ODE.WeakPairing
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Networked System Model, Contractive Nominal Dynamics, and Control Barrier Functions

Core definitions and foundational properties for Section 2 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 221–298):

1. **Extended class-$\mathcal{K}_\infty$ comparison functions**:
   `Papers.arxiv_2603_03632.IsExtendedClassKInf`,
   `Papers.arxiv_2603_03632.isExtendedClassKInf_mul_left`, and restriction to `ODE.IsClassKInf`.
2. **Block-monotone product norms and network operators**:
   `Papers.arxiv_2603_03632.IsBlockMonotone`, `Papers.arxiv_2603_03632.lpBlockSeminorm`,
   `Papers.arxiv_2603_03632.isBlockMonotone_lpBlockSeminorm`,
   `Papers.arxiv_2603_03632.blockDiagMap`, `Papers.arxiv_2603_03632.blockDiagCLM`,
   `Papers.arxiv_2603_03632.actuationGainOperator`, `Papers.arxiv_2603_03632.rieGrad`.
3. **Networked dynamics, nominal closed-loop, and incremental stability (`eq:network_dynamics`,
   `eq:network_nominal_cl`, `as:F`)**:
   `Papers.arxiv_2603_03632.networkDynamicsField`, `Papers.arxiv_2603_03632.nominalField`,
   `Papers.arxiv_2603_03632.IsContractiveOn`, and
   `Papers.arxiv_2603_03632.nominal_incremental_exp_stable`.
4. **Local/network safe sets and Network CBFs (`eq:local_safe_set`, `defi:cbfnetwork`)**:
   `Papers.arxiv_2603_03632.localSafeSet`, `Papers.arxiv_2603_03632.networkSafeSet`,
   `Papers.arxiv_2603_03632.IsNetworkCBFWithAlpha`, and
   `Papers.arxiv_2603_03632.IsNetworkCBF`.

## Main declarations

* `Papers.arxiv_2603_03632.IsExtendedClassKInf`,
  `Papers.arxiv_2603_03632.isExtendedClassKInf_mul_left`.
* `Papers.arxiv_2603_03632.IsBlockMonotone`, `Papers.arxiv_2603_03632.lpBlockSeminorm`,
  `Papers.arxiv_2603_03632.isBlockMonotone_lpBlockSeminorm`,
  `Papers.arxiv_2603_03632.blockDiagMap`, `Papers.arxiv_2603_03632.blockDiagCLM`,
  `Papers.arxiv_2603_03632.actuationGainOperator`, `Papers.arxiv_2603_03632.rieGrad`.
* `Papers.arxiv_2603_03632.networkDynamicsField`, `Papers.arxiv_2603_03632.nominalField`,
  `Papers.arxiv_2603_03632.IsContractiveOn`,
  `Papers.arxiv_2603_03632.nominal_incremental_exp_stable`.
* `Papers.arxiv_2603_03632.localSafeSet`, `Papers.arxiv_2603_03632.networkSafeSet`,
  `Papers.arxiv_2603_03632.IsNetworkCBFWithAlpha`,
  `Papers.arxiv_2603_03632.isNetworkCBFWithAlpha_iff_nominal`,
  `Papers.arxiv_2603_03632.IsNetworkCBF`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2
  (lines 225–298): `eq:network_dynamics`, `eq:network_dynamics_stacked`,
  `eq:network_nominal_cl`, `as:F`, `eq:local_safe_set`, and `defi:cbfnetwork`.

## Formalization Notes

* None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

/-! ### 1. Extended Class-$\mathcal{K}_\infty$ Functions -/

section ExtendedClassKInf

/-- An **extended class-$\mathcal{K}_\infty$ function** is a continuous strictly increasing map
`α : ℝ → ℝ` with `α 0 = 0`, `α(s) → +∞` as `s → +∞`, and `α(s) → -∞` as `s → -∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot

/-- Definitional expansion of `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α =
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot) :=
  rfl

/-- Unfolding characterization of `IsExtendedClassKInf`. -/
@[simp, grind =]
theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot :=
  Iff.rfl

namespace IsExtendedClassKInf

variable {α : ℝ → ℝ}

/-- Continuity of an extended class-$\mathcal{K}_\infty$ function on `ℝ`. -/
theorem continuous (h : IsExtendedClassKInf α) : Continuous α := h.1

/-- Normalization `α 0 = 0` of an extended class-$\mathcal{K}_\infty$ function. -/
theorem map_zero (h : IsExtendedClassKInf α) : α 0 = 0 := h.2.1

/-- Strict monotonicity of an extended class-$\mathcal{K}_\infty$ function on `ℝ`. -/
theorem strictMono (h : IsExtendedClassKInf α) : StrictMono α := h.2.2.1

/-- Divergence to `+∞` as `s → +∞`. -/
theorem tendsto_atTop (h : IsExtendedClassKInf α) : Tendsto α atTop atTop := h.2.2.2.1

/-- Divergence to `-∞` as `s → -∞`. -/
theorem tendsto_atBot (h : IsExtendedClassKInf α) : Tendsto α atBot atBot := h.2.2.2.2

/-- Restriction of an extended class-$\mathcal{K}_\infty$ function to `[0, ∞)` belongs to
`ODE.IsClassKInf`. -/
theorem isClassKInf (h : IsExtendedClassKInf α) : ODE.IsClassKInf α :=
  ⟨⟨h.continuous.continuousOn, h.map_zero, h.strictMono.strictMonoOn _⟩, h.tendsto_atTop⟩

/-- Sign preservation: `α s < 0` whenever `s < 0`. -/
theorem neg_of_neg (h : IsExtendedClassKInf α) {s : ℝ} (hs : s < 0) : α s < 0 :=
  h.map_zero ▸ h.strictMono hs

/-- Sign preservation: `0 ≤ α s` whenever `0 ≤ s`. -/
theorem nonneg_of_nonneg (h : IsExtendedClassKInf α) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ α s :=
  h.map_zero ▸ h.strictMono.monotone hs

end IsExtendedClassKInf

/-- Linear functions `s ↦ α₀ * s` with `α₀ > 0` are extended class-$\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {α₀ : ℝ} (hα₀ : 0 < α₀) :
    IsExtendedClassKInf (fun s : ℝ ↦ α₀ * s) :=
  ⟨continuous_const.mul continuous_id, mul_zero α₀,
    fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hα₀,
    Tendsto.const_mul_atTop hα₀ tendsto_id,
    Tendsto.const_mul_atBot hα₀ tendsto_id⟩

end ExtendedClassKInf

/-! ### 2. Block-Monotone Norms, Block-Diagonal Operators, and Riesz Gradients -/

section ProductNormsAndOperators

variable {N : ℕ}

/-- A seminorm `ν` on a product space `∀ i : Fin N, U i` is **block-monotone** across subsystems
if scaling each subsystem block `v i` by `θ i` with `|θ i| ≤ 1` does not increase `ν`:
`ν (fun i ↦ θ i • v i) ≤ ν v`. Every $\ell^p$ norm (`1 ≤ p ≤ ∞`) satisfies this property. -/
def IsBlockMonotone {U : Fin N → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (ν : Seminorm ℝ (∀ i, U i)) : Prop :=
  ∀ (v : ∀ i, U i) (θ : Fin N → ℝ), (∀ i, |θ i| ≤ 1) → ν (fun i ↦ θ i • v i) ≤ ν v

/-- Definitional expansion of `IsBlockMonotone`. -/
theorem isBlockMonotone_def {U : Fin N → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (ν : Seminorm ℝ (∀ i, U i)) :
    IsBlockMonotone ν =
      (∀ (v : ∀ i, U i) (θ : Fin N → ℝ), (∀ i, |θ i| ≤ 1) → ν (fun i ↦ θ i • v i) ≤ ν v) :=
  rfl

/-- Unfolding characterization of `IsBlockMonotone`. -/
@[simp, grind =]
theorem isBlockMonotone_iff {U : Fin N → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    {ν : Seminorm ℝ (∀ i, U i)} :
    IsBlockMonotone ν ↔
      ∀ (v : ∀ i, U i) (θ : Fin N → ℝ), (∀ i, |θ i| ≤ 1) → ν (fun i ↦ θ i • v i) ≤ ν v :=
  Iff.rfl

/-- The $\ell^p$ product seminorm (`1 ≤ p ≤ ∞`) on `∀ i : Fin N, E i`. -/
noncomputable def lpBlockSeminorm (E : Fin N → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) (hp : 1 ≤ p) : Seminorm ℝ (∀ i, E i) :=
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  { toFun := fun x ↦ ‖WithLp.toLp p x‖
    map_zero' := by simp
    add_le' := fun x y ↦ norm_add_le (WithLp.toLp p x) (WithLp.toLp p y)
    neg' := fun x ↦ by simp
    smul' := fun c x ↦ by
      change ‖c • WithLp.toLp p x‖ = _
      rw [norm_smul, Real.norm_eq_abs] }

/-- Evaluation formula for `lpBlockSeminorm`. -/
@[simp, grind =]
theorem lpBlockSeminorm_apply (E : Fin N → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) (hp : 1 ≤ p) (x : ∀ i, E i) :
    lpBlockSeminorm E p hp x = ‖WithLp.toLp p x‖ := rfl

instance instIsDefiniteSeminormLpBlock (E : Fin N → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsDefiniteSeminorm (lpBlockSeminorm E p hp) where
  eq_zero_of_map_zero x hx := by
    let _ : Fact (1 ≤ p) := ⟨hp⟩
    rw [lpBlockSeminorm_apply, norm_eq_zero] at hx
    exact WithLp.toLp_injective p hx

/-- Every $\ell^p$ product seminorm (`1 ≤ p ≤ ∞`) is block-monotone across subsystems. -/
theorem isBlockMonotone_lpBlockSeminorm (E : Fin N → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ℝ≥0∞) (hp : 1 ≤ p) : IsBlockMonotone (lpBlockSeminorm E p hp) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  intro v θ hθ
  rw [lpBlockSeminorm_apply, lpBlockSeminorm_apply]
  have hcomp : ∀ i : Fin N, ‖θ i • v i‖ ≤ ‖v i‖ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ i)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact ciSup_mono (Finite.bddAbove_range _) hcomp
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos ((zero_lt_one.trans_le hp).ne') hp_top
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
    exact Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hcomp i) hp_pos.le

/-- Block-diagonal linear operator `B = blkdiag(B₁, …, B_N)` acting on product vectors. -/
def blockDiagMap {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (B : ∀ i, U i →ₗ[ℝ] E i) : (∀ i, U i) →ₗ[ℝ] (∀ i, E i) where
  toFun u i := B i (u i)
  map_add' u v := funext fun i ↦ (B i).map_add (u i) (v i)
  map_smul' c u := funext fun i ↦ (B i).map_smul c (u i)

/-- Evaluation formula for `blockDiagMap`. -/
@[simp, grind =]
theorem blockDiagMap_apply {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (B : ∀ i, U i →ₗ[ℝ] E i) (u : ∀ i, U i) (i : Fin N) :
    blockDiagMap B u i = B i (u i) := rfl

/-- Continuous linear block-diagonal actuation operator
`B = blkdiag(B₁, …, B_N) : WithNorm (∀ i, U i) νU →L[ℝ] WithNorm (∀ i, E i) νE`. -/
noncomputable def blockDiagCLM {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) :
    WithNorm (∀ i, U i) νU →L[ℝ] WithNorm (∀ i, E i) νE :=
  let f : WithNorm (∀ i, U i) νU →ₗ[ℝ] WithNorm (∀ i, E i) νE :=
    { toFun := fun u ↦ ⟨blockDiagMap (fun i ↦ (B i).toLinearMap) u.val⟩
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }
  { toLinearMap := f
    cont := f.continuous_of_finiteDimensional }

/-- Componentwise evaluation formula for `blockDiagCLM`. -/
@[simp, grind =]
theorem blockDiagCLM_apply {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    (νE : Seminorm ℝ (∀ i, E i))
    (B : ∀ i, U i →L[ℝ] E i) (u : WithNorm (∀ i, U i) νU) (i : Fin N) :
    (blockDiagCLM νU νE B u).val i = B i (u.val i) := rfl

/-- Continuous linear operator `d(x) ∇h(x)ᵀ : WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, U i) νU`
mapping a state perturbation `e = (e₁, …, e_N)` to `i ↦ ⟪g i, e i⟫_ℝ • d i`. -/
noncomputable def actuationGainOperator {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, NormedAddCommGroup (U i)]
    [∀ i, NormedSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (g : ∀ i, E i) (d : ∀ i, U i) :
    WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, U i) νU :=
  let f : WithNorm (∀ i, E i) νE →ₗ[ℝ] WithNorm (∀ i, U i) νU :=
    { toFun := fun e ↦ ⟨fun i ↦ ⟪g i, e.val i⟫_ℝ • d i⟩
      map_add' := fun e₁ e₂ ↦ by
        ext i
        simp [inner_add_right, add_smul]
      map_smul' := fun c e ↦ by
        ext i
        simp [inner_smul_right, smul_smul] }
  { toLinearMap := f
    cont := f.continuous_of_finiteDimensional }

/-- Evaluation formula for `actuationGainOperator`. -/
@[simp, grind =]
theorem actuationGainOperator_apply {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, NormedAddCommGroup (U i)]
    [∀ i, NormedSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i))
    (g : ∀ i, E i) (d : ∀ i, U i) (e : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (actuationGainOperator νE νU g d e).val i = ⟪g i, e.val i⟫_ℝ • d i := rfl

/-- Riesz gradient `∇φ(x)` of a scalar function `φ : H → ℝ` on a finite-dimensional real inner
product space `H`, characterized by `⟪rieGrad φ x, v⟫_ℝ = fderiv ℝ φ x v`. -/
noncomputable def rieGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (φ : H → ℝ) (x : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ x)

/-- Defining inner-product identity `⟪rieGrad φ x, v⟫_ℝ = fderiv ℝ φ x v`. -/
@[simp]
theorem inner_rieGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (φ : H → ℝ) (x v : H) :
    ⟪rieGrad φ x, v⟫_ℝ = fderiv ℝ φ x v :=
  InnerProductSpace.toDual_symm_apply

end ProductNormsAndOperators

/-! ### 3. Network Dynamics, Contractive Nominal Closed-Loop, and Incremental Stability -/

section NominalDynamics

variable {N : ℕ}

/-- Open-loop networked dynamics vector field `f(x) + B u + w`
(`\eqref{eq:network_dynamics_stacked}`). -/
def networkDynamicsField {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i)
    (x : WithNorm (∀ i, E i) νE) (u : WithNorm (∀ i, U i) νU) (w : ∀ i, E i) :
    WithNorm (∀ i, E i) νE :=
  ⟨fun i ↦ f i x.val + B i (u.val i) + w i⟩

/-- Definitional expansion of `networkDynamicsField`. -/
theorem networkDynamicsField_def {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i)
    (x : WithNorm (∀ i, E i) νE) (u : WithNorm (∀ i, U i) νU) (w : ∀ i, E i) :
    networkDynamicsField νE νU f B x u w =
      ⟨fun i ↦ f i x.val + B i (u.val i) + w i⟩ := rfl

/-- Componentwise evaluation formula for `networkDynamicsField`. -/
@[simp, grind =]
theorem networkDynamicsField_apply {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i)
    (x : WithNorm (∀ i, E i) νE) (u : WithNorm (∀ i, U i) νU) (w : ∀ i, E i) (i : Fin N) :
    (networkDynamicsField νE νU f B x u w).val i = f i x.val + B i (u.val i) + w i := rfl

/-- Nominal closed-loop vector field `F(x) = f(x) + B κ(x)` (`\eqref{eq:network_nominal_cl}`). -/
def nominalField {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i) (κ : ∀ i, E i → U i)
    (x : WithNorm (∀ i, E i) νE) : WithNorm (∀ i, E i) νE :=
  ⟨fun i ↦ f i x.val + B i (κ i (x.val i))⟩

/-- Definitional expansion of `nominalField`. -/
theorem nominalField_def {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i) (κ : ∀ i, E i → U i)
    (x : WithNorm (∀ i, E i) νE) :
    nominalField νE f B κ x = ⟨fun i ↦ f i x.val + B i (κ i (x.val i))⟩ := rfl

/-- Componentwise evaluation formula for `nominalField`. -/
@[simp, grind =]
theorem nominalField_apply {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i) (κ : ∀ i, E i → U i)
    (x : WithNorm (∀ i, E i) νE) (i : Fin N) :
    (nominalField νE f B κ x).val i = f i x.val + B i (κ i (x.val i)) := rfl

/-- Substitution of the local nominal feedback `uᵢ = κᵢ(xᵢ)` into `networkDynamicsField` yields
`nominalField νE f B κ x + ⟨w⟩` (`\eqref{eq:network_nominal_cl}`). -/
theorem networkDynamicsField_kappa_eq {E U : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →ₗ[ℝ] E i) (κ : ∀ i, E i → U i)
    (x : WithNorm (∀ i, E i) νE) (w : ∀ i, E i) :
    networkDynamicsField νE νU f B x ⟨fun i ↦ κ i (x.val i)⟩ w =
      nominalField νE f B κ x + ⟨w⟩ := rfl

/-- Strong infinitesimal contractivity of `F` on `D` with rate `c_F < 0` (`Assumption as:F`):
`c_F < 0` and `μ(DF(x)) ≤ c_F` almost everywhere on `D`. -/
def IsContractiveOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasureSpace H]
    (D : Set H) (F : H → H) (c_F : ℝ) : Prop :=
  c_F < 0 ∧ ∀ᵐ x ∂volume.restrict D, (fderiv ℝ F x).logNorm ≤ c_F

/-- Definitional expansion of `IsContractiveOn`. -/
theorem isContractiveOn_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasureSpace H]
    (D : Set H) (F : H → H) (c_F : ℝ) :
    IsContractiveOn D F c_F =
      (c_F < 0 ∧ ∀ᵐ x ∂volume.restrict D, (fderiv ℝ F x).logNorm ≤ c_F) := rfl

/-- Unfolding characterization of `IsContractiveOn`. -/
@[simp, grind =]
theorem isContractiveOn_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasureSpace H]
    {D : Set H} {F : H → H} {c_F : ℝ} :
    IsContractiveOn D F c_F ↔
      c_F < 0 ∧ ∀ᵐ x ∂volume.restrict D, (fderiv ℝ F x).logNorm ≤ c_F := Iff.rfl

/-- **Incremental exponential stability of the nominal closed-loop system (`Assumption as:F`)**:
on an open convex domain `D`, if `F` is locally Lipschitz on `D` and `IsContractiveOn D F c_F`,
then for any disturbance `w` and any two absolutely continuous trajectories `x, y` of
`ẋ = F(x) + w` remaining in `D` on `[t₀, t₁]`,
`‖x(t) - y(t)‖ ≤ exp (c_F * (t - t₀)) * ‖x(t₀) - y(t₀)‖`. -/
theorem nominal_incremental_exp_stable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasureSpace H] [BorelSpace H]
    [Measure.IsAddHaarMeasure (volume : Measure H)]
    {D : Set H} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {F : H → H}
    (hF_lip : ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith C F s)
    {c_F : ℝ} (hcon : IsContractiveOn D F c_F) (w : H)
    {x y : ℝ → H} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hx_ac : AbsolutelyContinuousOnInterval x t₀ t₁)
    (hy_ac : AbsolutelyContinuousOnInterval y t₀ t₁)
    (hxD : ∀ t ∈ Icc t₀ t₁, x t ∈ D) (hyD : ∀ t ∈ Icc t₀ t₁, y t ∈ D)
    (hx_ode : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt x (F (x t) + w) t)
    (hy_ode : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt y (F (y t) + w) t)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖x t - y t‖ ≤ Real.exp (c_F * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  let z : ℝ → H := fun τ ↦ x τ - y τ
  have hz_ac : AbsolutelyContinuousOnInterval z t₀ t₁ := hx_ac.sub hy_ac
  let u : ℝ → ℝ := fun τ ↦ ‖z τ‖
  have hu_ac : AbsolutelyContinuousOnInterval u t₀ t₁ :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hz_ac
  have hae_deriv : ∀ᵐ τ ∂volume.restrict (Icc t₀ t₁),
      DifferentiableAt ℝ u τ → deriv u τ ≤ c_F * u τ + 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h1 := hz_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp hx_ode
    have h3 := (ae_restrict_iff' measurableSet_Icc).mp hy_ode
    filter_upwards [h1, h2, h3] with τ hz_d hτ_x hτ_y hτ_icc hu_d
    rcases eq_or_ne (z τ) 0 with hz0 | hz_ne
    · have hu0 : u τ = 0 := by simp [u, hz0]
      have hmin : IsLocalMin u τ := Filter.Eventually.of_forall fun σ ↦ by
        rw [hu0]
        exact norm_nonneg _
      rw [hmin.deriv_eq_zero, hu0, mul_zero, zero_add]
    · have hu_pos : 0 < u τ := norm_pos_iff.mpr hz_ne
      have huicc : τ ∈ uIcc t₀ t₁ := (uIcc_of_le ht₀₁).symm ▸ hτ_icc
      have hz_d' := hz_d huicc
      have hwp_eq : u τ * deriv u τ = superiorWeakPairing (deriv z τ) (z τ) :=
        norm_mul_deriv_norm_eq_weakPairing isCompatibleWeakPairing_superiorWeakPairing
          hz_d'.hasDerivAt hu_d
      have hderiv_eq : deriv z τ = F (x τ) - F (y τ) := by
        have hsub_d := (hτ_x hτ_icc).sub (hτ_y hτ_icc)
        rw [hsub_d.unique hz_d'.hasDerivAt |>.symm]
        abel
      have hwp_le : superiorWeakPairing (deriv z τ) (z τ) ≤ c_F * u τ ^ 2 := by
        rw [hderiv_eq]
        exact weakPairing_sub_le_of_ae_logNorm_le isCompatibleWeakPairing_superiorWeakPairing
          hD_open hD_conv hF_lip hcon.2 (hxD τ hτ_icc) (hyD τ hτ_icc)
      have hmul_le : deriv u τ * u τ ≤ (c_F * u τ + 0) * u τ := by
        calc deriv u τ * u τ
          _ = u τ * deriv u τ := mul_comm _ _
          _ = superiorWeakPairing (deriv z τ) (z τ) := hwp_eq
          _ ≤ c_F * u τ ^ 2 := hwp_le
          _ = (c_F * u τ + 0) * u τ := by ring
      exact le_of_mul_le_mul_right hmul_le hu_pos
  have hvoc := le_variation_of_constants_of_ae_deriv_le ht₀₁ hu_ac
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ c_F) volume t₀ t₁)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume t₀ t₁)
    hae_deriv ht
  simpa [u, z, mul_comm (t - t₀) c_F] using hvoc

end NominalDynamics

/-! ### 4. Local Safe Sets, Network Safe Set, and Network Control Barrier Functions -/

section SafeSetsAndCBF

/-- Local safe set `Sᵢ := {xᵢ | 0 ≤ hᵢ(xᵢ)}` (`\eqref{eq:local_safe_set}`). -/
def localSafeSet {Eᵢ : Type*} (hᵢ : Eᵢ → ℝ) : Set Eᵢ :=
  {xi : Eᵢ | 0 ≤ hᵢ xi}

/-- Definitional expansion of `localSafeSet`. -/
theorem localSafeSet_def {Eᵢ : Type*} (hᵢ : Eᵢ → ℝ) :
    localSafeSet hᵢ = {xi : Eᵢ | 0 ≤ hᵢ xi} := rfl

/-- Membership characterization for `localSafeSet`. -/
@[simp, grind =]
theorem mem_localSafeSet {Eᵢ : Type*} {hᵢ : Eᵢ → ℝ} {xi : Eᵢ} :
    xi ∈ localSafeSet hᵢ ↔ 0 ≤ hᵢ xi := Iff.rfl

/-- Network safe set `S := {x ∈ D | ∀ i, hᵢ(xᵢ) ≥ 0}`. -/
def networkSafeSet {N : ℕ} {E : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (h : ∀ i, E i → ℝ) : Set (WithNorm (∀ i, E i) νE) :=
  {x ∈ D | ∀ i : Fin N, x.val i ∈ localSafeSet (h i)}

/-- Definitional expansion of `networkSafeSet`. -/
theorem networkSafeSet_def {N : ℕ} {E : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (h : ∀ i, E i → ℝ) :
    networkSafeSet νE D h = {x ∈ D | ∀ i : Fin N, x.val i ∈ localSafeSet (h i)} := rfl

/-- Membership characterization for `networkSafeSet`. -/
@[simp, grind =]
theorem mem_networkSafeSet {N : ℕ} {E : Fin N → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {νE : Seminorm ℝ (∀ i, E i)} {D : Set (WithNorm (∀ i, E i) νE)}
    {h : ∀ i, E i → ℝ} {x : WithNorm (∀ i, E i) νE} :
    x ∈ networkSafeSet νE D h ↔ x ∈ D ∧ ∀ i : Fin N, 0 ≤ h i (x.val i) := Iff.rfl

/-- Network CBF condition with prescribed extended class-$\mathcal{K}_\infty$ functions `αᵢ`
(`Definition defi:cbfnetwork`). -/
def IsNetworkCBFWithAlpha {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ) : Prop :=
  (∀ i : Fin N, IsExtendedClassKInf (α i)) ∧
    ∀ x ∈ D, ∃ u : ∀ i, U i, ∀ i : Fin N,
      0 ≤ ⟪rieGrad (h i) (x.val i), f i x.val + B i (u i) + w i⟫_ℝ + α i (h i (x.val i))

/-- Definitional expansion of `IsNetworkCBFWithAlpha`. -/
theorem isNetworkCBFWithAlpha_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ) :
    IsNetworkCBFWithAlpha νE D f B w h α =
      ((∀ i : Fin N, IsExtendedClassKInf (α i)) ∧
        ∀ x ∈ D, ∃ u : ∀ i, U i, ∀ i : Fin N,
          0 ≤ ⟪rieGrad (h i) (x.val i), f i x.val + B i (u i) + w i⟫_ℝ + α i (h i (x.val i))) :=
  rfl

/-- Equivalence between `IsNetworkCBFWithAlpha` written in terms of the open-loop field `fᵢ` and the
nominal closed-loop field `Fᵢ(x) = fᵢ(x) + Bᵢ κᵢ(xᵢ)` (`Definition defi:cbfnetwork`). -/
theorem isNetworkCBFWithAlpha_iff_nominal {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} {D : Set (WithNorm (∀ i, E i) νE)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} (κ : ∀ i, E i → U i)
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ} :
    IsNetworkCBFWithAlpha νE D f B w h α ↔
      (∀ i : Fin N, IsExtendedClassKInf (α i)) ∧
        ∀ x ∈ D, ∃ v : ∀ i, U i, ∀ i : Fin N,
          0 ≤ ⟪rieGrad (h i) (x.val i),
            (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + B i (v i) + w i⟫_ℝ +
            α i (h i (x.val i)) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ u i - κ i (x.val i), fun i ↦ ?_⟩
    have heq : (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i +
        B i (u i - κ i (x.val i)) + w i = f i x.val + B i (u i) + w i := by
      simp only [nominalField_apply, ContinuousLinearMap.coe_coe, map_sub]
      abel
    rw [heq]
    exact hu i
  · refine ⟨fun i ↦ κ i (x.val i) + v i, fun i ↦ ?_⟩
    have heq : f i x.val + B i (κ i (x.val i) + v i) + w i =
        (nominalField νE f (fun j ↦ (B j).toLinearMap) κ x).val i + B i (v i) + w i := by
      simp only [nominalField_apply, ContinuousLinearMap.coe_coe, map_add]
      abel
    rw [heq]
    exact hv i

/-- Network Control Barrier Function (`Definition defi:cbfnetwork`): there exist extended
class-$\mathcal{K}_\infty$ functions `αᵢ` certifying `IsNetworkCBFWithAlpha`. -/
def IsNetworkCBF {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) : Prop :=
  ∃ α : Fin N → ℝ → ℝ, IsNetworkCBFWithAlpha νE D f B w h α

/-- Definitional expansion of `IsNetworkCBF`. -/
theorem isNetworkCBF_def {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (D : Set (WithNorm (∀ i, E i) νE))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i)
    (w : ∀ i, E i) (h : ∀ i, E i → ℝ) :
    IsNetworkCBF νE D f B w h = (∃ α : Fin N → ℝ → ℝ, IsNetworkCBFWithAlpha νE D f B w h α) := rfl

/-- Unfolding characterization of `IsNetworkCBF`. -/
@[simp, grind =]
theorem isNetworkCBF_iff {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} {D : Set (WithNorm (∀ i, E i) νE)}
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} :
    IsNetworkCBF νE D f B w h ↔ ∃ α : Fin N → ℝ → ℝ, IsNetworkCBFWithAlpha νE D f B w h α :=
  Iff.rfl

end SafeSetsAndCBF

end Papers.arxiv_2603_03632
