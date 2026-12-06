module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Binghang Lu, Zhaopeng Hao, Christian Moya, and Guang Lin, "fPINN-DeepONet: A Physics-Informed
Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations",
arXiv:2605.16594 (v1), https://arxiv.org/abs/2605.16594. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Scheme
public import PaperLib.NumericalAnalysis.CaputoDifference.L2Scheme
public import PaperLib.NumericalAnalysis.DeepOperator.PhysicsInformed
public import «Papers».arxiv_2605_16594.Benchmarks

/-!
# fPINN-DeepONet Framework for Multi-Term Time-Fractional Mixed Diffusion-Wave Equations

Formalizes Section 3 of Lu–Hao–Moya–Lin (`arXiv:2605.16594v1`) inside
`Papers.arxiv_2605_16594` on top of `DeepOperator.DeepONet`
(`PaperLib.NumericalAnalysis.DeepOperator.{Defs,PhysicsInformed}`):

1. **Continuous and discrete ($L_1$/$L_2$) residuals**: continuous two-term Caputo operator
   `fpinnContinuousOp` and residual `fpinnContinuousResidual`, discrete $L_1$/$L_2$ operator
   `fpinnDiscreteOp` and residual `fpinnDiscreteResidual`, exact difference identity, and
   $\mathcal{O}(\tau^{2-\alpha} + \tau)$ truncation estimates
   (`abs_fpinnDiscreteResidual_sub_continuous_le`,
   `abs_fpinnDiscreteResidual_deepONet_tanh_sub_continuous_le`).
2. **Loss functionals & relative $\ell^2$ error**: `fpinnResidualLoss`,
   `fpinnDiscreteResidualLoss`, `fpinnInitialLoss`, `fpinnInitialVelocityLoss`,
   `fpinnTwoTermInitialLoss`, `fpinnBoundaryLoss`, `fpinnPhysicalLoss`,
   `fpinnTwoTermPhysicalLoss`, `fpinnDiscretePhysicalLoss`, `fpinnTwoTermDiscretePhysicalLoss`,
   `fpinnDataLoss`, `fpinnTotalLoss`, `fpinnTwoTermTotalLoss`, `fpinnDiscreteTotalLoss`,
   `fpinnTwoTermDiscreteTotalLoss`, and `fpinnRelativeError`, bridged to
   `DeepOperator.piDeepONetPhysicalLoss` and `DeepOperator.piDeepONetTotalLoss`, with
   nonnegativity, exact-zero characterizations, `IsMinOn` optimality, and relative error control.
3. **Algorithms 1 & 2 (fixed- and variable-order frameworks)**: `SensorDeepONet`,
   `fixedOrderDeepONetPred`, `fixedOrderApproxForcing`, `fixedOrderEpochObjective`,
   `pairOrderInput`, `variableOrderDeepONetPred`, `variableOrderApproxForcing`,
   `variableOrderEpochObjective`, decoupled $C^\infty$ smoothness for discontinuous `(α, β)`,
   constant-order reduction, monotone epoch descent, and intended-domain non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2605_16594.fpinnContinuousOp`,
  `Papers.arxiv_2605_16594.fpinnContinuousResidual`,
  `Papers.arxiv_2605_16594.fpinnDiscreteOp`, `Papers.arxiv_2605_16594.fpinnDiscreteResidual`,
  `Papers.arxiv_2605_16594.fpinnContinuousResidual_sub_discreteResidual`,
  `Papers.arxiv_2605_16594.abs_fpinnDiscreteResidual_sub_continuous_le`,
  `Papers.arxiv_2605_16594.abs_fpinnDiscreteResidual_deepONet_tanh_sub_continuous_le`.
- `Papers.arxiv_2605_16594.fpinnResidualLoss`,
  `Papers.arxiv_2605_16594.fpinnDiscreteResidualLoss`,
  `Papers.arxiv_2605_16594.fpinnInitialLoss`, `Papers.arxiv_2605_16594.fpinnInitialVelocityLoss`,
  `Papers.arxiv_2605_16594.fpinnTwoTermInitialLoss`,
  `Papers.arxiv_2605_16594.fpinnBoundaryLoss`, `Papers.arxiv_2605_16594.fpinnPhysicalLoss`,
  `Papers.arxiv_2605_16594.fpinnTwoTermPhysicalLoss`,
  `Papers.arxiv_2605_16594.fpinnDiscretePhysicalLoss`,
  `Papers.arxiv_2605_16594.fpinnTwoTermDiscretePhysicalLoss`,
  `Papers.arxiv_2605_16594.fpinnDataLoss`, `Papers.arxiv_2605_16594.fpinnTotalLoss`,
  `Papers.arxiv_2605_16594.fpinnTwoTermTotalLoss`,
  `Papers.arxiv_2605_16594.fpinnDiscreteTotalLoss`,
  `Papers.arxiv_2605_16594.fpinnTwoTermDiscreteTotalLoss`,
  `Papers.arxiv_2605_16594.fpinnRelativeError`,
  `Papers.arxiv_2605_16594.fpinnTotalLoss_eq_zero_iff`,
  `Papers.arxiv_2605_16594.fpinnTwoTermTotalLoss_eq_zero_iff`,
  `Papers.arxiv_2605_16594.isMinOn_fpinnTotalLoss_of_exact`,
  `Papers.arxiv_2605_16594.isMinOn_fpinnTwoTermTotalLoss_of_exact`,
  `Papers.arxiv_2605_16594.fpinnRelativeError_le_of_totalLoss`,
  `Papers.arxiv_2605_16594.fpinnRelativeError_le_of_twoTermTotalLoss`.
- `Papers.arxiv_2605_16594.SensorDeepONet`,
  `Papers.arxiv_2605_16594.fixedOrderDeepONetPred`,
  `Papers.arxiv_2605_16594.fixedOrderApproxForcing`,
  `Papers.arxiv_2605_16594.fixedOrderEpochObjective`,
  `Papers.arxiv_2605_16594.contDiff_fixedOrderDeepONetPred`,
  `Papers.arxiv_2605_16594.fixedOrderDeepONetPred_congr_sensors`,
  `Papers.arxiv_2605_16594.fixedOrderEpoch_iterate_le`.
- `Papers.arxiv_2605_16594.pairOrderInput`,
  `Papers.arxiv_2605_16594.variableOrderDeepONetPred`,
  `Papers.arxiv_2605_16594.variableOrderApproxForcing`,
  `Papers.arxiv_2605_16594.variableOrderEpochObjective`,
  `Papers.arxiv_2605_16594.contDiff_variableOrderDeepONetPred_tanh`,
  `Papers.arxiv_2605_16594.variableOrderEpochObjective_eq_fixedOrderEpochObjective_of_const`,
  `Papers.arxiv_2605_16594.variableOrderEpoch_iterate_le`,
  `Papers.arxiv_2605_16594.exists_smooth_variableOrderDeepONetPred_of_discontinuous_orders`,
  `Papers.arxiv_2605_16594.exists_exact_and_perturbed_fpinnTotalLoss_and_epoch_step`,
  `Papers.arxiv_2605_16594.exists_exact_and_perturbed_fpinnTwoTermTotalLoss`.

## Source correspondence

From `main_arxiv.tex` (Section 3, `arXiv:2605.16594v1`):
- Fig. 1 and surrounding displays (Section 3): `SensorDeepONet`,
  `fpinnContinuousOp`, `fpinnContinuousResidual`, `fpinnDiscreteOp`, `fpinnDiscreteResidual`,
  `abs_fpinnDiscreteResidual_sub_continuous_le`,
  `abs_fpinnDiscreteResidual_deepONet_tanh_sub_continuous_le`, `fpinnResidualLoss`,
  `fpinnDiscreteResidualLoss`, `fpinnInitialLoss`, `fpinnInitialVelocityLoss`,
  `fpinnTwoTermInitialLoss`, `fpinnBoundaryLoss`, `fpinnPhysicalLoss`,
  `fpinnTwoTermPhysicalLoss`, `fpinnDiscretePhysicalLoss`, `fpinnTwoTermDiscretePhysicalLoss`,
  `fpinnDataLoss`.
- Eq. (32) (Section 3 total loss): `fpinnTotalLoss`, `fpinnTwoTermTotalLoss`,
  `fpinnDiscreteTotalLoss`, `fpinnTwoTermDiscreteTotalLoss`, `fpinnTotalLoss_nonneg`,
  `fpinnTotalLoss_eq_zero_iff`, `fpinnTwoTermTotalLoss_eq_zero_iff`,
  `isMinOn_fpinnTotalLoss_of_exact`, `isMinOn_fpinnTwoTermTotalLoss_of_exact`.
- Eq. (33) (Section 3 relative error): `fpinnRelativeError`, `fpinnRelativeError_nonneg`,
  `fpinnRelativeError_le_of_totalLoss`, `fpinnRelativeError_le_of_discreteTotalLoss`,
  `fpinnRelativeError_le_of_twoTermTotalLoss`,
  `fpinnRelativeError_le_of_twoTermDiscreteTotalLoss`.
- Algorithm 1 (Section 3): `fixedOrderDeepONetPred`, `fixedOrderApproxForcing`,
  `fixedOrderEpochObjective`, `contDiff_fixedOrderDeepONetPred`,
  `fixedOrderDeepONetPred_congr_sensors`, `fixedOrderEpoch_iterate_le`.
- Algorithm 2 (Section 3): `pairOrderInput`, `variableOrderDeepONetPred`,
  `variableOrderApproxForcing`, `variableOrderEpochObjective`,
  `contDiff_variableOrderDeepONetPred_tanh`,
  `variableOrderEpochObjective_eq_fixedOrderEpochObjective_of_const`,
  `variableOrderEpoch_iterate_le`,
  `exists_smooth_variableOrderDeepONetPred_of_discontinuous_orders`,
  `exists_exact_and_perturbed_fpinnTotalLoss_and_epoch_step`,
  `exists_exact_and_perturbed_fpinnTwoTermTotalLoss`.

## Formalization Notes

- Section 3 prose (`main_arxiv.tex`) states only $u(x, 0)$ for the initial condition loss
  $\mathcal{L}_{ic}$, which `fpinnInitialLoss` / `fpinnPhysicalLoss` / `fpinnTotalLoss` formalize
  directly (bridging to `DeepOperator.piDeepONetPhysicalLoss` and `piDeepONetTotalLoss`).
  For general superdiffusive orders $\beta \in (1, 2)$ in Section 2 Eq. (2), which
  also prescribes $u_t(x, 0) = \phi_1(x)$, `fpinnInitialVelocityLoss`, `fpinnTwoTermInitialLoss`,
  `fpinnTwoTermPhysicalLoss`, `fpinnTwoTermTotalLoss`, `fpinnTwoTermDiscretePhysicalLoss`, and
  `fpinnTwoTermDiscreteTotalLoss` incorporate the matching derivative-trace initial-velocity
  penalty.
-/

public section

open NeuralNetwork DeepOperator

namespace Papers.arxiv_2605_16594

/-! ### Sensor-Equipped Scalar DeepONet Adapter on Canonical `DeepOperator.DeepONet` -/

section SensorArchitecture

/-- Sensor-equipped scalar Deep Operator Network on input domain `X`, pairing `m` sensor
locations `sensors : Fin m → X` with a canonical `DeepOperator.DeepONet m d 1 q`. -/
@[ext]
structure SensorDeepONet (X : Type*) (m d q : ℕ) where
  /-- Fixed sensor locations `s₀, ..., s_{m - 1} ∈ X` discretizing the branch input function. -/
  sensors : Fin m → X
  /-- Canonical scalar-output `DeepOperator.DeepONet` mapping encoded sensor values and query
  coordinates to scalar predictions. -/
  net : DeepOperator.DeepONet m d 1 q

namespace SensorDeepONet

variable {X : Type*} {m d q : ℕ}

/-- Discretize an input function `u : X → ℝ` at the `m` sensor locations of `S`. -/
@[expose] def encode (S : SensorDeepONet X m d q) (u : X → ℝ) : Fin m → ℝ :=
  fun j ↦ u (S.sensors j)
/-- Definitional expansion of `SensorDeepONet.encode`. -/
theorem encode_def (S : SensorDeepONet X m d q) (u : X → ℝ) :
    S.encode u = fun j ↦ u (S.sensors j) := rfl

@[simp, grind =]
lemma encode_apply (S : SensorDeepONet X m d q) (u : X → ℝ) (j : Fin m) :
    S.encode u j = u (S.sensors j) := rfl

/-- Sensor encoding depends only on the values of `u` at `S.sensors`. -/
theorem encode_congr (S : SensorDeepONet X m d q) {u₁ u₂ : X → ℝ}
    (h : ∀ j, u₁ (S.sensors j) = u₂ (S.sensors j)) :
    S.encode u₁ = S.encode u₂ := by rw [S.encode_def u₁, S.encode_def u₂]; exact funext h

/-- `(1 + 1)`-dimensional spatiotemporal scalar prediction `G_θ(u)(x, t)` of `S` with scalar
activation `a : ℝ → ℝ`. -/
@[expose] def evalSpaceTime1D (S : SensorDeepONet X m 2 q) (a : ℝ → ℝ) (u : X → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  S.net.evalScalarSpaceTime a (S.encode u) p
/-- Definitional expansion of `SensorDeepONet.evalSpaceTime1D`. -/
theorem evalSpaceTime1D_def (S : SensorDeepONet X m 2 q) (a : ℝ → ℝ) (u : X → ℝ) (p : ℝ × ℝ) :
    S.evalSpaceTime1D a u p = S.net.evalScalarSpaceTime a (S.encode u) p := rfl

@[simp, grind =]
lemma evalSpaceTime1D_apply (S : SensorDeepONet X m 2 q) (a : ℝ → ℝ) (u : X → ℝ) (x t : ℝ) :
    S.evalSpaceTime1D a u (x, t) =
      S.net.evalScalarSpaceTime a (S.encode u) (x, t) := rfl

/-- Sensor locality for `SensorDeepONet.evalSpaceTime1D`. -/
theorem evalSpaceTime1D_congr_sensors (S : SensorDeepONet X m 2 q) (a : ℝ → ℝ) {u₁ u₂ : X → ℝ}
    (h : ∀ j, u₁ (S.sensors j) = u₂ (S.sensors j)) :
    S.evalSpaceTime1D a u₁ = S.evalSpaceTime1D a u₂ := by
  ext p
  rw [evalSpaceTime1D_def, evalSpaceTime1D_def, S.encode_congr h]

/-- Spatiotemporal `ContDiff ℝ k` smoothness of `S.evalSpaceTime1D a u` whenever
`ContDiff ℝ k a`. -/
theorem contDiff_evalSpaceTime1D (S : SensorDeepONet X m 2 q) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (u : X → ℝ) :
    ContDiff ℝ k (S.evalSpaceTime1D a u) :=
  S.net.contDiff_evalScalarSpaceTime ha (S.encode u)

/-- Every `Real.tanh`-activated `SensorDeepONet` produces a $C^\infty$ field on `ℝ × ℝ`. -/
theorem contDiff_evalSpaceTime1D_tanh (S : SensorDeepONet X m 2 q) {k : WithTop ℕ∞} (u : X → ℝ) :
    ContDiff ℝ k (S.evalSpaceTime1D Real.tanh u) :=
  S.net.contDiff_evalScalarSpaceTime_tanh (S.encode u)

/-- Construct a single-layer branch and trunk `SensorDeepONet X m d q` on canonical
`DeepOperator.DeepONet`. -/
@[expose] def singleLayer (sensors : Fin m → X) (Lb : AffineLayer m q) (Lt : AffineLayer d q) :
    SensorDeepONet X m d q where
  sensors := sensors
  net :=
    { branch := ⟨m, 1 * q, (ANNChain.single Lb).cast rfl (Nat.one_mul q).symm⟩
      trunk := ⟨d, 1 * q, (ANNChain.single Lt).cast rfl (Nat.one_mul q).symm⟩
      branch_inDim := rfl
      trunk_inDim := rfl
      branch_outDim := rfl
      trunk_outDim := rfl }

attribute [nolint defsWithUnderscore] sensors net encode evalSpaceTime1D singleLayer

end SensorDeepONet

end SensorArchitecture

/-! ### Continuous and Discrete ($L_1$ and Modified $L_2$) Two-Term FPDE Residuals -/

section Residuals

/-- Continuous two-term variable-order time-fractional mixed diffusion-wave operator
`K₁ * {}_0^C D_t^α u(x, t) + K₂ * {}_0^C D_t^{2, β} u(x, t) - ∂_x^2 u(x, t)` on `ℝ × ℝ`. -/
@[expose] noncomputable def fpinnContinuousOp (K₁ K₂ : ℝ) (α β : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  K₁ * MeasureTheory.caputoDeriv (α p) 0 (fun s ↦ u (p.1, s)) p.2 +
    K₂ * MeasureTheory.caputoDerivOrder 2 (β p) 0 (fun s ↦ u (p.1, s)) p.2 -
    iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) p.1
/-- Definitional expansion of `fpinnContinuousOp`. -/
theorem fpinnContinuousOp_def (K₁ K₂ : ℝ) (α β : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fpinnContinuousOp K₁ K₂ α β u p =
      K₁ * MeasureTheory.caputoDeriv (α p) 0 (fun s ↦ u (p.1, s)) p.2 +
        K₂ * MeasureTheory.caputoDerivOrder 2 (β p) 0 (fun s ↦ u (p.1, s)) p.2 -
        iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) p.1 := rfl

/-- Pointwise continuous two-term fPINN PDE residual
`K₁ * {}_0^C D_t^α u(x, t) + K₂ * {}_0^C D_t^{2, β} u(x, t) - ∂_x^2 u(x, t) - f(x, t)`. -/
@[expose] noncomputable def fpinnContinuousResidual (K₁ K₂ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  K₁ * MeasureTheory.caputoDeriv (α p) 0 (fun s ↦ u (p.1, s)) p.2 +
    K₂ * MeasureTheory.caputoDerivOrder 2 (β p) 0 (fun s ↦ u (p.1, s)) p.2 -
    iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) p.1 - f p
/-- Definitional expansion of `fpinnContinuousResidual`. -/
theorem fpinnContinuousResidual_def (K₁ K₂ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fpinnContinuousResidual K₁ K₂ α β f u p =
      K₁ * MeasureTheory.caputoDeriv (α p) 0 (fun s ↦ u (p.1, s)) p.2 +
        K₂ * MeasureTheory.caputoDerivOrder 2 (β p) 0 (fun s ↦ u (p.1, s)) p.2 -
        iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) p.1 - f p := rfl

@[simp, grind =]
theorem fpinnContinuousResidual_apply (K₁ K₂ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fpinnContinuousResidual K₁ K₂ α β f u p =
      K₁ * MeasureTheory.caputoDeriv (α p) 0 (fun s ↦ u (p.1, s)) p.2 +
        K₂ * MeasureTheory.caputoDerivOrder 2 (β p) 0 (fun s ↦ u (p.1, s)) p.2 -
        iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) p.1 - f p := rfl

/-- Bridge identifying `fpinnContinuousResidual` with `physicsResidual (fpinnContinuousOp ...)`. -/
theorem fpinnContinuousResidual_eq_physicsResidual (K₁ K₂ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    fpinnContinuousResidual K₁ K₂ α β f u p =
      physicsResidual (fpinnContinuousOp K₁ K₂ α β) f u p := by
  rw [fpinnContinuousResidual_def, physicsResidual_apply, fpinnContinuousOp_def]

/-- Discrete $L_1$/modified-$L_2$ fPINN operator at `(q.1, q.2 * τ)` using exact spatial second
differentiation `iteratedDeriv 2` and initial velocity `deriv (fun s ↦ u (q.1, s)) 0`. -/
@[expose] noncomputable def fpinnDiscreteOp (K₁ K₂ τ : ℝ) (α β : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (q : ℝ × ℕ) : ℝ :=
  let p : ℝ × ℝ := (q.1, (q.2 : ℝ) * τ)
  K₁ * NumericalAnalysis.caputoL1Diff (α p) τ (fun k ↦ u (q.1, (k : ℝ) * τ)) q.2 +
    K₂ * NumericalAnalysis.caputoL2Approx (β p) τ (fun k ↦ u (q.1, (k : ℝ) * τ))
      (deriv (fun s ↦ u (q.1, s)) 0) q.2 -
    iteratedDeriv 2 (fun ξ ↦ u (ξ, p.2)) q.1
/-- Definitional expansion of `fpinnDiscreteOp`. -/
theorem fpinnDiscreteOp_def (K₁ K₂ τ : ℝ) (α β : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℕ) :
    fpinnDiscreteOp K₁ K₂ τ α β u q =
      K₁ * NumericalAnalysis.caputoL1Diff (α (q.1, (q.2 : ℝ) * τ)) τ
          (fun k ↦ u (q.1, (k : ℝ) * τ)) q.2 +
        K₂ * NumericalAnalysis.caputoL2Approx (β (q.1, (q.2 : ℝ) * τ)) τ
          (fun k ↦ u (q.1, (k : ℝ) * τ)) (deriv (fun s ↦ u (q.1, s)) 0) q.2 -
        iteratedDeriv 2 (fun ξ ↦ u (ξ, (q.2 : ℝ) * τ)) q.1 := rfl

/-- Discrete $L_1$/modified-$L_2$ fPINN physics residual at `(x, n)`. -/
@[expose] noncomputable def fpinnDiscreteResidual (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℕ) : ℝ :=
  fpinnDiscreteOp K₁ K₂ τ α β u q - f (q.1, (q.2 : ℝ) * τ)
/-- Definitional expansion of `fpinnDiscreteResidual`. -/
theorem fpinnDiscreteResidual_def (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℕ) :
    fpinnDiscreteResidual K₁ K₂ τ α β f u q =
      fpinnDiscreteOp K₁ K₂ τ α β u q - f (q.1, (q.2 : ℝ) * τ) := rfl

@[simp, grind =]
theorem fpinnDiscreteResidual_apply (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (q : ℝ × ℕ) :
    fpinnDiscreteResidual K₁ K₂ τ α β f u q =
      K₁ * NumericalAnalysis.caputoL1Diff (α (q.1, (q.2 : ℝ) * τ)) τ
          (fun k ↦ u (q.1, (k : ℝ) * τ)) q.2 +
        K₂ * NumericalAnalysis.caputoL2Approx (β (q.1, (q.2 : ℝ) * τ)) τ
          (fun k ↦ u (q.1, (k : ℝ) * τ)) (deriv (fun s ↦ u (q.1, s)) 0) q.2 -
        iteratedDeriv 2 (fun ξ ↦ u (ξ, (q.2 : ℝ) * τ)) q.1 -
        f (q.1, (q.2 : ℝ) * τ) := rfl

/-- Exact residual decomposition: when `s ↦ u (x, s)` is differentiable at `0`, the spatial
second derivative and forcing `f` cancel identically between continuous and discrete residuals. -/
theorem fpinnContinuousResidual_sub_discreteResidual (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    {u : ℝ × ℝ → ℝ} {x : ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u (x, s)) 0) (n : ℕ) :
    fpinnContinuousResidual K₁ K₂ α β f u (x, (n : ℝ) * τ) -
        fpinnDiscreteResidual K₁ K₂ τ α β f u (x, n) =
      K₁ * NumericalAnalysis.caputoL1Residual (α (x, (n : ℝ) * τ)) τ (fun s ↦ u (x, s)) n +
        K₂ * NumericalAnalysis.caputoL2Residual (β (x, (n : ℝ) * τ)) τ (fun s ↦ u (x, s)) n := by
  rw [fpinnContinuousResidual_apply, fpinnDiscreteResidual_apply,
    NumericalAnalysis.caputoL1Residual_def,
    NumericalAnalysis.caputoL2Residual_eq_of_differentiableAt _ _ hu0 n,
    NumericalAnalysis.caputoL2Approx_def]
  ring

/-- Quantitative $\mathcal{O}(\tau^{2 - \alpha} + \tau)$ truncation error bound between the
discrete $L_1$/modified-$L_2$ fPINN residual and the continuous two-term FPDE residual for
$0 < \alpha(x, n\tau) < 1$ and $\beta(x, n\tau) < 2$ (in particular $1 < \beta(x, n\tau) < 2$),
$\tau > 0$, $n \ge 1$, and any field with $s \mapsto u(x, s)$ of class $C^3$. -/
theorem abs_fpinnDiscreteResidual_sub_continuous_le (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    {u : ℝ × ℝ → ℝ} {x : ℝ} (hu : ContDiff ℝ 3 (fun s ↦ u (x, s))) {n : ℕ}
    (hn : 1 ≤ n) (hτ : 0 < τ) (hα0 : 0 < α (x, (n : ℝ) * τ))
    (hα1 : α (x, (n : ℝ) * τ) < 1) (hβ : β (x, (n : ℝ) * τ) < 2) :
    |fpinnDiscreteResidual K₁ K₂ τ α β f u (x, n) -
        fpinnContinuousResidual K₁ K₂ α β f u (x, (n : ℝ) * τ)| ≤
      |K₁| * NumericalAnalysis.caputoL1ErrorConst (α (x, (n : ℝ) * τ)) *
          sSup ((fun s ↦ |iteratedDeriv 2 (fun t ↦ u (x, t)) s|) ''
            Set.Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α (x, (n : ℝ) * τ)) +
        |K₂| * (9 * ((n : ℝ) * τ) ^ (2 - β (x, (n : ℝ) * τ)) /
          Real.Gamma (3 - β (x, (n : ℝ) * τ))) *
          sSup ((fun s ↦ |iteratedDeriv 3 (fun t ↦ u (x, t)) s|) ''
            Set.Icc 0 ((n : ℝ) * τ)) * τ := by
  let v : ℝ → ℝ := fun s ↦ u (x, s)
  let T : ℝ := (n : ℝ) * τ
  let p : ℝ × ℝ := (x, T)
  have hu0 : DifferentiableAt ℝ v 0 := hu.differentiable (by norm_num) 0
  have hv2 : ContDiff ℝ 2 v := hu.of_le (by norm_num)
  have hl1 := NumericalAnalysis.abs_caputoL1Residual_le hα0 hα1 hτ hn hv2
  have hv3_cont : Continuous (fun s ↦ |iteratedDeriv 3 v s|) :=
    (hu.continuous_iteratedDeriv 3 le_rfl).abs
  have hl2_raw := NumericalAnalysis.abs_caputoL2Residual_le hβ hτ hn hv2.contDiffOn
    hu.contDiffOn (hv3_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have hbdd3 : BddAbove ((fun s ↦ |iteratedDeriv 3 v s|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image hv3_cont).bddAbove
  let M₃ : ℝ := sSup ((fun s ↦ |iteratedDeriv 3 v s|) '' Set.Icc 0 T)
  have hsup_le : (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (by omega))
      (fun k ↦ ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|) ≤ M₃ := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
    have hle_on : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)| ≤ M₃ := fun θ hθ ↦ by
      refine le_csSup hbdd3 (Set.mem_image_of_mem _
        ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg k) hτ.le) (mul_nonneg hθ.1 hτ.le), ?_⟩)
      calc (k : ℝ) * τ + θ * τ ≤ (k : ℝ) * τ + 1 * τ := by gcongr; exact hθ.2
        _ = ((k + 1 : ℕ) : ℝ) * τ := by push_cast; ring
        _ ≤ T := mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hτ.le
    calc ∫ θ in (0 : ℝ)..1, |iteratedDeriv 3 v ((k : ℝ) * τ + θ * τ)|
        ≤ ∫ _ in (0 : ℝ)..1, M₃ := intervalIntegral.integral_mono_on zero_le_one
          ((hv3_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
          intervalIntegrable_const hle_on
      _ = M₃ := by simp
  have hT_nonneg : 0 ≤ T := by positivity
  have hG3 : 0 < Real.Gamma (3 - β p) := Real.Gamma_pos_of_pos (by linarith)
  have hcoeff_nonneg : 0 ≤ 9 * T ^ (2 - β p) / Real.Gamma (3 - β p) := by positivity
  have hl2 : |NumericalAnalysis.caputoL2Residual (β p) τ v n| ≤
      9 * T ^ (2 - β p) / Real.Gamma (3 - β p) * M₃ * τ :=
    hl2_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup_le hcoeff_nonneg) hτ.le)
  rw [abs_sub_comm, fpinnContinuousResidual_sub_discreteResidual K₁ K₂ τ α β f hu0 n]
  calc |K₁ * NumericalAnalysis.caputoL1Residual (α p) τ v n +
          K₂ * NumericalAnalysis.caputoL2Residual (β p) τ v n|
      ≤ |K₁| * |NumericalAnalysis.caputoL1Residual (α p) τ v n| +
          |K₂| * |NumericalAnalysis.caputoL2Residual (β p) τ v n| := by
        simpa [abs_mul] using abs_add_le
          (K₁ * NumericalAnalysis.caputoL1Residual (α p) τ v n)
          (K₂ * NumericalAnalysis.caputoL2Residual (β p) τ v n)
    _ ≤ |K₁| * (NumericalAnalysis.caputoL1ErrorConst (α p) *
            sSup ((fun s ↦ |iteratedDeriv 2 v s|) '' Set.Icc 0 T) * τ ^ (2 - α p)) +
          |K₂| * (9 * T ^ (2 - β p) / Real.Gamma (3 - β p) * M₃ * τ) :=
        add_le_add (mul_le_mul_of_nonneg_left hl1 (abs_nonneg K₁))
          (mul_le_mul_of_nonneg_left hl2 (abs_nonneg K₂))
    _ = _ := by ring

/-- Consistency bound specialized to `Real.tanh`-activated spatiotemporal `SensorDeepONet`
predictions with no regularity assumption on `S` or `branchInput`. -/
theorem abs_fpinnDiscreteResidual_deepONet_tanh_sub_continuous_le
    {X : Type*} {m q : ℕ} (K₁ K₂ τ : ℝ) (α β f : ℝ × ℝ → ℝ)
    (S : SensorDeepONet X m 2 q) (branchInput : X → ℝ) (x : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hτ : 0 < τ) (hα0 : 0 < α (x, (n : ℝ) * τ))
    (hα1 : α (x, (n : ℝ) * τ) < 1) (hβ : β (x, (n : ℝ) * τ) < 2) :
    |fpinnDiscreteResidual K₁ K₂ τ α β f
          (S.evalSpaceTime1D Real.tanh branchInput) (x, n) -
        fpinnContinuousResidual K₁ K₂ α β f
          (S.evalSpaceTime1D Real.tanh branchInput) (x, (n : ℝ) * τ)| ≤
      |K₁| * NumericalAnalysis.caputoL1ErrorConst (α (x, (n : ℝ) * τ)) *
          sSup ((fun s ↦ |iteratedDeriv 2
            (fun t ↦ S.evalSpaceTime1D Real.tanh branchInput (x, t)) s|) ''
            Set.Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α (x, (n : ℝ) * τ)) +
        |K₂| * (9 * ((n : ℝ) * τ) ^ (2 - β (x, (n : ℝ) * τ)) /
          Real.Gamma (3 - β (x, (n : ℝ) * τ))) *
          sSup ((fun s ↦ |iteratedDeriv 3
            (fun t ↦ S.evalSpaceTime1D Real.tanh branchInput (x, t)) s|) ''
            Set.Icc 0 ((n : ℝ) * τ)) * τ := by
  have hsmooth : ContDiff ℝ ⊤
      (fun t : ℝ ↦ S.evalSpaceTime1D Real.tanh branchInput (x, t)) :=
    (S.contDiff_evalSpaceTime1D_tanh (k := ⊤) branchInput).comp
      (contDiff_const.prodMk contDiff_id)
  exact abs_fpinnDiscreteResidual_sub_continuous_le K₁ K₂ τ α β f
    (hsmooth.of_le le_top) hn hτ hα0 hα1 hβ

end Residuals

/-! ### Section 3 Loss Functionals and Relative $\ell^2$ Error Bridges -/

section LossFunctionals

variable {ι_res ι_ic ι_bc ι_d : Type*}
variable [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]

private lemma meanSqReal_nonneg {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    0 ≤ (∑ i : ι, (g i) ^ 2) / (Fintype.card ι : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

private lemma meanSqReal_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    (∑ i : ι, (g i) ^ 2) / (Fintype.card ι : ℝ) = 0 ↔ ∀ i, g i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [div_eq_zero_iff, or_iff_left hcard, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff]

section BasicLosses

variable (K₁ K₂ τ : ℝ) (α β f φ_ic φ_bc : ℝ × ℝ → ℝ)
variable (pts_res : ι_res → ℝ × ℝ) (pts_disc : ι_res → ℝ × ℕ)
variable (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
variable (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (u : ℝ × ℝ → ℝ)

/-- Continuous fPINN PDE residual loss `L_res(u)` on `pts_res` (`0` when `ι_res` is empty). -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnResidualLoss : ℝ :=
  physicsLoss (fpinnContinuousOp K₁ K₂ α β) f pts_res u
/-- Definitional expansion of `fpinnResidualLoss`. -/
theorem fpinnResidualLoss_def :
    fpinnResidualLoss K₁ K₂ α β f pts_res u =
      physicsLoss (fpinnContinuousOp K₁ K₂ α β) f pts_res u := rfl
/-- Mean-squared expansion of `fpinnResidualLoss` in terms of `fpinnContinuousResidual`. -/
theorem fpinnResidualLoss_eq_mean_sq :
    fpinnResidualLoss K₁ K₂ α β f pts_res u =
      (∑ i : ι_res, (fpinnContinuousResidual K₁ K₂ α β f u (pts_res i)) ^ 2) /
        (Fintype.card ι_res : ℝ) := by
  rw [fpinnResidualLoss_def, physicsLoss_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, fpinnContinuousResidual_eq_physicsResidual]
/-- `fpinnResidualLoss` is always nonnegative. -/
theorem fpinnResidualLoss_nonneg : 0 ≤ fpinnResidualLoss K₁ K₂ α β f pts_res u :=
  physicsLoss_nonneg _ f pts_res u

/-- Discrete $L_1$/modified-$L_2$ fPINN PDE residual MSE loss on `pts_disc : ι_res → ℝ × ℕ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnDiscreteResidualLoss : ℝ :=
  (∑ i : ι_res, (fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i)) ^ 2) /
    (Fintype.card ι_res : ℝ)
/-- Definitional expansion of `fpinnDiscreteResidualLoss`. -/
theorem fpinnDiscreteResidualLoss_def :
    fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u =
      (∑ i : ι_res, (fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i)) ^ 2) /
        (Fintype.card ι_res : ℝ) := rfl
/-- `fpinnDiscreteResidualLoss` is always nonnegative. -/
theorem fpinnDiscreteResidualLoss_nonneg :
    0 ≤ fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u := meanSqReal_nonneg _
/-- Exact-zero characterization for `fpinnDiscreteResidualLoss` on a nonempty grid. -/
theorem fpinnDiscreteResidualLoss_eq_zero_iff [Nonempty ι_res] :
    fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u = 0 ↔
      ∀ i, fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i) = 0 := meanSqReal_eq_zero_iff _

/-- Initial-condition MSE loss `L_ic(u)` via `dirichletBoundaryLoss`. -/
@[expose] noncomputable def fpinnInitialLoss : ℝ := dirichletBoundaryLoss φ_ic pts_ic u
/-- Definitional expansion of `fpinnInitialLoss`. -/
theorem fpinnInitialLoss_def :
    fpinnInitialLoss φ_ic pts_ic u = dirichletBoundaryLoss φ_ic pts_ic u := rfl
/-- `fpinnInitialLoss` is always nonnegative. -/
theorem fpinnInitialLoss_nonneg : 0 ≤ fpinnInitialLoss φ_ic pts_ic u :=
  dirichletBoundaryLoss_nonneg φ_ic pts_ic u

/-- Initial-velocity MSE loss `L_{ic,1}(u)` penalizing $u_t(x, t) = \phi_1(x, t)$ on `pts_ic1`,
complementing `fpinnInitialLoss` for the superdiffusive initial velocity condition $u_t(x, 0) =
\phi_1(x)$ in Section 2 Eq. (2) ($\beta \in (1, 2)$). -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnInitialVelocityLoss
    {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic1 : ℝ × ℝ → ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  boundaryLoss (fun v p ↦ deriv (fun s ↦ v (p.1, s)) p.2) φ_ic1 pts_ic1 u
/-- Definitional expansion of `fpinnInitialVelocityLoss`. -/
theorem fpinnInitialVelocityLoss_def {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic1 : ℝ × ℝ → ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    fpinnInitialVelocityLoss φ_ic1 pts_ic1 u =
      boundaryLoss (fun v p ↦ deriv (fun s ↦ v (p.1, s)) p.2) φ_ic1 pts_ic1 u := rfl
/-- `fpinnInitialVelocityLoss` is always nonnegative. -/
theorem fpinnInitialVelocityLoss_nonneg {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic1 : ℝ × ℝ → ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    0 ≤ fpinnInitialVelocityLoss φ_ic1 pts_ic1 u :=
  boundaryLoss_nonneg _ φ_ic1 pts_ic1 u
/-- Exact-zero characterization for `fpinnInitialVelocityLoss` on nonempty collocation points. -/
theorem fpinnInitialVelocityLoss_eq_zero_iff {ι_ic1 : Type*} [Fintype ι_ic1] [Nonempty ι_ic1]
    (φ_ic1 : ℝ × ℝ → ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    fpinnInitialVelocityLoss φ_ic1 pts_ic1 u = 0 ↔
      ∀ j, deriv (fun s ↦ u ((pts_ic1 j).1, s)) (pts_ic1 j).2 = φ_ic1 (pts_ic1 j) := by
  rw [fpinnInitialVelocityLoss_def, boundaryLoss_eq_zero_iff]

/-- Combined two-term initial-condition MSE loss `fpinnInitialLoss + fpinnInitialVelocityLoss`
encoding both $u(x, 0) = \phi_0(x)$ and $u_t(x, 0) = \phi_1(x)$ for general $\beta \in (1, 2)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTwoTermInitialLoss
    {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic0 φ_ic1 : ℝ × ℝ → ℝ) (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ)
    (u : ℝ × ℝ → ℝ) : ℝ :=
  fpinnInitialLoss φ_ic0 pts_ic0 u + fpinnInitialVelocityLoss φ_ic1 pts_ic1 u
/-- Definitional expansion of `fpinnTwoTermInitialLoss`. -/
theorem fpinnTwoTermInitialLoss_def {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic0 φ_ic1 : ℝ × ℝ → ℝ) (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ)
    (u : ℝ × ℝ → ℝ) :
    fpinnTwoTermInitialLoss φ_ic0 φ_ic1 pts_ic0 pts_ic1 u =
      fpinnInitialLoss φ_ic0 pts_ic0 u + fpinnInitialVelocityLoss φ_ic1 pts_ic1 u := rfl
/-- `fpinnTwoTermInitialLoss` is always nonnegative. -/
theorem fpinnTwoTermInitialLoss_nonneg {ι_ic1 : Type*} [Fintype ι_ic1]
    (φ_ic0 φ_ic1 : ℝ × ℝ → ℝ) (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ)
    (u : ℝ × ℝ → ℝ) :
    0 ≤ fpinnTwoTermInitialLoss φ_ic0 φ_ic1 pts_ic0 pts_ic1 u :=
  add_nonneg (fpinnInitialLoss_nonneg φ_ic0 pts_ic0 u)
    (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u)
/-- Exact-zero characterization for `fpinnTwoTermInitialLoss` on nonempty grids. -/
theorem fpinnTwoTermInitialLoss_eq_zero_iff {ι_ic1 : Type*} [Fintype ι_ic1]
    [Nonempty ι_ic] [Nonempty ι_ic1] (φ_ic0 φ_ic1 : ℝ × ℝ → ℝ)
    (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (u : ℝ × ℝ → ℝ) :
    fpinnTwoTermInitialLoss φ_ic0 φ_ic1 pts_ic0 pts_ic1 u = 0 ↔
      (∀ i, u (pts_ic0 i) = φ_ic0 (pts_ic0 i)) ∧
      (∀ j, deriv (fun s ↦ u ((pts_ic1 j).1, s)) (pts_ic1 j).2 = φ_ic1 (pts_ic1 j)) := by
  rw [fpinnTwoTermInitialLoss_def, add_eq_zero_iff_of_nonneg (fpinnInitialLoss_nonneg _ _ _)
    (fpinnInitialVelocityLoss_nonneg _ _ _), fpinnInitialLoss_def,
    dirichletBoundaryLoss_eq_zero_iff, fpinnInitialVelocityLoss_eq_zero_iff]

/-- Boundary-condition MSE loss `L_bc(u)` via `dirichletBoundaryLoss`. -/
@[expose] noncomputable def fpinnBoundaryLoss : ℝ := dirichletBoundaryLoss φ_bc pts_bc u
/-- Definitional expansion of `fpinnBoundaryLoss`. -/
theorem fpinnBoundaryLoss_def :
    fpinnBoundaryLoss φ_bc pts_bc u = dirichletBoundaryLoss φ_bc pts_bc u := rfl
/-- `fpinnBoundaryLoss` is always nonnegative. -/
theorem fpinnBoundaryLoss_nonneg : 0 ≤ fpinnBoundaryLoss φ_bc pts_bc u :=
  dirichletBoundaryLoss_nonneg φ_bc pts_bc u

/-- Observational MSE data loss `L_data(u) = (∑ i, |u(obs_pts i) - obs_u i|^2) / |ι_d|`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnDataLoss : ℝ := dataLoss obs_pts obs_u u
/-- Definitional expansion of `fpinnDataLoss`. -/
theorem fpinnDataLoss_def : fpinnDataLoss obs_pts obs_u u = dataLoss obs_pts obs_u u := rfl
/-- Explicit mean-squared-error formula for `fpinnDataLoss`. -/
theorem fpinnDataLoss_eq_mean_sq :
    fpinnDataLoss obs_pts obs_u u =
      (∑ i : ι_d, |u (obs_pts i) - obs_u i| ^ 2) / (Fintype.card ι_d : ℝ) := by
  rw [fpinnDataLoss_def, dataLoss_def]; rfl
/-- `fpinnDataLoss` is always nonnegative. -/
theorem fpinnDataLoss_nonneg : 0 ≤ fpinnDataLoss obs_pts obs_u u := dataLoss_nonneg obs_pts obs_u u

end BasicLosses

section CompositeLosses

variable (K₁ K₂ τ : ℝ) (α β f φ_ic φ_bc : ℝ × ℝ → ℝ)
variable (pts_res : ι_res → ℝ × ℝ) (pts_disc : ι_res → ℝ × ℕ)
variable (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
variable (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (u : ℝ × ℝ → ℝ)

/-- Continuous composite physical loss `L_phy = L_res + L_ic + L_bc`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnPhysicalLoss : ℝ :=
  fpinnResidualLoss K₁ K₂ α β f pts_res u + fpinnInitialLoss φ_ic pts_ic u +
    fpinnBoundaryLoss φ_bc pts_bc u
/-- Definitional expansion of `fpinnPhysicalLoss`. -/
theorem fpinnPhysicalLoss_def :
    fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u =
      fpinnResidualLoss K₁ K₂ α β f pts_res u + fpinnInitialLoss φ_ic pts_ic u +
        fpinnBoundaryLoss φ_bc pts_bc u := rfl
/-- Bridge identifying `fpinnPhysicalLoss` with `piDeepONetPhysicalLoss`. -/
@[simp, grind =]
theorem fpinnPhysicalLoss_eq_piDeepONetPhysicalLoss :
    fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u =
      piDeepONetPhysicalLoss (fpinnContinuousOp K₁ K₂ α β) f φ_ic φ_bc
        pts_res pts_ic pts_bc u := by
  rw [fpinnPhysicalLoss_def, piDeepONetPhysicalLoss_def, fpinnResidualLoss_def,
    fpinnInitialLoss_def, fpinnBoundaryLoss_def]
/-- `fpinnPhysicalLoss` is always nonnegative. -/
theorem fpinnPhysicalLoss_nonneg :
    0 ≤ fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u := by
  rw [fpinnPhysicalLoss_eq_piDeepONetPhysicalLoss]
  exact piDeepONetPhysicalLoss_nonneg _ f φ_ic φ_bc pts_res pts_ic pts_bc u

/-- Continuous fPINN-DeepONet total loss `L = L_phy + L_data`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTotalLoss : ℝ :=
  fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u +
    fpinnDataLoss obs_pts obs_u u
/-- Definitional expansion of `fpinnTotalLoss`. -/
theorem fpinnTotalLoss_def :
    fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u =
      fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u +
        fpinnDataLoss obs_pts obs_u u := rfl
/-- Bridge identifying `fpinnTotalLoss` with `piDeepONetTotalLoss`. -/
@[simp, grind =]
theorem fpinnTotalLoss_eq_piDeepONetTotalLoss :
    fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u =
      piDeepONetTotalLoss (fpinnContinuousOp K₁ K₂ α β) f φ_ic φ_bc
        pts_res pts_ic pts_bc obs_pts obs_u u := by
  rw [fpinnTotalLoss_def, piDeepONetTotalLoss_def, fpinnPhysicalLoss_eq_piDeepONetPhysicalLoss,
    fpinnDataLoss_def]
/-- `fpinnTotalLoss` is always nonnegative. -/
theorem fpinnTotalLoss_nonneg :
    0 ≤ fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u := by
  rw [fpinnTotalLoss_eq_piDeepONetTotalLoss]
  exact piDeepONetTotalLoss_nonneg _ f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u

/-- Exact-zero characterization on nonempty grids: `fpinnTotalLoss` vanishes iff the continuous
residual, initial condition, boundary condition, and data error vanish at every sampled point. -/
theorem fpinnTotalLoss_eq_zero_iff
    [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_bc] [Nonempty ι_d] :
    fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u = 0 ↔
      (∀ i, fpinnContinuousResidual K₁ K₂ α β f u (pts_res i) = 0) ∧
      (∀ j, u (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ k, u (pts_bc k) = φ_bc (pts_bc k)) ∧ (∀ l, u (obs_pts l) = obs_u l) := by
  rw [fpinnTotalLoss_eq_piDeepONetTotalLoss, piDeepONetTotalLoss_eq_zero_iff]
  simp only [fpinnContinuousResidual_eq_physicsResidual, physicsResidual_eq_zero_iff]

/-- Global optimality of exact solutions for `fpinnTotalLoss` over all fields `ℝ × ℝ → ℝ`. -/
theorem isMinOn_fpinnTotalLoss_of_exact {u : ℝ × ℝ → ℝ}
    (hres : ∀ i, fpinnContinuousResidual K₁ K₂ α β f u (pts_res i) = 0)
    (hic : ∀ j, u (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, u (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, u (obs_pts l) = obs_u l) :
    IsMinOn (fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u)
      Set.univ u := by
  have hres' : ∀ i, fpinnContinuousOp K₁ K₂ α β u (pts_res i) = f (pts_res i) := fun i ↦ by
    have hi := hres i
    rwa [fpinnContinuousResidual_eq_physicsResidual, physicsResidual_eq_zero_iff] at hi
  intro w _
  change fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u ≤
    fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u w
  rw [fpinnTotalLoss_eq_piDeepONetTotalLoss, fpinnTotalLoss_eq_piDeepONetTotalLoss]
  exact isMinOn_piDeepONetTotalLoss_of_exact (fpinnContinuousOp K₁ K₂ α β) f φ_ic φ_bc
    pts_res pts_ic pts_bc obs_pts obs_u hres' hic hbc hdata trivial

/-- Discrete $L_1$/modified-$L_2$ composite physical loss `L_phy^disc`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnDiscretePhysicalLoss : ℝ :=
  fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u + fpinnInitialLoss φ_ic pts_ic u +
    fpinnBoundaryLoss φ_bc pts_bc u
/-- Definitional expansion of `fpinnDiscretePhysicalLoss`. -/
theorem fpinnDiscretePhysicalLoss_def :
    fpinnDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u =
      fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u + fpinnInitialLoss φ_ic pts_ic u +
        fpinnBoundaryLoss φ_bc pts_bc u := rfl
/-- `fpinnDiscretePhysicalLoss` is always nonnegative. -/
theorem fpinnDiscretePhysicalLoss_nonneg :
    0 ≤ fpinnDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u :=
  add_nonneg (add_nonneg (fpinnDiscreteResidualLoss_nonneg K₁ K₂ τ α β f pts_disc u)
    (fpinnInitialLoss_nonneg φ_ic pts_ic u)) (fpinnBoundaryLoss_nonneg φ_bc pts_bc u)

/-- Discrete $L_1$/modified-$L_2$ fPINN-DeepONet total loss `L^disc = L_phy^disc + L_data`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnDiscreteTotalLoss : ℝ :=
  fpinnDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u +
    fpinnDataLoss obs_pts obs_u u
/-- Definitional expansion of `fpinnDiscreteTotalLoss`. -/
theorem fpinnDiscreteTotalLoss_def :
    fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u u =
      fpinnDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u +
        fpinnDataLoss obs_pts obs_u u := rfl
/-- `fpinnDiscreteTotalLoss` is always nonnegative. -/
theorem fpinnDiscreteTotalLoss_nonneg :
    0 ≤ fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u u :=
  add_nonneg (fpinnDiscretePhysicalLoss_nonneg K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u)
    (fpinnDataLoss_nonneg obs_pts obs_u u)

/-- Exact-zero characterization for `fpinnDiscreteTotalLoss` on nonempty grids. -/
theorem fpinnDiscreteTotalLoss_eq_zero_iff
    [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_bc] [Nonempty ι_d] :
    fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u u = 0 ↔
      (∀ i, fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i) = 0) ∧
      (∀ j, u (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ k, u (pts_bc k) = φ_bc (pts_bc k)) ∧ (∀ l, u (obs_pts l) = obs_u l) := by
  have h1 := fpinnDiscreteResidualLoss_nonneg K₁ K₂ τ α β f pts_disc u
  have h2 := fpinnInitialLoss_nonneg φ_ic pts_ic u
  have h3 := fpinnBoundaryLoss_nonneg φ_bc pts_bc u
  have h4 := fpinnDiscretePhysicalLoss_nonneg K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u
  have h5 := fpinnDataLoss_nonneg obs_pts obs_u u
  rw [fpinnDiscreteTotalLoss_def, add_eq_zero_iff_of_nonneg h4 h5, fpinnDiscretePhysicalLoss_def,
    add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3, add_eq_zero_iff_of_nonneg h1 h2,
    fpinnDiscreteResidualLoss_eq_zero_iff, fpinnInitialLoss_def, fpinnBoundaryLoss_def,
    fpinnDataLoss_def, dirichletBoundaryLoss_eq_zero_iff, dirichletBoundaryLoss_eq_zero_iff,
    dataLoss_eq_zero_iff, and_assoc, and_assoc]

/-- Global optimality of exact discrete solutions for `fpinnDiscreteTotalLoss`. -/
theorem isMinOn_fpinnDiscreteTotalLoss_of_exact {u : ℝ × ℝ → ℝ}
    (hres : ∀ i, fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i) = 0)
    (hic : ∀ j, u (pts_ic j) = φ_ic (pts_ic j))
    (hbc : ∀ k, u (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, u (obs_pts l) = obs_u l) :
    IsMinOn (fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u)
      Set.univ u := by
  intro w _
  have hres_loss : fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u = 0 := by
    simp only [fpinnDiscreteResidualLoss_def, hres, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_div]
  have hu0 : fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc
      obs_pts obs_u u = 0 := by
    rw [fpinnDiscreteTotalLoss_def, fpinnDiscretePhysicalLoss_def, hres_loss,
      fpinnInitialLoss_def, dirichletBoundaryLoss_def,
      boundaryLoss_eq_zero_of_exact id φ_ic pts_ic hic, fpinnBoundaryLoss_def,
      dirichletBoundaryLoss_def, boundaryLoss_eq_zero_of_exact id φ_bc pts_bc hbc,
      fpinnDataLoss_def, dataLoss_eq_zero_of_exact obs_pts obs_u hdata,
      add_zero, add_zero, add_zero]
  change fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u u ≤
    fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u w
  rw [hu0]
  exact fpinnDiscreteTotalLoss_nonneg K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u w

end CompositeLosses

section TwoTermICLosses

variable {ι_ic1 : Type*} [Fintype ι_ic1]
variable (K₁ K₂ τ : ℝ) (α β f φ_ic φ_ic1 φ_bc : ℝ × ℝ → ℝ)
variable (pts_res : ι_res → ℝ × ℝ) (pts_disc : ι_res → ℝ × ℕ)
variable (pts_ic : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
variable (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (u : ℝ × ℝ → ℝ)

/-- Continuous composite physical loss including both $u(x, 0) = \phi_0(x)$ and
$u_t(x, 0) = \phi_1(x)$ for general $\beta \in (1, 2)$ in Section 2 Eq. (2). -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTwoTermPhysicalLoss : ℝ :=
  fpinnResidualLoss K₁ K₂ α β f pts_res u +
    fpinnTwoTermInitialLoss φ_ic φ_ic1 pts_ic pts_ic1 u + fpinnBoundaryLoss φ_bc pts_bc u
/-- Definitional expansion of `fpinnTwoTermPhysicalLoss`. -/
theorem fpinnTwoTermPhysicalLoss_def :
    fpinnTwoTermPhysicalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc u =
      fpinnResidualLoss K₁ K₂ α β f pts_res u +
        fpinnTwoTermInitialLoss φ_ic φ_ic1 pts_ic pts_ic1 u + fpinnBoundaryLoss φ_bc pts_bc u := rfl
/-- Decomposition relating `fpinnTwoTermPhysicalLoss` to `fpinnPhysicalLoss`. -/
theorem fpinnTwoTermPhysicalLoss_eq_fpinnPhysicalLoss_add :
    fpinnTwoTermPhysicalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc u =
      fpinnPhysicalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u +
        fpinnInitialVelocityLoss φ_ic1 pts_ic1 u := by
  rw [fpinnTwoTermPhysicalLoss_def, fpinnTwoTermInitialLoss_def, fpinnPhysicalLoss_def]; ring
/-- `fpinnTwoTermPhysicalLoss` is always nonnegative. -/
theorem fpinnTwoTermPhysicalLoss_nonneg :
    0 ≤ fpinnTwoTermPhysicalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc u := by
  rw [fpinnTwoTermPhysicalLoss_eq_fpinnPhysicalLoss_add]
  exact add_nonneg (fpinnPhysicalLoss_nonneg K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc u)
    (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u)

/-- Continuous fPINN-DeepONet total loss including both initial position and initial velocity. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTwoTermTotalLoss : ℝ :=
  fpinnTwoTermPhysicalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc u +
    fpinnDataLoss obs_pts obs_u u
/-- Definitional expansion of `fpinnTwoTermTotalLoss`. -/
theorem fpinnTwoTermTotalLoss_def :
    fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc
        obs_pts obs_u u =
      fpinnTwoTermPhysicalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc u +
        fpinnDataLoss obs_pts obs_u u := rfl
/-- Decomposition relating `fpinnTwoTermTotalLoss` to `fpinnTotalLoss`. -/
theorem fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add :
    fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc
        obs_pts obs_u u =
      fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc obs_pts obs_u u +
        fpinnInitialVelocityLoss φ_ic1 pts_ic1 u := by
  rw [fpinnTwoTermTotalLoss_def, fpinnTwoTermPhysicalLoss_eq_fpinnPhysicalLoss_add,
    fpinnTotalLoss_def]; ring
/-- `fpinnTwoTermTotalLoss` is always nonnegative. -/
theorem fpinnTwoTermTotalLoss_nonneg :
    0 ≤ fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc
      obs_pts obs_u u := by
  rw [fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add]
  exact add_nonneg (fpinnTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ u)
    (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u)
/-- Exact-zero characterization for `fpinnTwoTermTotalLoss` on nonempty grids. -/
theorem fpinnTwoTermTotalLoss_eq_zero_iff
    [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_ic1] [Nonempty ι_bc] [Nonempty ι_d] :
    fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc
        obs_pts obs_u u = 0 ↔
      (∀ i, fpinnContinuousResidual K₁ K₂ α β f u (pts_res i) = 0) ∧
      (∀ j, u (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ m, deriv (fun s ↦ u ((pts_ic1 m).1, s)) (pts_ic1 m).2 = φ_ic1 (pts_ic1 m)) ∧
      (∀ k, u (pts_bc k) = φ_bc (pts_bc k)) ∧ (∀ l, u (obs_pts l) = obs_u l) := by
  rw [fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add,
    add_eq_zero_iff_of_nonneg (fpinnTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ u)
      (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u),
    fpinnTotalLoss_eq_zero_iff, fpinnInitialVelocityLoss_eq_zero_iff]; tauto
/-- Global optimality of exact two-term IBVP solutions for `fpinnTwoTermTotalLoss`. -/
theorem isMinOn_fpinnTwoTermTotalLoss_of_exact {u : ℝ × ℝ → ℝ}
    (hres : ∀ i, fpinnContinuousResidual K₁ K₂ α β f u (pts_res i) = 0)
    (hic : ∀ j, u (pts_ic j) = φ_ic (pts_ic j))
    (hic1 : ∀ m, deriv (fun s ↦ u ((pts_ic1 m).1, s)) (pts_ic1 m).2 = φ_ic1 (pts_ic1 m))
    (hbc : ∀ k, u (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, u (obs_pts l) = obs_u l) :
    IsMinOn (fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic φ_ic1 φ_bc pts_res pts_ic pts_ic1 pts_bc
      obs_pts obs_u) Set.univ u := by
  intro w _
  have h1 := isMinOn_fpinnTotalLoss_of_exact K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc
    obs_pts obs_u hres hic hbc hdata (Set.mem_univ w)
  have h2 : fpinnInitialVelocityLoss φ_ic1 pts_ic1 u = 0 :=
    boundaryLoss_eq_zero_of_exact _ φ_ic1 pts_ic1 hic1
  change fpinnTwoTermTotalLoss _ _ _ _ _ _ _ _ _ _ _ _ _ _ u ≤ _
  rw [fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add, fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add,
    h2, add_zero]
  exact h1.trans (le_add_of_nonneg_right (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 w))

/-- Discrete $L_1$/modified-$L_2$ composite physical loss with both $u(x, 0)$ and $u_t(x, 0)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTwoTermDiscretePhysicalLoss : ℝ :=
  fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u +
    fpinnTwoTermInitialLoss φ_ic φ_ic1 pts_ic pts_ic1 u + fpinnBoundaryLoss φ_bc pts_bc u
/-- Definitional expansion of `fpinnTwoTermDiscretePhysicalLoss`. -/
theorem fpinnTwoTermDiscretePhysicalLoss_def :
    fpinnTwoTermDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
        pts_disc pts_ic pts_ic1 pts_bc u =
      fpinnDiscreteResidualLoss K₁ K₂ τ α β f pts_disc u +
        fpinnTwoTermInitialLoss φ_ic φ_ic1 pts_ic pts_ic1 u + fpinnBoundaryLoss φ_bc pts_bc u := rfl
/-- Decomposition relating `fpinnTwoTermDiscretePhysicalLoss` to `fpinnDiscretePhysicalLoss`. -/
theorem fpinnTwoTermDiscretePhysicalLoss_eq_fpinnDiscretePhysicalLoss_add :
    fpinnTwoTermDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
        pts_disc pts_ic pts_ic1 pts_bc u =
      fpinnDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc u +
        fpinnInitialVelocityLoss φ_ic1 pts_ic1 u := by
  rw [fpinnTwoTermDiscretePhysicalLoss_def, fpinnTwoTermInitialLoss_def,
    fpinnDiscretePhysicalLoss_def]; ring
/-- `fpinnTwoTermDiscretePhysicalLoss` is always nonnegative. -/
theorem fpinnTwoTermDiscretePhysicalLoss_nonneg :
    0 ≤ fpinnTwoTermDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
      pts_disc pts_ic pts_ic1 pts_bc u := by
  rw [fpinnTwoTermDiscretePhysicalLoss_eq_fpinnDiscretePhysicalLoss_add]
  exact add_nonneg (fpinnDiscretePhysicalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
    (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u)

/-- Discrete $L_1$/modified-$L_2$ total loss with both $u(x, 0)$ and $u_t(x, 0)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnTwoTermDiscreteTotalLoss : ℝ :=
  fpinnTwoTermDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
      pts_disc pts_ic pts_ic1 pts_bc u + fpinnDataLoss obs_pts obs_u u
/-- Definitional expansion of `fpinnTwoTermDiscreteTotalLoss`. -/
theorem fpinnTwoTermDiscreteTotalLoss_def :
    fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
        pts_disc pts_ic pts_ic1 pts_bc obs_pts obs_u u =
      fpinnTwoTermDiscretePhysicalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
          pts_disc pts_ic pts_ic1 pts_bc u + fpinnDataLoss obs_pts obs_u u := rfl
/-- Decomposition relating `fpinnTwoTermDiscreteTotalLoss` to `fpinnDiscreteTotalLoss`. -/
theorem fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add :
    fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
        pts_disc pts_ic pts_ic1 pts_bc obs_pts obs_u u =
      fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_disc pts_ic pts_bc obs_pts obs_u u +
        fpinnInitialVelocityLoss φ_ic1 pts_ic1 u := by
  rw [fpinnTwoTermDiscreteTotalLoss_def,
    fpinnTwoTermDiscretePhysicalLoss_eq_fpinnDiscretePhysicalLoss_add,
    fpinnDiscreteTotalLoss_def]; ring
/-- `fpinnTwoTermDiscreteTotalLoss` is always nonnegative. -/
theorem fpinnTwoTermDiscreteTotalLoss_nonneg :
    0 ≤ fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
      pts_disc pts_ic pts_ic1 pts_bc obs_pts obs_u u := by
  rw [fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add]
  exact add_nonneg (fpinnDiscreteTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ u)
    (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u)
/-- Exact-zero characterization for `fpinnTwoTermDiscreteTotalLoss` on nonempty grids. -/
theorem fpinnTwoTermDiscreteTotalLoss_eq_zero_iff
    [Nonempty ι_res] [Nonempty ι_ic] [Nonempty ι_ic1] [Nonempty ι_bc] [Nonempty ι_d] :
    fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
        pts_disc pts_ic pts_ic1 pts_bc obs_pts obs_u u = 0 ↔
      (∀ i, fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i) = 0) ∧
      (∀ j, u (pts_ic j) = φ_ic (pts_ic j)) ∧
      (∀ m, deriv (fun s ↦ u ((pts_ic1 m).1, s)) (pts_ic1 m).2 = φ_ic1 (pts_ic1 m)) ∧
      (∀ k, u (pts_bc k) = φ_bc (pts_bc k)) ∧ (∀ l, u (obs_pts l) = obs_u l) := by
  rw [fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add,
    add_eq_zero_iff_of_nonneg (fpinnDiscreteTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ u)
      (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u),
    fpinnDiscreteTotalLoss_eq_zero_iff, fpinnInitialVelocityLoss_eq_zero_iff]; tauto
/-- Global optimality of exact discrete solutions for `fpinnTwoTermDiscreteTotalLoss`. -/
theorem isMinOn_fpinnTwoTermDiscreteTotalLoss_of_exact {u : ℝ × ℝ → ℝ}
    (hres : ∀ i, fpinnDiscreteResidual K₁ K₂ τ α β f u (pts_disc i) = 0)
    (hic : ∀ j, u (pts_ic j) = φ_ic (pts_ic j))
    (hic1 : ∀ m, deriv (fun s ↦ u ((pts_ic1 m).1, s)) (pts_ic1 m).2 = φ_ic1 (pts_ic1 m))
    (hbc : ∀ k, u (pts_bc k) = φ_bc (pts_bc k)) (hdata : ∀ l, u (obs_pts l) = obs_u l) :
    IsMinOn (fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_ic1 φ_bc
      pts_disc pts_ic pts_ic1 pts_bc obs_pts obs_u) Set.univ u := by
  intro w _
  have h1 := isMinOn_fpinnDiscreteTotalLoss_of_exact K₁ K₂ τ α β f φ_ic φ_bc
    pts_disc pts_ic pts_bc obs_pts obs_u hres hic hbc hdata (Set.mem_univ w)
  have h2 : fpinnInitialVelocityLoss φ_ic1 pts_ic1 u = 0 :=
    boundaryLoss_eq_zero_of_exact _ φ_ic1 pts_ic1 hic1
  change fpinnTwoTermDiscreteTotalLoss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u ≤ _
  rw [fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add,
    fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add, h2, add_zero]
  exact h1.trans (le_add_of_nonneg_right (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 w))

end TwoTermICLosses

/-- Discrete relative $\ell^2$ testing error `‖ · ‖_r` comparing `u_approx` against `u_true` on
`test_pts` (`u_true ∘ test_pts ≠ 0` is required for non-degenerate normalization). -/
@[expose, nolint defsWithUnderscore] noncomputable def fpinnRelativeError (test_pts : ι_d → ℝ × ℝ)
    (u_true u_approx : ℝ × ℝ → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (u_true ∘ test_pts) (u_approx ∘ test_pts)
/-- Definitional expansion of `fpinnRelativeError`. -/
theorem fpinnRelativeError_def (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx =
      NumericalAnalysis.relativeL2Error (u_true ∘ test_pts) (u_approx ∘ test_pts) := rfl

/-- Explicit square-root sum expansion of `fpinnRelativeError` matching `‖ · ‖_r`. -/
theorem fpinnRelativeError_eq_sqrt_sum_div (test_pts : ι_d → ℝ × ℝ)
    (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx =
      Real.sqrt (∑ i : ι_d, (u_approx (test_pts i) - u_true (test_pts i)) ^ 2) /
        Real.sqrt (∑ i : ι_d, (u_true (test_pts i)) ^ 2) := by
  rw [fpinnRelativeError_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.sub_apply, Function.comp_apply]; ring

/-- `fpinnRelativeError` is always nonnegative. -/
theorem fpinnRelativeError_nonneg (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    0 ≤ fpinnRelativeError test_pts u_true u_approx :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Relative $\ell^2$ testing error bound controlled by `fpinnTotalLoss` (when
`u_true ∘ test_pts = 0`, both sides equal `0` under totalized division). -/
theorem fpinnRelativeError_le_of_totalLoss (K₁ K₂ : ℝ) (α β f φ_ic φ_bc : ℝ × ℝ → ℝ)
    (pts_res : ι_res → ℝ × ℝ) (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx ≤
      Real.sqrt (fpinnTotalLoss K₁ K₂ α β f φ_ic φ_bc pts_res pts_ic pts_bc test_pts
          (u_true ∘ test_pts) u_approx * (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ test_pts) := by
  rw [fpinnRelativeError_def, fpinnTotalLoss_eq_piDeepONetTotalLoss]
  exact relativeL2Error_le_sqrt_piDeepONetTotalLoss_mul_card_div
    (fpinnContinuousOp K₁ K₂ α β) f φ_ic φ_bc pts_res pts_ic pts_bc test_pts u_true u_approx

/-- Relative $\ell^2$ testing error bound controlled by `fpinnDiscreteTotalLoss`. -/
theorem fpinnRelativeError_le_of_discreteTotalLoss (K₁ K₂ τ : ℝ) (α β f φ_ic φ_bc : ℝ × ℝ → ℝ)
    (pts_res : ι_res → ℝ × ℕ) (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx ≤
      Real.sqrt (fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc test_pts
          (u_true ∘ test_pts) u_approx * (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ test_pts) := by
  rw [fpinnRelativeError_def, relativeL2Error_eq_sqrt_dataLoss_mul_card_div]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _))) (NumericalAnalysis.l2GridNorm_nonneg _)
  rw [fpinnDiscreteTotalLoss_def, fpinnDataLoss_def]
  exact le_add_of_nonneg_left
    (fpinnDiscretePhysicalLoss_nonneg K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc u_approx)

/-- Relative $\ell^2$ testing error bound controlled by `fpinnTwoTermTotalLoss`. -/
theorem fpinnRelativeError_le_of_twoTermTotalLoss {ι_ic1 : Type*} [Fintype ι_ic1]
    (K₁ K₂ : ℝ) (α β f φ_ic0 φ_ic1 φ_bc : ℝ × ℝ → ℝ)
    (pts_res : ι_res → ℝ × ℝ) (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ)
    (pts_bc : ι_bc → ℝ × ℝ) (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx ≤
      Real.sqrt (fpinnTwoTermTotalLoss K₁ K₂ α β f φ_ic0 φ_ic1 φ_bc pts_res pts_ic0 pts_ic1
          pts_bc test_pts (u_true ∘ test_pts) u_approx * (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ test_pts) := by
  refine (fpinnRelativeError_le_of_totalLoss K₁ K₂ α β f φ_ic0 φ_bc pts_res pts_ic0 pts_bc
    test_pts u_true u_approx).trans ?_
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _))) (NumericalAnalysis.l2GridNorm_nonneg _)
  rw [fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add]
  exact le_add_of_nonneg_right (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u_approx)

/-- Relative $\ell^2$ testing error bound controlled by `fpinnTwoTermDiscreteTotalLoss`. -/
theorem fpinnRelativeError_le_of_twoTermDiscreteTotalLoss {ι_ic1 : Type*} [Fintype ι_ic1]
    (K₁ K₂ τ : ℝ) (α β f φ_ic0 φ_ic1 φ_bc : ℝ × ℝ → ℝ)
    (pts_res : ι_res → ℝ × ℕ) (pts_ic0 : ι_ic → ℝ × ℝ) (pts_ic1 : ι_ic1 → ℝ × ℝ)
    (pts_bc : ι_bc → ℝ × ℝ) (test_pts : ι_d → ℝ × ℝ) (u_true u_approx : ℝ × ℝ → ℝ) :
    fpinnRelativeError test_pts u_true u_approx ≤
      Real.sqrt (fpinnTwoTermDiscreteTotalLoss K₁ K₂ τ α β f φ_ic0 φ_ic1 φ_bc pts_res pts_ic0
          pts_ic1 pts_bc test_pts (u_true ∘ test_pts) u_approx * (Fintype.card ι_d : ℝ)) /
        NumericalAnalysis.l2GridNorm (u_true ∘ test_pts) := by
  refine (fpinnRelativeError_le_of_discreteTotalLoss K₁ K₂ τ α β f φ_ic0 φ_bc pts_res pts_ic0
    pts_bc test_pts u_true u_approx).trans ?_
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (Nat.cast_nonneg _))) (NumericalAnalysis.l2GridNorm_nonneg _)
  rw [fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add]
  exact le_add_of_nonneg_right (fpinnInitialVelocityLoss_nonneg φ_ic1 pts_ic1 u_approx)

end LossFunctionals

/-! ### Algorithm 1: Fixed Fractional-Order fPINN-DeepONet Framework -/

section FixedOrderFramework

/-- Fixed-order fPINN-DeepONet prediction `u_approx(x, t) = G_θ(f)(x, t)` encoding source `f` at
`m` spacetime sensors and evaluating the trunk network at `[x, t] : ℝ × ℝ`. -/
@[expose] def fixedOrderDeepONetPred {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    (a : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  S.evalSpaceTime1D a f
/-- Definitional expansion of `fixedOrderDeepONetPred`. -/
theorem fixedOrderDeepONetPred_def {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    (a : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    fixedOrderDeepONetPred S a f = S.evalSpaceTime1D a f := rfl
@[simp, grind =]
theorem fixedOrderDeepONetPred_apply {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    (a : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (x t : ℝ) :
    fixedOrderDeepONetPred S a f (x, t) =
      S.net.evalScalarSpaceTime a (S.encode f) (x, t) := rfl

/-- Discrete $L_1$/modified-$L_2$ approximate forcing `f_approx` computed from
`u_approx = fixedOrderDeepONetPred S a f` for fixed orders `(α, β)`. -/
@[expose] noncomputable def fixedOrderApproxForcing {m q : ℕ} (K₁ K₂ τ α β : ℝ)
    (S : SensorDeepONet (ℝ × ℝ) m 2 q) (a : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℕ → ℝ :=
  fpinnDiscreteOp K₁ K₂ τ (fun _ ↦ α) (fun _ ↦ β) (fixedOrderDeepONetPred S a f)
/-- Definitional expansion of `fixedOrderApproxForcing`. -/
theorem fixedOrderApproxForcing_def {m q : ℕ} (K₁ K₂ τ α β : ℝ)
    (S : SensorDeepONet (ℝ × ℝ) m 2 q) (a : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    fixedOrderApproxForcing K₁ K₂ τ α β S a f =
      fpinnDiscreteOp K₁ K₂ τ (fun _ ↦ α) (fun _ ↦ β)
        (fixedOrderDeepONetPred S a f) := rfl

/-- Spatiotemporal $C^k$ smoothness of `fixedOrderDeepONetPred` when `a` is $C^k$-smooth. -/
theorem contDiff_fixedOrderDeepONetPred {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (f : ℝ × ℝ → ℝ) :
    ContDiff ℝ k (fixedOrderDeepONetPred S a f) :=
  S.contDiff_evalSpaceTime1D ha f

/-- Every `Real.tanh`-activated fixed-order fPINN-DeepONet field is $C^\infty$ on `ℝ × ℝ`. -/
theorem contDiff_fixedOrderDeepONetPred_tanh {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    {k : WithTop ℕ∞} (f : ℝ × ℝ → ℝ) :
    ContDiff ℝ k (fixedOrderDeepONetPred S Real.tanh f) :=
  S.contDiff_evalSpaceTime1D_tanh f

/-- Sensor locality for `fixedOrderDeepONetPred` in the source function `f`. -/
theorem fixedOrderDeepONetPred_congr_sensors {m q : ℕ} (S : SensorDeepONet (ℝ × ℝ) m 2 q)
    (a : ℝ → ℝ) {f₁ f₂ : ℝ × ℝ → ℝ}
    (h : ∀ j, f₁ (S.sensors j) = f₂ (S.sensors j)) :
    fixedOrderDeepONetPred S a f₁ = fixedOrderDeepONetPred S a f₂ :=
  S.evalSpaceTime1D_congr_sensors a h

section FixedObjective

variable {ι_res ι_ic ι_bc ι_d : Type*}
variable [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]
variable {m q : ℕ} (K₁ K₂ τ α β : ℝ) (f φ_ic φ_bc : ℝ × ℝ → ℝ)
variable (pts_res : ι_res → ℝ × ℕ) (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
variable (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (a : ℝ → ℝ)

/-- Per-epoch total objective minimized in Algorithm 1 for fixed orders `(α, β)`. -/
@[expose] noncomputable def fixedOrderEpochObjective (S : SensorDeepONet (ℝ × ℝ) m 2 q) : ℝ :=
  fpinnDiscreteTotalLoss K₁ K₂ τ (fun _ ↦ α) (fun _ ↦ β) f φ_ic φ_bc
    pts_res pts_ic pts_bc obs_pts obs_u (fixedOrderDeepONetPred S a f)
/-- Definitional expansion of `fixedOrderEpochObjective`. -/
theorem fixedOrderEpochObjective_def (S : SensorDeepONet (ℝ × ℝ) m 2 q) :
    fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S =
      fpinnDiscreteTotalLoss K₁ K₂ τ (fun _ ↦ α) (fun _ ↦ β) f φ_ic φ_bc
        pts_res pts_ic pts_bc obs_pts obs_u (fixedOrderDeepONetPred S a f) := rfl
/-- `fixedOrderEpochObjective` is always nonnegative. -/
theorem fixedOrderEpochObjective_nonneg (S : SensorDeepONet (ℝ × ℝ) m 2 q) :
    0 ≤ fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
      obs_pts obs_u a S :=
  fpinnDiscreteTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ (fixedOrderDeepONetPred S a f)

/-- Monotone epoch-descent invariance for Algorithm 1: iterating a non-increasing parameter update
for `I` epochs yields `objective (step^[I] S₀) ≤ objective S₀`. -/
theorem fixedOrderEpoch_iterate_le
    (step : SensorDeepONet (ℝ × ℝ) m 2 q → SensorDeepONet (ℝ × ℝ) m 2 q)
    (hstep : ∀ S,
      fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a (step S) ≤
      fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S)
    (S₀ : SensorDeepONet (ℝ × ℝ) m 2 q) (I : ℕ) :
    fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a (step^[I] S₀) ≤
      fixedOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S₀ := by
  induction I with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hstep (step^[k] S₀)).trans ih

end FixedObjective

end FixedOrderFramework

/-! ### Algorithm 2: Variable Fractional-Order fPINN-DeepONet Framework -/

section VariableOrderFramework

/-- Tagged branch input pairing variable fractional-order functions `α, β : ℝ × ℝ → ℝ` on
`Bool × (ℝ × ℝ)`: `false` indexes `α` and `true` indexes `β`. -/
@[expose, nolint defsWithUnderscore] def pairOrderInput (α β : ℝ × ℝ → ℝ) : Bool × (ℝ × ℝ) → ℝ
  | (false, p) => α p
  | (true, p) => β p
/-- Definitional expansion of `pairOrderInput`. -/
theorem pairOrderInput_def (α β : ℝ × ℝ → ℝ) (q : Bool × (ℝ × ℝ)) :
    pairOrderInput α β q = match q with | (false, p) => α p | (true, p) => β p := by
  cases q with | mk b p => cases b <;> rfl
@[simp, grind =]
theorem pairOrderInput_false (α β : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pairOrderInput α β (false, p) = α p := rfl
@[simp, grind =]
theorem pairOrderInput_true (α β : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pairOrderInput α β (true, p) = β p := rfl

/-- Variable-order fPINN-DeepONet prediction `u_approx(x, t) = G_θ(α, β)(x, t)` encoding both
variable orders `(α, β)` via `pairOrderInput` at `m` tagged sensors. -/
@[expose] def variableOrderDeepONetPred {m q : ℕ} (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    (a : ℝ → ℝ) (α β : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  S.evalSpaceTime1D a (pairOrderInput α β)
/-- Definitional expansion of `variableOrderDeepONetPred`. -/
theorem variableOrderDeepONetPred_def {m q : ℕ} (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    (a : ℝ → ℝ) (α β : ℝ × ℝ → ℝ) :
    variableOrderDeepONetPred S a α β =
      S.evalSpaceTime1D a (pairOrderInput α β) := rfl
@[simp, grind =]
theorem variableOrderDeepONetPred_apply {m q : ℕ} (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    (a : ℝ → ℝ) (α β : ℝ × ℝ → ℝ) (x t : ℝ) :
    variableOrderDeepONetPred S a α β (x, t) =
      S.net.evalScalarSpaceTime a (S.encode (pairOrderInput α β)) (x, t) := rfl

/-- Discrete $L_1$/modified-$L_2$ approximate forcing `f_approx` computed from
`variableOrderDeepONetPred` for variable orders `α(x, t), β(x, t)`. -/
@[expose] noncomputable def variableOrderApproxForcing {m q : ℕ} (K₁ K₂ τ : ℝ)
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (a : ℝ → ℝ)
    (α β : ℝ × ℝ → ℝ) : ℝ × ℕ → ℝ :=
  fpinnDiscreteOp K₁ K₂ τ α β (variableOrderDeepONetPred S a α β)
/-- Definitional expansion of `variableOrderApproxForcing`. -/
theorem variableOrderApproxForcing_def {m q : ℕ} (K₁ K₂ τ : ℝ)
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (a : ℝ → ℝ)
    (α β : ℝ × ℝ → ℝ) :
    variableOrderApproxForcing K₁ K₂ τ S a α β =
      fpinnDiscreteOp K₁ K₂ τ α β (variableOrderDeepONetPred S a α β) := rfl

/-- Spatiotemporal $C^k$ smoothness of `variableOrderDeepONetPred` when `a` is $C^k$-smooth. -/
theorem contDiff_variableOrderDeepONetPred {m q : ℕ} (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    {k : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (α β : ℝ × ℝ → ℝ) :
    ContDiff ℝ k (variableOrderDeepONetPred S a α β) :=
  S.contDiff_evalSpaceTime1D ha (pairOrderInput α β)

/-- Every `Real.tanh`-activated variable-order fPINN-DeepONet output field is $C^\infty$ in
`(x, t)`, even when the variable fractional orders `α(x, t)` and `β(x, t)` are discontinuous. -/
theorem contDiff_variableOrderDeepONetPred_tanh {m q : ℕ}
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) {k : WithTop ℕ∞} (α β : ℝ × ℝ → ℝ) :
    ContDiff ℝ k (variableOrderDeepONetPred S Real.tanh α β) :=
  S.contDiff_evalSpaceTime1D_tanh (pairOrderInput α β)

/-- Sensor locality for `variableOrderDeepONetPred` in `(α, β)`. -/
theorem variableOrderDeepONetPred_congr_sensors {m q : ℕ}
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (a : ℝ → ℝ) {α₁ α₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (h : ∀ j, pairOrderInput α₁ β₁ (S.sensors j) = pairOrderInput α₂ β₂ (S.sensors j)) :
    variableOrderDeepONetPred S a α₁ β₁ =
      variableOrderDeepONetPred S a α₂ β₂ :=
  S.evalSpaceTime1D_congr_sensors a h

/-- Constant-order compatibility for `variableOrderDeepONetPred`: on constant `(α₀, β₀)`, it
coincides with `fixedOrderDeepONetPred` under shared `DeepOperator.DeepONet` weights and matched
sensor readings. -/
theorem variableOrderDeepONetPred_eq_fixedOrderDeepONetPred_of_const {m q : ℕ}
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (S_fixed : SensorDeepONet (ℝ × ℝ) m 2 q)
    (hnet : S_fixed.net = S.net) (a : ℝ → ℝ) (α₀ β₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (hsens : ∀ j, f (S_fixed.sensors j) =
      pairOrderInput (fun _ ↦ α₀) (fun _ ↦ β₀) (S.sensors j)) :
    variableOrderDeepONetPred S a (fun _ ↦ α₀) (fun _ ↦ β₀) =
      fixedOrderDeepONetPred S_fixed a f := by
  ext ⟨x, t⟩
  rw [variableOrderDeepONetPred_apply, fixedOrderDeepONetPred_apply, hnet,
    show S_fixed.encode f = S.encode (pairOrderInput (fun _ ↦ α₀) (fun _ ↦ β₀)) from
      funext hsens]

/-- Constant-order compatibility for Algorithm 2 discrete approximate forcing. -/
theorem variableOrderApproxForcing_eq_fixedOrderApproxForcing_of_const {m q : ℕ}
    (K₁ K₂ τ : ℝ) (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    (S_fixed : SensorDeepONet (ℝ × ℝ) m 2 q) (hnet : S_fixed.net = S.net)
    (a : ℝ → ℝ) (α₀ β₀ : ℝ) (f : ℝ × ℝ → ℝ)
    (hsens : ∀ j, f (S_fixed.sensors j) =
      pairOrderInput (fun _ ↦ α₀) (fun _ ↦ β₀) (S.sensors j)) :
    variableOrderApproxForcing K₁ K₂ τ S a (fun _ ↦ α₀) (fun _ ↦ β₀) =
      fixedOrderApproxForcing K₁ K₂ τ α₀ β₀ S_fixed a f := by
  rw [variableOrderApproxForcing_def, fixedOrderApproxForcing_def,
    variableOrderDeepONetPred_eq_fixedOrderDeepONetPred_of_const S S_fixed hnet
      a α₀ β₀ f hsens]

section VariableObjective

variable {ι_res ι_ic ι_bc ι_d : Type*}
variable [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]
variable {m q : ℕ} (K₁ K₂ τ : ℝ) (α β f φ_ic φ_bc : ℝ × ℝ → ℝ)
variable (pts_res : ι_res → ℝ × ℕ) (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
variable (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (a : ℝ → ℝ)

/-- Per-epoch total objective minimized in Algorithm 2 for variable orders `(α, β)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def variableOrderEpochObjective
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) : ℝ :=
  fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc
    pts_res pts_ic pts_bc obs_pts obs_u (variableOrderDeepONetPred S a α β)
/-- Definitional expansion of `variableOrderEpochObjective`. -/
theorem variableOrderEpochObjective_def (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) :
    variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S =
      fpinnDiscreteTotalLoss K₁ K₂ τ α β f φ_ic φ_bc
        pts_res pts_ic pts_bc obs_pts obs_u (variableOrderDeepONetPred S a α β) := rfl
/-- `variableOrderEpochObjective` is always nonnegative. -/
theorem variableOrderEpochObjective_nonneg (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) :
    0 ≤ variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
      obs_pts obs_u a S :=
  fpinnDiscreteTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ (variableOrderDeepONetPred S a α β)

/-- Monotone epoch-descent invariance for Algorithm 2: iterating a non-increasing parameter update
for `I` epochs yields `objective (step^[I] S₀) ≤ objective S₀`. -/
theorem variableOrderEpoch_iterate_le
    (step : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q → SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q)
    (hstep : ∀ S,
      variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a (step S) ≤
      variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S)
    (S₀ : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (I : ℕ) :
    variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a (step^[I] S₀) ≤
      variableOrderEpochObjective K₁ K₂ τ α β f φ_ic φ_bc pts_res pts_ic pts_bc
        obs_pts obs_u a S₀ := by
  induction I with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (hstep (step^[k] S₀)).trans ih

end VariableObjective

/-- Constant-order compatibility for Algorithm 2 epoch objectives: when `α ≡ α₀` and `β ≡ β₀` are
constant functions, `variableOrderEpochObjective` reduces to `fixedOrderEpochObjective`. -/
theorem variableOrderEpochObjective_eq_fixedOrderEpochObjective_of_const
    {ι_res ι_ic ι_bc ι_d : Type*} [Fintype ι_res] [Fintype ι_ic] [Fintype ι_bc] [Fintype ι_d]
    {m q : ℕ} (K₁ K₂ τ α₀ β₀ : ℝ) (f φ_ic φ_bc : ℝ × ℝ → ℝ)
    (pts_res : ι_res → ℝ × ℕ) (pts_ic : ι_ic → ℝ × ℝ) (pts_bc : ι_bc → ℝ × ℝ)
    (obs_pts : ι_d → ℝ × ℝ) (obs_u : ι_d → ℝ) (a : ℝ → ℝ)
    (S : SensorDeepONet (Bool × (ℝ × ℝ)) m 2 q) (S_fixed : SensorDeepONet (ℝ × ℝ) m 2 q)
    (hnet : S_fixed.net = S.net)
    (hsens : ∀ j, f (S_fixed.sensors j) =
      pairOrderInput (fun _ ↦ α₀) (fun _ ↦ β₀) (S.sensors j)) :
    variableOrderEpochObjective K₁ K₂ τ (fun _ ↦ α₀) (fun _ ↦ β₀) f φ_ic φ_bc
        pts_res pts_ic pts_bc obs_pts obs_u a S =
      fixedOrderEpochObjective K₁ K₂ τ α₀ β₀ f φ_ic φ_bc
        pts_res pts_ic pts_bc obs_pts obs_u a S_fixed := by
  rw [variableOrderEpochObjective_def, fixedOrderEpochObjective_def,
    variableOrderDeepONetPred_eq_fixedOrderDeepONetPred_of_const S S_fixed hnet
      a α₀ β₀ f hsens]

end VariableOrderFramework

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_continuous_left_comp_discontinuousAlphaTrue :
    ¬ Continuous (fun p : ℝ × ℝ ↦ discontinuousAlphaTrue p.2) := fun hcont ↦
  not_continuousAt_discontinuousAlphaTrue_half
    ((hcont.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).continuousAt)

/-- Intended-domain witness for Algorithm 2 and residual consistency: discontinuous variable
orders `α(x, t) = discontinuousAlphaTrue t ∈ (0, 1)`, `β(x, t) = 1 + discontinuousAlphaTrue t
∈ (1, 2)` and a concrete rank-`1` `Real.tanh`-activated `SensorDeepONet` whose prediction is
$C^\infty$-smooth, nonconstant, and obeys the consistency bound. -/
theorem exists_smooth_variableOrderDeepONetPred_of_discontinuous_orders :
    ∃ (S : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1) (α β f : ℝ × ℝ → ℝ),
      ¬ Continuous α ∧ ¬ Continuous β ∧
      0 < α (1, ((1 : ℕ) : ℝ) * (1 / 2)) ∧ α (1, ((1 : ℕ) : ℝ) * (1 / 2)) < 1 ∧
      1 < β (1, ((1 : ℕ) : ℝ) * (1 / 2)) ∧ β (1, ((1 : ℕ) : ℝ) * (1 / 2)) < 2 ∧
      ContDiff ℝ ⊤ (variableOrderDeepONetPred S Real.tanh α β) ∧
      variableOrderDeepONetPred S Real.tanh α β (0, 0) ≠
        variableOrderDeepONetPred S Real.tanh α β (1, 0) ∧
      |fpinnDiscreteResidual 1 1 (1 / 2) α β f
            (variableOrderDeepONetPred S Real.tanh α β) (1, 1) -
          fpinnContinuousResidual 1 1 α β f
            (variableOrderDeepONetPred S Real.tanh α β)
            (1, ((1 : ℕ) : ℝ) * (1 / 2))| ≤
        |1| * NumericalAnalysis.caputoL1ErrorConst (α (1, ((1 : ℕ) : ℝ) * (1 / 2))) *
            sSup ((fun s ↦ |iteratedDeriv 2
              (fun t ↦ variableOrderDeepONetPred S Real.tanh α β (1, t)) s|) ''
              Set.Icc 0 (((1 : ℕ) : ℝ) * (1 / 2))) *
            (1 / 2) ^ (2 - α (1, ((1 : ℕ) : ℝ) * (1 / 2))) +
          |1| * (9 * (((1 : ℕ) : ℝ) * (1 / 2)) ^ (2 - β (1, ((1 : ℕ) : ℝ) * (1 / 2))) /
            Real.Gamma (3 - β (1, ((1 : ℕ) : ℝ) * (1 / 2)))) *
            sSup ((fun s ↦ |iteratedDeriv 3
              (fun t ↦ variableOrderDeepONetPred S Real.tanh α β (1, t)) s|) ''
              Set.Icc 0 (((1 : ℕ) : ℝ) * (1 / 2))) * (1 / 2) := by
  let α : ℝ × ℝ → ℝ := fun p ↦ discontinuousAlphaTrue p.2
  let β : ℝ × ℝ → ℝ := fun p ↦ 1 + discontinuousAlphaTrue p.2
  let sensors : Fin 2 → Bool × (ℝ × ℝ) := fun j ↦
    if j = 0 then (false, (0, 1 / 2)) else (true, (0, 1 / 2))
  let S : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 := SensorDeepONet.singleLayer sensors
    ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 0⟩
    ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, fun _ ↦ 0⟩
  have hdis_β : ¬ Continuous β := fun hcont ↦ by
    have hsub : Continuous (fun p : ℝ × ℝ ↦ β p - 1) := hcont.sub continuous_const
    have heq : (fun p : ℝ × ℝ ↦ β p - 1) = fun p ↦ discontinuousAlphaTrue p.2 := by ext p; simp [β]
    rw [heq] at hsub; exact not_continuous_left_comp_discontinuousAlphaTrue hsub
  have hval : discontinuousAlphaTrue (1 / 2) = 9 / 10 := by norm_num [discontinuousAlphaTrue_def]
  have hα0 : 0 < α (1, ((1 : ℕ) : ℝ) * (1 / 2)) := by
    dsimp [α]; rw [Nat.cast_one, one_mul, hval]; norm_num
  have hα1 : α (1, ((1 : ℕ) : ℝ) * (1 / 2)) < 1 := by
    dsimp [α]; rw [Nat.cast_one, one_mul, hval]; norm_num
  have hβ1 : 1 < β (1, ((1 : ℕ) : ℝ) * (1 / 2)) := by
    dsimp [β]; rw [Nat.cast_one, one_mul, hval]; norm_num
  have hβ2 : β (1, ((1 : ℕ) : ℝ) * (1 / 2)) < 2 := by
    dsimp [β]; rw [Nat.cast_one, one_mul, hval]; norm_num
  have heval : ∀ x t : ℝ,
      variableOrderDeepONetPred S Real.tanh α β (x, t) =
        (α (0, 1 / 2) + β (0, 1 / 2)) * x := fun x t ↦ by
    simp [variableOrderDeepONetPred_apply, S, sensors, SensorDeepONet.singleLayer,
      SensorDeepONet.encode, DeepONet.evalScalarSpaceTime_apply, DeepONet.evalScalar_def,
      DeepONet.branchEval_def, DeepONet.trunkEval_def, Matrix.mulVec, dotProduct]
  have hne : variableOrderDeepONetPred S Real.tanh α β (0, 0) ≠
      variableOrderDeepONetPred S Real.tanh α β (1, 0) := by
    rw [heval, heval]; dsimp [α, β]; rw [hval]; norm_num
  refine ⟨S, α, β, 0, not_continuous_left_comp_discontinuousAlphaTrue, hdis_β,
    hα0, hα1, hβ1, hβ2, contDiff_variableOrderDeepONetPred_tanh S α β, hne, ?_⟩
  exact abs_fpinnDiscreteResidual_deepONet_tanh_sub_continuous_le 1 1 (1 / 2) α β 0
    S (pairOrderInput α β) 1 le_rfl (by norm_num) hα0 hα1 hβ2

/-- Joint non-vacuity witness for `fpinnTotalLoss`, `fpinnDiscreteTotalLoss`, `fpinnRelativeError`,
and `variableOrderEpoch_iterate_le` on nonzero reference solution `u_true (x, t) = x`. -/
theorem exists_exact_and_perturbed_fpinnTotalLoss_and_epoch_step :
    ∃ (α β f φ_ic φ_bc u_true : ℝ × ℝ → ℝ)
      (pts_res_c pts_ic pts_bc test_pts : Fin 1 → ℝ × ℝ) (pts_res_d : Fin 1 → ℝ × ℕ)
      (S_exact S_pert : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1)
      (step : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 → SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1),
      u_true ∘ test_pts ≠ 0 ∧
      fpinnTotalLoss 1 1 α β f φ_ic φ_bc pts_res_c pts_ic pts_bc test_pts (u_true ∘ test_pts)
        (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 ∧
      fpinnDiscreteTotalLoss 1 1 (1 / 2) α β f φ_ic φ_bc pts_res_d pts_ic pts_bc test_pts
        (u_true ∘ test_pts) (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 ∧
      fpinnRelativeError test_pts u_true
        (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 ∧
      0 < fpinnTotalLoss 1 1 α β f φ_ic φ_bc pts_res_c pts_ic pts_bc test_pts (u_true ∘ test_pts)
        (variableOrderDeepONetPred S_pert Real.tanh α β) ∧
      0 < fpinnDiscreteTotalLoss 1 1 (1 / 2) α β f φ_ic φ_bc pts_res_d pts_ic pts_bc test_pts
        (u_true ∘ test_pts) (variableOrderDeepONetPred S_pert Real.tanh α β) ∧
      0 < fpinnRelativeError test_pts u_true
        (variableOrderDeepONetPred S_pert Real.tanh α β) ∧
      (∀ S,
        variableOrderEpochObjective 1 1 (1 / 2) α β f φ_ic φ_bc pts_res_d pts_ic pts_bc
          test_pts (u_true ∘ test_pts) Real.tanh (step S) ≤
        variableOrderEpochObjective 1 1 (1 / 2) α β f φ_ic φ_bc pts_res_d pts_ic pts_bc
          test_pts (u_true ∘ test_pts) Real.tanh S) ∧
      variableOrderEpochObjective 1 1 (1 / 2) α β f φ_ic φ_bc pts_res_d pts_ic pts_bc
        test_pts (u_true ∘ test_pts) Real.tanh (step^[1] S_pert) = 0 := by
  let α : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
  let β : ℝ × ℝ → ℝ := fun _ ↦ 3 / 2
  let u_true : ℝ × ℝ → ℝ := fun p ↦ p.1
  let f : ℝ × ℝ → ℝ := 0
  let sensors : Fin 2 → Bool × (ℝ × ℝ) := fun j ↦
    if j = 0 then (false, (0, 0)) else (true, (0, 0))
  let W_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 0
  let Lt : AffineLayer 2 1 := ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, fun _ ↦ 0⟩
  let S_exact : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 :=
    SensorDeepONet.singleLayer sensors ⟨W_b, fun _ ↦ 0⟩ Lt
  let S_pert : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 :=
    SensorDeepONet.singleLayer sensors ⟨W_b, fun _ ↦ 1⟩ Lt
  let pts_c : Fin 1 → ℝ × ℝ := fun _ ↦ (2, 1 / 2)
  let pts_d : Fin 1 → ℝ × ℕ := fun _ ↦ (2, 1)
  let step : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 → SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 :=
    fun _ ↦ S_exact
  have hexact_eq : variableOrderDeepONetPred S_exact Real.tanh α β = u_true := by
    ext ⟨x, t⟩
    simp [variableOrderDeepONetPred_apply, S_exact, W_b, Lt, sensors, α, β, u_true,
      SensorDeepONet.singleLayer, SensorDeepONet.encode, DeepONet.evalScalarSpaceTime_apply,
      DeepONet.evalScalar_def, DeepONet.branchEval_def, DeepONet.trunkEval_def,
      Matrix.mulVec, dotProduct]
  have hpert_at : variableOrderDeepONetPred S_pert Real.tanh α β (2, 1 / 2) = 4 := by
    simp [variableOrderDeepONetPred_apply, S_pert, W_b, Lt, sensors, α, β,
      SensorDeepONet.singleLayer, SensorDeepONet.encode, DeepONet.evalScalarSpaceTime_apply,
      DeepONet.evalScalar_def, DeepONet.branchEval_def, DeepONet.trunkEval_def,
      Matrix.mulVec, dotProduct]
    norm_num
  have h2 : ∀ z : ℝ, iteratedDeriv 2 (fun ξ : ℝ ↦ ξ) z = 0 := fun z ↦ by
    have hd1 : deriv (fun ξ : ℝ ↦ ξ) = fun _ ↦ 1 := by ext ξ; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hres_c : ∀ i : Fin 1, fpinnContinuousResidual 1 1 α β f u_true (pts_c i) = 0 := fun _ ↦ by
    simp [fpinnContinuousResidual_apply, u_true, f, MeasureTheory.caputoDeriv_const,
      MeasureTheory.caputoDerivOrder_const, h2]
  have hres_d : ∀ i : Fin 1,
      fpinnDiscreteResidual 1 1 (1 / 2) α β f u_true (pts_d i) = 0 := fun _ ↦ by
    have hd0 : deriv (fun _ : ℝ ↦ (2 : ℝ)) 0 = 0 := deriv_const 0 2
    simp [fpinnDiscreteResidual_apply, u_true, f, pts_d, NumericalAnalysis.caputoL1Diff_const,
      hd0, NumericalAnalysis.caputoL2Approx_const, h2]
  have hu_nz : u_true ∘ pts_c ≠ 0 := fun h ↦ by simpa [u_true, pts_c] using congrFun h 0
  have hpert_ne : variableOrderDeepONetPred S_pert Real.tanh α β ∘ pts_c ≠ u_true ∘ pts_c := by
    intro h; have h0 := congrFun h 0
    simp only [Function.comp_apply, pts_c, u_true] at h0; linarith [hpert_at]
  have h_tot_exact : fpinnTotalLoss 1 1 α β f u_true u_true pts_c pts_c pts_c pts_c
      (u_true ∘ pts_c) (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 := by
    rw [hexact_eq, fpinnTotalLoss_eq_zero_iff]
    exact ⟨hres_c, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_disc_exact : fpinnDiscreteTotalLoss 1 1 (1 / 2) α β f u_true u_true pts_d pts_c pts_c
      pts_c (u_true ∘ pts_c) (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 := by
    rw [hexact_eq, fpinnDiscreteTotalLoss_eq_zero_iff]
    exact ⟨hres_d, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hdata_pos : 0 < fpinnDataLoss pts_c (u_true ∘ pts_c)
      (variableOrderDeepONetPred S_pert Real.tanh α β) := by
    refine lt_of_le_of_ne (fpinnDataLoss_nonneg _ _ _) (Ne.symm ?_)
    intro hzero; rw [fpinnDataLoss_def, dataLoss_eq_zero_iff] at hzero
    exact hpert_ne (funext hzero)
  refine ⟨α, β, f, u_true, u_true, u_true, pts_c, pts_c, pts_c, pts_c, pts_d,
    S_exact, S_pert, step, hu_nz, h_tot_exact, h_disc_exact, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hexact_eq, fpinnRelativeError_def, NumericalAnalysis.relativeL2Error_self]
  · rw [fpinnTotalLoss_def]
    exact lt_of_lt_of_le hdata_pos
      (le_add_of_nonneg_left (fpinnPhysicalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _))
  · rw [fpinnDiscreteTotalLoss_def]
    exact lt_of_lt_of_le hdata_pos
      (le_add_of_nonneg_left (fpinnDiscretePhysicalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
  · rw [fpinnRelativeError_def]
    exact (NumericalAnalysis.relativeL2Error_pos_iff hu_nz).mpr hpert_ne
  · intro S; rw [variableOrderEpochObjective_def, h_disc_exact]
    exact variableOrderEpochObjective_nonneg 1 1 (1 / 2) α β f u_true u_true
      pts_d pts_c pts_c pts_c (u_true ∘ pts_c) Real.tanh S
  · rw [Function.iterate_one, variableOrderEpochObjective_def]; exact h_disc_exact

/-- Joint non-vacuity witness for `fpinnInitialVelocityLoss`, `fpinnTwoTermTotalLoss`, and
`fpinnTwoTermDiscreteTotalLoss` (exact solution vs. velocity-perturbed field). -/
theorem exists_exact_and_perturbed_fpinnTwoTermTotalLoss :
    ∃ (α β f φ_ic0 φ_ic1 φ_bc u_true : ℝ × ℝ → ℝ)
      (pts_res_c pts_ic0 pts_ic1 pts_bc test_pts : Fin 1 → ℝ × ℝ)
      (pts_res_d : Fin 1 → ℝ × ℕ)
      (S_exact S_pert : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1),
      u_true ∘ test_pts ≠ 0 ∧
      fpinnTwoTermTotalLoss 1 1 α β f φ_ic0 φ_ic1 φ_bc pts_res_c pts_ic0 pts_ic1 pts_bc
        test_pts (u_true ∘ test_pts) (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 ∧
      fpinnTwoTermDiscreteTotalLoss 1 1 (1 / 2) α β f φ_ic0 φ_ic1 φ_bc pts_res_d pts_ic0
        pts_ic1 pts_bc test_pts (u_true ∘ test_pts)
        (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 ∧
      0 < fpinnInitialVelocityLoss φ_ic1 pts_ic1
        (variableOrderDeepONetPred S_pert Real.tanh α β) ∧
      0 < fpinnTwoTermTotalLoss 1 1 α β f φ_ic0 φ_ic1 φ_bc pts_res_c pts_ic0 pts_ic1 pts_bc
        test_pts (u_true ∘ test_pts) (variableOrderDeepONetPred S_pert Real.tanh α β) ∧
      0 < fpinnTwoTermDiscreteTotalLoss 1 1 (1 / 2) α β f φ_ic0 φ_ic1 φ_bc pts_res_d pts_ic0
        pts_ic1 pts_bc test_pts (u_true ∘ test_pts)
        (variableOrderDeepONetPred S_pert Real.tanh α β) := by
  let α : ℝ × ℝ → ℝ := fun _ ↦ 1 / 2
  let β : ℝ × ℝ → ℝ := fun _ ↦ 3 / 2
  let u_true : ℝ × ℝ → ℝ := fun p ↦ p.1
  let sensors : Fin 2 → Bool × (ℝ × ℝ) := fun j ↦ if j = 0 then (false, (0, 0)) else (true, (0, 0))
  let W_b : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 0
  let S_exact : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 :=
    SensorDeepONet.singleLayer sensors ⟨W_b, fun _ ↦ 0⟩
      ⟨Matrix.of fun _ j ↦ if j = 0 then 1 else 0, fun _ ↦ 0⟩
  let S_pert : SensorDeepONet (Bool × (ℝ × ℝ)) 2 2 1 :=
    SensorDeepONet.singleLayer sensors ⟨W_b, fun _ ↦ 0⟩ ⟨Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
  let pts_c : Fin 1 → ℝ × ℝ := fun _ ↦ (2, 1 / 2)
  let pts_ic : Fin 1 → ℝ × ℝ := fun _ ↦ (2, 0)
  let pts_d : Fin 1 → ℝ × ℕ := fun _ ↦ (2, 1)
  have hexact_eq : variableOrderDeepONetPred S_exact Real.tanh α β = u_true := by
    ext ⟨x, t⟩; simp [variableOrderDeepONetPred_apply, S_exact, W_b, sensors, α, β, u_true,
      SensorDeepONet.singleLayer, SensorDeepONet.encode, DeepONet.evalScalarSpaceTime_apply,
      DeepONet.evalScalar_def, DeepONet.branchEval_def, DeepONet.trunkEval_def,
      Matrix.mulVec, dotProduct]
  have hpert_eq : variableOrderDeepONetPred S_pert Real.tanh α β =
      fun p : ℝ × ℝ ↦ p.1 + p.2 + 1 := by
    ext ⟨x, t⟩; simp [variableOrderDeepONetPred_apply, S_pert, W_b, sensors, α, β,
      SensorDeepONet.singleLayer, SensorDeepONet.encode, DeepONet.evalScalarSpaceTime_apply,
      DeepONet.evalScalar_def, DeepONet.branchEval_def, DeepONet.trunkEval_def,
      Matrix.mulVec, dotProduct]
  have h2 : ∀ z : ℝ, iteratedDeriv 2 (fun ξ : ℝ ↦ ξ) z = 0 := fun z ↦ by
    have hd1 : deriv (fun ξ : ℝ ↦ ξ) = fun _ ↦ 1 := by ext ξ; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_const]
  have hres_c : ∀ i : Fin 1, fpinnContinuousResidual 1 1 α β 0 u_true (pts_c i) = 0 := fun _ ↦ by
    simp [fpinnContinuousResidual_apply, u_true, MeasureTheory.caputoDeriv_const,
      MeasureTheory.caputoDerivOrder_const, h2]
  have hres_d : ∀ i : Fin 1,
      fpinnDiscreteResidual 1 1 (1 / 2) α β 0 u_true (pts_d i) = 0 := fun _ ↦ by
    simp [fpinnDiscreteResidual_apply, u_true, pts_d, NumericalAnalysis.caputoL1Diff_const,
      NumericalAnalysis.caputoL2Approx_const, h2]
  have hvel_pos : 0 < fpinnInitialVelocityLoss 0 pts_ic
      (variableOrderDeepONetPred S_pert Real.tanh α β) := by
    rw [hpert_eq, fpinnInitialVelocityLoss_def, boundaryLoss_def]
    have hd : deriv (fun s : ℝ ↦ (2 : ℝ) + s + 1) 0 = 1 := by simp
    simp [pts_ic, hd]
  have h_tot : fpinnTwoTermTotalLoss 1 1 α β 0 u_true 0 u_true pts_c pts_ic pts_ic pts_c
      pts_c (u_true ∘ pts_c) (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 := by
    rw [hexact_eq, fpinnTwoTermTotalLoss_eq_zero_iff]
    exact ⟨hres_c, fun _ ↦ rfl, fun _ ↦ by simp [u_true], fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h_disc : fpinnTwoTermDiscreteTotalLoss 1 1 (1 / 2) α β 0 u_true 0 u_true pts_d
      pts_ic pts_ic pts_c pts_c (u_true ∘ pts_c)
      (variableOrderDeepONetPred S_exact Real.tanh α β) = 0 := by
    rw [hexact_eq, fpinnTwoTermDiscreteTotalLoss_eq_zero_iff]
    exact ⟨hres_d, fun _ ↦ rfl, fun _ ↦ by simp [u_true], fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨α, β, 0, u_true, 0, u_true, u_true, pts_c, pts_ic, pts_ic, pts_c, pts_c, pts_d,
    S_exact, S_pert, fun h ↦ by simpa [u_true, pts_c] using congrFun h 0, h_tot, h_disc, hvel_pos,
    ?_, ?_⟩
  · rw [fpinnTwoTermTotalLoss_eq_fpinnTotalLoss_add]
    exact lt_of_lt_of_le hvel_pos
      (le_add_of_nonneg_left (fpinnTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _))
  · rw [fpinnTwoTermDiscreteTotalLoss_eq_fpinnDiscreteTotalLoss_add]
    exact lt_of_lt_of_le hvel_pos
      (le_add_of_nonneg_left (fpinnDiscreteTotalLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _))

end Witnesses

attribute [nolint defsWithUnderscore]
  fpinnContinuousOp fpinnContinuousResidual fpinnDiscreteOp fpinnDiscreteResidual
  fpinnInitialLoss fpinnBoundaryLoss fixedOrderDeepONetPred fixedOrderApproxForcing
  fixedOrderEpochObjective variableOrderDeepONetPred variableOrderApproxForcing

end Papers.arxiv_2605_16594
