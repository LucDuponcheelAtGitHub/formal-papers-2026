module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures --
applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_11825.FiniteVolumeLP
public import Papers.arxiv_2604_11825.InteriorPointMethod
public import Papers.arxiv_2604_11825.MeasureValuedDefs
public import Papers.arxiv_2604_11825.PrototypeEntropies
public import Papers.arxiv_2604_11825.RandomCollocationLP
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum Linear Programming Complexity, Prototype Speedups, and Random PDE Advantage

Lean 4 formalization of Sections 3.1 (lines 536–617, Tables 1–3), 3.2
(lines 618–663, Tables 4–5), and 4.2 complexity and quantum-advantage analysis (lines 812–855,
Tables 7–8), together with an end-to-end Young-measure synthesis, of Shi Jin, Nana Liu,
Mária Lukáčová-Medviďová, and Yuhuan Yuan, *Quantum algorithms for Young measures -- applications
to nonlinear partial differential equations* (`arXiv:2604.11825v1`,
`arXiv1.tex`), verified under standard Lean axioms:

1. **Matrix-level classical and quantum LP complexity scale functionals**: `vecL1Norm`,
   `ipmCostScale`, `sipmCostScale`, `qipmCostScale`, `qipmMuCostScale` (`μ ≤ √(2s)` bound),
   `qzsgCostScale`, `qzsgDualCostScale`, `qcpQueryCostScale`, `qcpGateCostScale`, `qsdpCostScale`,
   and the diagonal semidefinite-programming embedding of standard-form linear programs.
2. **Structured Young-measure LP bounds, `detAllStepMatrix` specialization, and particle methods**:
   parametric two-sided cost bounds covering deterministic (`Mω = 1`) and random (`Mω = Nω ^ m`)
   collocation matrices, complete Table 2–3 specialization on `detAllStepMatrix` (with two-sided
   `qzsgCostScale` bounds), and particle-method `(d, n)`-dimension invariance.
3. **Precision scaling and deterministic no-advantage**: `k`-th order phase-quadrature advantage
   `Nξ ^ (n - k)` (`Tendsto ... atTop ↔ k < n`), higher-order FxM (`N ^ (c - q - k)`) versus
   exponential decay of quantum advantage under spectral accuracy (`ε = exp(-N)`), and
   deterministic no-advantage against direct `O(d Nt Nx^d)` classical PDE solvers.
4. **Prototype PDE dimensions and 3D speedup exponents**: state dimensions `1, d + 1, d + 2`
   matching `ℝ`, `BarotropicState d`, and `FullEulerState d`, Table 4–5 exponents, and exact
   `d = 3`, `ω = 2.38` first-order SIPM-to-QCP query/gate exponents (`4.4, 10.04, 11.92` and
   `-0.6, 2.04, 2.92`).
5. **Random PDE Table 7 complexity, quantum advantage threshold, and observable bottleneck**:
   complete Table 7 specialization `randAllStepMatrix_table7_bounds` on `randAllStepMatrix`,
   QCP gate speedup `Nω ^ m * Nξ ^ n * ε = N ^ (m + n - 1)`, headline threshold
   `Tendsto ... atTop atTop ↔ n + d + 3 < m`, Table 8 (`d = 3`) prototype speedups including
   `N ^ (m / 2 - 5.5)` and `N ^ 44.5` at `m = 100`, and the `N ^ (d + 1 + m + n)` deterministic
   observable integration bottleneck.
6. **End-to-end synthesis**: `youngMeasure_qlp_end_to_end` uniting KKT primal–dual optimality,
   feasible `ℓ¹` mass, and `qcpQueryCostScale` bounds on `detAllStepMatrix` with continuous
   strict-Jensen Dirac collapse and weak-entropy recovery, instantiated on inviscid Burgers.

## Main declarations

- `Papers.arxiv_2604_11825.ipmCostScale`, `Papers.arxiv_2604_11825.sipmCostScale`,
  `Papers.arxiv_2604_11825.qipmCostScale`, `Papers.arxiv_2604_11825.qzsgCostScale`,
  `Papers.arxiv_2604_11825.qcpQueryCostScale`, `Papers.arxiv_2604_11825.qcpGateCostScale`,
  `Papers.arxiv_2604_11825.qsdpCostScale`.
- `Papers.arxiv_2604_11825.isPrimalFeasible_iff_diagonal_posSemidef_trace`,
  `Papers.arxiv_2604_11825.structuredYoungLP_cost_bounds`,
  `Papers.arxiv_2604_11825.detAllStepMatrix_table3_bounds`,
  `Papers.arxiv_2604_11825.particleMethod_dimension_invariance`.
- `Papers.arxiv_2604_11825.tendsto_phaseQuadrature_advantage_atTop_iff`,
  `Papers.arxiv_2604_11825.tendsto_spectral_advantage_zero`,
  `Papers.arxiv_2604_11825.detAllStepMatrix_no_direct_advantage`.
- `Papers.arxiv_2604_11825.prototype3D_sipm_qcp_speedup_exponents`,
  `Papers.arxiv_2604_11825.randAllStepMatrix_table7_bounds`,
  `Papers.arxiv_2604_11825.tendsto_randDirect_div_qcpQuery_atTop_iff`,
  `Papers.arxiv_2604_11825.randObservable_gt_directCollocation`,
  `Papers.arxiv_2604_11825.youngMeasure_qlp_end_to_end`.

## Source correspondence

- Section 3.1, Tables 1–3 (lines 536–617): Sections 1–3 below (noting that the inline
  display `O(N^{c-q}/\epsilon) = O(N^{c-q-k})` at line 607 is a typographical slip for
  `O(N^{c-q} \epsilon) = O(N^{c-q-k})` stated in the preceding sentence).
- Section 3.2, Tables 4–5 (lines 618–663): Section 4 below.
- Section 4.2, Tables 7–8 (lines 812–855): Section 5 below.
-/

public section

namespace Papers.arxiv_2604_11825

open Filter MeasureTheory
open scoped Kronecker Matrix Topology

/-! ### 1. Matrix-Level Classical & Quantum LP Complexity Scales (Section 3.1, Table 1) -/

/-- Vector `ℓ¹`-norm `R₁ = ∑ j, |F j|` of a primal LP vector `F : κ → ℝ`. -/
def vecL1Norm {κ : Type*} [Fintype κ] (F : κ → ℝ) : ℝ := ∑ j : κ, |F j|

/-- Definitional formula for `vecL1Norm`. -/
theorem vecL1Norm_def {κ : Type*} [Fintype κ] (F : κ → ℝ) : vecL1Norm F = ∑ j : κ, |F j| := by rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {κ : Type*} [Fintype κ] (F : κ → ℝ) : 0 ≤ vecL1Norm F :=
  Finset.sum_nonneg fun j _ ↦ abs_nonneg (F j)

/-- Classical Lee–Sidford interior-point cost scale `√s (nnz(M) + s²)` with `s = |κ|`. -/
noncomputable def ipmCostScale {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  (Fintype.card κ : ℝ) ^ (1 / 2 : ℝ) * ((M.nnz : ℝ) + (Fintype.card κ : ℝ) ^ (2 : ℝ))

/-- Definitional formula for `ipmCostScale`. -/
theorem ipmCostScale_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    ipmCostScale M =
      (Fintype.card κ : ℝ) ^ (1 / 2 : ℝ) * ((M.nnz : ℝ) + (Fintype.card κ : ℝ) ^ (2 : ℝ)) := by rfl

/-- Classical Cohen–Lee–Song stochastic IPM cost scale `s ^ ω` with `s = |κ|`. -/
noncomputable def sipmCostScale {ι κ : Type*} [Fintype κ] (_M : Matrix ι κ ℝ) (ω : ℝ) : ℝ :=
  (Fintype.card κ : ℝ) ^ ω

/-- Definitional formula for `sipmCostScale`. -/
theorem sipmCostScale_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (ω : ℝ) :
    sipmCostScale M ω = (Fintype.card κ : ℝ) ^ ω := by rfl

/-- Quantum interior-point cost scale `κNewt ^ 3 * s ^ 2 / δ ^ 2` with tomography error `δ`. -/
noncomputable def qipmCostScale {ι κ : Type*} [Fintype κ] (_M : Matrix ι κ ℝ) (κNewt δ : ℝ) : ℝ :=
  κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (2 : ℝ) / δ ^ (2 : ℝ)

/-- Definitional formula for `qipmCostScale`. -/
theorem qipmCostScale_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (κNewt δ : ℝ) :
    qipmCostScale M κNewt δ =
      κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (2 : ℝ) / δ ^ (2 : ℝ) := by rfl

/-- Block-encoding QIPM cost scale `κNewt ^ 3 * s ^ (3 / 2) * μ / δ ^ 2`. -/
noncomputable def qipmMuCostScale {ι κ : Type*} [Fintype κ] (_M : Matrix ι κ ℝ)
    (κNewt μ δ : ℝ) : ℝ :=
  κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (3 / 2 : ℝ) * μ / δ ^ (2 : ℝ)

/-- Definitional formula for `qipmMuCostScale`. -/
theorem qipmMuCostScale_def {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (κNewt μ δ : ℝ) :
    qipmMuCostScale M κNewt μ δ =
      κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (3 / 2 : ℝ) * μ / δ ^ (2 : ℝ) := by rfl

/-- Under the block-encoding bound `μ ≤ √(2 s)`, `qipmMuCostScale` is bounded by
`√2 * qipmCostScale`. -/
theorem qipmMuCostScale_le_sqrt_two_mul {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    {κNewt μ δ : ℝ} (hκ : 0 ≤ κNewt) (hδ : 0 < δ)
    (hμ : μ ≤ Real.sqrt (2 * (Fintype.card κ : ℝ))) :
    qipmMuCostScale M κNewt μ δ ≤ Real.sqrt 2 * qipmCostScale M κNewt δ := by
  rw [qipmMuCostScale_def, qipmCostScale_def, ← mul_div_assoc]
  have hs : 0 ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _
  have hsqrt : Real.sqrt (2 * (Fintype.card κ : ℝ)) =
      Real.sqrt 2 * (Fintype.card κ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul zero_le_two, ← Real.sqrt_eq_rpow]
  have hrpow : (Fintype.card κ : ℝ) ^ (3 / 2 : ℝ) * (Fintype.card κ : ℝ) ^ (1 / 2 : ℝ) =
      (Fintype.card κ : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_add' hs (by norm_num)]; norm_num
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hδ.le _)
  calc κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (3 / 2 : ℝ) * μ
      ≤ κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (2 * (Fintype.card κ : ℝ)) :=
        mul_le_mul_of_nonneg_left hμ (mul_nonneg (Real.rpow_nonneg hκ _) (Real.rpow_nonneg hs _))
    _ = Real.sqrt 2 * (κNewt ^ (3 : ℝ) * (Fintype.card κ : ℝ) ^ (2 : ℝ)) := by
        rw [hsqrt, ← hrpow]; ring

section RowColMatrixScales
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Quantum zero-sum-game LP cost scale `√s_M * (‖F‖₁ / ε) ^ (7 / 2)`. -/
noncomputable def qzsgCostScale (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) : ℝ :=
  (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) * (vecL1Norm F / ε) ^ (7 / 2 : ℝ)

/-- Definitional formula for `qzsgCostScale`. -/
theorem qzsgCostScale_def (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) :
    qzsgCostScale M F ε =
      (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) * (vecL1Norm F / ε) ^ (7 / 2 : ℝ) := by rfl

/-- Dual-multiplier-explicit QZSG cost scale `√s_M * (‖F‖₁ * (dualL1 + 1) / ε) ^ (7 / 2)`. -/
noncomputable def qzsgDualCostScale (M : Matrix ι κ ℝ) (F : κ → ℝ) (dualL1 ε : ℝ) : ℝ :=
  (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) * (vecL1Norm F * (dualL1 + 1) / ε) ^ (7 / 2 : ℝ)

/-- Definitional formula for `qzsgDualCostScale`. -/
theorem qzsgDualCostScale_def (M : Matrix ι κ ℝ) (F : κ → ℝ) (dualL1 ε : ℝ) :
    qzsgDualCostScale M F dualL1 ε =
      (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) *
        (vecL1Norm F * (dualL1 + 1) / ε) ^ (7 / 2 : ℝ) := by rfl

/-- Nonnegative dual `ℓ¹`-norm `0 ≤ dualL1` yields the exact scaling identity
`qzsgDualCostScale M F dualL1 ε = (dualL1 + 1) ^ (7 / 2) * qzsgCostScale M F ε` and lower bound
`qzsgCostScale M F ε ≤ qzsgDualCostScale M F dualL1 ε`. -/
theorem qzsgDualCostScale_bounds (M : Matrix ι κ ℝ) (F : κ → ℝ) {dualL1 ε : ℝ}
    (hd0 : 0 ≤ dualL1) (hε : 0 < ε) :
    qzsgCostScale M F ε ≤ qzsgDualCostScale M F dualL1 ε ∧
      qzsgDualCostScale M F dualL1 ε = (dualL1 + 1) ^ (7 / 2 : ℝ) * qzsgCostScale M F ε := by
  have hF : 0 ≤ vecL1Norm F := vecL1Norm_nonneg F
  have hbase : 0 ≤ vecL1Norm F / ε := div_nonneg hF hε.le
  have heq : qzsgDualCostScale M F dualL1 ε =
      (dualL1 + 1) ^ (7 / 2 : ℝ) * qzsgCostScale M F ε := by
    rw [qzsgDualCostScale_def, qzsgCostScale_def, mul_div_right_comm, mul_comm _ (dualL1 + 1),
      Real.mul_rpow (by linarith) hbase]
    ring
  refine ⟨?_, heq⟩
  rw [heq]
  exact le_mul_of_one_le_left
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hbase _))
    (Real.one_le_rpow (by linarith) (by positivity))

/-- Quantum central-path (QCP) query cost scale `√(r + s) * ‖F‖₁ / ε`. -/
noncomputable def qcpQueryCostScale (_M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) : ℝ :=
  ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * vecL1Norm F / ε

/-- Definitional formula for `qcpQueryCostScale`. -/
theorem qcpQueryCostScale_def (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) :
    qcpQueryCostScale M F ε =
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * vecL1Norm F / ε := by rfl

/-- Quantum central-path (QCP) gate cost scale `qcpQueryCostScale M F ε * nnz(M)`. -/
noncomputable def qcpGateCostScale (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) : ℝ :=
  qcpQueryCostScale M F ε * (M.nnz : ℝ)

/-- Definitional formula for `qcpGateCostScale`. -/
theorem qcpGateCostScale_def (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) :
    qcpGateCostScale M F ε = qcpQueryCostScale M F ε * (M.nnz : ℝ) := by rfl

/-- Quantum semidefinite-programming (QSDP) query cost scale `r * ‖F‖₁ ^ 2 * s / ε ^ 2`. -/
noncomputable def qsdpCostScale (_M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * vecL1Norm F ^ 2 * (Fintype.card κ : ℝ) / ε ^ 2

/-- Definitional formula for `qsdpCostScale`. -/
theorem qsdpCostScale_def (M : Matrix ι κ ℝ) (F : κ → ℝ) (ε : ℝ) :
    qsdpCostScale M F ε =
      (Fintype.card ι : ℝ) * vecL1Norm F ^ 2 * (Fintype.card κ : ℝ) / ε ^ 2 := by rfl

end RowColMatrixScales

private theorem trace_diagonal_mul_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c F : κ → ℝ) :
    (Matrix.diagonal c * Matrix.diagonal F).trace = c ⬝ᵥ F := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, dotProduct]

/-- **Diagonal SDP Embedding of Standard-Form LP**: `F` is primal-feasible for `(M, b)` if and
only if `Matrix.diagonal F` is positive semidefinite and satisfies the linear trace constraints
`Tr(diag(M_i) diag(F)) = b_i`, while `Matrix.diagonal F` is symmetric and commutes with every
diagonal Hamiltonian (exhibiting zero off-diagonal coherence). -/
theorem isPrimalFeasible_iff_diagonal_posSemidef_trace {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (b : ι → ℝ) (F : κ → ℝ) :
    (LinearProgramming.IsPrimalFeasible M b F ↔
      (Matrix.diagonal F).PosSemidef ∧
        ∀ i : ι, (Matrix.diagonal (M i) * Matrix.diagonal F).trace = b i) ∧
    (Matrix.diagonal F).IsSymm ∧
    ∀ H : κ → ℝ, Commute (Matrix.diagonal H) (Matrix.diagonal F) := by
  refine ⟨?_, Matrix.isSymm_diagonal F, fun H ↦ ?_⟩
  · rw [LinearProgramming.isPrimalFeasible_iff, Matrix.posSemidef_diagonal_iff, funext_iff]
    simp_rw [trace_diagonal_mul_diagonal, Matrix.mulVec, and_comm]
  · change Matrix.diagonal H * Matrix.diagonal F = Matrix.diagonal F * Matrix.diagonal H
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; ext j k; simp [mul_comm]

/-! ### 2. Structured Young-Measure LP Bounds, `detAllStepMatrix` (Tables 2–3), & Particles -/

private theorem rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) ∧ x ^ (3 / 2 : ℝ) * x = x ^ (5 / 2 : ℝ) :=
  ⟨calc x ^ (1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add' hx (by norm_num)]; norm_num,
   calc x ^ (3 / 2 : ℝ) * x = x ^ (3 / 2 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add' hx (by norm_num)]; norm_num⟩

/-- General two-sided complexity bounds for structured Young-measure LPs covering both
deterministic (`Mω = 1`) and random collocation (`Mω = Nω ^ m`) constraint matrices. -/
theorem structuredYoungLP_cost_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (F : κ → ℝ) {q Mω Mξ n Cnnz : ℕ} {ω κNewt δ ε : ℝ}
    (hr : Fintype.card ι = q * (1 + Mω * n)) (hs : Fintype.card κ = q * Mω * Mξ)
    (hR1 : vecL1Norm F = (q : ℝ)) (hnnz_lo : q * Mω * Mξ ≤ M.nnz)
    (hnnz_hi : M.nnz ≤ q * Mω * Mξ * Cnnz)
    (hq : 1 ≤ q) (hMω : 1 ≤ Mω) (hMξ : 1 ≤ Mξ) (hε : 0 < ε) :
    let qR := (q : ℝ); let ωR := (Mω : ℝ); let ξR := (Mξ : ℝ)
    (qR ^ (5 / 2 : ℝ) * ωR ^ (5 / 2 : ℝ) * ξR ^ (5 / 2 : ℝ) ≤ ipmCostScale M ∧
      ipmCostScale M ≤
        ((Cnnz : ℝ) + 1) * (qR ^ (5 / 2 : ℝ) * ωR ^ (5 / 2 : ℝ) * ξR ^ (5 / 2 : ℝ))) ∧
    sipmCostScale M ω = qR ^ ω * ωR ^ ω * ξR ^ ω ∧
    qipmCostScale M κNewt δ =
      κNewt ^ (3 : ℝ) * qR ^ (2 : ℝ) * ωR ^ (2 : ℝ) * ξR ^ (2 : ℝ) / δ ^ (2 : ℝ) ∧
    (qR ^ (3 / 2 : ℝ) * ωR ^ (1 / 2 : ℝ) * ξR ^ (1 / 2 : ℝ) / ε ≤ qcpQueryCostScale M F ε ∧
      qcpQueryCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (qR ^ (3 / 2 : ℝ) * ωR ^ (1 / 2 : ℝ) * ξR ^ (1 / 2 : ℝ) / ε)) ∧
    (qR ^ (5 / 2 : ℝ) * ωR ^ (3 / 2 : ℝ) * ξR ^ (3 / 2 : ℝ) / ε ≤ qcpGateCostScale M F ε ∧
      qcpGateCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Cnnz : ℝ) *
        (qR ^ (5 / 2 : ℝ) * ωR ^ (3 / 2 : ℝ) * ξR ^ (3 / 2 : ℝ) / ε)) ∧
    qsdpCostScale M F ε = ((1 + Mω * n : ℕ) : ℝ) * qR ^ 4 * ωR * ξR / ε ^ 2 := by
  set sN : ℕ := q * Mω * Mξ
  have hs_pos : 1 ≤ sN := Nat.mul_le_mul (Nat.mul_le_mul hq hMω) hMξ
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hω0 : 0 ≤ (Mω : ℝ) := Nat.cast_nonneg Mω
  have hξ0 : 0 ≤ (Mξ : ℝ) := Nat.cast_nonneg Mξ
  have hs0 : 0 ≤ (sN : ℝ) := Nat.cast_nonneg sN
  have hs_cast : (sN : ℝ) = (q : ℝ) * (Mω : ℝ) * (Mξ : ℝ) := by simp [sN]
  have hs_rpow : ∀ p : ℝ, (sN : ℝ) ^ p = (q : ℝ) ^ p * (Mω : ℝ) ^ p * (Mξ : ℝ) ^ p := fun p ↦ by
    rw [hs_cast, Real.mul_rpow (mul_nonneg hq0 hω0) hξ0, Real.mul_rpow hq0 hω0]
  have hs52 : (sN : ℝ) ^ (1 / 2 : ℝ) * (sN : ℝ) ^ (2 : ℝ) = (sN : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_add' hs0 (by norm_num)]; norm_num
  obtain ⟨hq32, hq52⟩ := rpow_half_mul_self hq0
  obtain ⟨hω32, _⟩ := rpow_half_mul_self hω0
  obtain ⟨hξ32, _⟩ := rpow_half_mul_self hξ0
  have hqcp_lo : (q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε ≤
      qcpQueryCostScale M F ε := by
    rw [qcpQueryCostScale_def, hr, hs, hR1]
    have hle : (sN : ℝ) ^ (1 / 2 : ℝ) ≤ ((q * (1 + Mω * n) + sN : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hs0 (by exact_mod_cast Nat.le_add_left sN _) (by positivity)
    calc (q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε
        = (sN : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) / ε := by rw [hs_rpow, ← hq32]; ring
      _ ≤ ((q * (1 + Mω * n) + sN : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hq0) hε.le
  have hqcp_hi : qcpQueryCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
      ((q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε) := by
    rw [qcpQueryCostScale_def, hr, hs, hR1]
    have hrs : q * (1 + Mω * n) + sN ≤ (n + 2) * sN := by
      have h3 : 1 + Mω * n ≤ (1 + n) * (Mω * Mξ) := by
        calc 1 + Mω * n ≤ Mω * Mξ + Mω * Mξ * n :=
              Nat.add_le_add (Nat.mul_le_mul hMω hMξ)
                (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right Mω hMξ))
          _ = (1 + n) * (Mω * Mξ) := by ring
      calc q * (1 + Mω * n) + sN ≤ q * ((1 + n) * (Mω * Mξ)) + sN :=
            Nat.add_le_add_right (Nat.mul_le_mul_left q h3) sN
        _ = (n + 2) * sN := by dsimp [sN]; ring
    have hle : ((q * (1 + Mω * n) + sN : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (sN : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) hs0]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrs) (by positivity)
    calc ((q * (1 + Mω * n) + sN : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) / ε
        ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (sN : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hq0) hε.le
      _ = ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε) := by
          rw [hs_rpow, ← hq32]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨hqcp_lo, hqcp_hi⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [ipmCostScale_def, hs, ← hs_rpow, ← hs52]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (Real.rpow_nonneg hs0 _)
  · rw [ipmCostScale_def, hs, ← hs_rpow]
    have hs_sq : (sN : ℝ) ≤ (sN : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_ofNat]
      have h1 : (1 : ℝ) ≤ (sN : ℝ) := by exact_mod_cast hs_pos
      nlinarith
    have hnnz_r : (M.nnz : ℝ) ≤ (Cnnz : ℝ) * (sN : ℝ) ^ (2 : ℝ) := by
      have h1 : (M.nnz : ℝ) ≤ (sN : ℝ) * (Cnnz : ℝ) := by exact_mod_cast hnnz_hi
      nlinarith [Nat.cast_nonneg (α := ℝ) Cnnz]
    calc (sN : ℝ) ^ (1 / 2 : ℝ) * ((M.nnz : ℝ) + (sN : ℝ) ^ (2 : ℝ))
        ≤ (sN : ℝ) ^ (1 / 2 : ℝ) * (((Cnnz : ℝ) + 1) * (sN : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs0 _)
      _ = ((Cnnz : ℝ) + 1) * (sN : ℝ) ^ (5 / 2 : ℝ) := by rw [← hs52]; ring
  · rw [sipmCostScale_def, hs, hs_rpow]
  · rw [qipmCostScale_def, hs, hs_rpow]; ring
  · rw [qcpGateCostScale_def]
    have hlo_nnz : (sN : ℝ) ≤ (M.nnz : ℝ) := by exact_mod_cast hnnz_lo
    calc (q : ℝ) ^ (5 / 2 : ℝ) * (Mω : ℝ) ^ (3 / 2 : ℝ) * (Mξ : ℝ) ^ (3 / 2 : ℝ) / ε
        = ((q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε) *
            (sN : ℝ) := by rw [hs_cast, ← hq52, ← hω32, ← hξ32]; ring
      _ ≤ qcpQueryCostScale M F ε * (M.nnz : ℝ) :=
          mul_le_mul hqcp_lo hlo_nnz hs0 (le_trans (div_nonneg (by positivity) hε.le) hqcp_lo)
  · rw [qcpGateCostScale_def]
    have hhi_nnz : (M.nnz : ℝ) ≤ (sN : ℝ) * (Cnnz : ℝ) := by exact_mod_cast hnnz_hi
    calc qcpQueryCostScale M F ε * (M.nnz : ℝ)
        ≤ (((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((q : ℝ) ^ (3 / 2 : ℝ) * (Mω : ℝ) ^ (1 / 2 : ℝ) * (Mξ : ℝ) ^ (1 / 2 : ℝ) / ε)) *
            ((sN : ℝ) * (Cnnz : ℝ)) :=
          mul_le_mul hqcp_hi hhi_nnz (Nat.cast_nonneg _) (by positivity)
      _ = ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Cnnz : ℝ) *
            ((q : ℝ) ^ (5 / 2 : ℝ) * (Mω : ℝ) ^ (3 / 2 : ℝ) * (Mξ : ℝ) ^ (3 / 2 : ℝ) / ε) := by
          rw [hs_cast, ← hq52, ← hω32, ← hξ32]; ring
  · rw [qsdpCostScale_def, hr, hs, hs_cast, hR1]; push_cast; ring

/-- Row/column sparsity lower bound `Nξ ^ n ≤ maxRowColSparsity (detAllStepMatrix ...)`. -/
theorem le_maxRowColSparsity_detAllStepMatrix {d n Nt Nx Nξ : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNξ : 1 ≤ Nξ) (dt hx : ℝ)
    (uAvg : PhaseGrid n Nξ → Fin n → ℝ) (fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ)
    (εVisc : PhaseGrid n Nξ → ℝ) :
    Nξ ^ n ≤ maxRowColSparsity (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) := by
  let M := Matrix.fromRows (detAllStepA d n Nt Nx Nξ) (detAllStepB Nt Nx dt hx uAvg fAvg εVisc)
  rw [← maxRowColSparsity_detAllStepA (d := d) (n := n) hNt (NeZero.one_le (n := Nx)) hNξ,
    detAllStepMatrix_def, maxRowColSparsity_def]
  refine max_le (Finset.sup_le fun i₁ _ ↦ row_ncard_le_maxRowColSparsity M (Sum.inl i₁))
    (Finset.sup_le fun j _ ↦ ?_)
  have hsub : Sum.inl '' Matrix.colSparsity (detAllStepA d n Nt Nx Nξ).supportPattern j ⊆
      Matrix.colSparsity M.supportPattern j := by
    rintro _ ⟨i₁, hi₁, rfl⟩; exact hi₁
  rw [← Set.ncard_image_of_injective _ Sum.inl_injective]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (col_ncard_le_maxRowColSparsity M j)

/-- **Deterministic Young-Measure LP Complexity Theorem on `detAllStepMatrix`**: for every primal-
feasible discrete Young measure `F` of `detAllStepMatrix`, IPM, SIPM, QIPM, QZSG, QCP (query and
gate), and QSDP scales match the `r = Nt * Nx ^ d` and `Nξ ^ n` exponents with explicit
dimension-only constants. -/
theorem detAllStepMatrix_table3_bounds {d n Nt Nx Nξ : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNξ : 1 ≤ Nξ) {dt hx ω κNewt δ ε : ℝ} (hε : 0 < ε)
    {uAvg : PhaseGrid n Nξ → Fin n → ℝ} {fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ}
    {εVisc : PhaseGrid n Nξ → ℝ} {F0 : DetSingleCol d n Nx Nξ → ℝ}
    {F : DetAllCol d n Nt Nx Nξ → ℝ}
    (hF : LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    let M := detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc
    let rR := ((Nt * Nx ^ d : ℕ) : ℝ)
    (rR ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) ≤ ipmCostScale M ∧
      ipmCostScale M ≤ ((2 * (d + 1) * n + 2 : ℕ) : ℝ) *
        (rR ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2))) ∧
    sipmCostScale M ω = rR ^ ω * (Nξ : ℝ) ^ (ω * (n : ℝ)) ∧
    qipmCostScale M κNewt δ =
      κNewt ^ (3 : ℝ) * rR ^ (2 : ℝ) * (Nξ : ℝ) ^ (2 * (n : ℝ)) / δ ^ (2 : ℝ) ∧
    ((rR / ε) ^ (7 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) ≤ qzsgCostScale M F ε ∧
      qzsgCostScale M F ε ≤ ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        ((rR / ε) ^ (7 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2))) ∧
    (rR ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε ≤ qcpQueryCostScale M F ε ∧
      qcpQueryCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (rR ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε)) ∧
    (rR ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / ε ≤ qcpGateCostScale M F ε ∧
      qcpGateCostScale M F ε ≤
        ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((2 * (d + 1) * n + 1 : ℕ) : ℝ) *
          (rR ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / ε)) ∧
    qsdpCostScale M F ε = ((1 + n : ℕ) : ℝ) * rR ^ 4 * ((Nξ ^ n : ℕ) : ℝ) / ε ^ 2 := by
  let M := detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc
  have hq : 1 ≤ Nt * Nx ^ d := Nat.mul_le_mul hNt (Nat.one_le_pow d Nx (NeZero.one_le (n := Nx)))
  have hMξ : 1 ≤ Nξ ^ n := Nat.one_le_pow n Nξ hNξ
  have hR1 : vecL1Norm F = ((Nt * Nx ^ d : ℕ) : ℝ) := by
    rw [vecL1Norm_def, detFeasible_l1Norm_eq hF]; push_cast; rfl
  have hnnz_lo : (Nt * Nx ^ d) * 1 * Nξ ^ n ≤ M.nnz := by
    simp only [mul_one, M, detAllStepMatrix_def, nnz_fromRows, nnz_detAllStepA]
    exact Nat.le_add_right _ _
  have hnnz_hi : M.nnz ≤ (Nt * Nx ^ d) * 1 * Nξ ^ n * (2 * (d + 1) * n + 1) := by
    simpa only [mul_one] using nnz_detAllStepMatrix_le Nt Nx dt hx uAvg fAvg εVisc
  have hr : Fintype.card (DetAllRow d n Nt Nx) = (Nt * Nx ^ d) * (1 + 1 * n) := by
    simpa only [one_mul] using card_detAllRow d n Nt Nx
  have hs : Fintype.card (DetAllCol d n Nt Nx Nξ) = (Nt * Nx ^ d) * 1 * Nξ ^ n := by
    simpa only [mul_one] using card_detAllCol d n Nt Nx Nξ
  obtain ⟨hipm, hsipm, hqipm, hqcpQ, hqcpG, hqsdp⟩ :=
    structuredYoungLP_cost_bounds M F (ω := ω) (κNewt := κNewt) (δ := δ)
      hr hs hR1 hnnz_lo hnnz_hi hq le_rfl hMξ hε
  have hpow : ∀ p : ℝ, ((Nξ ^ n : ℕ) : ℝ) ^ p = (Nξ : ℝ) ^ ((n : ℝ) * p) := fun p ↦ by
    rw [Nat.cast_pow, ← Real.rpow_natCast (Nξ : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg Nξ)]
  simp only [Nat.cast_one, Real.one_rpow, mul_one, one_mul] at hipm hsipm hqipm hqcpQ hqcpG hqsdp
  have hipm' : ((Nt * Nx ^ d : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) ≤
        ipmCostScale M ∧
      ipmCostScale M ≤ ((2 * (d + 1) * n + 2 : ℕ) : ℝ) *
        (((Nt * Nx ^ d : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2)) := by
    rw [hpow, show (n : ℝ) * (5 / 2 : ℝ) = 5 * (n : ℝ) / 2 by ring] at hipm
    exact ⟨hipm.1, hipm.2.trans (le_of_eq (by push_cast; ring))⟩
  have hqzsg :
      (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) ≤
          qzsgCostScale M F ε ∧
        qzsgCostScale M F ε ≤ ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          ((((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by
    have hfac : 0 ≤ (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hε.le) _
    refine ⟨?_, ?_⟩
    · rw [qzsgCostScale_def, hR1, mul_comm]
      have hsp := le_maxRowColSparsity_detAllStepMatrix (Nx := Nx) hNt hNξ dt hx uAvg fAvg εVisc
      have hle : ((Nξ ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsp) (by positivity)
      rw [hpow, show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring] at hle
      exact mul_le_mul_of_nonneg_right hle hfac
    · rw [qzsgCostScale_def, hR1]
      have hsp_hi : maxRowColSparsity M ≤ (2 * (d + 1) * (n + 1) + 1) * Nξ ^ n := by
        refine (maxRowColSparsity_detAllStepMatrix_le dt hx uAvg fAvg εVisc).trans (max_le ?_ ?_)
        · exact Nat.mul_le_mul_right _ (by nlinarith)
        · calc 2 * (d + 1) * n + 1 ≤ (2 * (d + 1) * (n + 1) + 1) * 1 := by nlinarith
            _ ≤ (2 * (d + 1) * (n + 1) + 1) * Nξ ^ n := Nat.mul_le_mul_left _ hMξ
      have hle : (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) ≤
          ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) := by
        calc (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ)
            ≤ (((2 * (d + 1) * (n + 1) + 1) * Nξ ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsp_hi) (by positivity)
          _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                ((Nξ ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                (Nξ : ℝ) ^ ((n : ℝ) / 2) := by
              rw [hpow, show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring]
      calc (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ)
          ≤ (((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hle hfac
        _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by ring
  refine ⟨hipm', ?_, ?_, hqzsg, ?_, ?_, hqsdp⟩
  · rw [hsipm, hpow, mul_comm (n : ℝ) ω]
  · rw [hqipm, hpow, mul_comm (n : ℝ) 2]
  · rw [hpow, show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring] at hqcpQ; exact hqcpQ
  · rw [hpow, show (n : ℝ) * (3 / 2 : ℝ) = 3 * (n : ℝ) / 2 by ring] at hqcpG; exact hqcpG

/-- **Particle-Method Dimension Invariance**: for any particle-discretized LP matrix on
`Nt * Nx` constraints and `Nt * Nx * Nξ` variables with feasible mass `‖F‖₁ = Nt * Nx`, both
`sipmCostScale` and `qcpQueryCostScale` depend solely on `(Nt, Nx, Nξ, ω, ε)` and are invariant
with respect to `(d, n)`. -/
theorem particleMethod_dimension_invariance {Nt Nx Nξ : ℕ} (ω ε : ℝ)
    (M₁ M₂ : Matrix (Fin (Nt * Nx)) (Fin (Nt * Nx * Nξ)) ℝ)
    {F₁ F₂ : Fin (Nt * Nx * Nξ) → ℝ}
    (hF₁ : vecL1Norm F₁ = (Nt * Nx : ℝ)) (hF₂ : vecL1Norm F₂ = (Nt * Nx : ℝ)) :
    sipmCostScale M₁ ω = ((Nt * Nx * Nξ : ℕ) : ℝ) ^ ω ∧
    sipmCostScale M₁ ω = sipmCostScale M₂ ω ∧
    qcpQueryCostScale M₁ F₁ ε =
      ((Nt * Nx + Nt * Nx * Nξ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Nt * Nx : ℝ) / ε ∧
    qcpQueryCostScale M₁ F₁ ε = qcpQueryCostScale M₂ F₂ ε := by
  simp [sipmCostScale_def, qcpQueryCostScale_def, hF₁, hF₂]

/-! ### 3. Precision Scaling (FxM vs Spectral) and Deterministic No-Advantage (Section 3.1) -/

/-- Under `k`-th order phase-space quadrature `ε = Nξ ^ (-k)`, the IPM-to-QCP-gate phase ratio
equals `Nξ ^ (n - k)`. -/
theorem phaseQuadrature_ipm_div_qcpGate_eq {Nξ : ℝ} (hNξ : 0 < Nξ) (n : ℕ) (k : ℝ) :
    Nξ ^ (5 * (n : ℝ) / 2) / (Nξ ^ (3 * (n : ℝ) / 2) / Nξ ^ (-k)) = Nξ ^ ((n : ℝ) - k) := by
  rw [div_div_eq_mul_div, ← Real.rpow_add hNξ, ← Real.rpow_sub hNξ]
  congr 1; ring

/-- The `k`-th order phase-quadrature IPM-to-QCP-gate speedup diverges as `Nξ → ∞` if and only if
`k < n`. -/
theorem tendsto_phaseQuadrature_advantage_atTop_iff (n k : ℕ) :
    Tendsto (fun Nξ : ℕ ↦
      (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) / ((Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / (Nξ : ℝ) ^ (-(k : ℝ))))
      atTop atTop ↔ k < n := by
  have hev : (fun Nξ : ℕ ↦
      (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) / ((Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / (Nξ : ℝ) ^ (-(k : ℝ))))
      =ᶠ[atTop] fun Nξ : ℕ ↦ (Nξ : ℝ) ^ ((n : ℝ) - (k : ℝ)) :=
    (eventually_ge_atTop 1).mono fun Nξ hNξ ↦
      phaseQuadrature_ipm_div_qcpGate_eq (by positivity) n (k : ℝ)
  rw [tendsto_congr' hev]
  refine ⟨fun h ↦ ?_, fun hkn ↦
    (tendsto_rpow_atTop (sub_pos.mpr (by exact_mod_cast hkn))).comp tendsto_natCast_atTop_atTop⟩
  by_contra hnk
  have hle : (n : ℝ) - (k : ℝ) ≤ 0 := by
    linarith [(Nat.cast_le (α := ℝ)).mpr (Nat.le_of_not_lt hnk)]
  obtain ⟨Nξ, hge2, hge1⟩ := (((tendsto_atTop.mp h) 2).and (eventually_ge_atTop 1)).exists
  have hle1 : (Nξ : ℝ) ^ ((n : ℝ) - (k : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hge1) hle
  linarith

/-- Higher-order FxM precision `ε = N ^ (-k)` reduces the classical-to-quantum ratio
`N ^ c / (N ^ q / ε)` to `N ^ (c - q - k)`, strictly decreasing with scheme order `k` for `1 < N`.
-/
theorem fxm_advantage_eq_and_strictAnti {N : ℝ} (hN : 1 < N) (c q : ℝ) :
    (∀ k : ℝ, N ^ c / (N ^ q / N ^ (-k)) = N ^ (c - q - k)) ∧
      StrictAnti (fun k : ℝ ↦ N ^ c / (N ^ q / N ^ (-k))) := by
  have hpos : 0 < N := zero_lt_one.trans hN
  have heq : ∀ k : ℝ, N ^ c / (N ^ q / N ^ (-k)) = N ^ (c - q - k) := fun k ↦ by
    rw [div_div_eq_mul_div, ← Real.rpow_add hpos, ← Real.rpow_sub hpos]
    congr 1; ring
  refine ⟨heq, fun k₁ k₂ hk ↦ ?_⟩
  dsimp only; rw [heq k₁, heq k₂]
  exact Real.rpow_lt_rpow_of_exponent_lt hN (by linarith)

/-- **Spectral Precision Decay Theorem**: under spectral accuracy `ε = exp(-N)`, the classical-to-
quantum ratio `N ^ c / (N ^ q / exp(-N))` converges to `0` as `N → ∞` for all exponents `c, q`. -/
theorem tendsto_spectral_advantage_zero (c q : ℝ) :
    Tendsto (fun N : ℝ ↦ N ^ c / (N ^ q / Real.exp (-N))) atTop (𝓝 0) := by
  have hev : (fun N : ℝ ↦ N ^ c / (N ^ q / Real.exp (-N))) =ᶠ[atTop]
      fun N : ℝ ↦ N ^ (c - q) * Real.exp (-1 * N) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun N hN ↦ by
      dsimp only; rw [div_div_eq_mul_div, mul_div_right_comm, ← Real.rpow_sub hN, neg_one_mul]
  exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c - q) 1 one_pos).congr' hev.symm

/-- Direct classical PDE solver cost scale `d * Nt * Nx ^ d` in physical dimension `d`. -/
def detDirectClassicalScale (d Nt Nx : ℕ) : ℝ := (d : ℝ) * (Nt * Nx ^ d : ℝ)

/-- Definitional formula for `detDirectClassicalScale`. -/
theorem detDirectClassicalScale_def (d Nt Nx : ℕ) :
    detDirectClassicalScale d Nt Nx = (d : ℝ) * (Nt * Nx ^ d : ℝ) := by rfl

/-- Uniform first-order (`Nt = Nx = Nξ = N, ε = 1 / N`) QCP query exponent
`3 * d / 2 + n / 2 + 5 / 2` for deterministic Young-measure LPs. -/
noncomputable def detQCPQueryExponent (d n : ℕ) : ℝ := 3 * (d : ℝ) / 2 + (n : ℝ) / 2 + 5 / 2

/-- Definitional formula for `detQCPQueryExponent`. -/
theorem detQCPQueryExponent_def (d n : ℕ) :
    detQCPQueryExponent d n = 3 * (d : ℝ) / 2 + (n : ℝ) / 2 + 5 / 2 := by rfl

/-- Uniform first-order (`Nt = Nx = Nξ = N, ε = 1 / N`) QCP gate exponent
`5 * d / 2 + 3 * n / 2 + 7 / 2` for deterministic Young-measure LPs. -/
noncomputable def detQCPGateExponent (d n : ℕ) : ℝ := 5 * (d : ℝ) / 2 + 3 * (n : ℝ) / 2 + 7 / 2

/-- Definitional formula for `detQCPGateExponent`. -/
theorem detQCPGateExponent_def (d n : ℕ) :
    detQCPGateExponent d n = 5 * (d : ℝ) / 2 + 3 * (n : ℝ) / 2 + 7 / 2 := by rfl

/-- Uniform first-order (`Nt = Nx = Nξ = N`) SIPM exponent `ω * (1 + d + n)`. -/
def detSIPMExponent (d n : ℕ) (ω : ℝ) : ℝ := ω * (1 + (d : ℝ) + (n : ℝ))

/-- Definitional formula for `detSIPMExponent`. -/
theorem detSIPMExponent_def (d n : ℕ) (ω : ℝ) :
    detSIPMExponent d n ω = ω * (1 + (d : ℝ) + (n : ℝ)) := by rfl

/-- Uniform first-order (`Nt = Nx = N`) direct classical PDE solver exponent `d + 1`. -/
def detDirectClassicalExponent (d : ℕ) : ℝ := (d : ℝ) + 1

/-- Definitional formula for `detDirectClassicalExponent`. -/
theorem detDirectClassicalExponent_def (d : ℕ) : detDirectClassicalExponent d = (d : ℝ) + 1 := by
  rfl

/-- **Deterministic No-Advantage over Direct Classical PDE Solvers**: for any primal-feasible `F`
of `detAllStepMatrix` with `0 < ε ≤ 1`, `qcpQueryCostScale` exceeds `Nt * Nx ^ d` (and exceeds
`detDirectClassicalScale d Nt Nx` whenever `d ^ 2 ≤ Nt * Nx ^ d`), while under uniform first-order
scaling the QCP query exponent strictly exceeds `d + 1` for all `(d, n)`. -/
theorem detAllStepMatrix_no_direct_advantage {d n Nt Nx Nξ : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNξ : 1 ≤ Nξ) {dt hx ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {uAvg : PhaseGrid n Nξ → Fin n → ℝ} {fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ}
    {εVisc : PhaseGrid n Nξ → ℝ} {F0 : DetSingleCol d n Nx Nξ → ℝ}
    {F : DetAllCol d n Nt Nx Nξ → ℝ}
    (hF : LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc)
      (detAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    (Nt * Nx ^ d : ℝ) ≤
      qcpQueryCostScale (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) F ε ∧
    (d ^ 2 ≤ Nt * Nx ^ d →
      detDirectClassicalScale d Nt Nx ≤
        qcpQueryCostScale (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) F ε) ∧
    detDirectClassicalExponent d < detQCPQueryExponent d n ∧
    Tendsto (fun N : ℝ ↦ N ^ detDirectClassicalExponent d / N ^ detQCPQueryExponent d n)
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, ⟨hqlo, _⟩, _, _⟩ :=
    detAllStepMatrix_table3_bounds (ω := 1) (κNewt := 1) (δ := 1) hNt hNξ hε hF
  set rN : ℕ := Nt * Nx ^ d
  have hr1 : 1 ≤ (rN : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hNt (Nat.one_le_pow d Nx NeZero.one_le)
  have hξ1 : 1 ≤ (Nξ : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hNξ) (by positivity)
  have hr32 : (rN : ℝ) ^ (3 / 2 : ℝ) ≤
      qcpQueryCostScale (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) F ε := by
    calc (rN : ℝ) ^ (3 / 2 : ℝ)
        ≤ (rN : ℝ) ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / 1 := by
          rw [div_one]; exact le_mul_of_one_le_right (by positivity) hξ1
      _ ≤ (rN : ℝ) ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε :=
          div_le_div_of_nonneg_left (by positivity) hε hε1
      _ ≤ qcpQueryCostScale (detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc) F ε := hqlo
  refine ⟨?_, fun hd ↦ ?_, ?_, ?_⟩
  · have hle : (rN : ℝ) ^ (1 : ℝ) ≤ (rN : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact le_trans (by simpa [rN] using hle) hr32
  · rw [detDirectClassicalScale_def]
    have hd_rpow : (d : ℝ) ≤ (rN : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast hd)
    have hmul : (d : ℝ) * (rN : ℝ) ≤ (rN : ℝ) ^ (3 / 2 : ℝ) := by
      calc (d : ℝ) * (rN : ℝ) ≤ (rN : ℝ) ^ (1 / 2 : ℝ) * (rN : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hd_rpow (by positivity)
        _ = (rN : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    exact le_trans (by simpa [rN] using hmul) hr32
  · rw [detDirectClassicalExponent_def, detQCPQueryExponent_def]
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n]
  · have hlt : 0 < detQCPQueryExponent d n - detDirectClassicalExponent d := by
      rw [detDirectClassicalExponent_def, detQCPQueryExponent_def]
      linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) n]
    have hev : (fun N : ℝ ↦ N ^ detDirectClassicalExponent d / N ^ detQCPQueryExponent d n)
        =ᶠ[atTop] fun N : ℝ ↦ N ^ (-(detQCPQueryExponent d n - detDirectClassicalExponent d)) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun N hN ↦ by
        dsimp only; rw [← Real.rpow_sub hN, neg_sub]
    exact (tendsto_rpow_neg_atTop hlt).congr' hev.symm

/-! ### 4. Prototype PDE State Dimensions & 3D Speedups (Section 3.2, Tables 4–5) -/

/-- State dimension `n = 1` for the scalar inviscid Burgers and Allen–Cahn equations. -/
def burgersStateDim : ℕ := 1

/-- Definitional value of `burgersStateDim`. -/
@[simp] theorem burgersStateDim_eq : burgersStateDim = 1 := by rfl

/-- State dimension `n = d + 1` for the `d`-dimensional barotropic Euler system. -/
def barotropicEulerStateDim (d : ℕ) : ℕ := d + 1

/-- Definitional formula for `barotropicEulerStateDim`. -/
@[simp] theorem barotropicEulerStateDim_apply (d : ℕ) : barotropicEulerStateDim d = d + 1 := by rfl

/-- State dimension `n = d + 2` for the `d`-dimensional full compressible Euler and
Navier–Stokes–Fourier systems. -/
def fullEulerStateDim (d : ℕ) : ℕ := d + 2

/-- Definitional formula for `fullEulerStateDim`. -/
@[simp] theorem fullEulerStateDim_apply (d : ℕ) : fullEulerStateDim d = d + 2 := by rfl

/-- Fast matrix-multiplication exponent `ω = 238 / 100` (`2.38`) for stochastic IPM comparisons. -/
noncomputable def sipmFastMatMulExp : ℝ := 238 / 100

/-- Definitional value of `sipmFastMatMulExp`. -/
theorem sipmFastMatMulExp_def : sipmFastMatMulExp = 238 / 100 := by rfl

/-- Vector-space dimensions of the canonical prototype phase carriers `ℝ`, `BarotropicState d`,
and `FullEulerState d` match `burgersStateDim`, `barotropicEulerStateDim d`, and
`fullEulerStateDim d`. -/
theorem finrank_prototype_state_carriers (d : ℕ) :
    Module.finrank ℝ ℝ = burgersStateDim ∧
    Module.finrank ℝ (BarotropicState d) = barotropicEulerStateDim d ∧
    Module.finrank ℝ (FullEulerState d) = fullEulerStateDim d :=
  ⟨Module.finrank_self ℝ, finrank_barotropicState d, finrank_fullEulerState d⟩

/-- Three-dimensional (`d = 3`, `ω = 238 / 100`) `sipmCostScale` identities on any matrix indexed
by `(DetAllRow 3 n Nt Nx, DetAllCol 3 n Nt Nx Nξ)` for the three prototype state dimensions. -/
theorem detAllStep_prototype3D_sipm_eq {Nt Nx Nξ : ℕ}
    (MB : Matrix (DetAllRow 3 burgersStateDim Nt Nx) (DetAllCol 3 burgersStateDim Nt Nx Nξ) ℝ)
    (MBar : Matrix (DetAllRow 3 (barotropicEulerStateDim 3) Nt Nx)
      (DetAllCol 3 (barotropicEulerStateDim 3) Nt Nx Nξ) ℝ)
    (MFull : Matrix (DetAllRow 3 (fullEulerStateDim 3) Nt Nx)
      (DetAllCol 3 (fullEulerStateDim 3) Nt Nx Nξ) ℝ) :
    sipmCostScale MB sipmFastMatMulExp =
      (Nt : ℝ) ^ (238 / 100 : ℝ) * (Nx : ℝ) ^ (714 / 100 : ℝ) * (Nξ : ℝ) ^ (238 / 100 : ℝ) ∧
    sipmCostScale MBar sipmFastMatMulExp =
      (Nt : ℝ) ^ (238 / 100 : ℝ) * (Nx : ℝ) ^ (714 / 100 : ℝ) * (Nξ : ℝ) ^ (952 / 100 : ℝ) ∧
    sipmCostScale MFull sipmFastMatMulExp =
      (Nt : ℝ) ^ (238 / 100 : ℝ) * (Nx : ℝ) ^ (714 / 100 : ℝ) * (Nξ : ℝ) ^ (119 / 10 : ℝ) := by
  have hgen : ∀ (n : ℕ) (M : Matrix (DetAllRow 3 n Nt Nx) (DetAllCol 3 n Nt Nx Nξ) ℝ),
      sipmCostScale M sipmFastMatMulExp =
        (Nt : ℝ) ^ (238 / 100 : ℝ) * (Nx : ℝ) ^ (714 / 100 : ℝ) *
          (Nξ : ℝ) ^ ((238 / 100 : ℝ) * (n : ℝ)) := fun n M ↦ by
    rw [sipmCostScale_def, card_detAllCol, sipmFastMatMulExp_def]; push_cast
    rw [Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      ← Real.rpow_natCast (Nx : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast (Nξ : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [show ((3 : ℕ) : ℝ) * (238 / 100 : ℝ) = 714 / 100 by norm_num, mul_comm (n : ℝ)]
  exact ⟨by simp only [hgen, burgersStateDim_eq]; norm_num,
    by simp only [hgen, barotropicEulerStateDim_apply]; norm_num,
    by simp only [hgen, fullEulerStateDim_apply]; norm_num⟩

/-- **3D Prototype Speedup Exponents**: in dimension `d = 3` with `ω = 238 / 100` under first-order
scaling `Nt = Nx = Nξ = N` and `ε = 1 / N` (`0 < N`), SIPM-to-QCP query speedup exponents are
`22 / 5` (`4.4`), `251 / 25` (`10.04`), and `298 / 25` (`11.92`), while SIPM-to-QCP gate exponents
are `-3 / 5` (`-0.6`, no gate advantage for Burgers/Allen–Cahn), `51 / 25` (`2.04`), and
`73 / 25` (`2.92`). -/
theorem prototype3D_sipm_qcp_speedup_exponents {N : ℝ} (hN : 0 < N) :
    (detSIPMExponent 3 burgersStateDim sipmFastMatMulExp = 119 / 10 ∧
      detQCPQueryExponent 3 burgersStateDim = 15 / 2 ∧
      detSIPMExponent 3 burgersStateDim sipmFastMatMulExp -
        detQCPQueryExponent 3 burgersStateDim = 22 / 5 ∧
      detQCPGateExponent 3 burgersStateDim = 25 / 2 ∧
      detSIPMExponent 3 burgersStateDim sipmFastMatMulExp -
        detQCPGateExponent 3 burgersStateDim = -3 / 5 ∧
      N ^ detSIPMExponent 3 burgersStateDim sipmFastMatMulExp /
        N ^ detQCPGateExponent 3 burgersStateDim = N ^ (-(3 / 5 : ℝ))) ∧
    (detSIPMExponent 3 (barotropicEulerStateDim 3) sipmFastMatMulExp = 476 / 25 ∧
      detQCPQueryExponent 3 (barotropicEulerStateDim 3) = 9 ∧
      detSIPMExponent 3 (barotropicEulerStateDim 3) sipmFastMatMulExp -
        detQCPQueryExponent 3 (barotropicEulerStateDim 3) = 251 / 25 ∧
      detQCPGateExponent 3 (barotropicEulerStateDim 3) = 17 ∧
      detSIPMExponent 3 (barotropicEulerStateDim 3) sipmFastMatMulExp -
        detQCPGateExponent 3 (barotropicEulerStateDim 3) = 51 / 25) ∧
    (detSIPMExponent 3 (fullEulerStateDim 3) sipmFastMatMulExp = 1071 / 50 ∧
      detQCPQueryExponent 3 (fullEulerStateDim 3) = 19 / 2 ∧
      detSIPMExponent 3 (fullEulerStateDim 3) sipmFastMatMulExp -
        detQCPQueryExponent 3 (fullEulerStateDim 3) = 298 / 25 ∧
      detQCPGateExponent 3 (fullEulerStateDim 3) = 37 / 2 ∧
      detSIPMExponent 3 (fullEulerStateDim 3) sipmFastMatMulExp -
        detQCPGateExponent 3 (fullEulerStateDim 3) = 73 / 25 ∧
      N ^ detSIPMExponent 3 (fullEulerStateDim 3) sipmFastMatMulExp /
        N ^ detQCPQueryExponent 3 (fullEulerStateDim 3) = N ^ (298 / 25 : ℝ)) := by
  have hdiv1 : N ^ detSIPMExponent 3 burgersStateDim sipmFastMatMulExp /
      N ^ detQCPGateExponent 3 burgersStateDim = N ^ (-(3 / 5 : ℝ)) := by
    rw [← Real.rpow_sub hN, detSIPMExponent_def, detQCPGateExponent_def, sipmFastMatMulExp_def]
    congr 1; norm_num
  have hdiv2 : N ^ detSIPMExponent 3 (fullEulerStateDim 3) sipmFastMatMulExp /
      N ^ detQCPQueryExponent 3 (fullEulerStateDim 3) = N ^ (298 / 25 : ℝ) := by
    rw [← Real.rpow_sub hN, detSIPMExponent_def, detQCPQueryExponent_def, sipmFastMatMulExp_def]
    congr 1; norm_num
  simp only [detSIPMExponent_def, detQCPQueryExponent_def, detQCPGateExponent_def,
    sipmFastMatMulExp_def, burgersStateDim_eq, barotropicEulerStateDim_apply,
    fullEulerStateDim_apply]
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · simpa [detSIPMExponent_def, detQCPGateExponent_def, sipmFastMatMulExp_def] using hdiv1
  · simpa [detSIPMExponent_def, detQCPQueryExponent_def, sipmFastMatMulExp_def] using hdiv2

/-! ### 5. Random PDE Complexity, `m > n + d + 3` Advantage, & Bottleneck (Section 4.2) -/

/-- **Stochastic-Collocation Young-Measure LP Complexity Theorem on `randAllStepMatrix`**: for
every primal-feasible discrete random Young measure `F` of `randAllStepMatrix`, IPM, SIPM, QIPM,
QZSG, QCP (query and gate), and QSDP scales match the `q = Nt * Nx ^ d`, `Nω ^ m`, and `Nξ ^ n`
exponents with explicit `(d, n)`-only constants. -/
theorem randAllStepMatrix_table7_bounds {d m n Nt Nx Nω Nξ : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNω : 1 ≤ Nω) (hNξ : 1 ≤ Nξ) {dt hx ω κNewt δ ε : ℝ} (hε : 0 < ε)
    {uAvg : PhaseGrid n Nξ → Fin n → ℝ} {fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ}
    {εVisc : PhaseGrid n Nξ → ℝ} {F0 : RandSingleCol d m n Nx Nω Nξ → ℝ}
    {F : RandAllCol d m n Nt Nx Nω Nξ → ℝ}
    (hF : LinearProgramming.IsPrimalFeasible
      (randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc)
      (randAllStepRHS Nt dt hx uAvg fAvg εVisc F0) F) :
    let M := randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc
    let qR := ((Nt * Nx ^ d : ℕ) : ℝ)
    (qR ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (5 * (m : ℝ) / 2) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) ≤
        ipmCostScale M ∧
      ipmCostScale M ≤ ((2 * (d + 1) * n + 2 : ℕ) : ℝ) *
        (qR ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (5 * (m : ℝ) / 2) * (Nξ : ℝ) ^ (5 * (n : ℝ) / 2))) ∧
    sipmCostScale M ω =
      qR ^ ω * (Nω : ℝ) ^ (ω * (m : ℝ)) * (Nξ : ℝ) ^ (ω * (n : ℝ)) ∧
    qipmCostScale M κNewt δ =
      κNewt ^ (3 : ℝ) * qR ^ (2 : ℝ) * (Nω : ℝ) ^ (2 * (m : ℝ)) *
        (Nξ : ℝ) ^ (2 * (n : ℝ)) / δ ^ (2 : ℝ) ∧
    ((qR / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2) ≤
        qzsgCostScale M F ε ∧
      qzsgCostScale M F ε ≤ ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        ((qR / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2))) ∧
    (qR ^ (3 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε ≤
        qcpQueryCostScale M F ε ∧
      qcpQueryCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (qR ^ (3 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε)) ∧
    (qR ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (3 * (m : ℝ) / 2) * (Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / ε ≤
        qcpGateCostScale M F ε ∧
      qcpGateCostScale M F ε ≤
        ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((2 * (d + 1) * n + 1 : ℕ) : ℝ) *
          (qR ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (3 * (m : ℝ) / 2) *
            (Nξ : ℝ) ^ (3 * (n : ℝ) / 2) / ε)) ∧
    qsdpCostScale M F ε =
      ((1 + Nω ^ m * n : ℕ) : ℝ) * qR ^ 4 * ((Nω ^ m : ℕ) : ℝ) * ((Nξ ^ n : ℕ) : ℝ) / ε ^ 2 := by
  let M := randAllStepMatrix m Nt Nx Nω dt hx uAvg fAvg εVisc
  have hq : 1 ≤ Nt * Nx ^ d := Nat.mul_le_mul hNt (Nat.one_le_pow d Nx (NeZero.one_le (n := Nx)))
  have hMω : 1 ≤ Nω ^ m := Nat.one_le_pow m Nω hNω
  have hMξ : 1 ≤ Nξ ^ n := Nat.one_le_pow n Nξ hNξ
  have hR1 : vecL1Norm F = ((Nt * Nx ^ d : ℕ) : ℝ) := by
    rw [vecL1Norm_def, randFeasible_l1Norm_eq hF]; push_cast; rfl
  have hnnz_lo : (Nt * Nx ^ d) * Nω ^ m * Nξ ^ n ≤ M.nnz := by
    simp only [M, randAllStepMatrix_def, nnz_fromRows, nnz_randAllStepA]
    exact Nat.le_add_right _ _
  have hnnz_hi : M.nnz ≤ (Nt * Nx ^ d) * Nω ^ m * Nξ ^ n * (2 * (d + 1) * n + 1) :=
    nnz_randAllStepMatrix_le m Nt Nx Nω dt hx uAvg fAvg εVisc
  have hr : Fintype.card (RandAllRow d m n Nt Nx Nω) = (Nt * Nx ^ d) * (1 + Nω ^ m * n) :=
    card_randAllRow d m n Nt Nx Nω
  have hs : Fintype.card (RandAllCol d m n Nt Nx Nω Nξ) = (Nt * Nx ^ d) * Nω ^ m * Nξ ^ n :=
    card_randAllCol d m n Nt Nx Nω Nξ
  obtain ⟨hipm, hsipm, hqipm, hqcpQ, hqcpG, hqsdp⟩ :=
    structuredYoungLP_cost_bounds M F (ω := ω) (κNewt := κNewt) (δ := δ)
      hr hs hR1 hnnz_lo hnnz_hi hq hMω hMξ hε
  have hpowω : ∀ p : ℝ, ((Nω ^ m : ℕ) : ℝ) ^ p = (Nω : ℝ) ^ ((m : ℝ) * p) := fun p ↦ by
    rw [Nat.cast_pow, ← Real.rpow_natCast (Nω : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg Nω)]
  have hpowξ : ∀ p : ℝ, ((Nξ ^ n : ℕ) : ℝ) ^ p = (Nξ : ℝ) ^ ((n : ℝ) * p) := fun p ↦ by
    rw [Nat.cast_pow, ← Real.rpow_natCast (Nξ : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg Nξ)]
  have hωξ_half : (((Nω ^ m * Nξ ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
      (Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hpowω, hpowξ,
      show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring,
      show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring]
  have hipm' : ((Nt * Nx ^ d : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (5 * (m : ℝ) / 2) *
          (Nξ : ℝ) ^ (5 * (n : ℝ) / 2) ≤ ipmCostScale M ∧
        ipmCostScale M ≤ ((2 * (d + 1) * n + 2 : ℕ) : ℝ) *
          (((Nt * Nx ^ d : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Nω : ℝ) ^ (5 * (m : ℝ) / 2) *
            (Nξ : ℝ) ^ (5 * (n : ℝ) / 2)) := by
    rw [hpowω, hpowξ, show (m : ℝ) * (5 / 2 : ℝ) = 5 * (m : ℝ) / 2 by ring,
      show (n : ℝ) * (5 / 2 : ℝ) = 5 * (n : ℝ) / 2 by ring] at hipm
    exact ⟨hipm.1, hipm.2.trans (le_of_eq (by push_cast; ring))⟩
  have hqzsg :
      (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) *
          (Nξ : ℝ) ^ ((n : ℝ) / 2) ≤ qzsgCostScale M F ε ∧
        qzsgCostScale M F ε ≤ ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          ((((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) *
            (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by
    have hfac : 0 ≤ (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hε.le) _
    refine ⟨?_, ?_⟩
    · rw [qzsgCostScale_def, hR1]
      have hsp := le_maxRowColSparsity_randAllStepMatrix (d := d) (m := m) (n := n)
        (Nx := Nx) (Nω := Nω) (Nξ := Nξ) hNt (NeZero.one_le (n := Nx)) hNω hNξ dt hx
        uAvg fAvg εVisc
      have hle : ((Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) ≤
          (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hωξ_half]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsp) (by positivity)
      calc (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) *
              (Nξ : ℝ) ^ ((n : ℝ) / 2)
          = ((Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) := by ring
        _ ≤ (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) := mul_le_mul_of_nonneg_right hle hfac
    · rw [qzsgCostScale_def, hR1]
      have hsp_hi : maxRowColSparsity M ≤ (2 * (d + 1) * (n + 1) + 1) * (Nω ^ m * Nξ ^ n) := by
        refine (maxRowColSparsity_randAllStepMatrix_le dt hx uAvg fAvg εVisc).trans
          (max_le (max_le ?_ ?_) ?_)
        · exact Nat.le_mul_of_pos_left _ (by nlinarith)
        · calc 2 * (d + 1) * Nξ ^ n ≤ (2 * (d + 1) * (n + 1) + 1) * (1 * Nξ ^ n) := by
                rw [one_mul]; exact Nat.mul_le_mul_right _ (by nlinarith)
            _ ≤ (2 * (d + 1) * (n + 1) + 1) * (Nω ^ m * Nξ ^ n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMω)
        · calc 2 * (d + 1) * n + 1 ≤ (2 * (d + 1) * (n + 1) + 1) * 1 := by nlinarith
            _ ≤ (2 * (d + 1) * (n + 1) + 1) * (Nω ^ m * Nξ ^ n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hMω hMξ)
      have hle : (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) ≤
          ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by
        calc (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ)
            ≤ (((2 * (d + 1) * (n + 1) + 1) * (Nω ^ m * Nξ ^ n) : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsp_hi) (by positivity)
          _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                (((Nω ^ m * Nξ ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                ((Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by rw [hωξ_half]
      calc (maxRowColSparsity M : ℝ) ^ (1 / 2 : ℝ) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ)
          ≤ (((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((Nω : ℝ) ^ ((m : ℝ) / 2) * (Nξ : ℝ) ^ ((n : ℝ) / 2))) *
              (((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hle hfac
        _ = ((2 * (d + 1) * (n + 1) + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              ((((Nt * Nx ^ d : ℕ) : ℝ) / ε) ^ (7 / 2 : ℝ) * (Nω : ℝ) ^ ((m : ℝ) / 2) *
                (Nξ : ℝ) ^ ((n : ℝ) / 2)) := by ring
  refine ⟨hipm', ?_, ?_, hqzsg, ?_, ?_, hqsdp⟩
  · rw [hsipm, hpowω, hpowξ, mul_comm (m : ℝ) ω, mul_comm (n : ℝ) ω]
  · rw [hqipm, hpowω, hpowξ, mul_comm (m : ℝ) 2, mul_comm (n : ℝ) 2]
  · rw [hpowω, hpowξ, show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring,
      show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring] at hqcpQ
    exact hqcpQ
  · rw [hpowω, hpowξ, show (m : ℝ) * (3 / 2 : ℝ) = 3 * (m : ℝ) / 2 by ring,
      show (n : ℝ) * (3 / 2 : ℝ) = 3 * (n : ℝ) / 2 by ring] at hqcpG
    exact hqcpG

/-- First-order QCP query exponent `(m + n) / 2 + (3 / 2) * d + 5 / 2` for random nonlinear PDEs
under `1 / ε = N = Nt = Nx = Nω = Nξ`. -/
noncomputable def randQCPQueryExponent (d m n : ℕ) : ℝ :=
  ((m + n : ℕ) : ℝ) / 2 + (3 / 2 : ℝ) * (d : ℝ) + 5 / 2

/-- Definitional formula for `randQCPQueryExponent`. -/
theorem randQCPQueryExponent_def (d m n : ℕ) :
    randQCPQueryExponent d m n = ((m + n : ℕ) : ℝ) / 2 + (3 / 2 : ℝ) * (d : ℝ) + 5 / 2 := by rfl

/-- First-order direct classical stochastic-collocation exponent `m + d + 1`. -/
def randDirectCollocationExponent (d m : ℕ) : ℝ := ((m + d + 1 : ℕ) : ℝ)

/-- Definitional formula for `randDirectCollocationExponent`. -/
theorem randDirectCollocationExponent_def (d m : ℕ) :
    randDirectCollocationExponent d m = ((m + d + 1 : ℕ) : ℝ) := by rfl

/-- First-order deterministic observable quadrature exponent `d + 1 + m + n` across all space-time
cells and `(ω, ξ)` collocation/phase points. -/
def randObservableQuadratureExponent (d m n : ℕ) : ℝ := ((d + 1 + m + n : ℕ) : ℝ)

/-- Definitional formula for `randObservableQuadratureExponent`. -/
theorem randObservableQuadratureExponent_def (d m n : ℕ) :
    randObservableQuadratureExponent d m n = ((d + 1 + m + n : ℕ) : ℝ) := by rfl

/-- **Random Collocation QCP-Gate vs IPM Speedup Identity**: for `q = Nt * Nx ^ d` (`0 < q`),
`0 < Nω`, `0 < Nξ`, and `0 < ε`, the IPM-to-QCP-gate scale ratio equals `Nω ^ m * Nξ ^ n * ε`,
reducing under uniform first-order scaling `Nω = Nξ = N, ε = 1 / N` (`0 < N`) to
`N ^ (m + n - 1)`, while the QCP query scale `(N * N ^ d) ^ 1.5 * N ^ (m / 2) * N ^ (n / 2) / ε`
equals `N ^ randQCPQueryExponent d m n`. -/
theorem randCollocation_gate_speedup_and_query_scale {q Nω Nξ ε N : ℝ}
    (hq : 0 < q) (hNω : 0 < Nω) (hNξ : 0 < Nξ) (hN : 0 < N) (d m n : ℕ) :
    (q ^ (5 / 2 : ℝ) * Nω ^ (5 * (m : ℝ) / 2) * Nξ ^ (5 * (n : ℝ) / 2)) /
      (q ^ (5 / 2 : ℝ) * Nω ^ (3 * (m : ℝ) / 2) * Nξ ^ (3 * (n : ℝ) / 2) / ε) =
      Nω ^ (m : ℝ) * Nξ ^ (n : ℝ) * ε ∧
    N ^ (m : ℝ) * N ^ (n : ℝ) * (1 / N) = N ^ ((m : ℝ) + (n : ℝ) - 1) ∧
    (N * N ^ (d : ℝ)) ^ (3 / 2 : ℝ) * N ^ ((m : ℝ) / 2) * N ^ ((n : ℝ) / 2) / (1 / N) =
      N ^ randQCPQueryExponent d m n := by
  have hq0 : q ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
    have hmul : q ^ (5 / 2 : ℝ) * Nω ^ (5 * (m : ℝ) / 2) * Nξ ^ (5 * (n : ℝ) / 2) /
        (q ^ (5 / 2 : ℝ) * Nω ^ (3 * (m : ℝ) / 2) * Nξ ^ (3 * (n : ℝ) / 2)) =
        (Nω ^ (5 * (m : ℝ) / 2) / Nω ^ (3 * (m : ℝ) / 2)) *
          (Nξ ^ (5 * (n : ℝ) / 2) / Nξ ^ (3 * (n : ℝ) / 2)) := by field_simp [hq0]
    rw [hmul, ← Real.rpow_sub hNω, ← Real.rpow_sub hNξ,
      show 5 * (m : ℝ) / 2 - 3 * (m : ℝ) / 2 = (m : ℝ) by ring,
      show 5 * (n : ℝ) / 2 - 3 * (n : ℝ) / 2 = (n : ℝ) by ring]
  · rw [one_div, ← div_eq_mul_inv, ← Real.rpow_add hN, ← Real.rpow_sub_one hN.ne']
  · have h1 : N * N ^ (d : ℝ) = N ^ (1 + (d : ℝ)) :=
      calc N * N ^ (d : ℝ) = N ^ (1 : ℝ) * N ^ (d : ℝ) := by rw [Real.rpow_one]
        _ = N ^ (1 + (d : ℝ)) := (Real.rpow_add hN 1 (d : ℝ)).symm
    rw [h1, ← Real.rpow_mul hN.le, one_div, div_inv_eq_mul, ← Real.rpow_add hN,
      ← Real.rpow_add hN, ← Real.rpow_add_one hN.ne', randQCPQueryExponent_def]
    congr 1; push_cast; ring

/-- Algebraic characterization of random PDE quantum query advantage over direct classical
stochastic collocation: `randQCPQueryExponent d m n < randDirectCollocationExponent d m` if and
only if `n + d + 3 < m`. -/
theorem randQCPQueryExponent_lt_direct_iff (d m n : ℕ) :
    randQCPQueryExponent d m n < randDirectCollocationExponent d m ↔ n + d + 3 < m := by
  rw [randQCPQueryExponent_def, randDirectCollocationExponent_def]; push_cast
  refine ⟨fun h ↦ Nat.cast_lt.mp (show ((n + d + 3 : ℕ) : ℝ) < (m : ℝ) by push_cast; linarith),
    fun h ↦ ?_⟩
  have hnat : ((n + d + 3 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
  push_cast at hnat; linarith

/-- **Headline Random PDE Quantum Advantage Threshold Theorem**: the polynomial speedup ratio
`N ^ randDirectCollocationExponent d m / N ^ randQCPQueryExponent d m n` of QCP query complexity
over direct classical stochastic collocation diverges to `+∞` as `N → ∞` if and only if
`n + d + 3 < m`. -/
theorem tendsto_randDirect_div_qcpQuery_atTop_iff (d m n : ℕ) :
    Tendsto (fun N : ℝ ↦
      N ^ randDirectCollocationExponent d m / N ^ randQCPQueryExponent d m n)
      atTop atTop ↔ n + d + 3 < m := by
  rw [← randQCPQueryExponent_lt_direct_iff]
  set Δ := randDirectCollocationExponent d m - randQCPQueryExponent d m n
  have hev : (fun N : ℝ ↦
      N ^ randDirectCollocationExponent d m / N ^ randQCPQueryExponent d m n)
      =ᶠ[atTop] fun N : ℝ ↦ N ^ Δ :=
    (eventually_gt_atTop (0 : ℝ)).mono fun N hN ↦ (Real.rpow_sub hN _ _).symm
  rw [tendsto_congr' hev]
  refine ⟨fun h ↦ ?_, fun hlt ↦ tendsto_rpow_atTop (sub_pos.mpr hlt)⟩
  by_contra hle
  have hΔ : Δ ≤ 0 := by dsimp [Δ]; linarith
  obtain ⟨N, hN2, hN1⟩ := (((tendsto_atTop.mp h) 2).and (eventually_ge_atTop (1 : ℝ))).exists
  have hle1 : N ^ Δ ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN1 hΔ
  linarith

/-- **3D Random Prototype Exponents, Thresholds, and `m = 100` Speedup**:
in `d = 3` spatial dimensions, direct collocation scales as `N ^ (m + 4)`, while QCP query scales
as `N ^ (m / 2 + 7.5)` (`7 < m`), `N ^ (m / 2 + 9)` (`10 < m`), and `N ^ (m / 2 + 9.5)` (`11 < m`)
with Full Euler speedup exponent `m / 2 - 11 / 2` (`m / 2 - 5.5`), reaching `89 / 2` (`44.5`) at
`m = 100`. -/
theorem randPrototype3D_exponents_and_thresholds (m : ℕ) :
    randDirectCollocationExponent 3 m = (m : ℝ) + 4 ∧
    (randQCPQueryExponent 3 m burgersStateDim = (m : ℝ) / 2 + 15 / 2 ∧
      (randQCPQueryExponent 3 m burgersStateDim < randDirectCollocationExponent 3 m ↔ 7 < m)) ∧
    (randQCPQueryExponent 3 m (barotropicEulerStateDim 3) = (m : ℝ) / 2 + 9 ∧
      (randQCPQueryExponent 3 m (barotropicEulerStateDim 3) <
        randDirectCollocationExponent 3 m ↔ 10 < m)) ∧
    (randQCPQueryExponent 3 m (fullEulerStateDim 3) = (m : ℝ) / 2 + 19 / 2 ∧
      randDirectCollocationExponent 3 m - randQCPQueryExponent 3 m (fullEulerStateDim 3) =
        (m : ℝ) / 2 - 11 / 2 ∧
      (randQCPQueryExponent 3 m (fullEulerStateDim 3) <
        randDirectCollocationExponent 3 m ↔ 11 < m)) ∧
    randDirectCollocationExponent 3 100 - randQCPQueryExponent 3 100 (fullEulerStateDim 3) =
      89 / 2 := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [randDirectCollocationExponent_def]; push_cast; ring
  · rw [randQCPQueryExponent_def, burgersStateDim_eq]; push_cast; ring
  · rw [randQCPQueryExponent_lt_direct_iff, burgersStateDim_eq]
  · rw [randQCPQueryExponent_def, barotropicEulerStateDim_apply]; push_cast; ring
  · rw [randQCPQueryExponent_lt_direct_iff, barotropicEulerStateDim_apply]
  · rw [randQCPQueryExponent_def, fullEulerStateDim_apply]; push_cast; ring
  · rw [randDirectCollocationExponent_def, randQCPQueryExponent_def, fullEulerStateDim_apply]
    push_cast; ring
  · rw [randQCPQueryExponent_lt_direct_iff, fullEulerStateDim_apply]
  · rw [randDirectCollocationExponent_def, randQCPQueryExponent_def, fullEulerStateDim_apply]
    norm_num

/-- **Classical Observable Quadrature Bottleneck**: for `1 ≤ n` and `1 < N`, deterministic
quadrature of expected observables `∫∫ ξ F dξ dω` from a classical vector `F` costs
`N ^ (d + 1 + m + n)`, strictly exceeding direct stochastic collocation `N ^ (m + d + 1)`. -/
theorem randObservable_gt_directCollocation {d m n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 1 < N) :
    randDirectCollocationExponent d m < randObservableQuadratureExponent d m n ∧
      N ^ randDirectCollocationExponent d m < N ^ randObservableQuadratureExponent d m n := by
  have hlt : randDirectCollocationExponent d m < randObservableQuadratureExponent d m n := by
    rw [randDirectCollocationExponent_def, randObservableQuadratureExponent_def]
    exact_mod_cast (by omega : m + d + 1 < d + 1 + m + n)
  exact ⟨hlt, Real.rpow_lt_rpow_of_exponent_lt hN hlt⟩

/-! ### 6. End-to-End Young-Measure QLP Synthesis & Concrete Burgers Witness -/

private theorem isPrimalFeasible_submatrix_iff {ι κ : Type*} [Fintype κ] {r s : ℕ}
    (eRow : Fin r ≃ ι) (eCol : Fin s ≃ κ) (M : Matrix ι κ ℝ) (b : ι → ℝ) (G : κ → ℝ) :
    LinearProgramming.IsPrimalFeasible (M.submatrix eRow eCol) (b ∘ eRow) (G ∘ eCol) ↔
      LinearProgramming.IsPrimalFeasible M b G := by
  rw [LinearProgramming.isPrimalFeasible_iff, LinearProgramming.isPrimalFeasible_iff,
    funext_iff, funext_iff]
  have hmul : ∀ i : Fin r, ((M.submatrix eRow eCol) *ᵥ (G ∘ eCol)) i = (M *ᵥ G) (eRow i) :=
    fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact eCol.sum_comp fun k ↦ M (eRow i) k * G k
  simp_rw [hmul, Function.comp_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun b ↦ eRow.apply_symm_apply b ▸ h1 (eRow.symm b),
        fun k ↦ eCol.apply_symm_apply k ▸ h2 (eCol.symm k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 (eRow i), fun j ↦ h2 (eCol j)⟩⟩

private theorem isPrimalOptimal_submatrix_iff {ι κ : Type*} [Fintype κ] {r s : ℕ}
    (eRow : Fin r ≃ ι) (eCol : Fin s ≃ κ) (M : Matrix ι κ ℝ) (b : ι → ℝ) (c F : κ → ℝ) :
    LinearProgramming.IsPrimalOptimal (M.submatrix eRow eCol) (b ∘ eRow) (c ∘ eCol) (F ∘ eCol) ↔
      LinearProgramming.IsPrimalOptimal M b c F := by
  have hdot : ∀ G : κ → ℝ, (c ∘ eCol) ⬝ᵥ (G ∘ eCol) = c ⬝ᵥ G := fun G ↦ by
    simp only [dotProduct, Function.comp_apply]; exact eCol.sum_comp fun k ↦ c k * G k
  rw [LinearProgramming.isPrimalOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    isPrimalFeasible_submatrix_iff eRow eCol M b F]
  refine and_congr_right fun _ ↦ ⟨fun h G hG ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← hdot F, ← hdot G]
    exact h (G ∘ eCol) ((isPrimalFeasible_submatrix_iff eRow eCol M b G).mpr hG)
  · let G : κ → ℝ := x ∘ eCol.symm
    have hxG : x = G ∘ eCol := by ext j; simp [G]
    rw [hxG, hdot F, hdot G]
    exact h G ((isPrimalFeasible_submatrix_iff eRow eCol M b G).mp (hxG ▸ hx))

/-- **End-to-End Young-Measure QLP Synthesis Theorem**: for a conservation law with flux `f`,
strictly concave entropy `η`, and entropy flux `q`, any KKT primal–dual point of the discretized
Kronecker LP `detAllStepMatrix` (with phase-grid evaluations of `f` and `η`) is primal-optimal,
has exact `ℓ¹`-mass `Nt * Nx ^ d`, and satisfies explicit two-sided `qcpQueryCostScale` bounds;
simultaneously, in the continuous Young-measure formulation, maximizing `⟨ν_p, η⟩` at fixed
barycenter `u(p) ∈ U` forces Dirac collapse `ν_p = δ_{u(p)}` and recovers `IsWeakEntropySolution`.
-/
theorem youngMeasure_qlp_end_to_end {d n Nt Nx Nξ r s : ℕ} [NeZero Nx]
    (hNt : 1 ≤ Nt) (hNξ : 1 ≤ Nξ) {dt hx ε T : ℝ} (hε : 0 < ε)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hη : StrictConcaveOn ℝ U η) (ξGrid : PhaseGrid n Nξ → EuclideanSpace ℝ (Fin n))
    (εVisc : PhaseGrid n Nξ → ℝ) (F0 : DetSingleCol d n Nx Nξ → ℝ)
    (eRow : Fin r ≃ DetAllRow d n Nt Nx) (eCol : Fin s ≃ DetAllCol d n Nt Nx Nξ)
    {F : DetAllCol d n Nt Nx Nξ → ℝ} {Θ : Fin r → ℝ} {slack : Fin s → ℝ}
    (hKKT : IsLPKKTPoint
      ((detAllStepMatrix Nt Nx dt hx (fun l a ↦ (ξGrid l).ofLp a)
          (fun l a i ↦ f (ξGrid l) a i) εVisc).submatrix eRow eCol)
      (detAllStepRHS Nt dt hx (fun l a ↦ (ξGrid l).ofLp a)
          (fun l a i ↦ f (ξGrid l) a i) εVisc F0 ∘ eRow)
      ((-detAllStepXi d Nt Nx (fun l ↦ η (ξGrid l))) ∘ eCol)
      (F ∘ eCol) Θ slack)
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))}
    (hu_meas : Measurable u) (hprob : ∀ p, IsProbabilityMeasure (ν p))
    (hu_mem : ∀ p, u p ∈ U) (hL : ∀ p, HasFDerivAt η (L p) (u p))
    (hsupp : ∀ p, ∀ᵐ z ∂(ν p), z ∈ U)
    (hid : ∀ p, Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν p))
    (hηi : ∀ p, Integrable η (ν p))
    (hbar : ∀ p, MeasureTheory.measureBarycenter (ν p) = u p)
    (hmax : ∀ p, MeasureTheory.youngPairing (Measure.dirac (u p)) η ≤
      MeasureTheory.youngPairing (ν p) η) :
    let uAvg : PhaseGrid n Nξ → Fin n → ℝ := fun l a ↦ (ξGrid l).ofLp a
    let fAvg : PhaseGrid n Nξ → Fin n → Fin d → ℝ := fun l a i ↦ f (ξGrid l) a i
    let M := detAllStepMatrix Nt Nx dt hx uAvg fAvg εVisc
    let b := detAllStepRHS Nt dt hx uAvg fAvg εVisc F0
    LinearProgramming.IsPrimalOptimal M b (-detAllStepXi d Nt Nx (fun l ↦ η (ξGrid l))) F ∧
    vecL1Norm F = (Nt * Nx ^ d : ℝ) ∧
    (((Nt * Nx ^ d : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε ≤
        qcpQueryCostScale M F ε ∧
      qcpQueryCostScale M F ε ≤ ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (((Nt * Nx ^ d : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (Nξ : ℝ) ^ ((n : ℝ) / 2) / ε)) ∧
    ν = (fun p ↦ Measure.dirac (u p)) ∧
    (IsMeasureValuedEntropySolution T Ω f η q u₀ ν ↔
      (∀ᵐ x ∂(volume.restrict Ω), u (0, x) = u₀ x) ∧ IsWeakEntropySolution T Ω f η q u) := by
  obtain ⟨hPopt_fin, _, _, _⟩ := isLPKKTPoint_iff_optimal.mp hKKT
  have hPopt := (isPrimalOptimal_submatrix_iff eRow eCol _ _ _ F).mp hPopt_fin
  have hFeas := hPopt.isPrimalFeasible
  have hL1 : vecL1Norm F = (Nt * Nx ^ d : ℝ) := by
    rw [vecL1Norm_def, detFeasible_l1Norm_eq hFeas]
  obtain ⟨_, _, _, _, hqcpQ, _, _⟩ :=
    detAllStepMatrix_table3_bounds (ω := 1) (κNewt := 1) (δ := 1) hNt hNξ hε hFeas
  have hν_eq : ν = fun p ↦ Measure.dirac (u p) := by
    ext1 p; have _ : IsProbabilityMeasure (ν p) := hprob p
    obtain ⟨hle, hiff⟩ := dirac_unique_maximizer_of_strictConcaveOn hη (hu_mem p) (hL p)
      (hsupp p) (hid p) (hηi p) (hbar p)
    exact hiff.mp (le_antisymm hle (hmax p))
  exact ⟨hPopt, hL1, hqcpQ, hν_eq, hν_eq ▸ isMeasureValuedEntropySolution_dirac_iff hu_meas⟩

/-- **Concrete Non-Vacuity Witness for `youngMeasure_qlp_end_to_end`**: on the scalar inviscid
Burgers equation (`d = 1, n = 1, Nt = 1, Nx = 2, Nξ = 2, r = 4, s = 4`) with `burgersFlux` and
strictly concave `burgersEntropy` on open nonempty `burgersRarefactionDomain`, there exist two
distinct phase velocities, a strict KKT primal-optimal LP solution with positive dual slack on the
off-equilibrium phase cell, and a Dirac measure-valued entropy solution jointly instantiating
`youngMeasure_qlp_end_to_end`. -/
theorem exists_burgers_end_to_end_witness :
    let f : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun u ↦ Matrix.of fun _ _ ↦ burgersFlux (u.ofLp 0)
    let η : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ burgersEntropy (u.ofLp 0)
    let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun u ↦ WithLp.toLp 2 fun _ ↦ burgersEntropyFlux (u.ofLp 0)
    IsOpen burgersRarefactionDomain ∧ burgersRarefactionDomain.Nonempty ∧
    ∃ (ξGrid : PhaseGrid 1 2 → EuclideanSpace ℝ (Fin 1))
      (F0 : DetSingleCol 1 1 2 2 → ℝ) (F : DetAllCol 1 1 1 2 2 → ℝ)
      (eRow : Fin 4 ≃ DetAllRow 1 1 1 2) (eCol : Fin 4 ≃ DetAllCol 1 1 1 2 2)
      (Θ : Fin 4 → ℝ) (slack : Fin 4 → ℝ),
      ξGrid (fun _ ↦ 0) ≠ ξGrid (fun _ ↦ 1) ∧
      LinearProgramming.IsPrimalOptimal
        (detAllStepMatrix 1 2 (1 / 4) 1 (fun l a ↦ (ξGrid l).ofLp a)
          (fun l a i ↦ f (ξGrid l) a i) (fun _ ↦ 1))
        (detAllStepRHS 1 (1 / 4) 1 (fun l a ↦ (ξGrid l).ofLp a)
          (fun l a i ↦ f (ξGrid l) a i) (fun _ ↦ 1) F0)
        (-detAllStepXi 1 1 2 (fun l ↦ η (ξGrid l))) F ∧
      vecL1Norm F = 2 ∧
      8 ≤ qcpQueryCostScale
        (detAllStepMatrix 1 2 (1 / 4) 1 (fun l a ↦ (ξGrid l).ofLp a)
          (fun l a i ↦ f (ξGrid l) a i) (fun _ ↦ 1)) F (1 / 2) ∧
      IsMeasureValuedEntropySolution 1 burgersRarefactionDomain f η q 0
        (fun _ ↦ Measure.dirac 0) ∧
      IsLPKKTPoint
        ((detAllStepMatrix 1 2 (1 / 4) 1 (fun l a ↦ (ξGrid l).ofLp a)
            (fun l a i ↦ f (ξGrid l) a i) (fun _ ↦ 1)).submatrix eRow eCol)
        (detAllStepRHS 1 (1 / 4) 1 (fun l a ↦ (ξGrid l).ofLp a)
            (fun l a i ↦ f (ξGrid l) a i) (fun _ ↦ 1) F0 ∘ eRow)
        ((-detAllStepXi 1 1 2 (fun l ↦ η (ξGrid l))) ∘ eCol)
        (F ∘ eCol) Θ slack := by
  intro f η q
  obtain ⟨hOpen, hNe, _, _, _⟩ := erratum1_weak_entropy_missing_eta_burgers
  refine ⟨hOpen, hNe, ?_⟩
  let ξGrid : PhaseGrid 1 2 → EuclideanSpace ℝ (Fin 1) :=
    fun l ↦ WithLp.toLp 2 fun _ ↦ if (l 0).1 = 0 then 0 else 2
  let F0 : DetSingleCol 1 1 2 2 → ℝ := fun kl ↦ if (kl.2 0).1 = 0 then 1 else 0
  let F : DetAllCol 1 1 1 2 2 → ℝ := fun jkl ↦ if (jkl.2.2 0).1 = 0 then 1 else 0
  have hRowCard : Fintype.card (DetAllRow 1 1 1 2) = 4 := by rw [card_detAllRow]; norm_num
  have hColCard : Fintype.card (DetAllCol 1 1 1 2 2) = 4 := by rw [card_detAllCol]; norm_num
  let eRow : Fin 4 ≃ DetAllRow 1 1 1 2 := (Fintype.equivFinOfCardEq hRowCard).symm
  let eCol : Fin 4 ≃ DetAllCol 1 1 1 2 2 := (Fintype.equivFinOfCardEq hColCard).symm
  let uAvg : PhaseGrid 1 2 → Fin 1 → ℝ := fun l a ↦ (ξGrid l).ofLp a
  let fAvg : PhaseGrid 1 2 → Fin 1 → Fin 1 → ℝ := fun l a i ↦ f (ξGrid l) a i
  let Ξ := -detAllStepXi 1 1 2 (fun l ↦ η (ξGrid l))
  let hPhaseEquiv : Fin 2 ≃ PhaseGrid 1 2 :=
    { toFun := fun m _ ↦ m, invFun := fun l ↦ l 0,
      left_inv := fun _ ↦ rfl, right_inv := fun l ↦ by ext i; fin_cases i; rfl }
  have hFeas : LinearProgramming.IsPrimalFeasible
      (detAllStepMatrix 1 2 (1 / 4) 1 uAvg fAvg (fun _ ↦ 1))
      (detAllStepRHS 1 (1 / 4) 1 uAvg fAvg (fun _ ↦ 1) F0) F := by
    rw [isPrimalFeasible_detAllStepMatrix_iff (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one]
    refine ⟨fun _ _ _ ↦ by dsimp [F]; split_ifs <;> norm_num, fun j k ↦ ?_, fun j k a ↦ ?_⟩
    · rw [← hPhaseEquiv.sum_comp, Fin.sum_univ_two]; simp [hPhaseEquiv, F]
    · rw [Subsingleton.elim j 0, Subsingleton.elim a 0, laxFriedrichsCellResidual_def,
        prevTimeSlice_of_zero F0 F 0 rfl, ← hPhaseEquiv.sum_comp, Fin.sum_univ_two]
      simp [hPhaseEquiv, F, F0, uAvg, fAvg, f, ξGrid, burgersFlux_apply]
  have hKKT : IsLPKKTPoint
      ((detAllStepMatrix 1 2 (1 / 4) 1 uAvg fAvg (fun _ ↦ 1)).submatrix eRow eCol)
      (detAllStepRHS 1 (1 / 4) 1 uAvg fAvg (fun _ ↦ 1) F0 ∘ eRow)
      (Ξ ∘ eCol) (F ∘ eCol) 0 (Ξ ∘ eCol) := by
    rw [isLPKKTPoint_iff]
    refine ⟨(isPrimalFeasible_submatrix_iff eRow eCol _ _ F).mpr hFeas, ?_, ?_, fun i ↦ ?_⟩
    · rw [LinearProgramming.isDualFeasible_iff]; intro j
      simp only [Matrix.mulVec_zero, Function.comp_apply, Ξ, Pi.neg_apply,
        detAllStepXi_apply, η, burgersEntropy_apply, ξGrid]
      split_ifs <;> norm_num
    · rw [LinearProgramming.dualSlack_def]; simp
    · simp only [Function.comp_apply, F, Ξ, Pi.neg_apply, detAllStepXi_apply,
        η, burgersEntropy_apply, ξGrid]
      split_ifs <;> norm_num
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hη_conc : StrictConcaveOn ℝ Set.univ η := ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have hne : x.ofLp 0 ≠ y.ofLp 0 := fun heq ↦ hxy (by ext i; fin_cases i; exact heq)
    simpa only [η, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using strictConcaveOn_burgersEntropy.2 trivial trivial hne ha hb hab⟩
  have hL0 : HasFDerivAt η (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    have hd : HasDerivAt burgersEntropy 0 (proj0 0) := by
      simpa using hasDerivAt_burgersEntropy 0
    have hcomp := hd.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) proj0.hasFDerivAt
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext v; simp
  have hsynth := youngMeasure_qlp_end_to_end (T := 1) (Ω := burgersRarefactionDomain)
    (q := q) (u₀ := 0) (u := fun _ ↦ 0) (ν := fun _ ↦ Measure.dirac 0)
    le_rfl (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) hη_conc ξGrid (fun _ ↦ 1) F0
    eRow eCol hKKT measurable_const (fun _ ↦ inferInstance) (fun _ ↦ trivial) (fun _ ↦ hL0)
    (fun _ ↦ .of_forall fun _ ↦ trivial)
    (fun _ ↦ MeasureTheory.integrable_dirac (by simp))
    (fun _ ↦ MeasureTheory.integrable_dirac (by simp [η]))
    (fun _ ↦ MeasureTheory.measureBarycenter_dirac 0) (fun _ ↦ le_rfl)
  have hWeak0 : IsWeakEntropySolution 1 burgersRarefactionDomain f η q (fun _ ↦ 0) := by
    have hf0 : f 0 = 0 := by ext i j; simp [f]
    have hη0 : η 0 = 0 := by simp [η]
    have hq0 : q 0 = 0 := by ext i; simp [q]
    rw [isWeakEntropySolution_iff, isWeakSolution_iff]
    refine ⟨⟨aestronglyMeasurable_const, fun ψ _ ↦ ?_⟩, fun ψ _ ↦ ?_⟩
    · simp [hf0, frobeniusDot_def]
    · simp [hη0, hq0]
  refine ⟨ξGrid, F0, F, eRow, eCol, 0, Ξ ∘ eCol, ?_, hsynth.1, ?_, ?_,
    hsynth.2.2.2.2.mpr ⟨.of_forall fun _ ↦ rfl, hWeak0⟩, hKKT⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    norm_num [ξGrid] at h0
  · simpa using hsynth.2.1
  · have hlo := hsynth.2.2.1.1
    have hnum : (((1 * 2 ^ 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2 : ℝ)) =
        8 := by
      have h2 : ((1 * 2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]; norm_num
    linarith [hlo, hnum]

end Papers.arxiv_2604_11825
