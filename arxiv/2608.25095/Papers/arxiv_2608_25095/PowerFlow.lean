module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25095.Formulation
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fixed-Point Power Flow Solver and Real Fréchet Jacobians

Formalizes Section III.C (`sec:power_flow_solver`, Equations `(2)`–`(3)`, Assumption 1, and
Lemma 1) and Appendix E (`lem:inv_square_lipschitz` and Proof of Lemma 1) of `arXiv:2608.25095v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25095.matrixMulVecCLM`, `norm_matrixMulVecCLM`: Continuous
  $\mathbb{R}$-linear matrix-vector multiplication map and its equality with Mathlib's canonical
  induced $\ell_\infty$ matrix norm (`Matrix.Norms.Operator`).
* `Papers.arxiv_2608_25095.noLoadVoltage`, `powerFlowMap`, `psiIter`, `iterDiscrepancy`:
  No-load voltage vector $\mathbf{w}(\mathbf{z})$, fixed-point power-flow operator
  $\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})$ `(2)`, $k$-fold composition
  $\psi_k(\mathbf{v}, \mathbf{s}) = \mathbf{G}^{\circ k}(\mathbf{v}, \mathbf{s})$ `(3)`, and
  iterate discrepancy $\Delta\mathbf{v}_k(\mathbf{s})$.
* `Papers.arxiv_2608_25095.powerFlow_iff_fixedPoint`: Equivalence between the multiphase
  power-flow equations `(1b)`–`(1c)` and the fixed-point equation
  $\mathbf{v} = \mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})$.
* `Papers.arxiv_2608_25095.operatingDomain`, `OperatingDomainAssumption`: Operating domain
  $\Omega$ and Assumption 1 (`as:operating_domain`).
* `Papers.arxiv_2608_25095.powerFlowMap_contraction`, `powerFlowMap_unique_fixedPoint`,
  `psiIter_dist_le`, `iterDiscrepancy_norm_le`: $\beta$-contraction, fixed-point uniqueness, and
  geometric convergence of fixed-point iterates on $\Omega$.
* `Papers.arxiv_2608_25095.jacVG`, `jacSG`, `jacVGExplicit`, `jacSGExplicit`: Real Fréchet
  Jacobians (`fderiv ℝ`) $J_{\mathbf{v}}\mathbf{G}$ and $J_{\mathbf{s}}\mathbf{G}$ and their
  explicit $\mathbb{R}$-linear operator forms.
* `Papers.arxiv_2608_25095.lem_inv_square_lipschitz`: Lemma 2 (`lem:inv_square_lipschitz`).
* `Papers.arxiv_2608_25095.lem_continuity`, `jacSG_lipschitz_v`: Lemma 1 (`lem:continuity`),
  local operator-norm and Lipschitz bounds on $J_{\mathbf{v}}\mathbf{G}$ and
  $J_{\mathbf{s}}\mathbf{G}$.

## Source correspondence

* `sec:power_flow_solver`, `eq:fixed-point`, `eq:fp_iter`, `as:operating_domain`,
  `lem:continuity` (`main.tex:252-312`).
* `lem:inv_square_lipschitz` and Proof of Lemma 1 (`appendix.tex:232-325`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.Operator

/-! ### Continuous $\mathbb{R}$-Linear Operators on $(\mathbb{C}^n, \|\cdot\|_\infty)$ -/

section OperatorNorms

/-- Continuous $\mathbb{R}$-linear map $\mathbf{v} \mapsto \mathbf{R}\mathbf{v}$ induced by a
complex matrix $\mathbf{R} \in \mathbb{C}^{n \times m}$ on $(\mathbb{C}^m, \|\cdot\|_\infty) \to
(\mathbb{C}^n, \|\cdot\|_\infty)$. -/
noncomputable def matrixMulVecCLM {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℂ) :
    (Fin m → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin m,
      ((ContinuousLinearMap.lsmul ℂ ℂ (R i j)).restrictScalars ℝ).comp
        (ContinuousLinearMap.proj j)

@[simp]
lemma matrixMulVecCLM_apply {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℂ) (v : Fin m → ℂ) :
    matrixMulVecCLM R v = R.mulVec v := by
  ext i
  simp [matrixMulVecCLM, Matrix.mulVec, dotProduct]

/-- The $\mathbb{R}$-linear operator norm of `matrixMulVecCLM R` equals Mathlib's canonical
induced $\ell_\infty$ matrix norm `‖R‖` (`Matrix.Norms.Operator`). -/
theorem norm_matrixMulVecCLM {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℂ) :
    ‖matrixMulVecCLM R‖ = ‖R‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun v ↦ ?_
    rw [matrixMulVecCLM_apply]
    exact Matrix.linfty_opNorm_mulVec R v
  · rw [Matrix.linfty_opNorm_eq_opNorm R]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (matrixMulVecCLM R)) fun v ↦ ?_
    simpa [matrixMulVecCLM_apply] using ContinuousLinearMap.le_opNorm (matrixMulVecCLM R) v

/-- Componentwise complex conjugation as a continuous $\mathbb{R}$-linear map on `Fin n → ℂ`. -/
noncomputable def conjCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

@[simp]
lemma conjCLM_apply {n : ℕ} (v : Fin n → ℂ) (i : Fin n) :
    conjCLM n v i = star (v i) := by rfl

/-- Complex conjugation preserves the vector $\ell_\infty$ norm:
$\|\overline{\mathbf{v}}\|_\infty = \|\mathbf{v}\|_\infty$. -/
@[simp]
lemma norm_conjCLM_apply {n : ℕ} (v : Fin n → ℂ) :
    ‖conjCLM n v‖ = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    simpa using norm_le_pi_norm v i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (conjCLM n v))]
    intro i
    simpa using norm_le_pi_norm (conjCLM n v) i

/-- Componentwise multiplication by a diagonal vector $\mathrm{diag}(\mathbf{d})$ as a continuous
$\mathbb{R}$-linear map on `Fin n → ℂ`. -/
noncomputable def diagCLM {n : ℕ} (d : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.lsmul ℂ ℂ (d i)).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj i)

@[simp]
lemma diagCLM_apply {n : ℕ} (d v : Fin n → ℂ) (i : Fin n) :
    diagCLM d v i = d i * v i := by rfl

/-- If $|d_i| \le C$ for all $i$ with $C \ge 0$, then
$\|\mathrm{diag}(\mathbf{d})\mathbf{v}\|_\infty \le C \|\mathbf{v}\|_\infty$. -/
lemma norm_diagCLM_apply_le {n : ℕ} {d : Fin n → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hd : ∀ i : Fin n, ‖d i‖ ≤ C) (v : Fin n → ℂ) :
    ‖diagCLM d v‖ ≤ C * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]
  intro i
  rw [diagCLM_apply, norm_mul]
  exact mul_le_mul (hd i) (norm_le_pi_norm v i) (norm_nonneg _) hC

/-- Operator-norm bound for composite operators of the form
$d\mathbf{v} \mapsto \mathbf{R}\,\mathrm{diag}(\mathbf{d})\,\overline{d\mathbf{v}}$:
if $|d_i| \le C$ for all $i$ with $C \ge 0$, then the operator norm is at most
$\|\mathbf{R}\|_\infty C$. -/
lemma opNorm_matrix_diag_conj_le {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    {d : Fin n → ℂ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i : Fin n, ‖d i‖ ≤ C) :
    ‖(matrixMulVecCLM R).comp ((diagCLM d).comp (conjCLM n))‖ ≤ ‖R‖ * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg R) hC) fun v ↦ ?_
  calc
    ‖((matrixMulVecCLM R).comp ((diagCLM d).comp (conjCLM n))) v‖
      = ‖R.mulVec (diagCLM d (conjCLM n v))‖ := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, matrixMulVecCLM_apply]
    _ ≤ ‖R‖ * ‖diagCLM d (conjCLM n v)‖ := Matrix.linfty_opNorm_mulVec R _
    _ ≤ ‖R‖ * (C * ‖conjCLM n v‖) :=
        mul_le_mul_of_nonneg_left (norm_diagCLM_apply_le hC hd _) (norm_nonneg R)
    _ = ‖R‖ * C * ‖v‖ := by rw [norm_conjCLM_apply]; ring

end OperatorNorms

/-! ### Section III.C: Fixed-Point Power Flow Solver and Operating Domain $\Omega$ -/

section FixedPointSolver

/-- No-load voltage vector $\mathbf{w}(\mathbf{z}) = -\mathbf{Y}_{LL}^{-1}(\mathbf{z})
\mathbf{Y}_{L0}(\mathbf{z})\mathbf{v}_0$. -/
def noLoadVoltage {N_p N_0 : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (yL0 : Matrix (Fin N_p) (Fin N_0) ℂ) (v0 : Fin N_0 → ℂ) : Fin N_p → ℂ :=
  -(R.mulVec (yL0.mulVec v0))

lemma noLoadVoltage_def {N_p N_0 : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (yL0 : Matrix (Fin N_p) (Fin N_0) ℂ) (v0 : Fin N_0 → ℂ) :
    noLoadVoltage R yL0 v0 = -(R.mulVec (yL0.mulVec v0)) := by rfl

/-- Fixed-point power flow mapping
$\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z}) = \mathbf{w}(\mathbf{z}) +
\mathbf{Y}_{LL}^{-1}(\mathbf{z})\mathrm{diag}(\overline{\mathbf{v}})^{-1}\overline{\mathbf{s}}$. -/
noncomputable def powerFlowMap {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) : Fin N_p → ℂ :=
  w + R.mulVec (fun i ↦ (star (v i))⁻¹ * star (s i))

lemma powerFlowMap_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) :
    powerFlowMap R w v s = w + R.mulVec (fun i ↦ (star (v i))⁻¹ * star (s i)) := by rfl

@[simp]
lemma powerFlowMap_apply {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) (i : Fin N_p) :
    powerFlowMap R w v s i =
      w i + R.mulVec (fun j ↦ (star (v j))⁻¹ * star (s j)) i := by rfl

/-- Equivalence between the AC power flow equations and the fixed-point equation
$\mathbf{v} = \mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})$ whenever
$\mathbf{R} = \mathbf{Y}_{LL}^{-1}(\mathbf{z})$ and $v_n \neq 0$ for all $n \in \mathcal{P}$. -/
theorem powerFlow_iff_fixedPoint {N_p N_0 : ℕ}
    (Y : AdmittanceBlocks N_p N_0) (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (v0 : Fin N_0 → ℂ) (sDer sLoad v : Fin N_p → ℂ)
    (hYR : Y.yLL * R = 1) (hRY : R * Y.yLL = 1)
    (hv : ∀ n : Fin N_p, v n ≠ 0) :
    PowerBalance sDer sLoad v (nodalCurrent Y v0 v) ↔
      v = powerFlowMap R (noLoadVoltage R Y.yL0 v0) v (sDer - sLoad) := by
  have hConjIso : ∀ n : Fin N_p,
      sDer n - sLoad n = v n * star (nodalCurrent Y v0 v n) ↔
        nodalCurrent Y v0 v n = (star (v n))⁻¹ * star (sDer n - sLoad n) := by
    intro n
    have hvn : star (v n) ≠ 0 := star_ne_zero.mpr (hv n)
    constructor
    · intro h
      have hstar : star (sDer n - sLoad n) = star (v n) * nodalCurrent Y v0 v n := by
        simpa [mul_comm] using congrArg star h
      rw [hstar, inv_mul_cancel_left₀ hvn]
    · intro h
      have hstar : star (nodalCurrent Y v0 v n) = (v n)⁻¹ * (sDer n - sLoad n) := by
        simpa using congrArg star h
      rw [hstar, mul_inv_cancel_left₀ (hv n)]
  rw [PowerBalance_iff, powerFlowMap_def, noLoadVoltage_def]
  constructor
  · intro h
    have hVec : Y.yL0.mulVec v0 + Y.yLL.mulVec v =
        fun n ↦ (star (v n))⁻¹ * star (sDer n - sLoad n) := by
      rw [← nodalCurrent_def]
      ext n
      exact (hConjIso n).mp (h n)
    have hMul := congrArg R.mulVec hVec
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec v, hRY, Matrix.one_mulVec] at hMul
    ext n
    have hn := congrFun hMul n
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hn ⊢
    linear_combination hn
  · intro h n
    apply (hConjIso n).mpr
    rw [nodalCurrent_apply]
    have hMul := congrArg Y.yLL.mulVec h
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec (Y.yL0.mulVec v0),
      Matrix.mulVec_mulVec (fun i ↦ (star (v i))⁻¹ * star ((sDer - sLoad) i)),
      hYR, Matrix.one_mulVec, Matrix.one_mulVec] at hMul
    have hn := congrFun hMul n
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hn ⊢
    linear_combination hn

/-- $k$-fold fixed-point composition $\psi_k(\mathbf{v}, \mathbf{s}) =
\mathbf{G}^{\circ k}(\mathbf{v}, \mathbf{s})$ (denoted $\psi_M$ in Section III.C and $\Phi_M$ in
Appendix E). -/
noncomputable def psiIter {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) : ℕ → (Fin N_p → ℂ) → (Fin N_p → ℂ) → (Fin N_p → ℂ)
  | 0, v, _ => v
  | k + 1, v, s => powerFlowMap R w (psiIter R w k v s) s

@[simp]
lemma psiIter_zero {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) :
    psiIter R w 0 v s = v := by rfl

@[simp]
lemma psiIter_succ {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (k : ℕ) (v s : Fin N_p → ℂ) :
    psiIter R w (k + 1) v s = powerFlowMap R w (psiIter R w k v s) s := by rfl

/-- Composition law $\psi_{M + m}(\mathbf{v}_0, \mathbf{s}) =
\psi_M(\psi_m(\mathbf{v}_0, \mathbf{s}), \mathbf{s})$. -/
lemma psiIter_add {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) (M m : ℕ) (v0 s : Fin N_p → ℂ) :
    psiIter R w (M + m) v0 s = psiIter R w M (psiIter R w m v0 s) s := by
  induction M with
  | zero => simp
  | succ M ih => simp [Nat.succ_add, ih]

/-- At a fixed point $\mathbf{v}_\star = \mathbf{G}(\mathbf{v}_\star, \mathbf{s})$, every iterate
$\psi_k(\mathbf{v}_\star, \mathbf{s})$ equals $\mathbf{v}_\star$. -/
lemma psiIter_of_fixedPoint {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w vStar s : Fin N_p → ℂ) (hfp : powerFlowMap R w vStar s = vStar) (k : ℕ) :
    psiIter R w k vStar s = vStar := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, hfp]

/-- Discrepancy $\Delta \mathbf{v}_k(\mathbf{s}) = \mathbf{v}_k(\mathbf{s}) -
\mathbf{v}_\star(\mathbf{s})$ between the $k$-th fixed-point iterate and the fixed point. -/
noncomputable def iterDiscrepancy {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w vInit vStar s : Fin N_p → ℂ) (k : ℕ) : Fin N_p → ℂ :=
  psiIter R w k vInit s - vStar

lemma iterDiscrepancy_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w vInit vStar s : Fin N_p → ℂ) (k : ℕ) :
    iterDiscrepancy R w vInit vStar s k = psiIter R w k vInit s - vStar := by rfl

/-- Operating domain
$\Omega = \{(\mathbf{v}, \mathbf{s}) : \|\mathbf{s}\|_\infty \le s^{\mathrm{max}},
\min_i |v_i| \ge v^{\mathrm{min}}\}$ from Assumption 1. -/
def operatingDomain {N_p : ℕ} (sMax vMin : ℝ) :
    Set ((Fin N_p → ℂ) × (Fin N_p → ℂ)) :=
  {p | ‖p.2‖ ≤ sMax ∧ ∀ i : Fin N_p, vMin ≤ ‖p.1 i‖}

@[simp]
lemma mem_operatingDomain_iff {N_p : ℕ} (sMax vMin : ℝ)
    (v s : Fin N_p → ℂ) :
    (v, s) ∈ operatingDomain sMax vMin ↔
      ‖s‖ ≤ sMax ∧ ∀ i : Fin N_p, vMin ≤ ‖v i‖ := by rfl

/-- Assumption 1 (Operating domain condition): $v^{\mathrm{min}} > 0$,
$0 \le s^{\mathrm{max}} < \infty$, and
$\frac{\|\mathbf{R}(\mathbf{z})\|_\infty s^{\mathrm{max}}}{(v^{\mathrm{min}})^2} < 1$. -/
structure OperatingDomainAssumption {N_p : ℕ}
    (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) : Prop where
  /-- Positive lower voltage magnitude bound $v^{\mathrm{min}} > 0$. -/
  vMin_pos : 0 < vMin
  /-- Nonnegative upper apparent-power injection bound $s^{\mathrm{max}} \ge 0$. -/
  sMax_nonneg : 0 ≤ sMax
  /-- Contraction condition $\|\mathbf{R}(\mathbf{z})\|_\infty s^{\mathrm{max}} /
  (v^{\mathrm{min}})^2 < 1$. -/
  contraction_lt_one : (‖R‖ * sMax) / (vMin ^ 2) < 1

/-- Every voltage vector $(\mathbf{v}, \mathbf{s}) \in \Omega$ under Assumption 1 has nonzero
entries $v_i \neq 0$. -/
lemma OperatingDomainAssumption.v_ne_zero {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    {v s : Fin N_p → ℂ} (hΩ : (v, s) ∈ operatingDomain sMax vMin) (i : Fin N_p) :
    v i ≠ 0 :=
  norm_ne_zero_iff.mp
    (ne_of_gt (lt_of_lt_of_le hAs.vMin_pos (((mem_operatingDomain_iff ..).mp hΩ).2 i)))

/-- Contraction modulus $\beta \coloneqq \frac{\|\mathbf{R}(\mathbf{z})\|_\infty s^{\mathrm{max}}}
{(v^{\mathrm{min}})^2}$ defined in Lemma 1. -/
noncomputable def betaConst {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (sMax vMin : ℝ) : ℝ :=
  (‖R‖ * sMax) / (vMin ^ 2)

lemma betaConst_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) :
    betaConst R sMax vMin = (‖R‖ * sMax) / (vMin ^ 2) := by rfl

/-- Sensitivity constant $L_{\mathbf{s}} \coloneqq \frac{\|\mathbf{R}(\mathbf{z})\|_\infty}
{v^{\mathrm{min}}}$ defined in Lemma 1. -/
noncomputable def lipSConst {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (vMin : ℝ) : ℝ :=
  ‖R‖ / vMin

lemma lipSConst_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (vMin : ℝ) :
    lipSConst R vMin = ‖R‖ / vMin := by rfl

/-- Jacobian Lipschitz constant $L_{\mathbf{v}} \coloneqq
\frac{2 \|\mathbf{R}(\mathbf{z})\|_\infty s^{\mathrm{max}}}{(v^{\mathrm{min}})^3}$ defined in
Lemma 1. -/
noncomputable def lipVConst {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (sMax vMin : ℝ) : ℝ :=
  (2 * ‖R‖ * sMax) / (vMin ^ 3)

lemma lipVConst_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (sMax vMin : ℝ) :
    lipVConst R sMax vMin = (2 * ‖R‖ * sMax) / (vMin ^ 3) := by rfl

lemma OperatingDomainAssumption.betaConst_nonneg {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) :
    0 ≤ betaConst R sMax vMin :=
  div_nonneg (mul_nonneg (norm_nonneg R) hAs.sMax_nonneg) (sq_nonneg vMin)

lemma OperatingDomainAssumption.betaConst_lt_one {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) :
    betaConst R sMax vMin < 1 :=
  hAs.contraction_lt_one

lemma OperatingDomainAssumption.lipSConst_nonneg {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) :
    0 ≤ lipSConst R vMin :=
  div_nonneg (norm_nonneg R) (le_of_lt hAs.vMin_pos)

lemma OperatingDomainAssumption.lipVConst_nonneg {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin) :
    0 ≤ lipVConst R sMax vMin :=
  div_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg R)) hAs.sMax_nonneg)
    (pow_nonneg (le_of_lt hAs.vMin_pos) 3)

end FixedPointSolver

/-! ### Appendix E: Lemma 2 (`lem:inv_square_lipschitz`), Contraction, and Convergence -/

section InverseLipschitz

/-- First-power complex reciprocal Lipschitz inequality: for $c > 0$ and $|a|, |b| \ge c$,
$\left|\frac{1}{a} - \frac{1}{b}\right| \le \frac{1}{c^2}|a - b|$. -/
theorem inv_lipschitz_of_ge {c : ℝ} (hc : 0 < c) {a b : ℂ}
    (ha : c ≤ ‖a‖) (hb : c ≤ ‖b‖) :
    ‖a⁻¹ - b⁻¹‖ ≤ (1 / c ^ 2) * ‖a - b‖ := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc ha))
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hc hb))
  have h1 : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    rw [eq_div_iff (mul_ne_zero ha0 hb0)]
    linear_combination b * inv_mul_cancel₀ ha0 - a * inv_mul_cancel₀ hb0
  rw [h1, norm_div, norm_mul, norm_sub_rev]
  have hprod : c ^ 2 ≤ ‖a‖ * ‖b‖ := by
    rw [sq]; exact mul_le_mul ha hb (le_of_lt hc) (le_trans (le_of_lt hc) ha)
  calc
    ‖a - b‖ / (‖a‖ * ‖b‖) ≤ ‖a - b‖ / c ^ 2 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hc) hprod
    _ = (1 / c ^ 2) * ‖a - b‖ := by ring

/-- **Lemma 2** (Inverse-square Lipschitz bound): Let $c > 0$. For any $a, b \in \mathbb{C}$
satisfying $|a| \ge c$ and $|b| \ge c$,
$\left|\frac{1}{a^2} - \frac{1}{b^2}\right| \le \frac{2}{c^3}|a - b|$. -/
theorem lem_inv_square_lipschitz {c : ℝ} (hc : 0 < c) {a b : ℂ}
    (ha : c ≤ ‖a‖) (hb : c ≤ ‖b‖) :
    ‖(1 : ℂ) / a ^ 2 - (1 : ℂ) / b ^ 2‖ ≤ (2 / c ^ 3) * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hc ha
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le hc hb
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ha_pos)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hb_pos)
  have h1 : (1 : ℂ) / a ^ 2 - (1 : ℂ) / b ^ 2 = ((b - a) * (a + b)) / (a ^ 2 * b ^ 2) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 hb0))]
    linear_combination
      b ^ 2 * one_div_mul_cancel (pow_ne_zero 2 ha0) -
        a ^ 2 * one_div_mul_cancel (pow_ne_zero 2 hb0)
  rw [h1, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_sub_rev]
  have hsplit : (‖a‖ + ‖b‖) / (‖a‖ ^ 2 * ‖b‖ ^ 2) =
      1 / (‖a‖ * ‖b‖ ^ 2) + 1 / (‖a‖ ^ 2 * ‖b‖) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
  have hterm1 : 1 / (‖a‖ * ‖b‖ ^ 2) ≤ 1 / c ^ 3 := by
    apply one_div_le_one_div_of_le (pow_pos hc 3)
    calc c ^ 3 = c * c ^ 2 := by ring
      _ ≤ ‖a‖ * ‖b‖ ^ 2 :=
        mul_le_mul ha (pow_le_pow_left₀ (le_of_lt hc) hb 2) (sq_nonneg c) (le_of_lt ha_pos)
  have hterm2 : 1 / (‖a‖ ^ 2 * ‖b‖) ≤ 1 / c ^ 3 := by
    apply one_div_le_one_div_of_le (pow_pos hc 3)
    calc c ^ 3 = c ^ 2 * c := by ring
      _ ≤ ‖a‖ ^ 2 * ‖b‖ :=
        mul_le_mul (pow_le_pow_left₀ (le_of_lt hc) ha 2) hb (le_of_lt hc) (sq_nonneg ‖a‖)
  calc
    ‖a - b‖ * ‖a + b‖ / (‖a‖ ^ 2 * ‖b‖ ^ 2)
      = ‖a - b‖ * (‖a + b‖ / (‖a‖ ^ 2 * ‖b‖ ^ 2)) := mul_div_assoc _ _ _
    _ ≤ ‖a - b‖ * ((‖a‖ + ‖b‖) / (‖a‖ ^ 2 * ‖b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (norm_add_le a b) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (norm_nonneg _)
    _ = ‖a - b‖ * (1 / (‖a‖ * ‖b‖ ^ 2) + 1 / (‖a‖ ^ 2 * ‖b‖)) := by rw [hsplit]
    _ ≤ ‖a - b‖ * (1 / c ^ 3 + 1 / c ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (norm_nonneg _)
    _ = (2 / c ^ 3) * ‖a - b‖ := by ring

/-- Under Assumption 1, $\mathbf{G}(\cdot, \mathbf{s}; \mathbf{z})$ is a $\beta$-contraction on
$\Omega$. -/
theorem powerFlowMap_contraction {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {v₁ v₂ s : Fin N_p → ℂ}
    (hΩ₁ : (v₁, s) ∈ operatingDomain sMax vMin)
    (hΩ₂ : (v₂, s) ∈ operatingDomain sMax vMin) :
    ‖powerFlowMap R w v₁ s - powerFlowMap R w v₂ s‖ ≤
      betaConst R sMax vMin * ‖v₁ - v₂‖ := by
  rw [mem_operatingDomain_iff] at hΩ₁ hΩ₂
  have hdiff : powerFlowMap R w v₁ s - powerFlowMap R w v₂ s =
      R.mulVec (fun i ↦ ((star (v₁ i))⁻¹ - (star (v₂ i))⁻¹) * star (s i)) := by
    rw [powerFlowMap_def, powerFlowMap_def, add_sub_add_left_eq_sub, ← Matrix.mulVec_sub]
    congr 1; ext i; simp [sub_mul]
  rw [hdiff]
  calc
    ‖R.mulVec (fun i ↦ ((star (v₁ i))⁻¹ - (star (v₂ i))⁻¹) * star (s i))‖
      ≤ ‖R‖ * ‖fun i ↦ ((star (v₁ i))⁻¹ - (star (v₂ i))⁻¹) * star (s i)‖ :=
        Matrix.linfty_opNorm_mulVec R _
    _ ≤ ‖R‖ * ((sMax / vMin ^ 2) * ‖v₁ - v₂‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg R)
        rw [pi_norm_le_iff_of_nonneg
          (mul_nonneg (div_nonneg hAs.sMax_nonneg (sq_nonneg vMin)) (norm_nonneg _))]
        intro i
        rw [norm_mul, norm_star]
        have hinv : ‖(star (v₁ i))⁻¹ - (star (v₂ i))⁻¹‖ ≤ (1 / vMin ^ 2) * ‖v₁ - v₂‖ :=
          le_trans (inv_lipschitz_of_ge hAs.vMin_pos (by simpa using hΩ₁.2 i)
            (by simpa using hΩ₂.2 i))
            (mul_le_mul_of_nonneg_left (by
              rw [← star_sub, norm_star]; exact norm_le_pi_norm (v₁ - v₂) i)
              (one_div_nonneg.mpr (sq_nonneg vMin)))
        calc
          ‖(star (v₁ i))⁻¹ - (star (v₂ i))⁻¹‖ * ‖s i‖
            ≤ ((1 / vMin ^ 2) * ‖v₁ - v₂‖) * sMax :=
              mul_le_mul hinv (le_trans (norm_le_pi_norm s i) hΩ₁.1) (norm_nonneg _)
                (mul_nonneg (one_div_nonneg.mpr (sq_nonneg vMin)) (norm_nonneg _))
          _ = (sMax / vMin ^ 2) * ‖v₁ - v₂‖ := by ring
    _ = betaConst R sMax vMin * ‖v₁ - v₂‖ := by rw [betaConst_def]; ring

/-- Under Assumption 1, $\mathbf{G}(\cdot, \mathbf{s}; \mathbf{z})$ admits at most one fixed point
in $\Omega$. -/
theorem powerFlowMap_unique_fixedPoint {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {v₁ v₂ s : Fin N_p → ℂ}
    (hΩ₁ : (v₁, s) ∈ operatingDomain sMax vMin)
    (hΩ₂ : (v₂, s) ∈ operatingDomain sMax vMin)
    (hfp₁ : powerFlowMap R w v₁ s = v₁)
    (hfp₂ : powerFlowMap R w v₂ s = v₂) :
    v₁ = v₂ := by
  have hcon := powerFlowMap_contraction hAs w hΩ₁ hΩ₂
  rw [hfp₁, hfp₂] at hcon
  have h1 : (1 - betaConst R sMax vMin) * ‖v₁ - v₂‖ ≤ 0 := by linarith
  have hle : ‖v₁ - v₂‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 (sub_pos.mpr hAs.betaConst_lt_one)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Geometric contraction of fixed-point iterates on $\Omega$: if $\psi_t(\mathbf{v}_1, \mathbf{s})$
and $\psi_t(\mathbf{v}_2, \mathbf{s})$ stay in $\Omega$ for all $t < k$, then
$\|\psi_k(\mathbf{v}_1, \mathbf{s}) - \psi_k(\mathbf{v}_2, \mathbf{s})\|_\infty \le
\beta^k \|\mathbf{v}_1 - \mathbf{v}_2\|_\infty$. -/
theorem psiIter_dist_le {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {v₁ v₂ s : Fin N_p → ℂ} {k : ℕ}
    (hΩ₁ : ∀ t < k, (psiIter R w t v₁ s, s) ∈ operatingDomain sMax vMin)
    (hΩ₂ : ∀ t < k, (psiIter R w t v₂ s, s) ∈ operatingDomain sMax vMin) :
    ‖psiIter R w k v₁ s - psiIter R w k v₂ s‖ ≤
      (betaConst R sMax vMin) ^ k * ‖v₁ - v₂‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [psiIter_succ, psiIter_succ]
    have hstep := powerFlowMap_contraction hAs w
      (hΩ₁ k (Nat.lt_succ_self k)) (hΩ₂ k (Nat.lt_succ_self k))
    have ih' := ih (fun t ht ↦ hΩ₁ t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hΩ₂ t (Nat.lt_succ_of_lt ht))
    calc
      ‖powerFlowMap R w (psiIter R w k v₁ s) s - powerFlowMap R w (psiIter R w k v₂ s) s‖
        ≤ betaConst R sMax vMin * ‖psiIter R w k v₁ s - psiIter R w k v₂ s‖ := hstep
      _ ≤ betaConst R sMax vMin * ((betaConst R sMax vMin) ^ k * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left ih' hAs.betaConst_nonneg
      _ = (betaConst R sMax vMin) ^ (k + 1) * ‖v₁ - v₂‖ := by rw [pow_succ']; ring

/-- Geometric decay of fixed-point discrepancy $\Delta \mathbf{v}_k(\mathbf{s})$: if
$\mathbf{v}_\star$ is a fixed point in $\Omega$ and the iterates $\psi_t(\mathbf{v}_0, \mathbf{s})$
remain in $\Omega$ for all $t < k$, then
$\|\Delta \mathbf{v}_k(\mathbf{s})\|_\infty \le
\beta^k \|\mathbf{v}_0 - \mathbf{v}_\star\|_\infty$. -/
theorem iterDiscrepancy_norm_le {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {vInit vStar s : Fin N_p → ℂ} {k : ℕ}
    (hfp : powerFlowMap R w vStar s = vStar)
    (hΩStar : (vStar, s) ∈ operatingDomain sMax vMin)
    (hΩ : ∀ t < k, (psiIter R w t vInit s, s) ∈ operatingDomain sMax vMin) :
    ‖iterDiscrepancy R w vInit vStar s k‖ ≤
      (betaConst R sMax vMin) ^ k * ‖vInit - vStar‖ := by
  rw [iterDiscrepancy_def]
  have h := psiIter_dist_le hAs w hΩ fun t _ ↦ by
    rwa [psiIter_of_fixedPoint R w vStar s hfp t]
  rwa [psiIter_of_fixedPoint R w vStar s hfp k] at h

end InverseLipschitz

/-! ### Real Fréchet Jacobians (`fderiv ℝ`) of $\mathbf{G}$ and Lemma 1 (`lem:continuity`) -/

section RealJacobians

/-- Explicit continuous $\mathbb{R}$-linear operator form of
$J_{\mathbf{s}}\mathbf{G}(\mathbf{v}, \mathbf{s})$:
$d\mathbf{s} \mapsto
\mathbf{R}(\mathbf{z})\mathrm{diag}(\overline{\mathbf{v}})^{-1}\overline{d\mathbf{s}}$. -/
noncomputable def jacSGExplicit {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (v : Fin N_p → ℂ) : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  (matrixMulVecCLM R).comp ((diagCLM (fun i ↦ (star (v i))⁻¹)).comp (conjCLM N_p))

lemma jacSGExplicit_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (v : Fin N_p → ℂ) :
    jacSGExplicit R v =
      (matrixMulVecCLM R).comp ((diagCLM (fun i ↦ (star (v i))⁻¹)).comp (conjCLM N_p)) := by rfl

@[simp]
lemma jacSGExplicit_apply {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (v ds : Fin N_p → ℂ) (i : Fin N_p) :
    jacSGExplicit R v ds i = R.mulVec (fun j ↦ (star (v j))⁻¹ * star (ds j)) i := by
  simp [jacSGExplicit, Matrix.mulVec, dotProduct]

/-- Explicit continuous $\mathbb{R}$-linear operator form of
$J_{\mathbf{v}}\mathbf{G}(\mathbf{v}, \mathbf{s})$:
$d\mathbf{v} \mapsto -\mathbf{R}(\mathbf{z})\mathrm{diag}(\overline{\mathbf{s}})
\mathrm{diag}(\overline{\mathbf{v}})^{-2}\overline{d\mathbf{v}}$. -/
noncomputable def jacVGExplicit {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (v s : Fin N_p → ℂ) : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  -((matrixMulVecCLM R).comp
    ((diagCLM (fun i ↦ star (s i) * (star (v i) ^ 2)⁻¹)).comp (conjCLM N_p)))

lemma jacVGExplicit_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (v s : Fin N_p → ℂ) :
    jacVGExplicit R v s =
      -((matrixMulVecCLM R).comp
        ((diagCLM (fun i ↦ star (s i) * (star (v i) ^ 2)⁻¹)).comp (conjCLM N_p))) := by rfl

@[simp]
lemma jacVGExplicit_apply {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (v s dv : Fin N_p → ℂ) (i : Fin N_p) :
    jacVGExplicit R v s dv i =
      -(R.mulVec (fun j ↦ star (s j) * (star (v j) ^ 2)⁻¹ * star (dv j)) i) := by
  simp [jacVGExplicit, Matrix.mulVec, dotProduct]

/-- Real Fréchet derivative $J_{\mathbf{s}}\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})$ of
$\mathbf{s}' \mapsto \mathbf{G}(\mathbf{v}, \mathbf{s}'; \mathbf{z})$ over $\mathbb{R}$. -/
noncomputable def jacSG {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  fderiv ℝ (fun s' ↦ powerFlowMap R w v s') s

lemma jacSG_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (w v s : Fin N_p → ℂ) :
    jacSG R w v s = fderiv ℝ (fun s' ↦ powerFlowMap R w v s') s := by rfl

/-- Real Fréchet derivative $J_{\mathbf{v}}\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})$ of
$\mathbf{v}' \mapsto \mathbf{G}(\mathbf{v}', \mathbf{s}; \mathbf{z})$ over $\mathbb{R}$. -/
noncomputable def jacVG {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ) :=
  fderiv ℝ (fun v' ↦ powerFlowMap R w v' s) v

lemma jacVG_def {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ) (w v s : Fin N_p → ℂ) :
    jacVG R w v s = fderiv ℝ (fun v' ↦ powerFlowMap R w v' s) v := by rfl

/-- `s' ↦ powerFlowMap R w v s'` has exact $\mathbb{R}$-Fréchet derivative `jacSGExplicit R v`. -/
theorem hasFDerivAt_powerFlowMap_s {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) :
    HasFDerivAt (fun s' ↦ powerFlowMap R w v s') (jacSGExplicit R v) s := by
  have heq : (fun s' ↦ powerFlowMap R w v s') = fun s' ↦ w + jacSGExplicit R v s' := by
    ext s' i
    simp [powerFlowMap_apply, jacSGExplicit_apply]
  rw [heq]
  exact (jacSGExplicit R v).hasFDerivAt.const_add w

/-- The real Fréchet Jacobian $J_{\mathbf{s}}\mathbf{G}(\mathbf{v}, \mathbf{s})$ coincides with
`jacSGExplicit R v`. -/
@[simp]
theorem jacSG_eq_explicit {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) :
    jacSG R w v s = jacSGExplicit R v :=
  (hasFDerivAt_powerFlowMap_s R w v s).fderiv

/-- Joint chain/product rule for
$\mathbf{s}' \mapsto \mathbf{G}(\mathbf{u}(\mathbf{s}'), \mathbf{v}_F(\mathbf{s}'))$
over $\mathbb{R}$ when $\mathbf{u}, \mathbf{v}_F$ have Fréchet derivatives $J_{\mathbf{u}},
J_{\mathbf{v}}$ at $\mathbf{s}$ and $u_i(\mathbf{s}) \neq 0$ for all $i$. -/
theorem hasFDerivAt_powerFlowMap_comp {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w : Fin N_p → ℂ) {u vF : (Fin N_p → ℂ) → (Fin N_p → ℂ)}
    {Ju Jv : (Fin N_p → ℂ) →L[ℝ] (Fin N_p → ℂ)} {s : Fin N_p → ℂ}
    (hu : HasFDerivAt u Ju s) (hvF : HasFDerivAt vF Jv s)
    (hu0 : ∀ i : Fin N_p, u s i ≠ 0) :
    HasFDerivAt (fun s' ↦ powerFlowMap R w (u s') (vF s'))
      ((jacVGExplicit R (u s) (vF s)).comp Ju + (jacSGExplicit R (u s)).comp Jv) s := by
  let projCLM (i : Fin N_p) : (Fin N_p → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hcoord : ∀ i : Fin N_p,
      HasFDerivAt (fun s' ↦ (star (u s' i))⁻¹ * star (vF s' i))
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (-(star (vF s i) * (star (u s i) ^ 2)⁻¹))).restrictScalars ℝ).comp
          (Complex.conjCLE.toContinuousLinearMap.comp ((projCLM i).comp Ju)) +
         ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            ((star (u s i))⁻¹)).restrictScalars ℝ).comp
          (Complex.conjCLE.toContinuousLinearMap.comp ((projCLM i).comp Jv))) s := by
    intro i
    have hui := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp s
      ((projCLM i).hasFDerivAt.comp s hu)
    have hvi := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp s
      ((projCLM i).hasFDerivAt.comp s hvF)
    have hinv := ((hasDerivAt_inv (star_ne_zero.mpr (hu0 i))).hasFDerivAt.restrictScalars ℝ).comp
      s hui
    have hprod := hinv.mul hvi
    change HasFDerivAt (fun s' ↦ (star (u s' i))⁻¹ * star (vF s' i)) _ s at hprod
    refine hprod.congr_fderiv ?_
    ext ds
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, smul_eq_mul, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, starRingEnd_apply, projCLM, ContinuousLinearMap.proj_apply]
    ring
  have hpi : HasFDerivAt (fun s' i ↦ (star (u s' i))⁻¹ * star (vF s' i))
      (((diagCLM (fun i ↦ -(star (vF s i) * (star (u s i) ^ 2)⁻¹))).comp
          ((conjCLM N_p).comp Ju)) +
       ((diagCLM (fun i ↦ (star (u s i))⁻¹)).comp ((conjCLM N_p).comp Jv))) s := by
    refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
    ext ds : 1
    ext i
    simp [projCLM]
    ring
  have hR := ((matrixMulVecCLM R).hasFDerivAt.comp s hpi).const_add w
  have heq : (fun x ↦ w + (⇑(matrixMulVecCLM R) ∘
      fun s' i ↦ (star (u s' i))⁻¹ * star (vF s' i)) x) =
      (fun s' ↦ powerFlowMap R w (u s') (vF s')) := by
    ext s' i
    simp [powerFlowMap_apply]
  rw [heq] at hR
  refine hR.congr_fderiv ?_
  ext ds : 1
  ext i
  simp only [add_apply, ContinuousLinearMap.comp_apply, jacVGExplicit_apply, jacSGExplicit_apply,
    matrixMulVecCLM_apply, Matrix.mulVec, dotProduct, Pi.add_apply, diagCLM_apply, conjCLM_apply,
    neg_mul]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When $v_i \neq 0$ for all $i$, `v' ↦ powerFlowMap R w v' s` has exact $\mathbb{R}$-Fréchet
derivative `jacVGExplicit R v s`. -/
theorem hasFDerivAt_powerFlowMap_v {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) (hv0 : ∀ i : Fin N_p, v i ≠ 0) :
    HasFDerivAt (fun v' ↦ powerFlowMap R w v' s) (jacVGExplicit R v s) v := by
  have h := hasFDerivAt_powerFlowMap_comp R w (hasFDerivAt_id v) (hasFDerivAt_const s v) hv0
  simpa using h

/-- When $v_i \neq 0$ for all $i$, the real Fréchet Jacobian
$J_{\mathbf{v}}\mathbf{G}(\mathbf{v}, \mathbf{s})$ coincides with `jacVGExplicit R v s`. -/
theorem jacVG_eq_explicit {N_p : ℕ} (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w v s : Fin N_p → ℂ) (hv0 : ∀ i : Fin N_p, v i ≠ 0) :
    jacVG R w v s = jacVGExplicit R v s :=
  (hasFDerivAt_powerFlowMap_v R w v s hv0).fderiv

/-- **Lemma 1** (Local Jacobian bounds and Lipschitz continuity): Suppose Assumption 1 holds.
Then for all $(\mathbf{v}, \mathbf{s}), (\mathbf{v}_1, \mathbf{s}), (\mathbf{v}_2, \mathbf{s})
\in \Omega$:
1. $\|J_{\mathbf{v}}\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})\|_\infty \le \beta$,
2. $\|J_{\mathbf{s}}\mathbf{G}(\mathbf{v}, \mathbf{s}; \mathbf{z})\|_\infty \le L_{\mathbf{s}}$,
3. $\|J_{\mathbf{v}}\mathbf{G}(\mathbf{v}_1, \mathbf{s}; \mathbf{z}) -
   J_{\mathbf{v}}\mathbf{G}(\mathbf{v}_2, \mathbf{s}; \mathbf{z})\|_\infty \le
   L_{\mathbf{v}} \|\mathbf{v}_1 - \mathbf{v}_2\|_\infty$. -/
theorem lem_continuity {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {v v₁ v₂ s : Fin N_p → ℂ}
    (hΩ : (v, s) ∈ operatingDomain sMax vMin)
    (hΩ₁ : (v₁, s) ∈ operatingDomain sMax vMin)
    (hΩ₂ : (v₂, s) ∈ operatingDomain sMax vMin) :
    ‖jacVG R w v s‖ ≤ betaConst R sMax vMin ∧
      ‖jacSG R w v s‖ ≤ lipSConst R vMin ∧
      ‖jacVG R w v₁ s - jacVG R w v₂ s‖ ≤ lipVConst R sMax vMin * ‖v₁ - v₂‖ := by
  have hΩ' := (mem_operatingDomain_iff ..).mp hΩ
  have hΩ₁' := (mem_operatingDomain_iff ..).mp hΩ₁
  have hΩ₂' := (mem_operatingDomain_iff ..).mp hΩ₂
  refine ⟨?_, ?_, ?_⟩
  · rw [jacVG_eq_explicit R w v s (hAs.v_ne_zero hΩ), jacVGExplicit_def, betaConst_def,
      norm_neg, mul_div_assoc]
    refine opNorm_matrix_diag_conj_le R (div_nonneg hAs.sMax_nonneg (sq_nonneg vMin)) fun i ↦ ?_
    rw [norm_mul, norm_inv, norm_pow, norm_star, norm_star, ← div_eq_mul_inv]
    exact le_trans (div_le_div_of_nonneg_right (le_trans (norm_le_pi_norm s i) hΩ'.1)
      (sq_nonneg _)) (div_le_div_of_nonneg_left hAs.sMax_nonneg (sq_pos_of_pos hAs.vMin_pos)
      (pow_le_pow_left₀ (le_of_lt hAs.vMin_pos) (hΩ'.2 i) 2))
  · rw [jacSG_eq_explicit, jacSGExplicit_def, lipSConst_def, div_eq_mul_inv]
    refine opNorm_matrix_diag_conj_le R (inv_nonneg.mpr (le_of_lt hAs.vMin_pos)) fun i ↦ ?_
    rw [norm_inv, norm_star]
    exact inv_anti₀ hAs.vMin_pos (hΩ'.2 i)
  · rw [jacVG_eq_explicit R w v₁ s (hAs.v_ne_zero hΩ₁),
      jacVG_eq_explicit R w v₂ s (hAs.v_ne_zero hΩ₂)]
    have hdiff : jacVGExplicit R v₁ s - jacVGExplicit R v₂ s =
        -((matrixMulVecCLM R).comp
          ((diagCLM (fun i ↦ star (s i) * ((star (v₁ i) ^ 2)⁻¹ - (star (v₂ i) ^ 2)⁻¹))).comp
            (conjCLM N_p))) := by
      ext dv : 1
      ext i
      simp only [sub_apply, neg_apply, jacVGExplicit_apply, ContinuousLinearMap.comp_apply,
        matrixMulVecCLM_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.neg_apply,
        diagCLM_apply, conjCLM_apply]
      have hsum : ∑ j, R i j * (star (s j) * ((star (v₁ j) ^ 2)⁻¹ - (star (v₂ j) ^ 2)⁻¹) *
          star (dv j)) =
          (∑ j, R i j * (star (s j) * (star (v₁ j) ^ 2)⁻¹ * star (dv j))) -
          (∑ j, R i j * (star (s j) * (star (v₂ j) ^ 2)⁻¹ * star (dv j))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    rw [hdiff, norm_neg]
    have hC : 0 ≤ (2 * sMax / vMin ^ 3) * ‖v₁ - v₂‖ :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hAs.sMax_nonneg)
        (pow_nonneg (le_of_lt hAs.vMin_pos) 3)) (norm_nonneg _)
    calc
      ‖(matrixMulVecCLM R).comp
          ((diagCLM (fun i ↦ star (s i) * ((star (v₁ i) ^ 2)⁻¹ - (star (v₂ i) ^ 2)⁻¹))).comp
            (conjCLM N_p))‖
        ≤ ‖R‖ * ((2 * sMax / vMin ^ 3) * ‖v₁ - v₂‖) := by
          refine opNorm_matrix_diag_conj_le R hC fun i ↦ ?_
          rw [norm_mul, norm_star]
          have hlip : ‖(star (v₁ i) ^ 2)⁻¹ - (star (v₂ i) ^ 2)⁻¹‖ ≤
              (2 / vMin ^ 3) * ‖v₁ - v₂‖ := by
            have h := @lem_inv_square_lipschitz vMin hAs.vMin_pos (star (v₁ i)) (star (v₂ i))
              (by simpa using hΩ₁'.2 i) (by simpa using hΩ₂'.2 i)
            simp only [one_div] at h
            exact le_trans h (mul_le_mul_of_nonneg_left (by
              rw [← star_sub, norm_star]; exact norm_le_pi_norm (v₁ - v₂) i)
              (div_nonneg zero_le_two (pow_nonneg (le_of_lt hAs.vMin_pos) 3)))
          calc
            ‖s i‖ * ‖(star (v₁ i) ^ 2)⁻¹ - (star (v₂ i) ^ 2)⁻¹‖
              ≤ sMax * ((2 / vMin ^ 3) * ‖v₁ - v₂‖) :=
                mul_le_mul (le_trans (norm_le_pi_norm s i) hΩ₁'.1) hlip (norm_nonneg _)
                  hAs.sMax_nonneg
            _ = (2 * sMax / vMin ^ 3) * ‖v₁ - v₂‖ := by ring
      _ = lipVConst R sMax vMin * ‖v₁ - v₂‖ := by rw [lipVConst_def]; ring

/-- Sharp $\mathbf{v}$-Lipschitz bound on $J_{\mathbf{s}}\mathbf{G}(\cdot, \mathbf{s})$ across
$\Omega$:
$\|J_{\mathbf{s}}\mathbf{G}(\mathbf{v}_1, \mathbf{s}) -
J_{\mathbf{s}}\mathbf{G}(\mathbf{v}_2, \mathbf{s})\|_\infty \le
\frac{L_{\mathbf{s}}}{v^{\mathrm{min}}} \|\mathbf{v}_1 - \mathbf{v}_2\|_\infty$. -/
theorem jacSG_lipschitz_v {N_p : ℕ}
    {R : Matrix (Fin N_p) (Fin N_p) ℂ} {sMax vMin : ℝ}
    (hAs : OperatingDomainAssumption R sMax vMin)
    (w : Fin N_p → ℂ) {v₁ v₂ s : Fin N_p → ℂ}
    (hΩ₁ : (v₁, s) ∈ operatingDomain sMax vMin)
    (hΩ₂ : (v₂, s) ∈ operatingDomain sMax vMin) :
    ‖jacSG R w v₁ s - jacSG R w v₂ s‖ ≤
      (lipSConst R vMin / vMin) * ‖v₁ - v₂‖ := by
  have hΩ₁' := (mem_operatingDomain_iff ..).mp hΩ₁
  have hΩ₂' := (mem_operatingDomain_iff ..).mp hΩ₂
  rw [jacSG_eq_explicit, jacSG_eq_explicit]
  have hdiff : jacSGExplicit R v₁ - jacSGExplicit R v₂ =
      (matrixMulVecCLM R).comp
        ((diagCLM (fun i ↦ (star (v₁ i))⁻¹ - (star (v₂ i))⁻¹)).comp (conjCLM N_p)) := by
    ext ds : 1
    ext i
    simp only [sub_apply, jacSGExplicit_apply, ContinuousLinearMap.comp_apply,
      matrixMulVecCLM_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, diagCLM_apply, conjCLM_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc
    ‖(matrixMulVecCLM R).comp
        ((diagCLM (fun i ↦ (star (v₁ i))⁻¹ - (star (v₂ i))⁻¹)).comp (conjCLM N_p))‖
      ≤ ‖R‖ * ((1 / vMin ^ 2) * ‖v₁ - v₂‖) := by
        refine opNorm_matrix_diag_conj_le R
          (mul_nonneg (one_div_nonneg.mpr (sq_nonneg vMin)) (norm_nonneg _)) fun i ↦ ?_
        exact le_trans (inv_lipschitz_of_ge hAs.vMin_pos
          (by simpa using hΩ₁'.2 i) (by simpa using hΩ₂'.2 i))
          (mul_le_mul_of_nonneg_left (by
            rw [← star_sub, norm_star]; exact norm_le_pi_norm (v₁ - v₂) i)
            (one_div_nonneg.mpr (sq_nonneg vMin)))
    _ = (lipSConst R vMin / vMin) * ‖v₁ - v₂‖ := by rw [lipSConst_def]; ring

end RealJacobians

end Papers.arxiv_2608_25095
