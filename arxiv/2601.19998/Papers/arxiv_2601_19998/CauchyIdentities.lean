module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Díaz, Esmeralda Mainar, "Total
   Positivity of Analytic Bases through Symmetric Functions", arXiv:2601.19998v1,
   https://arxiv.org/abs/2601.19998v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Papers.arxiv_2601_19998.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_19998.InitialMinors
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Diagram

/-!
# Cauchy-Type Identities and Total Positivity for Scaled Analytic Systems

Formalization of Section 4 of Pablo Díaz and Esmeralda Mainar,
*Total Positivity of Analytic Bases through Symmetric Functions* (`arXiv:2601.19998`), under
standard Lean axioms.

## Main declarations

* Scaled analytic systems and Wronskian factorization: `scaledSystem`, `derivPartitionProd`,
  `infinitePartitionMinor_scaledSystem`.
* Initial minor expansions and total positivity criterion: `initialMinor_scaledSystem_div_hasSum`,
  `initialTransposeMinor_scaledSystem_div_hasSum`, `isTPSystemOn_scaledSystem`,
  `isTPSystemOn_Ioo_scaledSystem`, `isTPSystemOn_Ioi_scaledSystem`.
* Full-matrix Cauchy-type identities and symmetries:
  `det_collocationMatrix_scaledSystem_div_hasSum`, `det_collocationMatrix_scaledSystem_div_tsum`,
  `det_collocationMatrix_scaledSystem_comp_perm`, `det_collocationMatrix_scaledSystem_swap`.
* Classical Cauchy determinant and the three Section 4 examples:
  - Example 1 (`n = 1` Maclaurin recovery): `maclaurin_recovery_of_scaledSystem`.
  - Example 2 (`f(x) = (1 - x)⁻¹`): `det_cauchy_one_sub`, `cauchy_identity_hasSum`,
    `cauchy_identity_tsum`, `isTPSystemOn_Ioo_inv_one_sub_mul`.
  - Example 3 (`f(x) = (1 - x^2)⁻¹` and `f(x) = (1 + x^2)⁻¹`): `PartitionsEven`,
    `det_cauchy_one_sub_sq`, `cauchy_even_sub_hasSum`, `cauchy_even_sub_tsum`,
    `isTPSystemOn_Ioo_inv_one_sub_sq_mul`, `det_cauchy_one_add_sq`, `cauchy_even_add_hasSum`,
    `cauchy_even_add_tsum`.

## Source correspondence

* Section 4 (`\label{defg}`, `\label{eq:FLambda}`, `\label{WFG}`): `scaledSystem`,
  `derivPartitionProd`, `infinitePartitionMinor_scaledSystem`.
* Section 4 (`\label{theo}`, `\label{MFG}`, `\label{MFtG}`): `initialMinor_scaledSystem_div_tsum`,
  `initialTransposeMinor_scaledSystem_div_tsum`.
* Section 4 (`\label{TheoremTP}`): `isTPSystemOn_Ioo_scaledSystem`.
* Section 4 (`\label{Theorem}`, `\label{Cor}`): `det_collocationMatrix_scaledSystem_div_tsum`.
* Section 4 (`\label{eq:detC0}`, `\label{eq:Cauchy}`, `\label{minusx2}`, `\label{plusx2}`):
  `det_cauchy_one_sub`, `cauchy_identity_tsum`, `cauchy_even_sub_tsum`, `cauchy_even_add_tsum`.

## Formalization notes

* In Example 3 of Section 4, the text states `f(0) = 0` for `f(x) = (1 - x^2)^{-1}`, whereas
  `f(0) = 1` (`inv_one_sub_sq_zero`); the subsequent series formulas use the true derivatives
  `(2m)!` and `(-1)^m (2m)!`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2601_19998

/-! ### 1. Scaled systems and Wronskian partition minor factorization -/

section ScaledSystem

/-- The scaled function system `f_i(x) = f (a_i * x)` associated to `f : ℝ → ℝ` and
`a : Fin n → ℝ`. -/
def scaledSystem {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) : Fin n → ℝ → ℝ :=
  fun i x ↦ f (a i * x)

/-- Definitional unfolding of `scaledSystem`. -/
theorem scaledSystem_def {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) :
    scaledSystem f a = fun i x ↦ f (a i * x) := rfl

/-- Pointwise evaluation of `scaledSystem`. -/
@[simp, grind =]
theorem scaledSystem_apply {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    scaledSystem f a i x = f (a i * x) := rfl

/-- Product of derivatives `∏_{l < j} f^(λ_{l+1} + j - (l+1))(0)` associated to a partition `μ`
and order `j`. -/
noncomputable def derivPartitionProd (f : ℝ → ℝ) (j : ℕ) (μ : YoungDiagram) : ℝ :=
  ∏ l : Fin j, iteratedDeriv (μ.betaNumber j l.1) f 0

/-- Definitional unfolding of `derivPartitionProd`. -/
theorem derivPartitionProd_def (f : ℝ → ℝ) (j : ℕ) (μ : YoungDiagram) :
    derivPartitionProd f j μ = ∏ l : Fin j, iteratedDeriv (μ.betaNumber j l.1) f 0 := rfl

/-- At `j = 1`, `derivPartitionProd f 1 μ = iteratedDeriv (μ.rowLen 0) f 0`. -/
@[simp]
theorem derivPartitionProd_one (f : ℝ → ℝ) (μ : YoungDiagram) :
    derivPartitionProd f 1 μ = iteratedDeriv (μ.rowLen 0) f 0 := by
  simp [derivPartitionProd, YoungDiagram.betaNumber_def]

/-- Nonnegativity of `derivPartitionProd f j μ` when all derivatives of `f` at `0` are
nonnegative. -/
theorem derivPartitionProd_nonneg {f : ℝ → ℝ} (hf : ∀ k : ℕ, 0 ≤ iteratedDeriv k f 0)
    (j : ℕ) (μ : YoungDiagram) : 0 ≤ derivPartitionProd f j μ :=
  Finset.prod_nonneg fun _ _ ↦ hf _

/-- Exact formula for `iteratedDeriv k (fun x ↦ f (c * x)) 0` when `f` has a power series on a
ball around `0`. -/
theorem iteratedDeriv_comp_mul_left_zero {f : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r) (c : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ f (c * x)) 0 = c ^ k * iteratedDeriv k f 0 := by
  let u : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hu0 : u 0 = 0 := map_zero u
  have h0 : HasFPowerSeriesAt f p (u 0) := by simpa only [hu0] using hf.hasFPowerSeriesAt
  have h1 : HasFPowerSeriesAt (fun x : ℝ ↦ f (c * x)) (p.compContinuousLinearMap u) 0 := by
    simpa only [Function.comp_def, u, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
      h0.compContinuousLinearMap
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  have heq := h1.eq_formalMultilinearSeries h2
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hf
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) heq
  rw [hp, FormalMultilinearSeries.compContinuousLinearMap_apply] at hcoeff
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, u, Function.comp_def, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, one_pow] at hcoeff
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac] at hcoeff
  rw [← hcoeff]
  field_simp [hfac]

/-- Factorization of the Wronskian partition minor for a scaled system:
`W_f^t[i, μ] = F_μ * V(a_{i-j+1}, …, a_i) * s_μ(a_{i-j+1}, …, a_i)` when `μ.colLen 0 ≤ j`. -/
theorem infinitePartitionMinor_scaledSystem {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    (a : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ j) :
    infinitePartitionMinor (infiniteWronskian (scaledSystem f a))ᵀ j i hji hin μ =
      derivPartitionProd f j μ * vandermondeDet (initialNodes a j i hji hin) *
        schurEval μ (initialNodes a j i hji hin) := by
  rw [infinitePartitionMinor_def]
  have hentry (u v : Fin j) :
      ((infiniteWronskian (scaledSystem f a))ᵀ.submatrix
          (initialRowEmb j i hji hin) (partitionColEmb j μ)) u v =
        (initialNodes a j i hji hin u) ^ (μ.rowLen (j - 1 - v.1) + v.1) *
          iteratedDeriv (μ.rowLen (j - 1 - v.1) + v.1) f 0 := by
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, infiniteWronskian_apply,
      scaledSystem_def, partitionColEmb_apply]
    rw [iteratedDeriv_comp_mul_left_zero hf]
    simp only [initialNodes_apply, initialRowEmb_apply, mul_comm]
  have hmat :
      ((infiniteWronskian (scaledSystem f a))ᵀ.submatrix
          (initialRowEmb j i hji hin) (partitionColEmb j μ)) =
        (Matrix.of fun u v : Fin j ↦
          (initialNodes a j i hji hin u) ^ (μ.rowLen (j - 1 - v.1) + v.1)) *
          Matrix.diagonal (fun v : Fin j ↦
            iteratedDeriv (μ.rowLen (j - 1 - v.1) + v.1) f 0) := by
    ext u v
    rw [hentry u v, Matrix.mul_diagonal, Matrix.of_apply]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
    det_risingExp_eq_vandermondeDet_mul_schurEval hμ]
  have hprod :
      (∏ v : Fin j, iteratedDeriv (μ.rowLen (j - 1 - v.1) + v.1) f 0) =
        derivPartitionProd f j μ := by
    rw [derivPartitionProd_def]
    refine (Fintype.prod_equiv Fin.revPerm _ _ fun v ↦ ?_).symm
    simp only [Fin.revPerm_apply, Fin.val_rev, YoungDiagram.betaNumber_def]
    rw [show j - 1 - (j - (v.1 + 1)) = v.1 by omega, show j - (v.1 + 1) = j - 1 - v.1 by omega]
  rw [hprod]
  ring

/-- Master collocation determinant expansion for a scaled system `scaledSystem f a` evaluated at
nodes `y`, assuming `a m * y k ∈ Metric.eball 0 r` for all `m, k`. -/
theorem det_collocationMatrix_scaledSystem_hasSum {j : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    (a y : Fin j → ℝ) (hy : ∀ m k : Fin j, a m * y k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet a * vandermondeDet y *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ a * schurEval μ y))
        (collocationMatrix (scaledSystem f a) y).det ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet a * vandermondeDet y *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ a * schurEval μ y)‖) := by
  have hd (m : Fin j) (d : ℕ) :
      iteratedDeriv d (scaledSystem f a m) 0 = a m ^ d * iteratedDeriv d f 0 :=
    iteratedDeriv_comp_mul_left_zero hf (a m) d
  have hsum_entry : ∀ m k : Fin j,
      HasSum (fun d : ℕ ↦
          iteratedDeriv d (scaledSystem f a m) 0 / d.factorial * (y k - 0) ^ d)
        (scaledSystem f a m (y k)) := by
    intro m k
    have hs := hasSum_taylorSeries_of_hasFPowerSeriesOnBall hf (hy m k)
    refine hs.congr_fun fun d ↦ ?_
    rw [hd m d, sub_zero, sub_zero]
    ring
  have habs_entry : ∀ m k : Fin j,
      Summable (fun d : ℕ ↦
        ‖iteratedDeriv d (scaledSystem f a m) 0 / d.factorial * (y k - 0) ^ d‖) := by
    intro m k
    have hs := summable_norm_taylorSeries_of_hasFPowerSeriesOnBall hf (hy m k)
    refine hs.congr fun d ↦ congrArg norm ?_
    rw [hd m d, sub_zero, sub_zero]
    ring
  obtain ⟨hS, hA⟩ := det_collocationMatrix_hasSum_of_hasSum (scaledSystem f a) y 0
    hsum_entry habs_entry
  have hterm (μ : YoungDiagram) :
      vandermondeDet y *
          ((partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt (scaledSystem f a) 0)ᵀ
              j j le_rfl le_rfl μ *
            schurEval μ (fun k ↦ y k - 0)) =
        vandermondeDet a * vandermondeDet y *
          ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
            schurEval μ a * schurEval μ y) := by
    by_cases hμ : μ.colLen 0 ≤ j
    · simp only [sub_zero, ← infiniteWronskian_def]
      rw [infinitePartitionMinor_scaledSystem hf a j j le_rfl le_rfl hμ]
      have ha_eq : initialNodes a j j le_rfl le_rfl = a := by
        ext k
        simp [initialNodes_apply]
      rw [ha_eq]
      ring
    · have hschur0 : schurEval μ y = 0 := schurEval_eq_zero_of_lt_colLen (not_le.mp hμ) y
      have hschur0' : schurEval μ (fun k ↦ y k - 0) = 0 := by
        simpa only [sub_zero] using hschur0
      rw [hschur0, hschur0']
      simp
  exact ⟨hS.congr_fun fun μ ↦ (hterm μ).symm, hA.congr fun μ ↦ congrArg norm (hterm μ)⟩

end ScaledSystem

/-! ### 2. Theorem 4, Theorem 5, and Corollary 2 -/

section MainCauchyTheorems

private theorem strictMono_initialColEmb {n : ℕ} (j : ℕ) (hjn : j ≤ n) :
    StrictMono (initialColEmb j hjn) := fun a b hab ↦ by
  rw [Fin.lt_def, initialColEmb_apply, initialColEmb_apply]
  exact hab

private theorem strictMono_initialRowEmb {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    StrictMono (initialRowEmb j i hji hin) := fun a b hab ↦ by
  rw [Fin.lt_def, initialRowEmb_apply, initialRowEmb_apply]
  exact Nat.add_lt_add_left (Fin.lt_def.mp hab) (i - j)

/-- Un-divided `HasSum` initial minor expansion for a scaled analytic system:
`\det M_{f, x}[i-j+1, …, i | 1, …, j] = V(a_1, …, a_j) V(x_{i-j+1}, …, x_i) *`
`∑_λ (F_λ / C_λ) s_λ(a_1, …, a_j) s_λ(x_{i-j+1}, …, x_i)`. -/
theorem initialMinor_scaledSystem_hasSum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    (a x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (leadingNodes a j (hji.trans hin)) *
            vandermondeDet (initialNodes x j i hji hin) *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ (leadingNodes a j (hji.trans hin)) *
              schurEval μ (initialNodes x j i hji hin)))
        (initialMinor (collocationMatrix (scaledSystem f a) x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (leadingNodes a j (hji.trans hin)) *
            vandermondeDet (initialNodes x j i hji hin) *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ (leadingNodes a j (hji.trans hin)) *
              schurEval μ (initialNodes x j i hji hin))‖) := by
  rw [initialMinor_collocationMatrix]
  have hscaled : leadingNodes (scaledSystem f a) j (hji.trans hin) =
      scaledSystem f (leadingNodes a j (hji.trans hin)) := rfl
  rw [hscaled]
  refine det_collocationMatrix_scaledSystem_hasSum hf
    (leadingNodes a j (hji.trans hin)) (initialNodes x j i hji hin) fun m k ↦ ?_
  exact hx (initialColEmb j (hji.trans hin) m) (initialRowEmb j i hji hin k)

/-- Divided `HasSum` initial minor expansion for strictly increasing `a` and `x`. -/
theorem initialMinor_scaledSystem_div_hasSum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
            schurEval μ (leadingNodes a j (hji.trans hin)) *
            schurEval μ (initialNodes x j i hji hin))
        (initialMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
          (vandermondeDet (leadingNodes a j (hji.trans hin)) *
            vandermondeDet (initialNodes x j i hji hin))) := by
  have hVa : vandermondeDet (leadingNodes a j (hji.trans hin)) ≠ 0 :=
    (vandermondeDet_pos_of_strictMono
      (ha.comp (strictMono_initialColEmb j (hji.trans hin)))).ne'
  have hVx : vandermondeDet (initialNodes x j i hji hin) ≠ 0 :=
    (vandermondeDet_pos_of_strictMono
      (hx_mono.comp (strictMono_initialRowEmb j i hji hin))).ne'
  have hV : vandermondeDet (leadingNodes a j (hji.trans hin)) *
      vandermondeDet (initialNodes x j i hji hin) ≠ 0 := mul_ne_zero hVa hVx
  have hS := (initialMinor_scaledSystem_hasSum hf a x j i hji hin hx).1
  rw [← hasSum_mul_left_iff hV]
  simpa only [mul_div_cancel₀ _ hV] using hS

/-- Divided `tsum` initial minor expansion for strictly increasing `a` and `x`. -/
theorem initialMinor_scaledSystem_div_tsum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    initialMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
        (vandermondeDet (leadingNodes a j (hji.trans hin)) *
          vandermondeDet (initialNodes x j i hji hin)) =
      ∑' μ : YoungDiagram,
        (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
          schurEval μ (leadingNodes a j (hji.trans hin)) *
          schurEval μ (initialNodes x j i hji hin) :=
  (initialMinor_scaledSystem_div_hasSum hf ha hx_mono j i hji hin hx).tsum_eq.symm

/-- Un-divided `HasSum` transpose initial minor expansion for a scaled analytic system. -/
theorem initialTransposeMinor_scaledSystem_hasSum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    (a x : Fin n → ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes a j i hji hin) *
            vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ (initialNodes a j i hji hin) *
              schurEval μ (leadingNodes x j (hji.trans hin))))
        (initialTransposeMinor (collocationMatrix (scaledSystem f a) x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (initialNodes a j i hji hin) *
            vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
              schurEval μ (initialNodes a j i hji hin) *
              schurEval μ (leadingNodes x j (hji.trans hin)))‖) := by
  rw [initialTransposeMinor_collocationMatrix]
  have hscaled : initialNodes (scaledSystem f a) j i hji hin =
      scaledSystem f (initialNodes a j i hji hin) := rfl
  rw [hscaled]
  refine det_collocationMatrix_scaledSystem_hasSum hf
    (initialNodes a j i hji hin) (leadingNodes x j (hji.trans hin)) fun m k ↦ ?_
  exact hx (initialRowEmb j i hji hin m) (initialColEmb j (hji.trans hin) k)

/-- Divided `HasSum` transpose initial minor expansion for strictly increasing `a` and `x`. -/
theorem initialTransposeMinor_scaledSystem_div_hasSum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
            schurEval μ (initialNodes a j i hji hin) *
            schurEval μ (leadingNodes x j (hji.trans hin)))
        (initialTransposeMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
          (vandermondeDet (initialNodes a j i hji hin) *
            vandermondeDet (leadingNodes x j (hji.trans hin)))) := by
  have hVa : vandermondeDet (initialNodes a j i hji hin) ≠ 0 :=
    (vandermondeDet_pos_of_strictMono
      (ha.comp (strictMono_initialRowEmb j i hji hin))).ne'
  have hVx : vandermondeDet (leadingNodes x j (hji.trans hin)) ≠ 0 :=
    (vandermondeDet_pos_of_strictMono
      (hx_mono.comp (strictMono_initialColEmb j (hji.trans hin)))).ne'
  have hV : vandermondeDet (initialNodes a j i hji hin) *
      vandermondeDet (leadingNodes x j (hji.trans hin)) ≠ 0 := mul_ne_zero hVa hVx
  have hS := (initialTransposeMinor_scaledSystem_hasSum hf a x j i hji hin hx).1
  rw [← hasSum_mul_left_iff hV]
  simpa only [mul_div_cancel₀ _ hV] using hS

/-- Divided `tsum` transpose initial minor expansion for strictly increasing `a` and `x`. -/
theorem initialTransposeMinor_scaledSystem_div_tsum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    initialTransposeMinor (collocationMatrix (scaledSystem f a) x) j i hji hin /
        (vandermondeDet (initialNodes a j i hji hin) *
          vandermondeDet (leadingNodes x j (hji.trans hin))) =
      ∑' μ : YoungDiagram,
        (derivPartitionProd f j μ / (partitionFactorialProd j μ : ℝ)) *
          schurEval μ (initialNodes a j i hji hin) *
          schurEval μ (leadingNodes x j (hji.trans hin)) :=
  (initialTransposeMinor_scaledSystem_div_hasSum hf ha hx_mono j i hji hin hx).tsum_eq.symm

/-- Total positivity criterion for scaled systems, general ball domain: if `f` has a Maclaurin
power series on `Metric.eball 0 r` with `iteratedDeriv k f 0 ≥ 0` for all `k` and
`0 < a_0 < … < a_{n-1}`, then `scaledSystem f a` is totally positive on
`{x : ℝ | 0 < x ∧ ∀ m : Fin n, a m * x ∈ Metric.eball 0 r}`. -/
theorem isTPSystemOn_scaledSystem {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    (hf_nn : ∀ k : ℕ, 0 ≤ iteratedDeriv k f 0) {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a) :
    IsTPSystemOn (scaledSystem f a) {y : ℝ | 0 < y ∧ ∀ m : Fin n, a m * y ∈ Metric.eball 0 r} := by
  intro x hx hmono k rows cols hrows hcols
  rw [collocationMatrix_submatrix_square]
  have hscaled : scaledSystem f a ∘ cols = scaledSystem f (a ∘ cols) := rfl
  rw [hscaled]
  have hsum := (det_collocationMatrix_scaledSystem_hasSum hf (a ∘ cols) (x ∘ rows)
    fun m l ↦ (hx (rows l)).2 (cols m)).1
  refine hsum.nonneg fun μ ↦ ?_
  have hVa : 0 ≤ vandermondeDet (a ∘ cols) :=
    (vandermondeDet_pos_of_strictMono (ha_mono.comp hcols)).le
  have hVx : 0 ≤ vandermondeDet (x ∘ rows) :=
    (vandermondeDet_pos_of_strictMono (hmono.comp hrows)).le
  have hF : 0 ≤ derivPartitionProd f k μ := derivPartitionProd_nonneg hf_nn k μ
  have hC : 0 ≤ (partitionFactorialProd k μ : ℝ) := (partitionFactorialProd_cast_pos k μ).le
  have hSa : 0 ≤ schurEval μ (a ∘ cols) :=
    schurEval_nonneg_of_nonneg μ fun m ↦ (ha_pos (cols m)).le
  have hSx : 0 ≤ schurEval μ (x ∘ rows) :=
    schurEval_nonneg_of_nonneg μ fun l ↦ (hx (rows l)).1.le
  exact mul_nonneg (mul_nonneg hVa hVx)
    (mul_nonneg (mul_nonneg (div_nonneg hF hC) hSa) hSx)

/-- Total positivity criterion on `(0, R / a_{n-1})` for finite positive radius `R : ℝ`. -/
theorem isTPSystemOn_Ioo_scaledSystem {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {R : ℝ}
    (hf : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R))
    (hf_nn : ∀ k : ℕ, 0 ≤ iteratedDeriv k f 0) {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a) :
    IsTPSystemOn (scaledSystem f a) (Set.Ioo 0 (R / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  have hR_pos : 0 < R := by
    by_contra hle
    have h0 : ENNReal.ofReal R = 0 := ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)
    exact hf.r_pos.ne' h0
  have hmain := isTPSystemOn_scaledSystem hf hf_nn ha_pos ha_mono
  refine hmain.mono fun y hy ↦ ⟨hy.1, fun m ↦ ?_⟩
  have ha_last_pos : 0 < a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := ha_pos _
  have hm_le : a m ≤ a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
    ha_mono.monotone (show m ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from Nat.le_pred_of_lt m.isLt)
  have hprod_lt : a m * y < R := by
    have h1 : a m * y ≤ a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * y :=
      mul_le_mul_of_nonneg_right hm_le hy.1.le
    have h2 : a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * y < R := by
      rw [mul_comm, ← lt_div_iff₀ ha_last_pos]
      exact hy.2
    exact h1.trans_lt h2
  have hprod_pos : 0 < a m * y := mul_pos (ha_pos m) hy.1
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos hprod_pos]
  exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hprod_lt

/-- Total positivity criterion on `(0, ∞)` when `f` has infinite radius of convergence (`r = ⊤`). -/
theorem isTPSystemOn_Ioi_scaledSystem {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hf : HasFPowerSeriesOnBall f p 0 ⊤)
    (hf_nn : ∀ k : ℕ, 0 ≤ iteratedDeriv k f 0) {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a) :
    IsTPSystemOn (scaledSystem f a) (Set.Ioi 0) :=
  (isTPSystemOn_scaledSystem hf hf_nn ha_pos ha_mono).mono fun _ hy ↦
    ⟨hy, fun _ ↦ by simp⟩

/-- Full-matrix Cauchy-type identity (`HasSum` form) for `scaledSystem f a` at strictly
increasing nodes `x`. -/
theorem det_collocationMatrix_scaledSystem_div_hasSum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          (derivPartitionProd f n μ / (partitionFactorialProd n μ : ℝ)) *
            schurEval μ a * schurEval μ x)
        ((collocationMatrix (scaledSystem f a) x).det / (vandermondeDet a * vandermondeDet x)) := by
  have hVa : vandermondeDet a ≠ 0 := (vandermondeDet_pos_of_strictMono ha).ne'
  have hVx : vandermondeDet x ≠ 0 := (vandermondeDet_pos_of_strictMono hx_mono).ne'
  have hV : vandermondeDet a * vandermondeDet x ≠ 0 := mul_ne_zero hVa hVx
  have hS := (det_collocationMatrix_scaledSystem_hasSum hf a x hx).1
  rw [← hasSum_mul_left_iff hV]
  simpa only [mul_div_cancel₀ _ hV] using hS

/-- Full-matrix Cauchy-type identity (`tsum` form). -/
theorem det_collocationMatrix_scaledSystem_div_tsum {n : ℕ} {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {a x : Fin n → ℝ} (ha : StrictMono a) (hx_mono : StrictMono x)
    (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 r) :
    (∑' μ : YoungDiagram,
        (derivPartitionProd f n μ / (partitionFactorialProd n μ : ℝ)) *
          schurEval μ a * schurEval μ x) =
      (collocationMatrix (scaledSystem f a) x).det / (vandermondeDet a * vandermondeDet x) :=
  (det_collocationMatrix_scaledSystem_div_hasSum hf ha hx_mono hx).tsum_eq

/-- Permutation invariance of the ratio `det M_{f, x} / (V(a) V(x))` under independent
permutations of `a` and `x`. -/
theorem det_collocationMatrix_scaledSystem_comp_perm {n : ℕ} (f : ℝ → ℝ) (a x : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    (collocationMatrix (scaledSystem f (a ∘ σ)) (x ∘ τ)).det /
        (vandermondeDet (a ∘ σ) * vandermondeDet (x ∘ τ)) =
      (collocationMatrix (scaledSystem f a) x).det / (vandermondeDet a * vandermondeDet x) := by
  have hM : collocationMatrix (scaledSystem f (a ∘ σ)) (x ∘ τ) =
      ((collocationMatrix (scaledSystem f a) x).submatrix τ τ).submatrix id (τ.symm * σ) := by
    ext i j
    simp [collocationMatrix_apply, scaledSystem_apply]
  rw [hM, Matrix.det_permute', Matrix.det_submatrix_equiv_self,
    vandermondeDet_isAlternatingFn.apply_comp, vandermondeDet_isAlternatingFn.apply_comp]
  simp only [map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_symm]
  by_cases hV : vandermondeDet a * vandermondeDet x = 0
  · rcases mul_eq_zero.mp hV with ha0 | hx0
    · simp only [ha0, mul_zero, zero_mul, div_zero]
    · simp only [hx0, mul_zero, div_zero]
  · have hσ_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hτ_ne : ((Equiv.Perm.sign τ : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    field_simp [hV, hσ_ne, hτ_ne]

/-- Exchange symmetry `(a ↔ x)` for `collocationMatrix (scaledSystem f a) x`. -/
theorem det_collocationMatrix_scaledSystem_swap {n : ℕ} (f : ℝ → ℝ) (a x : Fin n → ℝ) :
    (collocationMatrix (scaledSystem f x) a).det / (vandermondeDet x * vandermondeDet a) =
      (collocationMatrix (scaledSystem f a) x).det / (vandermondeDet a * vandermondeDet x) := by
  have hT : collocationMatrix (scaledSystem f x) a =
      (collocationMatrix (scaledSystem f a) x)ᵀ := by
    ext i j
    simp [collocationMatrix_apply, scaledSystem_apply, mul_comm]
  rw [hT, Matrix.det_transpose, mul_comm (vandermondeDet x)]

end MainCauchyTheorems

/-! ### 3. Classical Cauchy determinant and Section 4 examples -/

section CauchyDeterminants

private theorem vandermondeDet_succ {K : Type*} [CommRing K] {m : ℕ} (x : Fin (m + 1) → K) :
    vandermondeDet x =
      (∏ i : Fin m, (x i.succ - x 0)) * vandermondeDet (fun i : Fin m ↦ x i.succ) := by
  simp only [vandermondeDet_eq_prod]
  rw [Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun i hi ↦ i.pred (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp hi)))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
      (fun b _ ↦ ⟨b.succ, Finset.mem_Ioi.mpr (Fin.succ_pos b), by simp⟩) (fun _ _ ↦ by simp)
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij
      (fun j hj ↦ j.pred (Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le i.succ)
        (Finset.mem_Ioi.mp hj))))
      (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (by
        have hj' := Finset.mem_Ioi.mp hj
        simpa using hj')))
      (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
      (fun b hb ↦ ⟨b.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hb)),
        by simp⟩)
      (fun _ _ ↦ by simp)

private theorem prod_lt_succ {K : Type*} [CommRing K] {m : ℕ}
    (g : Fin (m + 1) → Fin (m + 1) → K) :
    (∏ i : Fin (m + 1), ∏ j : Fin (m + 1) with i < j, g i j) =
      (∏ j : Fin m, g 0 j.succ) *
        (∏ i : Fin m, ∏ j : Fin m with i < j, g i.succ j.succ) := by
  rw [Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun j hj ↦ j.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hj).2))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
      (fun b _ ↦ ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos b⟩, by simp⟩)
      (fun _ _ ↦ by simp)
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    refine Finset.prod_bij (fun j hj ↦ j.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hj).2))
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.succ_lt_succ_iff.mp (by simpa using (Finset.mem_filter.mp hj).2)⟩)
      (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
      (fun b hb ↦ ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hb).2⟩, by simp⟩)
      (fun _ _ ↦ by simp)

private theorem det_unit_lowerTriangular {K : Type*} [Field K] {m : ℕ} :
    (Matrix.of fun i j : Fin (m + 1) ↦ if i = j then (1 : K) else if j = 0 then -1 else 0).det =
      1 := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := hij
    simp [L, Fin.ne_of_lt hlt, Fin.ne_zero_of_lt hlt]
  change L.det = 1
  rw [Matrix.det_of_isLowerTriangular L hL_tri]
  simp [L]

private theorem det_unit_upperTriangular {K : Type*} [Field K] {m : ℕ} (u : Fin (m + 1) → K) :
    (Matrix.of fun i j : Fin (m + 1) ↦ if i = j then (1 : K) else if i = 0 then u j else 0).det =
      1 := by
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then u j else 0
  have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j < i := hij
    simp [U, (Fin.ne_of_lt hlt).symm, Fin.ne_zero_of_lt hlt]
  change U.det = 1
  rw [Matrix.det_of_isUpperTriangular hU_tri]
  simp [U]

private theorem det_lm_u_step {K : Type*} [Field K] {m : ℕ}
    (M L U : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hL : L.det = 1) (hU : U.det = 1)
    (h0 : ∀ j : Fin m, (L * M * U) 0 j.succ = 0) :
    M.det = (L * M * U) 0 0 * ((L * M * U).submatrix Fin.succ Fin.succ).det := by
  have hdet_eq : M.det = (L * M * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one]
  rw [hdet_eq, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rw [Finset.sum_eq_zero (fun j _ ↦ by simp [h0 j]), add_zero]

/-- Classical Cauchy determinant identity:
`\det ((x_i - y_j)⁻¹) = (∏_{i < j} (x_j - x_i) * (y_i - y_j)) / ∏_{i, j} (x_i - y_j)`
over any field `K`. -/
theorem det_cauchy_sub {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K)
    (hxy : ∀ i j : Fin n, x i - y j ≠ 0) :
    (Matrix.of fun i j : Fin n ↦ (x i - y j)⁻¹).det =
      (∏ i : Fin n, ∏ j : Fin n with i < j, (x j - x i) * (y i - y j)) /
        ∏ i : Fin n, ∏ j : Fin n, (x i - y j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j ↦ (x i - y j)⁻¹
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = 0 then -(x 0 - y 0) / (x 0 - y j) else 0
    have hLM (i j : Fin (m + 1)) :
        (L * M) i j = if i = 0 then (x 0 - y j)⁻¹
          else (x 0 - x i) / ((x i - y j) * (x 0 - y j)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Finset.sum_eq_zero (fun k _ ↦ by simp [L, Fin.ne_of_lt (Fin.succ_pos k)]), add_zero]
        simp [L, M]
      · obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero hi0
        subst hr
        have hsum : ∑ k : Fin m, L r.succ k.succ * M k.succ j = M r.succ j := by
          rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [L, hkr.symm, Fin.succ_ne_zero])
            (fun hk ↦ absurd (Finset.mem_univ r) hk)]
          simp [L]
        rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero r)]
        simp only [L, M, Matrix.of_apply, Fin.succ_ne_zero, ite_false, ite_true, neg_mul, one_mul]
        field_simp [hxy r.succ j, hxy 0 j]
        ring
    have hLMU_00 : (L * M * U) 0 0 = (x 0 - y 0)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_zero (fun j _ ↦ by simp [U, Fin.succ_ne_zero]), add_zero, hLM]
      simp [U]
    have hLMU_0s (j : Fin m) : (L * M * U) 0 j.succ = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hrest : ∑ k : Fin m, (L * M) 0 k.succ * U k.succ j.succ = (L * M) 0 j.succ := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, hkj, Fin.succ_ne_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [U]
      rw [hrest, hLM 0 0, hLM 0 j.succ]
      simp only [ite_true, U, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)]
      field_simp [hxy 0 0, hxy 0 j.succ]
      ring
    have hLMU_ss (i j : Fin m) :
        (L * M * U) i.succ j.succ =
          ((x 0 - x i.succ) / (x i.succ - y 0)) * (x i.succ - y j.succ)⁻¹ *
            ((y j.succ - y 0) / (x 0 - y j.succ)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hrest : ∑ k : Fin m, (L * M) i.succ k.succ * U k.succ j.succ =
          (L * M) i.succ j.succ := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, hkj, Fin.succ_ne_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [U]
      rw [hrest, hLM i.succ 0, hLM i.succ j.succ]
      simp only [Fin.succ_ne_zero, ite_false, U, Matrix.of_apply, ite_true]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)]
      have h00 : x 0 - y 0 ≠ 0 := hxy 0 0
      have hi0 : x i.succ - y 0 ≠ 0 := hxy i.succ 0
      have hij : x i.succ - y j.succ ≠ 0 := hxy i.succ j.succ
      have h0j : x 0 - y j.succ ≠ 0 := hxy 0 j.succ
      have hterm0 : (x 0 - x i.succ) / ((x i.succ - y 0) * (x 0 - y 0)) *
          (-(x 0 - y 0) / (x 0 - y j.succ)) =
          -((x 0 - x i.succ) / ((x i.succ - y 0) * (x 0 - y j.succ))) := by
        rw [div_mul_div_comm, ← neg_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hi0 h00) h0j)
          (mul_ne_zero hi0 h0j)]
        ring
      rw [hterm0, ← neg_div, div_add_div _ _ (mul_ne_zero hi0 h0j) (mul_ne_zero hij h0j)]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hi0 h0j) (mul_ne_zero hij h0j))]
      calc
        -(x 0 - x i.succ) * ((x i.succ - y j.succ) * (x 0 - y j.succ)) +
            (x i.succ - y 0) * (x 0 - y j.succ) * (x 0 - x i.succ) =
          (x 0 - x i.succ) * (y j.succ - y 0) * (x 0 - y j.succ) := by ring
        _ = (x 0 - x i.succ) * ((x i.succ - y 0) / (x i.succ - y 0)) *
            ((x i.succ - y j.succ)⁻¹ * (x i.succ - y j.succ)) *
            ((y j.succ - y 0) * ((x 0 - y j.succ) / (x 0 - y j.succ))) *
            (x 0 - y j.succ) := by
          rw [div_self hi0, inv_mul_cancel₀ hij, div_self h0j]; ring
        _ = (x 0 - x i.succ) / (x i.succ - y 0) * (x i.succ - y j.succ)⁻¹ *
            ((y j.succ - y 0) / (x 0 - y j.succ)) *
            ((x i.succ - y 0) * (x 0 - y j.succ) * ((x i.succ - y j.succ) * (x 0 - y j.succ))) := by
          ring
    have hstep := det_lm_u_step M L U det_unit_lowerTriangular (det_unit_upperTriangular _) hLMU_0s
    have hsub :
        (L * M * U).submatrix Fin.succ Fin.succ =
          Matrix.diagonal (fun i : Fin m ↦ (x 0 - x i.succ) / (x i.succ - y 0)) *
            (Matrix.of fun i j : Fin m ↦ (x i.succ - y j.succ)⁻¹) *
            Matrix.diagonal (fun j : Fin m ↦ (y j.succ - y 0) / (x 0 - y j.succ)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      rw [hLMU_ss i j, mul_assoc]
    rw [hstep, hLMU_00, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, ih (fun i ↦ x i.succ) (fun j ↦ y j.succ) fun i j ↦ hxy i.succ j.succ]
    have hden_split :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (x i - y j)) =
          (x 0 - y 0) * (∏ j : Fin m, (x 0 - y j.succ)) * (∏ i : Fin m, (x i.succ - y 0)) *
            (∏ i : Fin m, ∏ j : Fin m, (x i.succ - y j.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]; ring
    have hsign_prod :
        (∏ i : Fin m, (x 0 - x i.succ)) * (∏ j : Fin m, (y j.succ - y 0)) =
          ∏ j : Fin m, (x j.succ - x 0) * (y 0 - y j.succ) := by
      rw [Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin m, (x 0 - x i.succ)) = (-1 : K) ^ m * ∏ i : Fin m, (x i.succ - x 0) :=
        (Finset.prod_congr rfl fun i _ ↦ show x 0 - x i.succ = (-1 : K) * (x i.succ - x 0) by
          ring).trans (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin])
      have h2 : (∏ j : Fin m, (y j.succ - y 0)) = (-1 : K) ^ m * ∏ j : Fin m, (y 0 - y j.succ) :=
        (Finset.prod_congr rfl fun j _ ↦ show y j.succ - y 0 = (-1 : K) * (y 0 - y j.succ) by
          ring).trans (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin])
      rw [h1, h2]
      calc ((-1 : K) ^ m * ∏ i : Fin m, (x i.succ - x 0)) *
            ((-1 : K) ^ m * ∏ j : Fin m, (y 0 - y j.succ))
          = ((-1 : K) * (-1 : K)) ^ m *
            ((∏ i : Fin m, (x i.succ - x 0)) * (∏ j : Fin m, (y 0 - y j.succ))) := by
            rw [mul_pow]; ring
        _ = _ := by simp
    have hp1 : (∏ i : Fin m, ∏ j : Fin m, (x i.succ - y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy i.succ j.succ
    have hp2 : (∏ j : Fin m, (x 0 - y j.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hxy 0 j.succ
    have hp3 : (∏ i : Fin m, (x i.succ - y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hxy i.succ 0
    rw [prod_lt_succ, hden_split]
    simp only [Finset.prod_div_distrib]
    rw [← hsign_prod]
    field_simp [hxy 0 0, hp1, hp2, hp3]

/-- Classical Cauchy determinant in rational form:
`\det ((1 - a_j x_i)⁻¹) = V(a) V(x) / ∏_{i, j} (1 - a_j x_i)` over any field `K`, with no
nonvanishing assumptions on `a_j`. -/
theorem det_cauchy_one_sub {K : Type*} [Field K] {n : ℕ} (a x : Fin n → K)
    (hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0) :
    (Matrix.of fun i j : Fin n ↦ (1 - a j * x i)⁻¹).det =
      (vandermondeDet a * vandermondeDet x) /
        ∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j ↦ (1 - a j * x i)⁻¹
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j ↦
        if i = j then 1 else if i = 0 then -(1 - a 0 * x 0) / (1 - a j * x 0) else 0
    have hLM (i j : Fin (m + 1)) :
        (L * M) i j = if i = 0 then (1 - a j * x 0)⁻¹
          else a j * (x i - x 0) / ((1 - a j * x i) * (1 - a j * x 0)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Finset.sum_eq_zero (fun k _ ↦ by simp [L, Fin.ne_of_lt (Fin.succ_pos k)]), add_zero]
        simp [L, M]
      · obtain ⟨r, hr⟩ := Fin.eq_succ_of_ne_zero hi0
        subst hr
        have hsum : ∑ k : Fin m, L r.succ k.succ * M k.succ j = M r.succ j := by
          rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [L, hkr.symm, Fin.succ_ne_zero])
            (fun hk ↦ absurd (Finset.mem_univ r) hk)]
          simp [L]
        rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero r)]
        simp only [L, M, Matrix.of_apply, Fin.succ_ne_zero, ite_false, ite_true, neg_mul, one_mul]
        field_simp [hax r.succ j, hax 0 j]; ring
    have hLMU_00 : (L * M * U) 0 0 = (1 - a 0 * x 0)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ,
        Finset.sum_eq_zero (fun j _ ↦ by simp [U, Fin.succ_ne_zero]), add_zero, hLM]
      simp [U]
    have hLMU_0s (j : Fin m) : (L * M * U) 0 j.succ = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hrest : ∑ k : Fin m, (L * M) 0 k.succ * U k.succ j.succ = (L * M) 0 j.succ := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, hkj, Fin.succ_ne_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [U]
      rw [hrest, hLM 0 0, hLM 0 j.succ]
      simp only [ite_true, U, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)]
      field_simp [hax 0 0, hax 0 j.succ]; ring
    have hLMU_ss (i j : Fin m) :
        (L * M * U) i.succ j.succ =
          ((x i.succ - x 0) / (1 - a 0 * x i.succ)) * (1 - a j.succ * x i.succ)⁻¹ *
            ((a j.succ - a 0) / (1 - a j.succ * x 0)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hrest : ∑ k : Fin m, (L * M) i.succ k.succ * U k.succ j.succ =
          (L * M) i.succ j.succ := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, hkj, Fin.succ_ne_zero])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [U]
      rw [hrest, hLM i.succ 0, hLM i.succ j.succ]
      simp only [Fin.succ_ne_zero, ite_false, U, Matrix.of_apply, ite_true]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j)]
      have h00 : 1 - a 0 * x 0 ≠ 0 := hax 0 0
      have hi0 : 1 - a 0 * x i.succ ≠ 0 := hax i.succ 0
      have hij : 1 - a j.succ * x i.succ ≠ 0 := hax i.succ j.succ
      have h0j : 1 - a j.succ * x 0 ≠ 0 := hax 0 j.succ
      have hterm0 : a 0 * (x i.succ - x 0) / ((1 - a 0 * x i.succ) * (1 - a 0 * x 0)) *
          (-(1 - a 0 * x 0) / (1 - a j.succ * x 0)) =
          -(a 0 * (x i.succ - x 0) / ((1 - a 0 * x i.succ) * (1 - a j.succ * x 0))) := by
        rw [div_mul_div_comm, ← neg_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hi0 h00) h0j)
          (mul_ne_zero hi0 h0j)]
        ring
      rw [hterm0, ← neg_div, div_add_div _ _ (mul_ne_zero hi0 h0j) (mul_ne_zero hij h0j)]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hi0 h0j) (mul_ne_zero hij h0j))]
      calc
        -(a 0 * (x i.succ - x 0)) * ((1 - a j.succ * x i.succ) * (1 - a j.succ * x 0)) +
            (1 - a 0 * x i.succ) * (1 - a j.succ * x 0) * (a j.succ * (x i.succ - x 0)) =
          (x i.succ - x 0) * (a j.succ - a 0) * (1 - a j.succ * x 0) := by ring
        _ = ((x i.succ - x 0) * ((1 - a 0 * x i.succ) / (1 - a 0 * x i.succ))) *
            ((1 - a j.succ * x i.succ)⁻¹ * (1 - a j.succ * x i.succ)) *
            ((a j.succ - a 0) * ((1 - a j.succ * x 0) / (1 - a j.succ * x 0))) *
            (1 - a j.succ * x 0) := by
          rw [div_self hi0, inv_mul_cancel₀ hij, div_self h0j]; ring
        _ = (x i.succ - x 0) / (1 - a 0 * x i.succ) * (1 - a j.succ * x i.succ)⁻¹ *
            ((a j.succ - a 0) / (1 - a j.succ * x 0)) *
            ((1 - a 0 * x i.succ) * (1 - a j.succ * x 0) *
              ((1 - a j.succ * x i.succ) * (1 - a j.succ * x 0))) := by
          ring
    have hstep := det_lm_u_step M L U det_unit_lowerTriangular (det_unit_upperTriangular _) hLMU_0s
    have hsub :
        (L * M * U).submatrix Fin.succ Fin.succ =
          Matrix.diagonal (fun i : Fin m ↦ (x i.succ - x 0) / (1 - a 0 * x i.succ)) *
            (Matrix.of fun i j : Fin m ↦ (1 - a j.succ * x i.succ)⁻¹) *
            Matrix.diagonal (fun j : Fin m ↦ (a j.succ - a 0) / (1 - a j.succ * x 0)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
      rw [hLMU_ss i j, mul_assoc]
    rw [hstep, hLMU_00, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal, ih (fun j ↦ a j.succ) (fun i ↦ x i.succ) fun i j ↦ hax i.succ j.succ]
    have hden_split :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (1 - a j * x i)) =
          (1 - a 0 * x 0) * (∏ j : Fin m, (1 - a j.succ * x 0)) *
            (∏ i : Fin m, (1 - a 0 * x i.succ)) *
            (∏ i : Fin m, ∏ j : Fin m, (1 - a j.succ * x i.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]; ring
    have hp1 : (∏ i : Fin m, ∏ j : Fin m, (1 - a j.succ * x i.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hax i.succ j.succ
    have hp2 : (∏ j : Fin m, (1 - a j.succ * x 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hax 0 j.succ
    have hp3 : (∏ i : Fin m, (1 - a 0 * x i.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hax i.succ 0
    rw [vandermondeDet_succ a, vandermondeDet_succ x, hden_split]
    simp only [Finset.prod_div_distrib]
    field_simp [hax 0 0, hp1, hp2, hp3]

private theorem finset_Ioi_eq_filter {n : ℕ} (i : Fin n) :
    Finset.Ioi i = Finset.univ.filter (fun j : Fin n ↦ i < j) := by
  ext j; simp

/-- Determinant of the quadratic Cauchy matrix `((1 - a_j^2 x_i^2)⁻¹)`. -/
theorem det_cauchy_one_sub_sq {K : Type*} [Field K] {n : ℕ} (a x : Fin n → K)
    (hax : ∀ i j : Fin n, 1 - a j ^ 2 * x i ^ 2 ≠ 0) :
    (Matrix.of fun i j : Fin n ↦ (1 - a j ^ 2 * x i ^ 2)⁻¹).det =
      (vandermondeDet a * vandermondeDet x *
          ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
        ∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i)) := by
  have h0 := det_cauchy_one_sub (fun j ↦ a j ^ 2) (fun i ↦ x i ^ 2) hax
  have hVa2 : vandermondeDet (fun j ↦ a j ^ 2) =
      vandermondeDet a * ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) := by
    simp only [vandermondeDet_eq_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← finset_Ioi_eq_filter i, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hVx2 : vandermondeDet (fun i ↦ x i ^ 2) =
      vandermondeDet x * ∏ i : Fin n, ∏ j : Fin n with i < j, (x i + x j) := by
    simp only [vandermondeDet_eq_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← finset_Ioi_eq_filter i, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hden : (∏ i : Fin n, ∏ j : Fin n, (1 - a j ^ 2 * x i ^ 2)) =
      ∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i)) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  rw [h0, hVa2, hVx2, hden]; congr 1; simp_rw [Finset.prod_mul_distrib]; ring

private theorem sum_card_lt_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n ↦ i < j)).card) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.univ.filter (fun j : Fin (m + 1) ↦ (0 : Fin (m + 1)) < j)).card = m := by
      have hfil : Finset.univ.filter (fun j : Fin (m + 1) ↦ (0 : Fin (m + 1)) < j) =
          Finset.univ.erase 0 := by ext j; simp [Fin.pos_iff_ne_zero]
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
    have hrest :
        (∑ i : Fin m, (Finset.univ.filter (fun j : Fin (m + 1) ↦ i.succ < j)).card) =
          ∑ i : Fin m, (Finset.univ.filter (fun j : Fin m ↦ i < j)).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.card_bij (fun j hj ↦ j.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hj).2))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mp (by simpa using (Finset.mem_filter.mp hj).2)⟩)
        (fun _ _ _ _ h ↦ Fin.pred_inj.mp h)
        (fun b hb ↦ ⟨b.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hb).2⟩, by simp⟩)
    rw [h0, hrest, ih]
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self m)
    have ht_div : m * (m - 1) / 2 = t := by rw [ht, Nat.mul_div_right _ zero_lt_two]
    have h2eq : (m + 1) * (m + 1 - 1) = 2 * (m + t) := by
      rw [Nat.add_sub_cancel]
      calc (m + 1) * m = 2 * m + m * (m - 1) := by
            cases m with
            | zero => simp
            | succ k => simp only [Nat.add_sub_cancel]; ring
        _ = 2 * (m + t) := by rw [ht]; ring
    rw [ht_div, h2eq, Nat.mul_div_right _ zero_lt_two]

/-- Determinant of the alternating quadratic Cauchy matrix `((1 + a_j^2 x_i^2)⁻¹)`. -/
theorem det_cauchy_one_add_sq {K : Type*} [Field K] {n : ℕ} (a x : Fin n → K)
    (hax : ∀ i j : Fin n, 1 + a j ^ 2 * x i ^ 2 ≠ 0) :
    (Matrix.of fun i j : Fin n ↦ (1 + a j ^ 2 * x i ^ 2)⁻¹).det =
      ((-1 : K) ^ (n * (n - 1) / 2) * (vandermondeDet a * vandermondeDet x) *
          ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
        ∏ i : Fin n, ∏ j : Fin n, (1 + a j ^ 2 * x i ^ 2) := by
  have hax' : ∀ i j : Fin n, 1 - (-(a j ^ 2)) * x i ^ 2 ≠ 0 := fun i j ↦ by
    simpa only [neg_mul, sub_neg_eq_add] using hax i j
  have h0 := det_cauchy_one_sub (fun j ↦ -(a j ^ 2)) (fun i ↦ x i ^ 2) hax'
  have hVa2 : vandermondeDet (fun j ↦ -(a j ^ 2)) =
      (-1 : K) ^ (n * (n - 1) / 2) * vandermondeDet a *
        ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) := by
    simp only [vandermondeDet_eq_prod]
    have hsplit :
        (∏ i : Fin n, ∏ j : Fin n with i < j, (-(a j ^ 2) - -(a i ^ 2))) =
          (∏ i : Fin n, ∏ j : Fin n with i < j, (-1 : K)) *
            (∏ i : Fin n, ∏ j : Fin n with i < j, ((a j - a i) * (a i + a j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    have hsign : (∏ i : Fin n, ∏ j : Fin n with i < j, (-1 : K)) = (-1 : K) ^ (n * (n - 1) / 2) :=
      by simp_rw [Finset.prod_const]; rw [Finset.prod_pow_eq_pow_sum, sum_card_lt_fin]
    have hIoi_swap : (∏ i : Fin n, ∏ j > i, (-(a j ^ 2) - -(a i ^ 2))) =
        ∏ i : Fin n, ∏ j : Fin n with i < j, (-(a j ^ 2) - -(a i ^ 2)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [finset_Ioi_eq_filter]
    rw [hIoi_swap, hsplit, hsign, mul_assoc]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← finset_Ioi_eq_filter i, ← Finset.prod_mul_distrib]
  have hVx2 : vandermondeDet (fun i ↦ x i ^ 2) =
      vandermondeDet x * ∏ i : Fin n, ∏ j : Fin n with i < j, (x i + x j) := by
    simp only [vandermondeDet_eq_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← finset_Ioi_eq_filter i, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  have hden : (∏ i : Fin n, ∏ j : Fin n, (1 - (-(a j ^ 2)) * x i ^ 2)) =
      ∏ i : Fin n, ∏ j : Fin n, (1 + a j ^ 2 * x i ^ 2) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by ring
  have hnum : (Matrix.of fun i j : Fin n ↦ (1 - (-(a j ^ 2)) * x i ^ 2)⁻¹) =
      Matrix.of fun i j : Fin n ↦ (1 + a j ^ 2 * x i ^ 2)⁻¹ := by
    ext i j; simp only [Matrix.of_apply]; ring_nf
  rw [← hnum, h0, hVa2, hVx2, hden]; congr 1; simp_rw [Finset.prod_mul_distrib]; ring

/-! #### Example 1: Single-variable Maclaurin recovery -/

/-- Single-variable specialization (`n = 1, a = ![1], x = ![x₁]`): the full-matrix Cauchy-type
identity reduces to the Maclaurin series of `f`. -/
theorem maclaurin_recovery_of_scaledSystem {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {x₁ : ℝ} (hx₁ : x₁ ∈ Metric.eball 0 r) :
    let a : Fin 1 → ℝ := ![1]
    let x : Fin 1 → ℝ := ![x₁]
    (∀ μ : YoungDiagram, μ.colLen 0 ≤ 1 →
      (derivPartitionProd f 1 μ / (partitionFactorialProd 1 μ : ℝ)) *
          schurEval μ a * schurEval μ x =
        iteratedDeriv (μ.rowLen 0) f 0 / ((μ.rowLen 0).factorial : ℝ) * x₁ ^ (μ.rowLen 0)) ∧
      HasSum (fun μ : YoungDiagram ↦
        (derivPartitionProd f 1 μ / (partitionFactorialProd 1 μ : ℝ)) *
          schurEval μ a * schurEval μ x) (collocationMatrix (scaledSystem f a) x).det ∧
      (collocationMatrix (scaledSystem f a) x).det = f x₁ ∧
      HasSum (fun k : ℕ ↦ iteratedDeriv k f 0 / (k.factorial : ℝ) * x₁ ^ k) (f x₁) := by
  intro a x
  have hterm (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ 1) :
      (derivPartitionProd f 1 μ / (partitionFactorialProd 1 μ : ℝ)) *
          schurEval μ a * schurEval μ x =
        iteratedDeriv (μ.rowLen 0) f 0 / ((μ.rowLen 0).factorial : ℝ) * x₁ ^ (μ.rowLen 0) := by
    have ha_eq : a = fun _ : Fin 1 ↦ (1 : ℝ) := funext fun i ↦ by simp [Fin.eq_zero i, a]
    have hx_eq : x = fun _ : Fin 1 ↦ x₁ := funext fun i ↦ by simp [Fin.eq_zero i, x]
    rw [derivPartitionProd_one, partitionFactorialProd_one, ha_eq,
      schurEval_fin_one_of_colLen_le_one hμ, one_pow, mul_one, hx_eq,
      schurEval_fin_one_of_colLen_le_one hμ]
  have ha_mono : StrictMono a := fun i j hij ↦ absurd hij (by
    rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)
  have hx_mono : StrictMono x := fun i j hij ↦ absurd hij (by
    rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)
  have hball : ∀ m k : Fin 1, a m * x k ∈ Metric.eball 0 r := fun m k ↦ by
    have hm : m = 0 := Fin.eq_zero m
    have hk : k = 0 := Fin.eq_zero k
    subst hm; subst hk; simpa [a, x] using hx₁
  have hC := det_collocationMatrix_scaledSystem_div_hasSum hf ha_mono hx_mono hball
  rw [vandermondeDet_one, vandermondeDet_one, one_mul, div_one] at hC
  have hdet : (collocationMatrix (scaledSystem f a) x).det = f x₁ := by
    rw [Matrix.det_fin_one]; simp [collocationMatrix_apply, scaledSystem_apply, a, x]
  refine ⟨hterm, hC, hdet,
    by simpa only [sub_zero] using hasSum_taylorSeries_of_hasFPowerSeriesOnBall hf hx₁⟩

/-! #### Example 2: Classical Cauchy identity via `f(x) = (1 - x)⁻¹` -/

/-- `derivPartitionProd (fun x ↦ (1 - x)⁻¹) j μ = partitionFactorialProd j μ`. -/
theorem derivPartitionProd_inv_one_sub (j : ℕ) (μ : YoungDiagram) :
    derivPartitionProd (fun x : ℝ ↦ (1 - x)⁻¹) j μ = (partitionFactorialProd j μ : ℝ) := by
  have hps : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 - x)⁻¹)
      (formalMultilinearSeries_geometric ℝ ℝ) 0 1 := hasFPowerSeriesOnBall_inv_one_sub ℝ ℝ
  have hderiv (k : ℕ) : iteratedDeriv k (fun x : ℝ ↦ (1 - x)⁻¹) 0 = (k.factorial : ℝ) := by
    have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hps
    rw [formalMultilinearSeries_geometric_eq_ofScalars] at hp
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) hp
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact (div_eq_iff hfac).mp hcoeff.symm |>.trans (one_mul _)
  rw [derivPartitionProd_def, partitionFactorialProd_eq_prod_betaNumber, Nat.cast_prod]
  exact Finset.prod_congr rfl fun l _ ↦ hderiv _

/-- Classical Cauchy identity (`HasSum` form):
`∑_λ s_λ(a) s_λ(x) = ∏_{i, j} (1 - a_j x_i)⁻¹` when `a, x` are strictly increasing and
`a_m x_k ∈ Metric.eball 0 1`. -/
theorem cauchy_identity_hasSum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    HasSum (fun μ : YoungDiagram ↦ schurEval μ a * schurEval μ x)
      (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)⁻¹) := by
  have hps : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 - z)⁻¹)
      (formalMultilinearSeries_geometric ℝ ℝ) 0 1 := hasFPowerSeriesOnBall_inv_one_sub ℝ ℝ
  have hC := det_collocationMatrix_scaledSystem_div_hasSum hps ha hx_mono hx
  have hterm (μ : YoungDiagram) :
      (derivPartitionProd (fun z : ℝ ↦ (1 - z)⁻¹) n μ / (partitionFactorialProd n μ : ℝ)) *
          schurEval μ a * schurEval μ x =
        schurEval μ a * schurEval μ x := by
    rw [derivPartitionProd_inv_one_sub, div_self (partitionFactorialProd_cast_ne_zero n μ), one_mul]
  have hC' := hC.congr_fun fun μ ↦ (hterm μ).symm
  have hax : ∀ i j : Fin n, 1 - a j * x i ≠ 0 := by
    intro i j
    have hm := hx j i
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hm
    intro h0; have heq : a j * x i = 1 := by linarith
    rw [heq, abs_one] at hm; exact lt_irrefl 1 hm
  have hdet :
      (collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 - z)⁻¹) a) x).det /
          (vandermondeDet a * vandermondeDet x) =
        ∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)⁻¹ := by
    have hM : collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 - z)⁻¹) a) x =
        Matrix.of fun i j : Fin n ↦ (1 - a j * x i)⁻¹ := by
      ext i j; simp [collocationMatrix_apply, scaledSystem_apply]
    rw [hM, det_cauchy_one_sub a x hax]
    have hV : vandermondeDet a * vandermondeDet x ≠ 0 :=
      mul_ne_zero (vandermondeDet_pos_of_strictMono ha).ne'
        (vandermondeDet_pos_of_strictMono hx_mono).ne'
    rw [div_div, mul_comm (∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)), ← div_div,
      div_self hV, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_inv_distrib]
  rwa [hdet] at hC'

/-- Classical Cauchy identity (`tsum` form). -/
theorem cauchy_identity_tsum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    (∑' μ : YoungDiagram, schurEval μ a * schurEval μ x) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - a j * x i)⁻¹ :=
  (cauchy_identity_hasSum ha hx_mono hx).tsum_eq

/-- Total positivity of `((1 - a_i x)⁻¹)_{i=1}^n` on `(0, 1 / a_{n-1})` for
`0 < a_0 < … < a_{n-1}`. -/
theorem isTPSystemOn_Ioo_inv_one_sub_mul {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a) :
    IsTPSystemOn (fun i x ↦ (1 - a i * x)⁻¹)
      (Set.Ioo 0 (1 / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  have hps : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 - z)⁻¹)
      (formalMultilinearSeries_geometric ℝ ℝ) 0 (ENNReal.ofReal 1) := by
    simpa only [ENNReal.ofReal_one] using hasFPowerSeriesOnBall_inv_one_sub ℝ ℝ
  have hnn (k : ℕ) : 0 ≤ iteratedDeriv k (fun z : ℝ ↦ (1 - z)⁻¹) 0 := by
    have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hps
    rw [formalMultilinearSeries_geometric_eq_ofScalars] at hp
    have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) hp
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hval := (div_eq_iff hfac).mp hcoeff.symm |>.trans (one_mul _)
    rw [hval]; exact Nat.cast_nonneg _
  exact isTPSystemOn_Ioo_scaledSystem hn hps hnn ha_pos ha_mono

/-! #### Example 3: Even-partition Cauchy identities via `(1 - x^2)⁻¹` and `(1 + x^2)⁻¹` -/

/-- The subset `\Lambda^n_{even}` of Young diagrams with at most `n` rows such that
`λ_l + n - l` is even for every `1 ≤ l ≤ n` (in 0-based `Fin n`, `Even (μ.betaNumber n l.1)`). -/
def PartitionsEven (n : ℕ) : Set YoungDiagram :=
  {μ : YoungDiagram | μ.colLen 0 ≤ n ∧ ∀ l : Fin n, Even (μ.betaNumber n l.1)}

/-- Membership characterization for `PartitionsEven`. -/
@[simp, grind =]
theorem mem_partitionsEven_iff (n : ℕ) (μ : YoungDiagram) :
    μ ∈ PartitionsEven n ↔ μ.colLen 0 ≤ n ∧ ∀ l : Fin n, Even (μ.betaNumber n l.1) :=
  Iff.rfl

/-- Value of `(1 - x^2)⁻¹` at `0` equals `1`. -/
theorem inv_one_sub_sq_zero : ((1 - (0 : ℝ) ^ 2)⁻¹ : ℝ) = 1 := by norm_num

/-- Power series for `(1 - x^2)⁻¹` on `Metric.eball 0 1`. -/
theorem hasFPowerSeriesOnBall_inv_one_sub_sq :
    HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 - z ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Even k then (1 : ℝ) else 0) 0 1 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Even k then (1 : ℝ) else 0
  refine ⟨?_, zero_lt_one, ?_⟩
  · refine p.le_radius_of_bound 1 fun k ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
      Real.norm_eq_abs]
    split_ifs <;> simp
  · intro z hz
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hz
    have hz2 : |z ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
    have hgeom : HasSum (fun m : ℕ ↦ (z ^ 2) ^ m) (1 - z ^ 2)⁻¹ :=
      hasSum_geometric_of_abs_lt_one hz2
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by dsimp only at hab; omega
    have hsub : HasSum (fun k : ℕ ↦ if Even k then z ^ k else 0) (1 - z ^ 2)⁻¹ := by
      rw [← hinj.hasSum_iff (f := fun k : ℕ ↦ if Even k then z ^ k else 0)]
      · convert hgeom using 1; ext m
        simp only [Function.comp_apply, even_two, Even.mul_right, ite_true]; ring
      · intro k hk; rw [Set.mem_range, not_exists] at hk
        simp [show ¬ Even k from fun ⟨m, hm⟩ ↦ hk m (by omega)]
    rw [zero_add]; convert hsub using 1; ext k
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; split_ifs <;> simp

/-- Power series for `(1 + x^2)⁻¹` on `Metric.eball 0 1`. -/
theorem hasFPowerSeriesOnBall_inv_one_add_sq :
    HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 + z ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if Even k then (-1 : ℝ) ^ (k / 2) else 0) 0 1 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Even k then (-1 : ℝ) ^ (k / 2) else 0
  refine ⟨?_, zero_lt_one, ?_⟩
  · refine p.le_radius_of_bound 1 fun k ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
      Real.norm_eq_abs]
    split_ifs <;> simp
  · intro z hz
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hz
    have hz2 : |-(z ^ 2)| < 1 := by
      rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by decide)
    have hgeom : HasSum (fun m : ℕ ↦ (-(z ^ 2)) ^ m) (1 + z ^ 2)⁻¹ := by
      simpa only [sub_neg_eq_add] using hasSum_geometric_of_abs_lt_one hz2
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by dsimp only at hab; omega
    have hsub :
        HasSum (fun k : ℕ ↦ if Even k then (-1 : ℝ) ^ (k / 2) * z ^ k else 0) (1 + z ^ 2)⁻¹ := by
      rw [← hinj.hasSum_iff (f := fun k : ℕ ↦ if Even k then (-1 : ℝ) ^ (k / 2) * z ^ k else 0)]
      · convert hgeom using 1; ext m
        simp only [Function.comp_apply, even_two, Even.mul_right, ite_true,
          Nat.mul_div_right _ zero_lt_two]; ring
      · intro k hk; rw [Set.mem_range, not_exists] at hk
        simp [show ¬ Even k from fun ⟨m, hm⟩ ↦ hk m (by omega)]
    rw [zero_add]; convert hsub using 1; ext k
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; split_ifs <;> simp

/-- `k`-th derivative of `(1 - x^2)⁻¹` at `0`: `k!` if `k` is even, `0` if `k` is odd. -/
theorem iteratedDeriv_inv_one_sub_sq_zero (k : ℕ) :
    iteratedDeriv k (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) 0 =
      if Even k then (k.factorial : ℝ) else 0 := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hasFPowerSeriesOnBall_inv_one_sub_sq
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) hp
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac] at hcoeff; rw [← hcoeff]; split_ifs <;> ring

/-- `k`-th derivative of `(1 + x^2)⁻¹` at `0`: `(-1)^(k/2) * k!` if `k` is even, `0` otherwise. -/
theorem iteratedDeriv_inv_one_add_sq_zero (k : ℕ) :
    iteratedDeriv k (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) 0 =
      if Even k then (-1 : ℝ) ^ (k / 2) * (k.factorial : ℝ) else 0 := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hasFPowerSeriesOnBall_inv_one_add_sq
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q k fun _ ↦ (1 : ℝ)) hp
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hfac] at hcoeff; rw [← hcoeff]; split_ifs <;> ring

/-- `derivPartitionProd` for `(1 - x^2)⁻¹` equals `C_μ` when `μ ∈ PartitionsEven n`. -/
theorem derivPartitionProd_inv_one_sub_sq_of_mem {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ PartitionsEven n) :
    derivPartitionProd (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) n μ = (partitionFactorialProd n μ : ℝ) := by
  rw [derivPartitionProd_def, partitionFactorialProd_eq_prod_betaNumber, Nat.cast_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [iteratedDeriv_inv_one_sub_sq_zero, ite_eq_left_iff.mpr fun h ↦ absurd (hμ.2 l) h]

/-- `derivPartitionProd` for `(1 - x^2)⁻¹` vanishes when `μ.colLen 0 ≤ n` and
`μ ∉ PartitionsEven n`. -/
theorem derivPartitionProd_inv_one_sub_sq_of_notMem {n : ℕ} {μ : YoungDiagram}
    (hcol : μ.colLen 0 ≤ n) (hμ : μ ∉ PartitionsEven n) :
    derivPartitionProd (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) n μ = 0 := by
  have hev : ¬ ∀ l : Fin n, Even (μ.betaNumber n l.1) := fun h ↦ hμ ⟨hcol, h⟩
  push Not at hev; obtain ⟨l, hl⟩ := hev; rw [derivPartitionProd_def]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  rw [iteratedDeriv_inv_one_sub_sq_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hl)]

/-- Cauchy-type identity for `f(x) = (1 - x^2)⁻¹` over `PartitionsEven n` (`HasSum` form):
`∑_{λ ∈ Λ^n_{even}} s_λ(a) s_λ(x) =`
`(∏_{i < j} (a_i + a_j)(x_i + x_j)) / ∏_{i, j} (1 - a_j x_i)(1 + a_j x_i)`. -/
theorem cauchy_even_sub_hasSum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    HasSum
        (fun μ : PartitionsEven n ↦ schurEval μ.1 a * schurEval μ.1 x)
        ((∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
          ∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i))) := by
  have hps := hasFPowerSeriesOnBall_inv_one_sub_sq
  have hC := det_collocationMatrix_scaledSystem_div_hasSum hps ha hx_mono hx
  have hax : ∀ i j : Fin n, 1 - a j ^ 2 * x i ^ 2 ≠ 0 := by
    intro i j; have hm := hx j i
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one] at hm
    have hsq : a j ^ 2 * x i ^ 2 < 1 := by
      have h0 : 0 ≤ |a j * x i| := abs_nonneg _
      have h1 : |a j * x i| ^ 2 < 1 := by nlinarith
      calc a j ^ 2 * x i ^ 2 = (a j * x i) ^ 2 := by ring
        _ = |a j * x i| ^ 2 := (sq_abs _).symm
        _ < 1 := h1
    linarith
  have hdet :
      (collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) a) x).det /
          (vandermondeDet a * vandermondeDet x) =
        (∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
          ∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i)) := by
    have hM : collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) a) x =
        Matrix.of fun i j : Fin n ↦ (1 - a j ^ 2 * x i ^ 2)⁻¹ := by
      ext i j; simp [collocationMatrix_apply, scaledSystem_apply]; ring
    rw [hM, det_cauchy_one_sub_sq a x hax]
    have hV : vandermondeDet a * vandermondeDet x ≠ 0 :=
      mul_ne_zero (vandermondeDet_pos_of_strictMono ha).ne'
        (vandermondeDet_pos_of_strictMono hx_mono).ne'
    rw [div_div, mul_comm (∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i))),
      ← div_div, mul_div_cancel_left₀ _ hV]
  rw [hdet] at hC
  let fY : YoungDiagram → ℝ := fun μ ↦
    (derivPartitionProd (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) n μ / (partitionFactorialProd n μ : ℝ)) *
      schurEval μ a * schurEval μ x
  have hsupp : ∀ μ ∉ Set.range (Subtype.val : PartitionsEven n → YoungDiagram), fY μ = 0 := by
    intro μ hμ
    by_cases hcol : μ.colLen 0 ≤ n
    · have hnot : μ ∉ PartitionsEven n := fun hm ↦ hμ ⟨⟨μ, hm⟩, rfl⟩
      simp only [fY, derivPartitionProd_inv_one_sub_sq_of_notMem hcol hnot, zero_div, zero_mul]
    · simp only [fY, schurEval_eq_zero_of_lt_colLen (not_le.mp hcol) a, mul_zero, zero_mul]
  have hsub := (Subtype.val_injective.hasSum_iff hsupp).mpr hC
  refine hsub.congr_fun fun μ ↦ ?_
  dsimp only [Function.comp_apply, fY]
  rw [derivPartitionProd_inv_one_sub_sq_of_mem μ.2,
    div_self (partitionFactorialProd_cast_ne_zero n μ.1), one_mul]

/-- Cauchy-type identity for `f(x) = (1 - x^2)⁻¹` over `PartitionsEven n` (`tsum` form). -/
theorem cauchy_even_sub_tsum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    (∑' μ : PartitionsEven n, schurEval μ.1 a * schurEval μ.1 x) =
      (∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
        ∏ i : Fin n, ∏ j : Fin n, ((1 - a j * x i) * (1 + a j * x i)) :=
  (cauchy_even_sub_hasSum ha hx_mono hx).tsum_eq

/-- Total positivity of `((1 - a_i^2 x^2)⁻¹)_{i=1}^n` on `(0, 1 / a_{n-1})` for
`0 < a_0 < … < a_{n-1}`. -/
theorem isTPSystemOn_Ioo_inv_one_sub_sq_mul {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha_pos : ∀ m : Fin n, 0 < a m) (ha_mono : StrictMono a) :
    IsTPSystemOn (fun i x ↦ (1 - (a i) ^ 2 * x ^ 2)⁻¹)
      (Set.Ioo 0 (1 / a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  have hps : HasFPowerSeriesOnBall (fun z : ℝ ↦ (1 - z ^ 2)⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ if Even k then (1 : ℝ) else 0)
      0 (ENNReal.ofReal 1) := by
    simpa only [ENNReal.ofReal_one] using hasFPowerSeriesOnBall_inv_one_sub_sq
  have hnn (k : ℕ) : 0 ≤ iteratedDeriv k (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) 0 := by
    rw [iteratedDeriv_inv_one_sub_sq_zero]
    split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
  have htp := isTPSystemOn_Ioo_scaledSystem hn hps hnn ha_pos ha_mono
  have hfn : scaledSystem (fun z : ℝ ↦ (1 - z ^ 2)⁻¹) a =
      fun i x ↦ (1 - a i ^ 2 * x ^ 2)⁻¹ := by
    ext i x; simp only [scaledSystem_apply]; ring
  rwa [hfn] at htp

/-- For `μ ∈ PartitionsEven n`, `2 * μ.card ≥ n * (n - 1)` and the sum of `μ.betaNumber n l / 2`
equals `n * (n - 1) / 2 + (2 * μ.card - n * (n - 1)) / 4`, with `4 ∣ (2 * μ.card - n * (n - 1))`. -/
theorem sum_betaNumber_div_two_of_mem_partitionsEven {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ PartitionsEven n) :
    n * (n - 1) ≤ 2 * μ.card ∧
      4 ∣ (2 * μ.card - n * (n - 1)) ∧
      (∑ l : Fin n, μ.betaNumber n l.1 / 2) =
        n * (n - 1) / 2 + (2 * μ.card - n * (n - 1)) / 4 := by
  have hstrict : StrictAnti (fun l : Fin n ↦ μ.betaNumber n l.1) := μ.strictAnti_betaNumber n
  have hstep : ∀ k : ℕ, (hk : k < n) → 2 * k ≤ μ.betaNumber n (n - 1 - k) := by
    intro k hk; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      let a' : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      let b' : Fin n := ⟨n - 1 - k, by omega⟩
      have hlt : a' < b' := by rw [Fin.lt_def]; dsimp only [a', b']; omega
      have hbeta_lt : μ.betaNumber n b'.1 < μ.betaNumber n a'.1 := hstrict hlt
      dsimp only [a', b'] at hbeta_lt
      rcases hμ.2 b' with ⟨m1, hm1⟩; rcases hμ.2 a' with ⟨m2, hm2⟩
      dsimp only [a', b'] at hm1 hm2
      have hih := ih hk'; omega
  have hsum_beta :
      (∑ l : Fin n, μ.betaNumber n l.1) = μ.card + n * (n - 1) / 2 := by
    have hcard : μ.card = ∑ l : Fin n, μ.rowLen l.1 := by
      rw [_root_.YoungDiagram.card_eq_sum_range_rowLen μ hμ.1, ← Fin.sum_univ_eq_sum_range]
    have hsum_tri : (∑ l : Fin n, (n - 1 - l.1)) = n * (n - 1) / 2 := by
      have h1 : (∑ l : Fin n, (n - 1 - l.1)) = ∑ l : Fin n, l.1 :=
        Fintype.sum_equiv Fin.revPerm (fun l ↦ n - 1 - l.1) (fun l ↦ l.1) fun l ↦ by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [h1, Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ i), Finset.sum_range_id]
    have hsplit : (∑ l : Fin n, μ.betaNumber n l.1) =
        (∑ l : Fin n, μ.rowLen l.1) + ∑ l : Fin n, (n - 1 - l.1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [YoungDiagram.betaNumber_def]
    rw [hsplit, hcard, hsum_tri]
  have hsum_lb : n * (n - 1) ≤ ∑ l : Fin n, μ.betaNumber n l.1 := by
    have hrev : (∑ l : Fin n, μ.betaNumber n l.1) =
        ∑ k : Fin n, μ.betaNumber n (n - 1 - k.1) :=
      Fintype.sum_equiv Fin.revPerm (fun l ↦ μ.betaNumber n l.1)
        (fun k ↦ μ.betaNumber n (n - 1 - k.1)) fun k ↦ by
          simp only [Fin.revPerm_apply, Fin.val_rev]
          congr 1
          omega
    have h2sum : (∑ k : Fin n, 2 * k.1) ≤ ∑ k : Fin n, μ.betaNumber n (n - 1 - k.1) :=
      Finset.sum_le_sum fun k _ ↦ hstep k.1 k.isLt
    have h2id : (∑ k : Fin n, 2 * k.1) = n * (n - 1) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ i), Finset.sum_range_id]
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self n); omega
    rw [hrev]; omega
  have hsum_half : 2 * (∑ l : Fin n, μ.betaNumber n l.1 / 2) = μ.card + n * (n - 1) / 2 := by
    rw [Finset.mul_sum, ← hsum_beta]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases hμ.2 l with ⟨m, hm⟩; omega
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
  have ht_eq : n * (n - 1) / 2 = t := by rw [ht, Nat.mul_div_right _ zero_lt_two]
  have hle : 2 * t ≤ 2 * μ.card := by
    have h1 : 2 * t ≤ μ.card + t := by rw [← ht, ← ht_eq, ← hsum_beta]; exact hsum_lb
    omega
  exact ⟨by rw [ht]; exact hle, ⟨∑ l : Fin n, μ.betaNumber n l.1 / 2 - t, by omega⟩, by omega⟩

/-- `derivPartitionProd` for `(1 + x^2)⁻¹` when `μ ∈ PartitionsEven n`. -/
theorem derivPartitionProd_inv_one_add_sq_of_mem {n : ℕ} {μ : YoungDiagram}
    (hμ : μ ∈ PartitionsEven n) :
    derivPartitionProd (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) n μ =
      (-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ ((2 * μ.card - n * (n - 1)) / 4) *
        (partitionFactorialProd n μ : ℝ) := by
  rw [derivPartitionProd_def]
  have hprod_eq :
      (∏ l : Fin n, iteratedDeriv (μ.betaNumber n l.1) (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) 0) =
        (∏ l : Fin n, (-1 : ℝ) ^ (μ.betaNumber n l.1 / 2)) *
          (partitionFactorialProd n μ : ℝ) := by
    rw [partitionFactorialProd_eq_prod_betaNumber, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_inv_one_add_sq_zero, ite_eq_left_iff.mpr fun h ↦ absurd (hμ.2 l) h]
  rw [hprod_eq, Finset.prod_pow_eq_pow_sum,
    (sum_betaNumber_div_two_of_mem_partitionsEven hμ).2.2, pow_add]

/-- `derivPartitionProd` for `(1 + x^2)⁻¹` vanishes when `μ.colLen 0 ≤ n` and
`μ ∉ PartitionsEven n`. -/
theorem derivPartitionProd_inv_one_add_sq_of_notMem {n : ℕ} {μ : YoungDiagram}
    (hcol : μ.colLen 0 ≤ n) (hμ : μ ∉ PartitionsEven n) :
    derivPartitionProd (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) n μ = 0 := by
  have hev : ¬ ∀ l : Fin n, Even (μ.betaNumber n l.1) := fun h ↦ hμ ⟨hcol, h⟩
  push Not at hev; obtain ⟨l, hl⟩ := hev; rw [derivPartitionProd_def]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  rw [iteratedDeriv_inv_one_add_sq_zero,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hl)]

/-- Cauchy-type identity for `f(x) = (1 + x^2)⁻¹` over `PartitionsEven n` (`HasSum` form):
`∑_{λ ∈ Λ^n_{even}} (-1)^((2|λ| - n(n-1))/4) s_λ(a) s_λ(x) =`
`(∏_{i < j} (a_i + a_j)(x_i + x_j)) / ∏_{i, j} (1 + a_i^2 x_j^2)`. -/
theorem cauchy_even_add_hasSum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    HasSum
        (fun μ : PartitionsEven n ↦
          (-1 : ℝ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
            (schurEval μ.1 a * schurEval μ.1 x))
        ((∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
          ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)) := by
  have hps := hasFPowerSeriesOnBall_inv_one_add_sq
  have hC := det_collocationMatrix_scaledSystem_div_hasSum hps ha hx_mono hx
  have hax : ∀ i j : Fin n, 1 + a j ^ 2 * x i ^ 2 ≠ 0 := fun i j ↦ by positivity
  have hdet :
      (collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) a) x).det /
          (vandermondeDet a * vandermondeDet x) =
        (-1 : ℝ) ^ (n * (n - 1) / 2) *
          ((∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
            ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)) := by
    have hM : collocationMatrix (scaledSystem (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) a) x =
        Matrix.of fun i j : Fin n ↦ (1 + a j ^ 2 * x i ^ 2)⁻¹ := by
      ext i j; simp [collocationMatrix_apply, scaledSystem_apply]; ring
    rw [hM, det_cauchy_one_add_sq a x hax]
    have hV : vandermondeDet a * vandermondeDet x ≠ 0 :=
      mul_ne_zero (vandermondeDet_pos_of_strictMono ha).ne'
        (vandermondeDet_pos_of_strictMono hx_mono).ne'
    have hden_swap : (∏ i : Fin n, ∏ j : Fin n, (1 + a j ^ 2 * x i ^ 2)) =
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2) := Finset.prod_comm
    rw [hden_swap]
    have hnum :
        ((-1 : ℝ) ^ (n * (n - 1) / 2) * (vandermondeDet a * vandermondeDet x) *
            ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) =
          (vandermondeDet a * vandermondeDet x) *
            ((-1 : ℝ) ^ (n * (n - 1) / 2) *
              ∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) := by ring
    rw [hnum, div_div, mul_comm (∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2)), ← div_div,
      mul_div_cancel_left₀ _ hV, mul_div_assoc']
  rw [hdet] at hC
  let fY : YoungDiagram → ℝ := fun μ ↦
    (derivPartitionProd (fun z : ℝ ↦ (1 + z ^ 2)⁻¹) n μ / (partitionFactorialProd n μ : ℝ)) *
      schurEval μ a * schurEval μ x
  have hsupp : ∀ μ ∉ Set.range (Subtype.val : PartitionsEven n → YoungDiagram), fY μ = 0 := by
    intro μ hμ
    by_cases hcol : μ.colLen 0 ≤ n
    · have hnot : μ ∉ PartitionsEven n := fun hm ↦ hμ ⟨⟨μ, hm⟩, rfl⟩
      simp only [fY, derivPartitionProd_inv_one_add_sq_of_notMem hcol hnot, zero_div, zero_mul]
    · simp only [fY, schurEval_eq_zero_of_lt_colLen (not_le.mp hcol) a, mul_zero, zero_mul]
  have hsub := (Subtype.val_injective.hasSum_iff hsupp).mpr hC
  have hsign2 : (-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfactor := hsub.mul_left ((-1 : ℝ) ^ (n * (n - 1) / 2))
  rw [← mul_assoc, hsign2, one_mul] at hfactor
  refine hfactor.congr_fun fun μ ↦ ?_
  dsimp only [Function.comp_apply, fY]
  rw [derivPartitionProd_inv_one_add_sq_of_mem μ.2]
  have hfac : (partitionFactorialProd n μ.1 : ℝ) ≠ 0 :=
    partitionFactorialProd_cast_ne_zero n μ.1
  calc
    (-1 : ℝ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) * (schurEval μ.1 a * schurEval μ.1 x) =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2)) *
        (-1 : ℝ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) * (schurEval μ.1 a * schurEval μ.1 x) := by
        rw [hsign2, one_mul]
    _ = (-1 : ℝ) ^ (n * (n - 1) / 2) *
        ((-1 : ℝ) ^ (n * (n - 1) / 2) *
          (-1 : ℝ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          (partitionFactorialProd n μ.1 : ℝ) / (partitionFactorialProd n μ.1 : ℝ) *
          schurEval μ.1 a * schurEval μ.1 x) := by
        field_simp [hfac]

/-- Cauchy-type identity for `f(x) = (1 + x^2)⁻¹` over `PartitionsEven n` (`tsum` form). -/
theorem cauchy_even_add_tsum {n : ℕ} {a x : Fin n → ℝ} (ha : StrictMono a)
    (hx_mono : StrictMono x) (hx : ∀ m k : Fin n, a m * x k ∈ Metric.eball 0 1) :
    (∑' μ : PartitionsEven n,
        (-1 : ℝ) ^ ((2 * μ.1.card - n * (n - 1)) / 4) *
          (schurEval μ.1 a * schurEval μ.1 x)) =
      (∏ i : Fin n, ∏ j : Fin n with i < j, (a i + a j) * (x i + x j)) /
        ∏ i : Fin n, ∏ j : Fin n, (1 + a i ^ 2 * x j ^ 2) :=
  (cauchy_even_add_hasSum ha hx_mono hx).tsum_eq

end CauchyDeterminants

end Papers.arxiv_2601_19998
