module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konrad Aguilar, Karina Behera, Katrine von Bornemann Hjelmborg, Tron Omland, Gregory Wickham,
Nicole Wu, Adam M. Yassine, "The Bures metric and the quantum metric on the density space of a
C*-algebra: the non-unital case", arXiv:2604.02117 (v2), https://arxiv.org/abs/2604.02117.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2604_02117.BuresMetric
public import Papers.arxiv_2604_02117.ConcreteBuresExamples
public import Papers.arxiv_2604_02117.QuantizedIntervalCondExp

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Quantized Interval: Amplified Conditional Expectations, Non-Uniformity, and Non-Compactness

Formalizes the remainder of Section 4.1 of `arXiv:2604.02117v2`
(`main2.tex`, lines 1202–1399):

1. Entrywise compatibility of the amplified conditional expectations `quantizedCondExp N (m + 1)`
   with `quantizedScalarCondExp (m + 1)` and the Lipschitz seminorm inequality
   $L_\beta(f_{j,k}) \le L_\beta^N(f)$ (Proposition `\label{p:amplified-cond-exp}`), together with
   the `n = 0, N ≥ 2` counterexample to the unshifted entrywise formula.
2. The matrix-valued Dirac density sequence $a_{m+1}^N = 2^{m+1} \chi_m I_N$ and its density
   functional identity $\varphi_{a_{m+1}^N}^{\omega^N}(f) = \frac{1}{N}\mathrm{Tr}(f(m))$
   (Lemma `\label{l:dirac}`).
3. Quantum metric bound $d_{L_\beta^N}^{\omega^N}(a_{m+1}^N, a_{n+1}^N) \le 2\max\{\beta(m+1),
   \beta(n+1)\}$ and Cauchyness of $(a_n^N)$ (Lemma `\label{l:qm-calc}`).
4. Non-uniform equivalence of $d_{L_\beta^N}^{\omega^N}$ with both the Bures metric $d_B^{\omega^N}$
   (Theorem `\label{t:non-uniform}`) and the $C^*$-norm metric (Theorem at line 1338).
5. Pointwise convergence from quantum metric convergence (Proposition `\label{p:qm-pointwise}`) and
   non-compactness of $(D_{\omega^N}(C_0(\mathbb{N}, M_N(\mathbb{C}))), d_{L_\beta^N}^{\omega^N})$
   (Theorem `\label{t:non-compact}`), along with their scalar ($N = 1$) counterparts.

Indexing: the source paper writes $\mathbb{N} = \{1, 2, \dots\}$ and
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$. In Lean, `ℕ = {0, 1, 2, ...}`, so paper point `m + 1`
corresponds to `m : ℕ` with dyadic weight `2⁻¹ ^ (m + 1)`.

## Main declarations

* `quantizedMatrixEntry_quantizedCondExp_succ`, `quantizedMatrixEntry_quantizedCondExp_zero_one`,
  `not_quantizedCondExp_zero_entry_eq_of_two_le`, `quantizedScalarAmbientLipSeminorm_entry_le`,
  `quantizedScalarLipSeminorm_inr_entry_le`: Proposition `\label{p:amplified-cond-exp}` and its
  `n = 0, N ≥ 2` counterexample.
* `quantizedDiracSeq`, `norm_quantizedDiracSeq`, `quantizedDiracSeq_mem_densitySpace`,
  `densityFunctional_quantizedDiracSeq_apply`, `densityFunctional_dyadicBasisSeq_apply`:
  sequence $(a_n^N)$ and Lemma `\label{l:dirac}`.
* `quantumDensityDist_quantizedDiracSeq_le`, `cauchySeq_quantizedDiracSeq`:
  Lemma `\label{l:qm-calc}`.
* `buresDist_quantizedDiracSeq_eq_one`, `not_uniformContinuous_id_quantumDensity_to_bures`,
  `quantumDensityUniformSpace_ne_buresUniformSpace`: Theorem `\label{t:non-uniform}`.
* `not_cauchySeq_cstarNorm_quantizedDiracSeq`,
  `not_uniformContinuous_id_quantumDensity_to_cstarNorm`,
  `quantumDensityUniformSpace_ne_cstarNormUniformSpace`: C*-norm non-uniform-equivalence theorem.
* `tendsto_apply_of_tendsto_quantumDensityDist`: Proposition `\label{p:qm-pointwise}`.
* `not_compactSpace_quantized_quantumDensityMetricSpace`: Theorem `\label{t:non-compact}`.

## Source correspondence

Cites `main2.tex` (`arXiv:2604.02117v2`):
* Proposition `\label{p:amplified-cond-exp}` (`main2.tex` lines 1202–1244):
  `quantizedMatrixEntry_quantizedCondExp_succ`, `quantizedScalarAmbientLipSeminorm_entry_le`,
  `quantizedScalarLipSeminorm_inr_entry_le`.
* Lemma `\label{l:dirac}` (`main2.tex` lines 1254–1274):
  `quantizedDiracSeq`, `quantizedDiracSeq_mem_densitySpace`,
  `densityFunctional_quantizedDiracSeq_apply`, `densityFunctional_dyadicBasisSeq_apply`.
* Lemma `\label{l:qm-calc}` (`main2.tex` lines 1276–1327):
  `quantumDensityDist_quantizedDiracSeq_le`, `cauchySeq_quantizedDiracSeq`.
* Theorem `\label{t:non-uniform}` (`main2.tex` lines 1329–1335):
  `not_uniformContinuous_id_quantumDensity_to_bures`,
  `quantumDensityUniformSpace_ne_buresUniformSpace`.
* Theorem (`main2.tex` lines 1338–1343):
  `not_uniformContinuous_id_quantumDensity_to_cstarNorm`,
  `quantumDensityUniformSpace_ne_cstarNormUniformSpace`.
* Proposition `\label{p:qm-pointwise}` (`main2.tex` lines 1348–1390):
  `tendsto_normMatrixTrace_mul_of_isSelfAdjoint_of_tendsto_quantumDensityDist`,
  `tendsto_apply_of_tendsto_quantumDensityDist`.
* Theorem `\label{t:non-compact}` (`main2.tex` lines 1393–1398):
  `not_compactSpace_quantized_quantumDensityMetricSpace`.

## Formalization Notes

In `arXiv:2604.02117v2`, Proposition `\label{p:amplified-cond-exp}` (`main2.tex` lines 1202–1206)
states $E_n^N(f) = (E_n(f_{j,k}))_{j,k}$ for all $n \in \mathbb{N}_0$; at $n = 0$ and $N \ge 2$,
$E_0^N(f) = \omega^N(f) I_N$ is scalar-valued whereas $(E_0(f_{j,k}))_{j,k}$ need not be
(`not_quantizedCondExp_zero_entry_eq_of_two_le`). The entrywise formula holds for all $n \ge 1$
(`quantizedMatrixEntry_quantizedCondExp_succ`, and for $n = 0$ when $N = 1$), and the seminorm
inequality $L_\beta(f_{j,k}) \le L_\beta^N(f)$ holds for all $n \ge 0$
(`quantizedScalarAmbientLipSeminorm_entry_le`) because $E_0 = E_1$ and $\beta(0) = \beta(1)$.
-/

public section

open CStarAlgebra Filter Set Topology
open scoped BoundedContinuousFunction ComplexOrder ComplexStarModule CStarAlgebra ENNReal
  Matrix NNReal OnePoint ZeroAtInfty

namespace Papers.arxiv_2604_02117

open scoped PointwiseOrder

private lemma dyadic_complex_ofReal (m : ℕ) :
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) = (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_dyadic_complex (m : ℕ) :
    ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)‖ = (2 : ℝ)⁻¹ ^ (m + 1) := by
  rw [dyadic_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma half_pow_mul_two_pow (m : ℕ) :
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) = 1 := by
  rw [dyadic_complex_ofReal, ← Complex.ofReal_mul, ← mul_pow]
  norm_num

/-! ### Proposition `\label{p:amplified-cond-exp}`: Entrywise Conditional Expectations and Seminorm
Bound -/

section AmplifiedCondExp

private noncomputable def matrixEntryCLM (N : ℕ) (j k : Fin N) :
    CStarMatrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M j k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm (M := M) (i := j) (j := k)

private lemma matrixEntry_tailSum (N : ℕ) (m : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (j k : Fin N) :
    (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) • f ((m + i : ℕ) : OnePoint ℕ)) j k =
      ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) * f ((m + i : ℕ) : OnePoint ℕ) j k := by
  have hsumm : Summable (fun i : ℕ ↦
      ((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) • f ((m + i : ℕ) : OnePoint ℕ)) := by
    refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖f‖) fun i ↦ ?_
    rw [norm_smul, norm_dyadic_complex]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)
  change matrixEntryCLM N j k (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) •
    f ((m + i : ℕ) : OnePoint ℕ)) = _
  rw [(matrixEntryCLM N j k).map_tsum hsumm]
  refine tsum_congr fun i ↦ ?_
  change (((2 : ℝ)⁻¹ ^ (i + 1) : ℂ) • f ((m + i : ℕ) : OnePoint ℕ)) j k = _
  simp [smul_eq_mul]

/-- Entrywise action of `quantizedCondExp N (m + 1)` (`n ≥ 1`): `(E_{m+1}^N(f))_{j,k} =
E_{m+1}(f_{j,k})`. -/
theorem quantizedMatrixEntry_quantizedCondExp_succ (N : ℕ) [NeZero N] (m : ℕ)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (j k : Fin N) :
    quantizedMatrixEntry N j k (quantizedCondExp N (m + 1) f) =
      quantizedScalarCondExp (m + 1) (quantizedMatrixEntry N j k f) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    rw [quantizedMatrixEntry_apply, quantizedCondExp_succ_apply_infty,
      quantizedScalarCondExp_succ_apply_infty]
    simp_rw [quantizedMatrixEntry_apply]
    exact matrixEntry_tailSum N m f j k
  | coe r =>
    by_cases hrm : r < m
    · rw [quantizedMatrixEntry_apply, quantizedCondExp_succ_apply_lt N m f hrm,
        quantizedScalarCondExp_succ_apply_lt m _ hrm, quantizedMatrixEntry_apply]
    · have hmr : m ≤ r := not_lt.mp hrm
      rw [quantizedMatrixEntry_apply, quantizedCondExp_succ_apply_ge N m f hmr,
        quantizedScalarCondExp_succ_apply_ge m _ hmr]
      simp_rw [quantizedMatrixEntry_apply]
      exact matrixEntry_tailSum N m f j k

/-- At `N = 1`, `quantizedCondExp 1 0` also commutes with entry extraction. -/
theorem quantizedMatrixEntry_quantizedCondExp_zero_one
    (f : C(OnePoint ℕ, CStarMatrix (Fin 1) (Fin 1) ℂ)) (j k : Fin 1) :
    quantizedMatrixEntry 1 j k (quantizedCondExp 1 0 f) =
      quantizedScalarCondExp 0 (quantizedMatrixEntry 1 j k f) := by
  have hj : j = 0 := Subsingleton.elim j 0
  have hk : k = 0 := Subsingleton.elim k 0
  subst hj hk
  ext x
  simp only [quantizedMatrixEntry_apply, quantizedCondExp_zero_apply,
    quantizedScalarCondExp_zero_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    CStarMatrix.smul_apply, CStarMatrix.one_apply_eq, smul_eq_mul, mul_one,
    quantizedUnitizedTrace_one_eq_scalar]

/-- Counterexample at `n = 0, N ≥ 2` to the unshifted entrywise formula in Proposition
`\label{p:amplified-cond-exp}` (`main2.tex` line 1205): for the constant function with value
`diag(1, 0, ..., 0)`, `(E_0^N(f))_{0,0} = 1 / N` while `E_0(f_{0,0}) = 1`. -/
theorem not_quantizedCondExp_zero_entry_eq_of_two_le (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    ∃ f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ),
      quantizedMatrixEntry N 0 0 (quantizedCondExp N 0 f) ≠
        quantizedScalarCondExp 0 (quantizedMatrixEntry N 0 0 f) := by
  let e00 : CStarMatrix (Fin N) (Fin N) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0)
  let f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) := ContinuousMap.const (OnePoint ℕ) e00
  have hf_entry : quantizedMatrixEntry N 0 0 f = (1 : C(OnePoint ℕ, ℂ)) := by
    ext x
    simp [f, e00]
  have htr_e00 : normMatrixTrace N e00 = (N : ℂ)⁻¹ := by
    rw [normMatrixTrace_apply, Finset.sum_eq_single (0 : Fin N)]
    · simp [e00]
    · intro i _ hi
      simp [e00, hi]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin N)) hmem
  have htr_f : quantizedUnitizedTrace N f = (N : ℂ)⁻¹ := by
    rw [quantizedUnitizedTrace_apply]
    have hconst : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ))) =
        fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (N : ℂ)⁻¹ := by
      ext m
      change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N e00 = _
      rw [htr_e00]
    rw [hconst, tsum_mul_right, tsum_complex_half_pow_succ, one_mul]
  refine ⟨f, fun heq ↦ ?_⟩
  have h0 := congrArg (fun g : C(OnePoint ℕ, ℂ) ↦ g ((0 : ℕ) : OnePoint ℕ)) heq
  rw [hf_entry] at h0
  simp only [quantizedMatrixEntry_apply, quantizedCondExp_zero_apply,
    quantizedScalarCondExp_zero_apply, htr_f, quantizedScalarUnitizedTrace_one,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, CStarMatrix.smul_apply,
    CStarMatrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℂ) = 1 := by
    calc (N : ℂ) = (N : ℂ) * 1 := (mul_one _).symm
      _ = (N : ℂ) * (N : ℂ)⁻¹ := congrArg ((N : ℂ) * ·) h0.symm
      _ = 1 := mul_inv_cancel₀ hN0
  have : N = 1 := Nat.cast_eq_one.mp hN1
  omega

/-- Ambient Lip-seminorm inequality `L_β(f_{j,k}) ≤ L_β^N(f)` on `C(OnePoint ℕ, M_N(ℂ))`
(Proposition `\label{p:amplified-cond-exp}`). -/
theorem quantizedScalarAmbientLipSeminorm_entry_le (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (j k : Fin N) :
    quantizedScalarAmbientLipSeminorm β (quantizedMatrixEntry N j k f) ≤
      quantizedAmbientLipSeminorm N β f := by
  rw [quantizedScalarAmbientLipSeminorm_apply, quantizedAmbientLipSeminorm_apply]
  refine iSup_le fun n ↦ ?_
  cases n with
  | zero =>
    rw [quantizedScalarCondExp_zero_eq_one, ← quantizedMatrixEntry_quantizedCondExp_succ N 0 f j k,
      ← map_sub (quantizedMatrixEntry N j k), hβ01]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (norm_quantizedMatrixEntry_le N j k _) (inv_nonneg.mpr (hβ_pos 1).le))).trans ?_
    exact le_iSup (fun m ↦ ENNReal.ofReal ((β m)⁻¹ * ‖f - quantizedCondExp N m f‖)) 1
  | succ m =>
    rw [← quantizedMatrixEntry_quantizedCondExp_succ N m f j k,
      ← map_sub (quantizedMatrixEntry N j k)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (norm_quantizedMatrixEntry_le N j k _) (inv_nonneg.mpr (hβ_pos (m + 1)).le))).trans ?_
    exact le_iSup (fun r ↦ ENNReal.ofReal ((β r)⁻¹ * ‖f - quantizedCondExp N r f‖)) (m + 1)

/-- Pullback Lip-seminorm inequality `L_β(f_{j,k}) ≤ L_β^N(f)` for `f ∈ C₀(ℕ, M_N(ℂ))` inside
the minimal unitization. -/
theorem quantizedScalarLipSeminorm_inr_entry_le (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1)
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (j k : Fin N) :
    quantizedScalarLipSeminorm β (zeroAtInftyMatrixEntry N j k f : C₀(ℕ, ℂ)⁺¹) ≤
      quantizedLipSeminorm N β (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹) := by
  have h1 : unitizationToOnePoint ℕ ℂ (zeroAtInftyMatrixEntry N j k f : C₀(ℕ, ℂ)⁺¹) =
      zeroAtInftyToOnePoint ℕ ℂ (zeroAtInftyMatrixEntry N j k f) := by
    ext x
    induction x using OnePoint.rec <;> simp
  have h2 : unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)
      (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹) =
      zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) f := by
    ext x
    induction x using OnePoint.rec <;> simp
  rw [quantizedScalarLipSeminorm_apply, quantizedLipSeminorm_apply, h1, h2,
    ← quantizedMatrixEntry_zeroAtInftyToOnePoint N j k f]
  exact quantizedScalarAmbientLipSeminorm_entry_le N hβ_pos hβ01 _ j k

end AmplifiedCondExp

/-! ### Sequence `(a_n^N)` and Lemma `\label{l:dirac}` -/

section DiracSequence

/-- Matrix-valued dyadic Dirac sequence `a_{m+1}^N = 2^{m+1} χ_m I_N` in `C₀(ℕ, M_N(ℂ))`
(`main2.tex` line 1250; paper index `n = m + 1 ≥ 1`). -/
noncomputable def quantizedDiracSeq (N m : ℕ) : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
  natSingleZeroAtInfty m ((((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ))

/-- Pointwise evaluation of `quantizedDiracSeq`. -/
@[simp, grind =]
theorem quantizedDiracSeq_apply (N m k : ℕ) :
    quantizedDiracSeq N m k =
      if k = m then (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ) else 0 :=
  natSingleZeroAtInfty_apply m _ k

/-- The C*-norm of `quantizedDiracSeq N m` is `2 ^ (m + 1)`. -/
theorem norm_quantizedDiracSeq (N : ℕ) [NeZero N] (m : ℕ) :
    ‖quantizedDiracSeq N m‖ = (2 : ℝ) ^ (m + 1) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne N))
  refine le_antisymm ?_ ?_
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro k
    change ‖quantizedDiracSeq N m k‖ ≤ (2 : ℝ) ^ (m + 1)
    rw [quantizedDiracSeq_apply]
    split_ifs
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        CStarRing.norm_one, mul_one]
    · simp
  · calc (2 : ℝ) ^ (m + 1)
        = ‖quantizedDiracSeq N m m‖ := by
          rw [quantizedDiracSeq_apply]
          simp only [↓reduceIte]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            CStarRing.norm_one, mul_one]
      _ ≤ ‖quantizedDiracSeq N m‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ m

/-- Every `quantizedDiracSeq N m` belongs to the density space `densitySpace (quantizedTrace N)`.
-/
theorem quantizedDiracSeq_mem_densitySpace (N : ℕ) [NeZero N] (m : ℕ) :
    quantizedDiracSeq N m ∈ densitySpace (quantizedTrace N) := by
  rw [mem_densitySpace_iff]
  refine ⟨PointwiseOrder.zeroAtInftyContinuousMap_le_iff.mpr fun k ↦ ?_, ?_⟩
  · rw [quantizedDiracSeq_apply]
    split_ifs
    · let s : CStarMatrix (Fin N) (Fin N) ℂ :=
        (Real.sqrt ((2 : ℝ) ^ (m + 1)) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      have hsq : star s * s =
          (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ) := by
        simp only [s, star_smul, Complex.star_def, Complex.conj_ofReal, star_one,
          Algebra.smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt h2]
      rw [← hsq]
      exact star_mul_self_nonneg s
    · exact le_rfl
  · rw [quantizedTrace_apply, tsum_eq_single m]
    · simp only [quantizedDiracSeq_apply, ↓reduceIte, map_smul, normMatrixTrace_one, smul_eq_mul,
        mul_one, half_pow_mul_two_pow]
    · intro k hkm
      simp only [quantizedDiracSeq_apply, hkm, ↓reduceIte, map_zero, mul_zero]

/-- Lemma `\label{l:dirac}` (`main2.tex` line 1257): `φ_{a_{m+1}^N}^{ω^N}(f) = (1/N) Tr(f(m))`. -/
theorem densityFunctional_quantizedDiracSeq_apply (N : ℕ) [NeZero N] (m : ℕ)
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    densityFunctional (quantizedTrace N) (quantizedDiracSeq N m) f = normMatrixTrace N (f m) := by
  rw [densityFunctional_apply, quantizedTrace_apply, tsum_eq_single m]
  · change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
      normMatrixTrace N (quantizedDiracSeq N m m * f m) = _
    simp only [quantizedDiracSeq_apply, ↓reduceIte, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
      ← mul_assoc, half_pow_mul_two_pow, one_mul]
  · intro k hkm
    change ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * normMatrixTrace N (quantizedDiracSeq N m k * f k) = 0
    simp only [quantizedDiracSeq_apply, hkm, ↓reduceIte, zero_mul, map_zero, mul_zero]

/-- Specialization of Lemma `\label{l:dirac}` to `N = 1`. -/
theorem densityFunctional_quantizedDiracSeq_one_apply (m : ℕ)
    (f : C₀(ℕ, CStarMatrix (Fin 1) (Fin 1) ℂ)) :
    densityFunctional (quantizedTrace 1) (quantizedDiracSeq 1 m) f = f m 0 0 := by
  rw [densityFunctional_quantizedDiracSeq_apply, normMatrixTrace_apply]
  simp

/-- Every `dyadicBasisSeq m` belongs to `densitySpace quantizedScalarTrace`. -/
theorem dyadicBasisSeq_mem_quantizedScalarDensitySpace (m : ℕ) :
    dyadicBasisSeq m ∈ densitySpace quantizedScalarTrace := by
  rw [mem_densitySpace_iff]
  refine ⟨PointwiseOrder.zeroAtInftyContinuousMap_le_iff.mpr fun k ↦ ?_, ?_⟩
  · rw [dyadicBasisSeq_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (by positivity)
    · exact le_rfl
  · rw [quantizedScalarTrace_apply, tsum_eq_single m]
    · simp only [dyadicBasisSeq_apply, ↓reduceIte, half_pow_mul_two_pow]
    · intro k hkm
      simp only [dyadicBasisSeq_apply, hkm, ↓reduceIte, mul_zero]

/-- Scalar (`N = 1`) form of Lemma `\label{l:dirac}` (`main2.tex` line 1261):
`φ_{a_{m+1}}^ω(f) = δ_m(f) = f(m)`. -/
theorem densityFunctional_dyadicBasisSeq_apply (m : ℕ) (f : C₀(ℕ, ℂ)) :
    densityFunctional quantizedScalarTrace (dyadicBasisSeq m) f = f m := by
  rw [densityFunctional_apply, quantizedScalarTrace_apply, tsum_eq_single m]
  · change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (dyadicBasisSeq m m * f m) = _
    simp only [dyadicBasisSeq_apply, ↓reduceIte, ← mul_assoc, half_pow_mul_two_pow, one_mul]
  · intro k hkm
    change ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * (dyadicBasisSeq m k * f k) = 0
    simp only [dyadicBasisSeq_apply, hkm, ↓reduceIte, zero_mul, mul_zero]

end DiracSequence

/-! ### Lemma `\label{l:qm-calc}`: Quantum Metric Bound and Cauchyness -/

section QuantumMetricCauchy

/-- Scalar Lipschitz bound on `C(OnePoint ℕ, ℂ)`: if `L_β(g) ≤ 1`, then
`|g(m) - g(n)| ≤ 2 max(β(m + 1), β(n + 1))`. -/
theorem norm_apply_sub_apply_le_of_quantizedScalarAmbientLipSeminorm_le_one {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) {g : C(OnePoint ℕ, ℂ)}
    (hg : quantizedScalarAmbientLipSeminorm β g ≤ 1) (m n : ℕ) :
    ‖g (m : OnePoint ℕ) - g (n : OnePoint ℕ)‖ ≤ 2 * max (β (m + 1)) (β (n + 1)) := by
  let q : ℕ := min m n
  have hqm : q ≤ m := Nat.min_le_left m n
  have hqn : q ≤ n := Nat.min_le_right m n
  have hEq_eq : quantizedScalarCondExp (q + 1) g (m : OnePoint ℕ) =
      quantizedScalarCondExp (q + 1) g (n : OnePoint ℕ) := by
    rw [quantizedScalarCondExp_succ_apply_ge q g hqm, quantizedScalarCondExp_succ_apply_ge q g hqn]
  have hterm_le : ENNReal.ofReal ((β (q + 1))⁻¹ * ‖g - quantizedScalarCondExp (q + 1) g‖) ≤
      ENNReal.ofReal 1 := by
    calc ENNReal.ofReal ((β (q + 1))⁻¹ * ‖g - quantizedScalarCondExp (q + 1) g‖)
        ≤ quantizedScalarAmbientLipSeminorm β g := by
          rw [quantizedScalarAmbientLipSeminorm_apply]
          exact le_iSup
            (fun r ↦ ENNReal.ofReal ((β r)⁻¹ * ‖g - quantizedScalarCondExp r g‖)) (q + 1)
      _ ≤ 1 := hg
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hprod_le : (β (q + 1))⁻¹ * ‖g - quantizedScalarCondExp (q + 1) g‖ ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hterm_le
  have hnorm_le : ‖g - quantizedScalarCondExp (q + 1) g‖ ≤ β (q + 1) := by
    calc ‖g - quantizedScalarCondExp (q + 1) g‖
        = β (q + 1) * ((β (q + 1))⁻¹ * ‖g - quantizedScalarCondExp (q + 1) g‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hβ_pos (q + 1)).ne', one_mul]
      _ ≤ β (q + 1) * 1 := mul_le_mul_of_nonneg_left hprod_le (hβ_pos (q + 1)).le
      _ = β (q + 1) := mul_one _
  have hβq_le : β (q + 1) ≤ max (β (m + 1)) (β (n + 1)) := by
    rcases le_total m n with hmn | hnm
    · simp only [q, min_eq_left hmn, le_max_left]
    · simp only [q, min_eq_right hnm, le_max_right]
  have hdecomp : g (m : OnePoint ℕ) - g (n : OnePoint ℕ) =
      (g - quantizedScalarCondExp (q + 1) g) (m : OnePoint ℕ) -
        (g - quantizedScalarCondExp (q + 1) g) (n : OnePoint ℕ) := by
    simp only [ContinuousMap.sub_apply, hEq_eq]
    ring
  rw [hdecomp]
  calc ‖(g - quantizedScalarCondExp (q + 1) g) (m : OnePoint ℕ) -
          (g - quantizedScalarCondExp (q + 1) g) (n : OnePoint ℕ)‖
      ≤ ‖(g - quantizedScalarCondExp (q + 1) g) (m : OnePoint ℕ)‖ +
          ‖(g - quantizedScalarCondExp (q + 1) g) (n : OnePoint ℕ)‖ := norm_sub_le _ _
    _ ≤ ‖g - quantizedScalarCondExp (q + 1) g‖ + ‖g - quantizedScalarCondExp (q + 1) g‖ :=
        add_le_add ((g - quantizedScalarCondExp (q + 1) g).norm_coe_le_norm _)
          ((g - quantizedScalarCondExp (q + 1) g).norm_coe_le_norm _)
    _ = 2 * ‖g - quantizedScalarCondExp (q + 1) g‖ := by ring
    _ ≤ 2 * β (q + 1) := by linarith
    _ ≤ 2 * max (β (m + 1)) (β (n + 1)) := by linarith

/-- Lemma `\label{l:qm-calc}` (`main2.tex` line 1279):
`d_{L_β^N}^{ω^N}(a_{m+1}^N, a_{n+1}^N) ≤ 2 max(β(m + 1), β(n + 1))` (for all `m, n : ℕ`,
including `m ≠ n`). -/
theorem quantumDensityDist_quantizedDiracSeq_le (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (m n : ℕ) :
    quantumDensityDist (quantizedLipSeminorm N β) (quantizedTrace N)
      (quantizedDiracSeq N m) (quantizedDiracSeq N n) ≤
      2 * max (β (m + 1)) (β (n + 1)) := by
  let B : ℝ := 2 * max (β (m + 1)) (β (n + 1))
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have : 0 < β (m + 1) := hβ_pos (m + 1)
    linarith [le_max_left (β (m + 1)) (β (n + 1))]
  have hed_le : quantumDensityEDist (quantizedLipSeminorm N β) (quantizedTrace N)
      (quantizedDiracSeq N m) (quantizedDiracSeq N n) ≤ ENNReal.ofReal B := by
    rw [quantumDensityEDist_def, ExtendedLipSeminorm.mongeKantorovichEDist_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [ExtendedLipSeminorm.mem_closedUnitBall_iff, restrictInrLip_apply,
      quantizedLipSeminorm_apply] at hf
    have hdiff : densityFunctional (quantizedTrace N) (quantizedDiracSeq N m) f -
        densityFunctional (quantizedTrace N) (quantizedDiracSeq N n) f =
        (N : ℂ)⁻¹ * ∑ k : Fin N, (f m k k - f n k k) := by
      rw [densityFunctional_quantizedDiracSeq_apply, densityFunctional_quantizedDiracSeq_apply,
        normMatrixTrace_apply, normMatrixTrace_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    have hentry_le : ∀ k : Fin N, ‖f m k k - f n k k‖ ≤ B := fun k ↦ by
      let gk : C(OnePoint ℕ, ℂ) := quantizedMatrixEntry N k k
        (unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)
          (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹))
      have hgk_lip : quantizedScalarAmbientLipSeminorm β gk ≤ 1 :=
        (quantizedScalarAmbientLipSeminorm_entry_le N hβ_pos hβ01 _ k k).trans hf
      have hgm : gk (m : OnePoint ℕ) = f m k k := by
        simp [gk]
      have hgn : gk (n : OnePoint ℕ) = f n k k := by
        simp [gk]
      rw [← hgm, ← hgn]
      exact norm_apply_sub_apply_le_of_quantizedScalarAmbientLipSeminorm_le_one hβ_pos hgk_lip m n
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hnorm_le : ‖densityFunctional (quantizedTrace N) (quantizedDiracSeq N m) f -
        densityFunctional (quantizedTrace N) (quantizedDiracSeq N n) f‖ ≤ B := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (f m k k - f n k k)‖
          ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖f m k k - f n k k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hentry_le k) (by positivity)
        _ = (N : ℝ)⁻¹ * ((N : ℝ) * B) := by simp
        _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  rw [quantumDensityDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal hB_nonneg)

private lemma cauchySeq_of_dist_le_two_max_beta {α : Type*} (msp : MetricSpace α)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0))
    {a : ℕ → α}
    (hdist : ∀ m n, @dist α msp.toDist (a m) (a n) ≤ 2 * max (β (m + 1)) (β (n + 1))) :
    @CauchySeq α ℕ msp.toUniformSpace _ a := by
  rw [@Metric.cauchySeq_iff α ℕ msp.toPseudoMetricSpace _ _ _]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hβ_tend (ε / 2) (by positivity)
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have hβm : β (m + 1) < ε / 2 := by
    have h := hN₀ (m + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos (m + 1))] at h
  have hβn : β (n + 1) < ε / 2 := by
    have h := hN₀ (n + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hβ_pos (n + 1))] at h
  exact (hdist m n).trans_lt (by linarith [max_lt hβm hβn])

/-- Lemma `\label{l:qm-calc}` (`main2.tex` line 1281): `(a_{m+1}^N)` is Cauchy with respect to
`d_{L_β^N}^{ω^N}`. -/
theorem cauchySeq_quantizedDiracSeq (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    @CauchySeq (densitySpace (quantizedTrace N)) ℕ
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace
      _ (fun m ↦ ⟨quantizedDiracSeq N m, quantizedDiracSeq_mem_densitySpace N m⟩) :=
  cauchySeq_of_dist_le_two_max_beta
    (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
      (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend))
    hβ_pos hβ_tend fun m n ↦ quantumDensityDist_quantizedDiracSeq_le N hβ_pos hβ01 m n

end QuantumMetricCauchy

/-! ### Theorems `\label{t:non-uniform}` and Line 1338: Non-Uniform Equivalence with Bures and
C*-Norm Metrics -/

section NonUniformEquivalence

private lemma fidelity_eq_zero_of_sqrt_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →P[ℂ] ℂ) {x y sx sy : A}
    (hsx_nn : 0 ≤ sx) (hsx_sq : sx * sx = x)
    (hsy_nn : 0 ≤ sy) (hsy_sq : sy * sy = y)
    (hxy : sx * sy = 0) :
    fidelity τ x y = 0 := by
  rw [fidelity_def, CFC.sqrt_unique hsx_sq hsx_nn, CFC.sqrt_unique hsy_sq hsy_nn, hxy,
    CFC.abs_zero, map_zero, Complex.zero_re]

private lemma quantizedDiracSeq_sqrt_props (N m : ℕ) :
    let s : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
      natSingleZeroAtInfty m
        ((Real.sqrt ((2 : ℝ) ^ (m + 1)) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ))
    0 ≤ s ∧ s * s = quantizedDiracSeq N m := by
  refine ⟨?_, ?_⟩
  · refine PointwiseOrder.zeroAtInftyContinuousMap_le_iff.mpr fun k ↦ ?_
    rw [natSingleZeroAtInfty_apply]
    split_ifs
    · let t : CStarMatrix (Fin N) (Fin N) ℂ :=
        (Real.sqrt (Real.sqrt ((2 : ℝ) ^ (m + 1))) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ)
      have hsq : star t * t =
          (Real.sqrt ((2 : ℝ) ^ (m + 1)) : ℂ) • (1 : CStarMatrix (Fin N) (Fin N) ℂ) := by
        have hnn : 0 ≤ Real.sqrt ((2 : ℝ) ^ (m + 1)) := Real.sqrt_nonneg _
        simp only [t, star_smul, Complex.star_def, Complex.conj_ofReal, star_one,
          Algebra.smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hnn]
      rw [← hsq]
      exact star_mul_self_nonneg t
    · exact le_rfl
  · ext k j i
    rw [mul_apply, natSingleZeroAtInfty_apply, quantizedDiracSeq_apply]
    split_ifs
    · have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      simp only [Algebra.smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt h2]
    · simp

/-- Distinct terms of `quantizedDiracSeq N` have fidelity `0`. -/
theorem fidelity_quantizedDiracSeq_eq_zero (N : ℕ) [NeZero N] {m n : ℕ} (hmn : m ≠ n) :
    fidelity (quantizedTrace N) (quantizedDiracSeq N m) (quantizedDiracSeq N n) = 0 := by
  obtain ⟨hm_nn, hm_sq⟩ := quantizedDiracSeq_sqrt_props N m
  obtain ⟨hn_nn, hn_sq⟩ := quantizedDiracSeq_sqrt_props N n
  refine fidelity_eq_zero_of_sqrt_mul_eq_zero (quantizedTrace N) hm_nn hm_sq hn_nn hn_sq ?_
  ext k j i
  rw [mul_apply, zero_apply, natSingleZeroAtInfty_apply, natSingleZeroAtInfty_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hmn
  · simp
  · rw [zero_mul]
  · simp

/-- Distinct terms of `quantizedDiracSeq N` have Bures distance `1`. -/
theorem buresDist_quantizedDiracSeq_eq_one (N : ℕ) [NeZero N] {m n : ℕ} (hmn : m ≠ n) :
    buresDist (quantizedTrace N) (quantizedDiracSeq N m) (quantizedDiracSeq N n) = 1 := by
  rw [buresDist_def, fidelity_quantizedDiracSeq_eq_zero N hmn, sub_zero, Real.sqrt_one]

/-- `(a_{m+1}^N)` is not Cauchy in the Bures metric on `densitySpace (quantizedTrace N)`. -/
theorem not_cauchySeq_bures_quantizedDiracSeq (N : ℕ) [NeZero N] :
    ¬ @CauchySeq (densitySpace (quantizedTrace N)) ℕ
      (buresMetricSpace (isFaithfulTrace_quantizedTrace N)).toUniformSpace
      _ (fun m ↦ ⟨quantizedDiracSeq N m, quantizedDiracSeq_mem_densitySpace N m⟩) := by
  let bsp := buresMetricSpace (isFaithfulTrace_quantizedTrace N)
  rw [@Metric.cauchySeq_iff _ ℕ bsp.toPseudoMetricSpace _ _ _]
  intro hc
  obtain ⟨N₀, hN₀⟩ := hc 1 zero_lt_one
  have hlt := hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
  change buresDist (quantizedTrace N) (quantizedDiracSeq N N₀)
    (quantizedDiracSeq N (N₀ + 1)) < 1 at hlt
  rw [buresDist_quantizedDiracSeq_eq_one N (Nat.ne_of_lt (Nat.lt_succ_self N₀))] at hlt
  exact lt_irrefl 1 hlt

/-- Theorem `\label{t:non-uniform}` (`main2.tex` lines 1329–1335): the identity map from
`(D_{ω^N}(C_0(ℕ, M_N(ℂ))), d_{L_β^N}^{ω^N})` to `(D_{ω^N}(C_0(ℕ, M_N(ℂ))), d_B^{ω^N})` is not
uniformly continuous. -/
theorem not_uniformContinuous_id_quantumDensity_to_bures (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    ¬ @UniformContinuous (densitySpace (quantizedTrace N)) (densitySpace (quantizedTrace N))
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace
      (buresMetricSpace (isFaithfulTrace_quantizedTrace N)).toUniformSpace id := by
  intro huc
  exact not_cauchySeq_bures_quantizedDiracSeq N
    (@UniformContinuous.comp_cauchySeq _ _
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace
      ℕ (buresMetricSpace (isFaithfulTrace_quantizedTrace N)).toUniformSpace
      _ _ huc _ (cauchySeq_quantizedDiracSeq N hβ_pos hβ01 hβ_tend))

/-- Theorem `\label{t:non-uniform}`: the quantum metric uniformity and the Bures metric uniformity
on `densitySpace (quantizedTrace N)` are distinct (not uniformly equivalent). -/
theorem quantumDensityUniformSpace_ne_buresUniformSpace (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
      (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace ≠
      (buresMetricSpace (isFaithfulTrace_quantizedTrace N)).toUniformSpace := by
  intro heq
  apply not_uniformContinuous_id_quantumDensity_to_bures N hβ_pos hβ01 hβ_tend
  rw [heq]
  exact @uniformContinuous_id _
    (buresMetricSpace (isFaithfulTrace_quantizedTrace N)).toUniformSpace

/-- The sequence `(a_{m+1}^N)` is unbounded in the C*-norm on `C₀(ℕ, M_N(ℂ))`. -/
theorem exists_gt_norm_quantizedDiracSeq (N : ℕ) [NeZero N] (R : ℝ) :
    ∃ m : ℕ, R < ‖quantizedDiracSeq N m‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt R
  refine ⟨m, hm.trans ?_⟩
  rw [norm_quantizedDiracSeq N m]
  have hlt : (m : ℝ) < (2 : ℝ) ^ m := by
    exact_mod_cast Nat.lt_two_pow_self
  have hpow : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
  exact hlt.trans hpow

/-- `(a_{m+1}^N)` is not Cauchy in the C*-norm subspace metric on
`densitySpace (quantizedTrace N)`. -/
theorem not_cauchySeq_cstarNorm_quantizedDiracSeq (N : ℕ) [NeZero N] :
    ¬ CauchySeq (fun m : ℕ ↦
      (⟨quantizedDiracSeq N m, quantizedDiracSeq_mem_densitySpace N m⟩ :
        densitySpace (quantizedTrace N))) := by
  rw [Metric.cauchySeq_iff]
  intro hc
  obtain ⟨N₀, hN₀⟩ := hc 1 zero_lt_one
  let R : ℝ := max (‖quantizedDiracSeq N N₀‖ + 1) ((2 : ℝ) ^ N₀)
  obtain ⟨m, hm⟩ := exists_gt_norm_quantizedDiracSeq N R
  have hm_le : ‖quantizedDiracSeq N m‖ ≤ R := by
    rcases le_or_gt N₀ m with hge | hlt
    · have hdist := hN₀ m hge N₀ le_rfl
      rw [Subtype.dist_eq, dist_eq_norm] at hdist
      have htri : ‖quantizedDiracSeq N m‖ ≤
          ‖quantizedDiracSeq N m - quantizedDiracSeq N N₀‖ + ‖quantizedDiracSeq N N₀‖ := by
        calc ‖quantizedDiracSeq N m‖
            = ‖(quantizedDiracSeq N m - quantizedDiracSeq N N₀) + quantizedDiracSeq N N₀‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖quantizedDiracSeq N m - quantizedDiracSeq N N₀‖ + ‖quantizedDiracSeq N N₀‖ :=
              norm_add_le _ _
      exact (by linarith : ‖quantizedDiracSeq N m‖ ≤ ‖quantizedDiracSeq N N₀‖ + 1).trans
        (le_max_left _ _)
    · rw [norm_quantizedDiracSeq N m]
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt).trans (le_max_right _ _)
  exact not_lt_of_ge hm_le hm

/-- Theorem (`main2.tex` lines 1338–1343): the identity map from
`(D_{ω^N}(C_0(ℕ, M_N(ℂ))), d_{L_β^N}^{ω^N})` to `(D_{ω^N}(C_0(ℕ, M_N(ℂ))), d_A)` is not uniformly
continuous. -/
theorem not_uniformContinuous_id_quantumDensity_to_cstarNorm (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    ¬ @UniformContinuous (densitySpace (quantizedTrace N)) (densitySpace (quantizedTrace N))
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace
      inferInstance id := by
  intro huc
  exact not_cauchySeq_cstarNorm_quantizedDiracSeq N
    (@UniformContinuous.comp_cauchySeq _ _
      (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace
      ℕ inferInstance _ _ huc _ (cauchySeq_quantizedDiracSeq N hβ_pos hβ01 hβ_tend))

/-- Theorem (`main2.tex` lines 1338–1343): the quantum metric uniformity and the C*-norm subspace
uniformity on `densitySpace (quantizedTrace N)` are distinct (not uniformly equivalent). -/
theorem quantumDensityUniformSpace_ne_cstarNormUniformSpace (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
      (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace ≠
      (inferInstance : UniformSpace (densitySpace (quantizedTrace N))) := by
  intro heq
  apply not_uniformContinuous_id_quantumDensity_to_cstarNorm N hβ_pos hβ01 hβ_tend
  rw [heq]
  exact uniformContinuous_id

end NonUniformEquivalence

/-! ### Proposition `\label{p:qm-pointwise}` and Theorem `\label{t:non-compact}`: Pointwise
Convergence and Non-Compactness -/

section PointwiseConvergenceAndNonCompactness

/-- Every single-point matrix indicator `natSingleZeroAtInfty m H` has finite pullback
Lip-seminorm `quantizedLipSeminorm N β`. -/
theorem quantizedLipSeminorm_inr_natSingle_lt_top (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (m : ℕ) (H : CStarMatrix (Fin N) (Fin N) ℂ) :
    quantizedLipSeminorm N β
      (natSingleZeroAtInfty m H : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹) < ⊤ := by
  let χ : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) := natSingleZeroAtInfty m H
  let g : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
    unitizationToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)
      (χ : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)⁺¹)
  have hg_mem : g ∈ quantizedFiltration N (m + 2) := by
    rw [mem_quantizedFiltration_succ_iff]
    intro k hk
    have hkm : k ≠ m := by omega
    simp [g, χ, hkm]
  let bnd : ℕ → ℝ≥0 := fun n ↦
    ⟨(β n)⁻¹ * ‖g - quantizedCondExp N n g‖,
      mul_nonneg (inv_nonneg.mpr (hβ_pos n).le) (norm_nonneg _)⟩
  let M : ℝ≥0 := (Finset.range (m + 2)).sup bnd
  rw [quantizedLipSeminorm_apply]
  change quantizedAmbientLipSeminorm N β g < ⊤
  rw [quantizedAmbientLipSeminorm_apply]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.coe_lt_top (r := M))
  rcases lt_or_ge n (m + 2) with hn | hn
  · change ENNReal.ofReal (bnd n : ℝ) ≤ (M : ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_le_coe.mpr (Finset.le_sup (f := bnd) (Finset.mem_range.mpr hn))
  · have hfix := quantizedCondExp_eq_self_of_mem N n (monotone_quantizedFiltration N hn hg_mem)
    rw [hfix, sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Pairing `densityFunctional (quantizedTrace N) g` against `natSingleZeroAtInfty m H` extracts
`2⁻¹ ^ (m + 1) * normMatrixTrace N (g m * H)`. -/
private lemma densityFunctional_quantizedTrace_natSingle (N : ℕ) [NeZero N]
    (g : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (m : ℕ) (H : CStarMatrix (Fin N) (Fin N) ℂ) :
    densityFunctional (quantizedTrace N) g (natSingleZeroAtInfty m H) =
      ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (g m * H) := by
  rw [densityFunctional_apply, quantizedTrace_apply, tsum_eq_single m]
  · change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
      normMatrixTrace N (g m * natSingleZeroAtInfty m H m) = _
    simp only [natSingleZeroAtInfty_apply, ↓reduceIte]
  · intro k hkm
    change ((2 : ℝ)⁻¹ ^ (k + 1) : ℂ) * normMatrixTrace N (g k * natSingleZeroAtInfty m H k) = 0
    simp only [natSingleZeroAtInfty_apply, hkm, ↓reduceIte, mul_zero, map_zero]

/-- Proposition `\label{p:qm-pointwise}` (self-adjoint pairing step, `main2.tex` line 1388):
if `seq n → f` in `d_{L_β^N}^{ω^N}`, then `normMatrixTrace N (seq n m * H) → normMatrixTrace N
(f m * H)` for every self-adjoint `H ∈ M_N(ℂ)`. -/
theorem tendsto_normMatrixTrace_mul_of_isSelfAdjoint_of_tendsto_quantumDensityDist
    (N : ℕ) [NeZero N] {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n)
    (hβ_tend : Tendsto β atTop (𝓝 0))
    {seq : ℕ → C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)}
    {f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)}
    (hseq : ∀ n, seq n ∈ densitySpace (quantizedTrace N))
    (hf : f ∈ densitySpace (quantizedTrace N))
    (hconv : Tendsto (fun n ↦ quantumDensityDist (quantizedLipSeminorm N β)
      (quantizedTrace N) (seq n) f) atTop (𝓝 0))
    (m : ℕ) {H : CStarMatrix (Fin N) (Fin N) ℂ} (hH : IsSelfAdjoint H) :
    Tendsto (fun n ↦ normMatrixTrace N (seq n m * H)) atTop
      (𝓝 (normMatrixTrace N (f m * H))) := by
  let L := restrictInrLip (quantizedLipSeminorm N β)
  let χ : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) := natSingleZeroAtInfty m H
  have hχ_sa : IsSelfAdjoint χ := isSelfAdjoint_natSingleZeroAtInfty m hH
  have hχ_top : L χ < ⊤ := quantizedLipSeminorm_inr_natSingle_lt_top N hβ_pos m H
  let C : ℝ := (L χ).toReal
  have hbound : ∀ n : ℕ,
      ‖densityFunctional (quantizedTrace N) (seq n) χ -
          densityFunctional (quantizedTrace N) f χ‖ ≤
        C * quantumDensityDist (quantizedLipSeminorm N β) (quantizedTrace N) (seq n) f := by
    intro n
    have hφn : densityFunctional (quantizedTrace N) (seq n) ∈ TauCeti.stateSpace _ :=
      densityFunctional_mem_stateSpace (isFaithfulTrace_quantizedTrace N).1 (hseq n)
    have hφf : densityFunctional (quantizedTrace N) f ∈ TauCeti.stateSpace _ :=
      densityFunctional_mem_stateSpace (isFaithfulTrace_quantizedTrace N).1 hf
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ L χ) with h0 | hpos
    · have hed : L.mongeKantorovichEDist (densityFunctional (quantizedTrace N) (seq n))
          (densityFunctional (quantizedTrace N) f) < ⊤ := by
        rw [← quantumDensityEDist_def]
        exact quantumDensityEDist_lt_top (isFaithfulTrace_quantizedTrace N).1
          (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend) (hseq n) hf
      have heq := L.apply_eq_of_map_eq_zero hed h0.symm
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (quantumDensityDist_nonneg _ _ _ _)
    · have hC_pos : 0 < C := ENNReal.toReal_pos hpos.ne' hχ_top.ne
      let a : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) := ((C⁻¹ : ℝ) : ℂ) • χ
      have ha_sa : IsSelfAdjoint a := by
        rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hχ_sa.star_eq]
      have ha_lip : L a ≤ 1 := by
        rw [L.map_smul]
        have hnorm_inv : (‖((C⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal C⁻¹ := by
          rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
        rw [hnorm_inv, ← ENNReal.ofReal_toReal hχ_top.ne, ← ENNReal.ofReal_mul (by positivity),
          inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one]
      have ha_ball : a ∈ L.selfAdjointUnitBall := ⟨ha_sa, ha_lip⟩
      have ha_le_ed :
          (‖densityFunctional (quantizedTrace N) (seq n) a -
              densityFunctional (quantizedTrace N) f a‖₊ : ℝ≥0∞) ≤
            quantumDensityEDist (quantizedLipSeminorm N β) (quantizedTrace N) (seq n) f := by
        rw [quantumDensityEDist_def,
          mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall_nonUnital L hφn hφf]
        exact le_sSup ⟨a, ha_ball, rfl⟩
      have hne_top := quantumDensityEDist_ne_top (isFaithfulTrace_quantizedTrace N).1
        (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend) (hseq n) hf
      have ha_le :
          ‖densityFunctional (quantizedTrace N) (seq n) a -
              densityFunctional (quantizedTrace N) f a‖ ≤
            quantumDensityDist (quantizedLipSeminorm N β) (quantizedTrace N) (seq n) f := by
        simpa [quantumDensityDist_def] using ENNReal.toReal_mono hne_top ha_le_ed
      have hscale_a :
          ‖densityFunctional (quantizedTrace N) (seq n) a -
              densityFunctional (quantizedTrace N) f a‖ =
            C⁻¹ * ‖densityFunctional (quantizedTrace N) (seq n) χ -
              densityFunctional (quantizedTrace N) f χ‖ := by
        rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
      rw [hscale_a] at ha_le
      calc ‖densityFunctional (quantizedTrace N) (seq n) χ -
              densityFunctional (quantizedTrace N) f χ‖
          = C * (C⁻¹ * ‖densityFunctional (quantizedTrace N) (seq n) χ -
              densityFunctional (quantizedTrace N) f χ‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
        _ ≤ C * quantumDensityDist (quantizedLipSeminorm N β) (quantizedTrace N) (seq n) f :=
            mul_le_mul_of_nonneg_left ha_le hC_pos.le
  have hlim_df : Tendsto (fun n ↦ densityFunctional (quantizedTrace N) (seq n) χ) atTop
      (𝓝 (densityFunctional (quantizedTrace N) f χ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using hconv.const_mul C
  have hscale : (fun n ↦ normMatrixTrace N (seq n m * H)) =
      fun n ↦ (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) *
        densityFunctional (quantizedTrace N) (seq n) χ := by
    ext n
    rw [densityFunctional_quantizedTrace_natSingle, ← mul_assoc,
      mul_comm (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ), half_pow_mul_two_pow, one_mul]
  have hscale_f : normMatrixTrace N (f m * H) =
      (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * densityFunctional (quantizedTrace N) f χ := by
    rw [densityFunctional_quantizedTrace_natSingle, ← mul_assoc,
      mul_comm (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ), half_pow_mul_two_pow, one_mul]
  rw [hscale, hscale_f]
  exact hlim_df.const_mul _

private lemma cstarMatrix_finset_sum_apply {ι : Type*} (N : ℕ) (s : Finset ι)
    (g : ι → CStarMatrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (∑ i ∈ s, g i) a b = ∑ i ∈ s, g i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, CStarMatrix.add_apply, ih]

private lemma cstarMatrix_eq_sum_single (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    M = ∑ j : Fin N, ∑ k : Fin N,
      M j k • CStarMatrix.ofMatrix (Matrix.single j k (1 : ℂ)) := by
  ext a b
  rw [cstarMatrix_finset_sum_apply]
  simp_rw [cstarMatrix_finset_sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb
      simp [hkb]
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem
  · intro j _ hja
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hja]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

private lemma tendsto_finset_sum_nhds {ι β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (s : Finset ι) (g : ι → ℕ → β) (l : ι → β)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Proposition `\label{p:qm-pointwise}` (`main2.tex` lines 1348–1390): convergence with respect
to `d_{L_β^N}^{ω^N}` on `densitySpace (quantizedTrace N)` implies pointwise convergence. -/
theorem tendsto_apply_of_tendsto_quantumDensityDist (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0))
    {seq : ℕ → C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)}
    {f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)}
    (hseq : ∀ n, seq n ∈ densitySpace (quantizedTrace N))
    (hf : f ∈ densitySpace (quantizedTrace N))
    (hconv : Tendsto (fun n ↦ quantumDensityDist (quantizedLipSeminorm N β)
      (quantizedTrace N) (seq n) f) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun n ↦ seq n m) atTop (𝓝 (f m)) := by
  have hentry : ∀ j k : Fin N, Tendsto (fun n ↦ seq n m j k) atTop (𝓝 (f m j k)) := fun j k ↦ by
    let e_kj : CStarMatrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix (Matrix.single k j (1 : ℂ))
    let H1 : CStarMatrix (Fin N) (Fin N) ℂ := e_kj + star e_kj
    let H2 : CStarMatrix (Fin N) (Fin N) ℂ := Complex.I • (e_kj - star e_kj)
    have hH1 : IsSelfAdjoint H1 := by
      rw [IsSelfAdjoint, star_add, star_star, add_comm]
    have hH2 : IsSelfAdjoint H2 := by
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star,
        neg_smul, ← smul_neg, neg_sub]
    have he_decomp : e_kj = (2⁻¹ : ℂ) • H1 - (2⁻¹ * Complex.I) • H2 := by
      simp only [H1, H2, smul_smul]
      have hI : (2⁻¹ : ℂ) * Complex.I * Complex.I = -(2⁻¹ : ℂ) := by
        calc (2⁻¹ : ℂ) * Complex.I * Complex.I
            = (2⁻¹ : ℂ) * (Complex.I * Complex.I) := mul_assoc _ _ _
          _ = -(2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hI, smul_add, smul_sub]
      module
    have htr_ekj : ∀ M : CStarMatrix (Fin N) (Fin N) ℂ,
        (N : ℂ) * normMatrixTrace N (M * e_kj) = M j k := by
      intro M
      rw [normMatrixTrace_apply, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul, Finset.sum_eq_single j]
      · rw [CStarMatrix.mul_apply, Finset.sum_eq_single k]
        · simp [e_kj]
        · intro r _ hrk
          simp [e_kj, Ne.symm hrk]
        · intro hmem
          exact absurd (Finset.mem_univ k) hmem
      · intro i _ hij
        rw [CStarMatrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [e_kj, Ne.symm hij]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have h1 := tendsto_normMatrixTrace_mul_of_isSelfAdjoint_of_tendsto_quantumDensityDist
      N hβ_pos hβ_tend hseq hf hconv m hH1
    have h2 := tendsto_normMatrixTrace_mul_of_isSelfAdjoint_of_tendsto_quantumDensityDist
      N hβ_pos hβ_tend hseq hf hconv m hH2
    have he : Tendsto (fun n ↦ normMatrixTrace N (seq n m * e_kj)) atTop
        (𝓝 (normMatrixTrace N (f m * e_kj))) := by
      have hlin : ∀ M : CStarMatrix (Fin N) (Fin N) ℂ,
          normMatrixTrace N (M * e_kj) =
            (2⁻¹ : ℂ) * normMatrixTrace N (M * H1) -
              (2⁻¹ * Complex.I) * normMatrixTrace N (M * H2) := fun M ↦ by
        rw [he_decomp, mul_sub, mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul]
      simp_rw [hlin]
      exact (h1.const_mul _).sub (h2.const_mul _)
    simpa only [htr_ekj] using he.const_mul (N : ℂ)
  have hseq_eq : (fun n ↦ seq n m) = fun n ↦
      ∑ j : Fin N, ∑ k : Fin N,
        seq n m j k • CStarMatrix.ofMatrix (Matrix.single j k (1 : ℂ)) :=
    funext fun n ↦ cstarMatrix_eq_sum_single N (seq n m)
  rw [hseq_eq, cstarMatrix_eq_sum_single N (f m)]
  refine tendsto_finset_sum_nhds _ _ _ fun j _ ↦ tendsto_finset_sum_nhds _ _ _ fun k _ ↦ ?_
  exact (hentry j k).smul_const _

/-- Theorem `\label{t:non-compact}` (`main2.tex` lines 1393–1398): the metric space
`(D_{ω^N}(C_0(ℕ, M_N(ℂ))), d_{L_β^N}^{ω^N})` is not compact. -/
theorem not_compactSpace_quantized_quantumDensityMetricSpace (N : ℕ) [NeZero N] {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ01 : β 0 = β 1) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    ¬ @CompactSpace (densitySpace (quantizedTrace N))
      (@UniformSpace.toTopologicalSpace _
        (quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
          (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)).toUniformSpace) := by
  intro hcomp
  let msp := quantumDensityMetricSpace (isFaithfulTrace_quantizedTrace N)
    (isQuantumLipschitzTriple_quantized N β hβ_pos hβ_tend)
  have hcompl : @CompleteSpace (densitySpace (quantizedTrace N)) msp.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ msp.toUniformSpace).mpr
      (@IsCompact.isComplete _ msp.toUniformSpace _
        (@isCompact_univ _ msp.toUniformSpace.toTopologicalSpace hcomp))
  obtain ⟨f, hf_lim⟩ := @cauchySeq_tendsto_of_complete _ ℕ msp.toUniformSpace _ hcompl _
    (cauchySeq_quantizedDiracSeq N hβ_pos hβ01 hβ_tend)
  have hconv : Tendsto (fun n ↦ quantumDensityDist (quantizedLipSeminorm N β)
      (quantizedTrace N) (quantizedDiracSeq N n) f.1) atTop (𝓝 0) := by
    rw [@tendsto_iff_dist_tendsto_zero _ ℕ msp.toPseudoMetricSpace _ _ _] at hf_lim
    exact hf_lim
  have hf0 : f.1 = 0 := by
    ext m j k
    have hpt := tendsto_apply_of_tendsto_quantumDensityDist N hβ_pos hβ_tend
      (fun n ↦ quantizedDiracSeq_mem_densitySpace N n) f.2 hconv m
    have hzero : Tendsto (fun n ↦ quantizedDiracSeq N n m) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn ↦ by
        simp only [quantizedDiracSeq_apply, show m ≠ n by omega, ↓reduceIte]
    have hfm : f.1 m = 0 := tendsto_nhds_unique hpt hzero
    simp [hfm]
  have htr : quantizedTrace N f.1 = 1 := f.2.2
  rw [hf0, map_zero] at htr
  exact zero_ne_one htr

end PointwiseConvergenceAndNonCompactness

/-! ### Scalar (`N = 1`) Counterparts on `C₀(ℕ, ℂ)` -/

section ScalarQuantizedMetric

/-- Scalar (`N = 1`) Lemma `\label{l:qm-calc}`:
`d_{L_β}^ω(a_{m+1}, a_{n+1}) ≤ 2 max(β(m + 1), β(n + 1))`. -/
theorem quantumDensityDist_dyadicBasisSeq_le {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (m n : ℕ) :
    quantumDensityDist (quantizedScalarLipSeminorm β) quantizedScalarTrace
      (dyadicBasisSeq m) (dyadicBasisSeq n) ≤ 2 * max (β (m + 1)) (β (n + 1)) := by
  let B : ℝ := 2 * max (β (m + 1)) (β (n + 1))
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    linarith [hβ_pos (m + 1), le_max_left (β (m + 1)) (β (n + 1))]
  have hed_le : quantumDensityEDist (quantizedScalarLipSeminorm β) quantizedScalarTrace
      (dyadicBasisSeq m) (dyadicBasisSeq n) ≤ ENNReal.ofReal B := by
    rw [quantumDensityEDist_def, ExtendedLipSeminorm.mongeKantorovichEDist_def]
    refine sSup_le ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    rw [ExtendedLipSeminorm.mem_closedUnitBall_iff, restrictInrLip_apply,
      quantizedScalarLipSeminorm_apply] at hf
    rw [densityFunctional_dyadicBasisSeq_apply, densityFunctional_dyadicBasisSeq_apply]
    let g : C(OnePoint ℕ, ℂ) := unitizationToOnePoint ℕ ℂ (f : C₀(ℕ, ℂ)⁺¹)
    have hgm : g (m : OnePoint ℕ) = f m := by simp [g]
    have hgn : g (n : OnePoint ℕ) = f n := by simp [g]
    rw [← hgm, ← hgn, ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal
      (norm_apply_sub_apply_le_of_quantizedScalarAmbientLipSeminorm_le_one hβ_pos hf m n)
  rw [quantumDensityDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal hB_nonneg)

private lemma sqrt_dyadicBasisSeq (m : ℕ) :
    CFC.sqrt (dyadicBasisSeq m) =
      natSingleZeroAtInfty m (Real.sqrt ((2 : ℝ) ^ (m + 1)) : ℂ) := by
  let s : C₀(ℕ, ℂ) := natSingleZeroAtInfty m (Real.sqrt ((2 : ℝ) ^ (m + 1)) : ℂ)
  have hs_nonneg : 0 ≤ s := by
    refine PointwiseOrder.zeroAtInftyContinuousMap_le_iff.mpr fun k ↦ ?_
    rw [natSingleZeroAtInfty_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
    · exact le_rfl
  have hs_mul : s * s = dyadicBasisSeq m := by
    ext k
    change s k * s k = dyadicBasisSeq m k
    rw [natSingleZeroAtInfty_apply, dyadicBasisSeq_apply]
    split_ifs
    · have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by positivity
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2]
    · simp
  exact CFC.sqrt_unique hs_mul hs_nonneg

/-- Distinct terms of `dyadicBasisSeq` have fidelity `0` and Bures distance `1` with respect to
`quantizedScalarTrace`. -/
theorem buresDist_quantizedScalarTrace_dyadicBasisSeq_eq_one {m n : ℕ} (hmn : m ≠ n) :
    buresDist quantizedScalarTrace (dyadicBasisSeq m) (dyadicBasisSeq n) = 1 := by
  have hprod : CFC.sqrt (dyadicBasisSeq m) * CFC.sqrt (dyadicBasisSeq n) = 0 := by
    rw [sqrt_dyadicBasisSeq, sqrt_dyadicBasisSeq]
    ext k
    rw [mul_apply, zero_apply, natSingleZeroAtInfty_apply, natSingleZeroAtInfty_apply]
    by_cases hkm : k = m
    · subst hkm
      simp [hmn]
    · simp [hkm]
  rw [buresDist_def, fidelity_def, hprod, CFC.abs_zero, map_zero, Complex.zero_re, sub_zero,
    Real.sqrt_one]

/-- Scalar (`N = 1`) Theorem `\label{t:non-uniform}`: the quantum metric uniformity and Bures
metric uniformity on `densitySpace quantizedScalarTrace` are not uniformly equivalent. -/
theorem not_uniformContinuous_id_quantizedScalar_to_bures {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    ¬ @UniformContinuous (densitySpace quantizedScalarTrace) (densitySpace quantizedScalarTrace)
      (quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
        (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)).toUniformSpace
      (buresMetricSpace isFaithfulTrace_quantizedScalarTrace).toUniformSpace id := by
  intro huc
  let msp := quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
    (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)
  let bsp := buresMetricSpace isFaithfulTrace_quantizedScalarTrace
  let a : ℕ → densitySpace quantizedScalarTrace :=
    fun m ↦ ⟨dyadicBasisSeq m, dyadicBasisSeq_mem_quantizedScalarDensitySpace m⟩
  have hc_qm : @CauchySeq (densitySpace quantizedScalarTrace) ℕ msp.toUniformSpace _ a :=
    cauchySeq_of_dist_le_two_max_beta msp hβ_pos hβ_tend fun m n ↦
      quantumDensityDist_dyadicBasisSeq_le hβ_pos m n
  have hc_bures : @CauchySeq (densitySpace quantizedScalarTrace) ℕ bsp.toUniformSpace _ a :=
    @UniformContinuous.comp_cauchySeq _ _ msp.toUniformSpace ℕ bsp.toUniformSpace _ _ huc _ hc_qm
  rw [@Metric.cauchySeq_iff _ ℕ bsp.toPseudoMetricSpace _ _ _] at hc_bures
  obtain ⟨N₀, hN₀⟩ := hc_bures 1 zero_lt_one
  have hlt := hN₀ N₀ le_rfl (N₀ + 1) (Nat.le_succ N₀)
  change buresDist quantizedScalarTrace (dyadicBasisSeq N₀) (dyadicBasisSeq (N₀ + 1)) < 1 at hlt
  rw [buresDist_quantizedScalarTrace_dyadicBasisSeq_eq_one
    (Nat.ne_of_lt (Nat.lt_succ_self N₀))] at hlt
  exact lt_irrefl 1 hlt

/-- Scalar (`N = 1`) Theorem `\label{t:non-compact}`:
`(densitySpace quantizedScalarTrace, d_{L_β}^ω)` is not compact. -/
theorem not_compactSpace_quantizedScalar_quantumDensityMetricSpace {β : ℕ → ℝ}
    (hβ_pos : ∀ n, 0 < β n) (hβ_tend : Tendsto β atTop (𝓝 0)) :
    ¬ @CompactSpace (densitySpace quantizedScalarTrace)
      (@UniformSpace.toTopologicalSpace _
        (quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
          (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)).toUniformSpace) := by
  intro hcomp
  let msp := quantumDensityMetricSpace isFaithfulTrace_quantizedScalarTrace
    (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)
  have hcompl : @CompleteSpace (densitySpace quantizedScalarTrace) msp.toUniformSpace :=
    (@completeSpace_iff_isComplete_univ _ msp.toUniformSpace).mpr
      (@IsCompact.isComplete _ msp.toUniformSpace _
        (@isCompact_univ _ msp.toUniformSpace.toTopologicalSpace hcomp))
  let a : ℕ → densitySpace quantizedScalarTrace :=
    fun n ↦ ⟨dyadicBasisSeq n, dyadicBasisSeq_mem_quantizedScalarDensitySpace n⟩
  have hc_qm : @CauchySeq (densitySpace quantizedScalarTrace) ℕ msp.toUniformSpace _ a :=
    cauchySeq_of_dist_le_two_max_beta msp hβ_pos hβ_tend fun m n ↦
      quantumDensityDist_dyadicBasisSeq_le hβ_pos m n
  obtain ⟨f, hf_lim⟩ := @cauchySeq_tendsto_of_complete _ ℕ msp.toUniformSpace _ hcompl _ hc_qm
  have hf0 : f.1 = 0 := by
    ext m
    let χ : C₀(ℕ, ℂ) := natSingleZeroAtInfty m (1 : ℂ)
    let g : C(OnePoint ℕ, ℂ) := unitizationToOnePoint ℕ ℂ (χ : C₀(ℕ, ℂ)⁺¹)
    have hg_mem : g ∈ quantizedScalarFiltration (m + 2) := by
      rw [mem_quantizedScalarFiltration_succ_iff]
      intro k hk
      simp [g, χ, show k ≠ m by omega]
    let bnd : ℕ → ℝ≥0 := fun n ↦
      ⟨(β n)⁻¹ * ‖g - quantizedScalarCondExp n g‖,
        mul_nonneg (inv_nonneg.mpr (hβ_pos n).le) (norm_nonneg _)⟩
    let M : ℝ≥0 := (Finset.range (m + 2)).sup bnd
    have hχ_top : restrictInrLip (quantizedScalarLipSeminorm β) χ < ⊤ := by
      rw [restrictInrLip_apply, quantizedScalarLipSeminorm_apply]
      change quantizedScalarAmbientLipSeminorm β g < ⊤
      rw [quantizedScalarAmbientLipSeminorm_apply]
      refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.coe_lt_top (r := M))
      rcases lt_or_ge n (m + 2) with hn | hn
      · change ENNReal.ofReal (bnd n : ℝ) ≤ (M : ℝ≥0∞)
        rw [ENNReal.ofReal_coe_nnreal]
        exact ENNReal.coe_le_coe.mpr (Finset.le_sup (f := bnd) (Finset.mem_range.mpr hn))
      · have hfix := quantizedScalarCondExp_eq_self_of_mem n
          (monotone_quantizedScalarFiltration hn hg_mem)
        rw [hfix, sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    let C : ℝ := (restrictInrLip (quantizedScalarLipSeminorm β) χ).toReal
    have hconv : Tendsto (fun n ↦ quantumDensityDist (quantizedScalarLipSeminorm β)
        quantizedScalarTrace (dyadicBasisSeq n) f.1) atTop (𝓝 0) := by
      rw [@tendsto_iff_dist_tendsto_zero _ ℕ msp.toPseudoMetricSpace _ _ _] at hf_lim
      exact hf_lim
    have hbound : ∀ n : ℕ,
        ‖densityFunctional quantizedScalarTrace (dyadicBasisSeq n) χ -
            densityFunctional quantizedScalarTrace f.1 χ‖ ≤
          C * quantumDensityDist (quantizedScalarLipSeminorm β) quantizedScalarTrace
            (dyadicBasisSeq n) f.1 := by
      intro n
      let L := restrictInrLip (quantizedScalarLipSeminorm β)
      rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ L χ) with h0 | hpos
      · have hed : L.mongeKantorovichEDist
            (densityFunctional quantizedScalarTrace (dyadicBasisSeq n))
            (densityFunctional quantizedScalarTrace f.1) < ⊤ := by
          rw [← quantumDensityEDist_def]
          exact quantumDensityEDist_lt_top isFaithfulTrace_quantizedScalarTrace.1
            (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)
            (dyadicBasisSeq_mem_quantizedScalarDensitySpace n) f.2
        have heq := L.apply_eq_of_map_eq_zero hed h0.symm
        rw [heq, sub_self, norm_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (quantumDensityDist_nonneg _ _ _ _)
      · have hed_ineq := L.nnnorm_sub_apply_le_mul_mongeKantorovichEDist
          (densityFunctional quantizedScalarTrace (dyadicBasisSeq n))
          (densityFunctional quantizedScalarTrace f.1) hpos hχ_top
        rw [← quantumDensityEDist_def] at hed_ineq
        have hne_top := quantumDensityEDist_ne_top isFaithfulTrace_quantizedScalarTrace.1
          (isQuantumLipschitzTriple_quantizedScalar β hβ_pos hβ_tend)
          (dyadicBasisSeq_mem_quantizedScalarDensitySpace n) f.2
        have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hχ_top.ne hne_top) hed_ineq
        simpa [ENNReal.toReal_mul, C, quantumDensityDist_def] using htoReal
    have hlim_df : Tendsto (fun n ↦ densityFunctional quantizedScalarTrace (dyadicBasisSeq n) χ)
        atTop (𝓝 (densityFunctional quantizedScalarTrace f.1 χ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      simpa using hconv.const_mul C
    have hdf_eq : ∀ g₀ : C₀(ℕ, ℂ),
        densityFunctional quantizedScalarTrace g₀ χ = ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * g₀ m := by
      intro g₀
      rw [densityFunctional_apply, quantizedScalarTrace_apply, tsum_eq_single m]
      · simp [χ]
      · intro k hkm
        simp [χ, hkm]
    have hpt : Tendsto (fun n ↦ dyadicBasisSeq n m) atTop (𝓝 (f.1 m)) := by
      have hscale : (fun n ↦ dyadicBasisSeq n m) = fun n ↦
          (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) *
            densityFunctional quantizedScalarTrace (dyadicBasisSeq n) χ := by
        ext n
        rw [hdf_eq, ← mul_assoc, mul_comm (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ),
          half_pow_mul_two_pow, one_mul]
      have hscale_f : f.1 m = (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) *
          densityFunctional quantizedScalarTrace f.1 χ := by
        rw [hdf_eq, ← mul_assoc, mul_comm (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ),
          half_pow_mul_two_pow, one_mul]
      rw [hscale, hscale_f]
      exact hlim_df.const_mul _
    have hzero : Tendsto (fun n ↦ dyadicBasisSeq n m) atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn ↦ by
        simp only [dyadicBasisSeq_apply, show m ≠ n by omega, ↓reduceIte]
    exact tendsto_nhds_unique hpt hzero
  have htr : quantizedScalarTrace f.1 = 1 := f.2.2
  rw [hf0, map_zero] at htr
  exact zero_ne_one htr

end ScalarQuantizedMetric

end Papers.arxiv_2604_02117
