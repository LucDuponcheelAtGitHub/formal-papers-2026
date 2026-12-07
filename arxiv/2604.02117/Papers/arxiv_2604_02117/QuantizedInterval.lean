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

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2604_02117.AFQuantumMetric
public import Papers.arxiv_2604_02117.QuantumDensityMetric
public import Papers.arxiv_2604_02117.UnitalBures

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basis
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrix-Valued Functions on the Quantized Interval: Algebra and Dyadic Trace

This file formalizes the setup of Section 4.1 ("Matrix-valued functions on the quantized interval")
of `arXiv:2604.02117v2`: non-unitality of $C_0(\mathbb{N}, A)$, matrix-entry extraction maps on
$C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$ and $C_0(\mathbb{N}, M_N(\mathbb{C}))$, the
normalized matrix trace $\frac{1}{N}\mathrm{Tr}$, and the dyadic faithful tracial state
$\omega^N$ on $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$ and $C_0(\mathbb{N}, M_N(\mathbb{C}))$
(together with the $N = 1$ scalar counterparts). The AF filtration, conditional expectations, and
quantum Lipschitz triple are formalized in `Papers/arxiv_2604_02117/QuantizedIntervalCondExp.lean`,
and the amplified conditional-expectation, non-uniform-equivalence, and non-compactness theorems are
formalized in `Papers/arxiv_2604_02117/QuantizedIntervalMetric.lean`.

Note on indexing: the source paper writes $\mathbb{N} = \{1, 2, \dots\}$ and
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$. In Lean, `ℕ = {0, 1, 2, ...}`, so each point `m : ℕ` carries
dyadic weight `2⁻¹ ^ (m + 1)`.

## Main declarations

* `isNonUnital_zeroAtInftyNat`, `quantizedMatrixEntry`, `zeroAtInftyMatrixEntry`: non-unitality of
  $C_0(\mathbb{N}, A)$ and matrix-entry extraction.
* `normMatrixTrace`, `normMatrixTrace_apply`, `normMatrixTrace_one`,
  `isFaithfulTrace_normMatrixTrace`, `opNorm_normMatrixTrace`: normalized matrix trace
  $\frac{1}{N}\mathrm{Tr}$ on $M_N(\mathbb{C})$.
* `quantizedUnitizedTrace`, `quantizedUnitizedTrace_apply`, `quantizedUnitizedTrace_one`,
  `isFaithfulTrace_quantizedUnitizedTrace`, `opNorm_quantizedUnitizedTrace`: faithful tracial
  state $\omega^N$ on $C(\overline{\mathbb{N}}, M_N(\mathbb{C}))$.
* `quantizedTrace`, `quantizedTrace_apply`, `isFaithfulTrace_quantizedTrace`,
  `opNorm_quantizedTrace`: faithful trace $\omega^N$ on $C_0(\mathbb{N}, M_N(\mathbb{C}))$.
* `quantizedScalarUnitizedTrace`, `quantizedScalarTrace`: scalar ($N = 1$) faithful dyadic traces on
  $C(\overline{\mathbb{N}}, \mathbb{C})$ and $C_0(\mathbb{N}, \mathbb{C})$.

## Source correspondence

Formalizes the algebraic and trace setup of Section 4.1 of
`arXiv:2604.02117v2` (`main2.tex`, lines 1106–1162):
* `isNonUnital_zeroAtInftyNat`, `quantizedMatrixEntry`, `zeroAtInftyMatrixEntry`
* `normMatrixTrace`, `quantizedUnitizedTrace`, `quantizedTrace`,
  `quantizedScalarUnitizedTrace`, `quantizedScalarTrace`

## Formalization Notes

None in this algebraic/trace setup module (see `QuantizedIntervalMetric.lean` and
`README.md#formalization-notes` for
errata in Proposition `\label{p:amplified-cond-exp}` and the minimal unitization discussion).
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction ComplexOrder ComplexStarModule CStarAlgebra ENNReal
  Matrix NNReal OnePoint ZeroAtInfty

namespace Papers.arxiv_2604_02117

open scoped PointwiseOrder

section HelperSeries

private lemma dyadic_complex_eq_ofReal (m : ℕ) :
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) = (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_dyadic_complex (m : ℕ) :
    ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)‖ = (2 : ℝ)⁻¹ ^ (m + 1) := by
  rw [dyadic_complex_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma dyadic_complex_nonneg (m : ℕ) :
    (0 : ℂ) ≤ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) := by
  rw [dyadic_complex_eq_ofReal]
  exact Complex.zero_le_real.mpr (by positivity)

private lemma dyadic_complex_ne_zero (m : ℕ) :
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) ≠ 0 := by
  rw [dyadic_complex_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Summability of the dyadic weights `2⁻¹ ^ (m + 1)`. -/
lemma summable_half_pow_succ : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1)) := by
  simpa [pow_succ'] using
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left (2 : ℝ)⁻¹

/-- Sum of all dyadic weights `2⁻¹ ^ (m + 1)` equals `1`. -/
lemma tsum_half_pow_succ : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) = 1 := by
  have hgeom : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m = 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hmul : ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := by
    simp only [pow_succ', tsum_mul_left]
  rw [hmul, hgeom]
  norm_num

/-- Complex summability of the dyadic weights `((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)`. -/
lemma summable_complex_half_pow_succ :
    Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)) := by
  have hcoe : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)) =
      fun m : ℕ ↦ (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) :=
    funext dyadic_complex_eq_ofReal
  rw [hcoe, Complex.summable_ofReal]
  exact summable_half_pow_succ

/-- Complex sum of all dyadic weights `((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)` equals `1`. -/
lemma tsum_complex_half_pow_succ :
    ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) = 1 := by
  have hcoe : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ)) =
      fun m : ℕ ↦ (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) :=
    funext dyadic_complex_eq_ofReal
  rw [hcoe, ← Complex.ofReal_tsum, tsum_half_pow_succ, Complex.ofReal_one]

private lemma complex_tsum_nonneg {f : ℕ → ℂ} (hs : Summable f) (hf : ∀ m, 0 ≤ f m) :
    0 ≤ ∑' m : ℕ, f m := by
  have hre : 0 ≤ (∑' m : ℕ, f m).re := by
    rw [Complex.re_tsum hs]
    exact tsum_nonneg fun m ↦ (Complex.le_def.mp (hf m)).1
  have him_zero : (fun m : ℕ ↦ (f m).im) = fun _ ↦ 0 :=
    funext fun m ↦ (Complex.le_def.mp (hf m)).2.symm
  have him : (∑' m : ℕ, f m).im = 0 := by
    rw [Complex.im_tsum hs, him_zero, tsum_zero]
  exact Complex.le_def.mpr ⟨hre, him.symm⟩

private lemma complex_tsum_eq_zero_iff_of_nonneg {f : ℕ → ℂ} (hs : Summable f)
    (hf : ∀ m, 0 ≤ f m) : ∑' m : ℕ, f m = 0 ↔ ∀ m, f m = 0 := by
  refine ⟨fun h0 m ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hre0 : ∑' k : ℕ, (f k).re = 0 := by
    rw [← Complex.re_tsum hs, h0, Complex.zero_re]
  have hre_le : (f m).re ≤ 0 := by
    calc (f m).re ≤ ∑' k : ℕ, (f k).re :=
          (Complex.reCLM.summable hs).le_tsum m fun k _ ↦ (Complex.le_def.mp (hf k)).1
      _ = 0 := hre0
  have hre_k : (f m).re = 0 := le_antisymm hre_le (Complex.le_def.mp (hf m)).1
  exact Complex.ext hre_k (Complex.le_def.mp (hf m)).2.symm

end HelperSeries

section NonUnitalAndEntries

/-- Single-point indicator function `k ↦ if k = m then a else 0` in `C₀(ℕ, A)`. -/
def natSingleZeroAtInfty {A : Type*} [TopologicalSpace A] [Zero A] (m : ℕ) (a : A) :
    C₀(ℕ, A) where
  toFun k := if k = m then a else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    refine tendsto_nhds.mpr fun U _ h0U ↦ ?_
    filter_upwards [(Set.finite_singleton m).isCompact.compl_mem_cocompact] with k hk
    have hkm : k ≠ m := by simpa using hk
    simpa [hkm] using h0U

/-- Evaluation formula for `natSingleZeroAtInfty`. -/
@[simp]
lemma natSingleZeroAtInfty_apply {A : Type*} [TopologicalSpace A] [Zero A]
    (m : ℕ) (a : A) (k : ℕ) :
    natSingleZeroAtInfty m a k = if k = m then a else 0 := by rfl

/-- `natSingleZeroAtInfty m H` is self-adjoint whenever `H` is self-adjoint. -/
lemma isSelfAdjoint_natSingleZeroAtInfty {A : Type*} [NonUnitalCStarAlgebra A]
    (m : ℕ) {H : A} (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (natSingleZeroAtInfty m H) := by
  ext k
  by_cases hkm : k = m
  · simp [hkm, hH.star_eq]
  · simp [hkm]

/-- For any nontrivial unital C⋆-algebra `A`, `C₀(ℕ, A)` is genuinely non-unital. -/
theorem isNonUnital_zeroAtInftyNat (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    IsNonUnital C₀(ℕ, A) := by
  rintro ⟨e, he⟩
  have hnorm1 : ∀ m : ℕ, ‖e m‖ = 1 := fun m ↦ by
    have hmul := congrArg (fun f : C₀(ℕ, A) ↦ f m) (he (natSingleZeroAtInfty m (1 : A))).1
    simp only [mul_apply, natSingleZeroAtInfty_apply, ↓reduceIte, mul_one] at hmul
    rw [hmul, norm_one]
  have hlim : Tendsto (fun m : ℕ ↦ ‖e m‖) atTop (𝓝 0) := by
    simpa [cocompact_eq_atTop] using (tendsto_zero_iff_norm_tendsto_zero.mp e.zero_at_infty')
  have hlim1 : Tendsto (fun m : ℕ ↦ ‖e m‖) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun m ↦ (hnorm1 m).symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim)

/-- Entry extraction `f ↦ f_{j,k}` on `C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)`. -/
noncomputable def quantizedMatrixEntry (N : ℕ) (j k : Fin N) :
    C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] C(OnePoint ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun x ↦ f x j k
          continuous_toFun := by
            refine (continuous_apply k).comp ((continuous_apply j).comp ?_)
            exact f.continuous }
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    1
    fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
      exact (CStarMatrix.norm_entry_le_norm (M := f x) (i := j) (j := k)).trans
        (f.norm_coe_le_norm x)

/-- Evaluation formula for `quantizedMatrixEntry`. -/
@[simp, grind =]
theorem quantizedMatrixEntry_apply (N : ℕ) (j k : Fin N)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (x : OnePoint ℕ) :
    quantizedMatrixEntry N j k f x = f x j k := by rfl

/-- Action of `quantizedMatrixEntry` on `1`. -/
@[simp]
theorem quantizedMatrixEntry_one (N : ℕ) (j k : Fin N) :
    quantizedMatrixEntry N j k (1 : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) =
      if j = k then 1 else 0 := by
  ext x
  by_cases hjk : j = k
  · subst hjk
    simp [CStarMatrix.one_apply_eq]
  · simp [hjk, CStarMatrix.one_apply_ne hjk]

/-- Entry extraction sends `star f` at `(j, k)` to `star` of entry `(k, j)` of `f`. -/
@[simp]
theorem quantizedMatrixEntry_star (N : ℕ) (j k : Fin N)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedMatrixEntry N j k (star f) = star (quantizedMatrixEntry N k j f) := by
  ext x
  simp [CStarMatrix.star_apply]

/-- Entry extraction is contractive: `‖quantizedMatrixEntry N j k f‖ ≤ ‖f‖`. -/
theorem norm_quantizedMatrixEntry_le (N : ℕ) (j k : Fin N)
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    ‖quantizedMatrixEntry N j k f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  exact (CStarMatrix.norm_entry_le_norm (M := f x) (i := j) (j := k)).trans
    (f.norm_coe_le_norm x)

/-- Entry extraction `f ↦ f_{j,k}` on `C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)`. -/
noncomputable def zeroAtInftyMatrixEntry (N : ℕ) (j k : Fin N) :
    C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun m ↦ f m j k
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero (fun m ↦ norm_nonneg _)
              (fun m ↦ CStarMatrix.norm_entry_le_norm (M := f m) (i := j) (j := k)) ?_
            exact tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty' }
      map_add' := fun f g ↦ by ext m; simp
      map_smul' := fun c f ↦ by ext m; simp }
    1
    fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro m
      exact (CStarMatrix.norm_entry_le_norm (M := f m) (i := j) (j := k)).trans
        (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f) ▸ f.toBCF.norm_coe_le_norm m)

/-- Evaluation formula for `zeroAtInftyMatrixEntry`. -/
@[simp, grind =]
theorem zeroAtInftyMatrixEntry_apply (N : ℕ) (j k : Fin N)
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) (m : ℕ) :
    zeroAtInftyMatrixEntry N j k f m = f m j k := by rfl

/-- Compatibility between `zeroAtInftyToOnePoint` and matrix entry extraction. -/
@[simp]
theorem quantizedMatrixEntry_zeroAtInftyToOnePoint (N : ℕ) (j k : Fin N)
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedMatrixEntry N j k (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) f) =
      zeroAtInftyToOnePoint ℕ ℂ (zeroAtInftyMatrixEntry N j k f) := by
  ext x
  induction x using OnePoint.rec <;> simp

end NonUnitalAndEntries

section Traces

/-- The normalized matrix trace `(1 / N) Tr` on `M_N(ℂ)` as a positive continuous linear
functional. -/
noncomputable def normMatrixTrace (N : ℕ) :
    CStarMatrix (Fin N) (Fin N) ℂ →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    { toFun := fun M ↦ ((N : ℂ)⁻¹ * ∑ i : Fin N, M i i)
      map_add' := fun M K ↦ by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c M ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring
      cont := by fun_prop }
    fun M hM ↦ by
      obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
      have htr : ∑ i : Fin N, (star R * R) i i = ∑ i : Fin N, ∑ j : Fin N, star (R j i) * R j i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [CStarMatrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [CStarMatrix.star_apply]
      change 0 ≤ (N : ℂ)⁻¹ * ∑ i : Fin N, (star R * R) i i
      rw [htr, show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact mul_nonneg (Complex.zero_le_real.mpr (by positivity))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ star_mul_self_nonneg (R j i))

/-- Evaluation formula for `normMatrixTrace`. -/
@[simp, grind =]
theorem normMatrixTrace_apply (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    normMatrixTrace N M = (N : ℂ)⁻¹ * ∑ i : Fin N, M i i := by rfl

/-- `normMatrixTrace N` agrees with `(N : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace`. -/
theorem normMatrixTrace_eq_trace (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    normMatrixTrace N M = (N : ℂ)⁻¹ * (CStarMatrix.ofMatrix.symm M).trace := by rfl

/-- The normalized matrix trace is unital (`normMatrixTrace N 1 = 1`). -/
theorem normMatrixTrace_one (N : ℕ) [NeZero N] :
    normMatrixTrace N (1 : CStarMatrix (Fin N) (Fin N) ℂ) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [normMatrixTrace_apply, CStarMatrix.one_apply_eq, hN]

/-- The normalized matrix trace is a faithful trace on `M_N(ℂ)`. -/
theorem isFaithfulTrace_normMatrixTrace (N : ℕ) [NeZero N] :
    IsFaithfulTrace (normMatrixTrace N) := by
  refine ⟨fun M K ↦ ?_, fun M hM h0 ↦ ?_⟩
  · simp only [normMatrixTrace_eq_trace, CStarMatrix.ofMatrix_symm_mul]
    rw [Matrix.trace_mul_comm]
  · obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have htr : ∑ i : Fin N, (star R * R) i i = ∑ i : Fin N, ∑ j : Fin N, star (R j i) * R j i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [CStarMatrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [CStarMatrix.star_apply]
    rw [normMatrixTrace_apply, htr] at h0
    have hN : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have hsum0 : ∑ i : Fin N, ∑ j : Fin N, star (R j i) * R j i = 0 :=
      (mul_eq_zero.mp h0).resolve_left hN
    have hre0 : ∑ i : Fin N, ∑ j : Fin N, (star (R j i) * R j i).re = 0 := by
      simpa [Complex.re_sum] using congrArg Complex.re hsum0
    have hterm_nonneg : ∀ j i : Fin N, 0 ≤ (star (R j i) * R j i).re := fun j i ↦ by
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
      positivity
    have hR0 : ∀ j i : Fin N, R j i = 0 := fun j i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nonneg j' i')).mp hre0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j' _ ↦ hterm_nonneg j' i)).mp hi j (Finset.mem_univ j)
      rw [Complex.star_def, Complex.conj_mul'] at hj
      norm_cast at hj
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hReq : R = 0 := by ext j i; exact hR0 j i
    simp [hReq]

/-- The operator norm of `normMatrixTrace N` is `1`. -/
@[simp]
theorem opNorm_normMatrixTrace (N : ℕ) [NeZero N] :
    ‖(normMatrixTrace N : CStarMatrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ)‖ = 1 := by
  have h1 := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one (normMatrixTrace N)
  rw [normMatrixTrace_one] at h1
  exact Complex.ofReal_injective h1

private lemma normMatrixTrace_norm_le (N : ℕ) [NeZero N] (M : CStarMatrix (Fin N) (Fin N) ℂ) :
    ‖normMatrixTrace N M‖ ≤ ‖M‖ := by
  simpa [opNorm_normMatrixTrace N] using
    (normMatrixTrace N : CStarMatrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ).le_opNorm M

/-- Summability of the defining series for `quantizedUnitizedTrace N f`. -/
lemma summable_quantizedUnitizedTrace_terms (N : ℕ) [NeZero N]
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ))) := by
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖f‖) fun m ↦ ?_
  rw [norm_mul, norm_dyadic_complex]
  exact mul_le_mul_of_nonneg_left
    ((normMatrixTrace_norm_le N _).trans (f.norm_coe_le_norm (m : OnePoint ℕ))) (by positivity)

/-- The dyadic faithful tracial state `ω^N` on `C(OnePoint ℕ, M_N(ℂ))`. -/
noncomputable def quantizedUnitizedTrace (N : ℕ) [NeZero N] :
    C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (LinearMap.mkContinuous
      { toFun := fun f ↦
          ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ))
        map_add' := fun f g ↦ by
          simp only [ContinuousMap.add_apply, map_add, mul_add]
          exact (summable_quantizedUnitizedTrace_terms N f).tsum_add
            (summable_quantizedUnitizedTrace_terms N g)
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
          have hmul : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
              (c * normMatrixTrace N (f (m : OnePoint ℕ)))) =
              fun m : ℕ ↦ c * (((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
                normMatrixTrace N (f (m : OnePoint ℕ))) := by
            ext m; ring
          rw [hmul, tsum_mul_left] }
      1
      fun f ↦ by
        rw [one_mul]
        refine (norm_tsum_le_tsum_norm (summable_quantizedUnitizedTrace_terms N f).norm).trans ?_
        calc ∑' m : ℕ, ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ))‖
            ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * ‖f‖ := by
              refine Summable.tsum_le_tsum (fun m ↦ ?_)
                (summable_quantizedUnitizedTrace_terms N f).norm
                (summable_half_pow_succ.mul_right ‖f‖)
              rw [norm_mul, norm_dyadic_complex]
              exact mul_le_mul_of_nonneg_left
                ((normMatrixTrace_norm_le N _).trans (f.norm_coe_le_norm (m : OnePoint ℕ)))
                (by positivity)
          _ = ‖f‖ := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])
    fun f hf ↦ by
      refine complex_tsum_nonneg (summable_quantizedUnitizedTrace_terms N f) fun m ↦ ?_
      exact mul_nonneg (dyadic_complex_nonneg m)
        ((normMatrixTrace N).map_nonneg (hf (m : OnePoint ℕ)))

/-- Evaluation formula for `quantizedUnitizedTrace`. -/
theorem quantizedUnitizedTrace_apply (N : ℕ) [NeZero N]
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedUnitizedTrace N f =
      ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ)) := by rfl

/-- `quantizedUnitizedTrace N` evaluates to `1` at `1`. -/
@[simp]
theorem quantizedUnitizedTrace_one (N : ℕ) [NeZero N] :
    quantizedUnitizedTrace N (1 : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) = 1 := by
  simp only [quantizedUnitizedTrace_apply, ContinuousMap.one_apply, normMatrixTrace_one, mul_one]
  exact tsum_complex_half_pow_succ

/-- `quantizedUnitizedTrace N` is a faithful trace on `C(OnePoint ℕ, M_N(ℂ))`. -/
theorem isFaithfulTrace_quantizedUnitizedTrace (N : ℕ) [NeZero N] :
    IsFaithfulTrace (quantizedUnitizedTrace N) := by
  have hft := isFaithfulTrace_normMatrixTrace N
  refine ⟨fun f g ↦ ?_, fun f hf h0 ↦ ?_⟩
  · simp only [quantizedUnitizedTrace_apply, ContinuousMap.mul_apply]
    congr 1 with m
    rw [hft.1]
  · have hterm_nonneg : ∀ m : ℕ, 0 ≤ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
        normMatrixTrace N (f (m : OnePoint ℕ)) := fun m ↦
      mul_nonneg (dyadic_complex_nonneg m) ((normMatrixTrace N).map_nonneg (hf (m : OnePoint ℕ)))
    have hterm0 : ∀ m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
        normMatrixTrace N (f (m : OnePoint ℕ)) = 0 :=
      (complex_tsum_eq_zero_iff_of_nonneg (summable_quantizedUnitizedTrace_terms N f)
        hterm_nonneg).mp h0
    have hnat0 : ∀ m : ℕ, f (m : OnePoint ℕ) = 0 := fun m ↦ by
      exact hft.2 _ (hf (m : OnePoint ℕ))
        ((mul_eq_zero.mp (hterm0 m)).resolve_left (dyadic_complex_ne_zero m))
    have hlim : Tendsto (fun m : ℕ ↦ f (m : OnePoint ℕ)) atTop (𝓝 (f ∞)) :=
      (OnePoint.continuous_iff_from_nat f).mp f.continuous
    have hlim0 : Tendsto (fun m : ℕ ↦ f (m : OnePoint ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ (hnat0 m).symm
    have hinfty0 : f ∞ = 0 := tendsto_nhds_unique hlim hlim0
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact hinfty0
    | coe m => exact hnat0 m

/-- The operator norm of `quantizedUnitizedTrace N` is `1`. -/
@[simp]
theorem opNorm_quantizedUnitizedTrace (N : ℕ) [NeZero N] :
    ‖(quantizedUnitizedTrace N :
      C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ)‖ = 1 := by
  have h1 := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one (quantizedUnitizedTrace N)
  rw [quantizedUnitizedTrace_one] at h1
  exact Complex.ofReal_injective h1

/-- The dyadic faithful trace `ω^N` on `C₀(ℕ, M_N(ℂ))`. -/
noncomputable def quantizedTrace (N : ℕ) [NeZero N] :
    C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →P[ℂ] ℂ :=
  (quantizedUnitizedTrace N).comp
    (PositiveContinuousLinearMap.ofClass
      (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)))

/-- Definitional unfolding of `quantizedTrace N`. -/
theorem quantizedTrace_def (N : ℕ) [NeZero N] :
    quantizedTrace N =
      (quantizedUnitizedTrace N).comp
        (PositiveContinuousLinearMap.ofClass
          (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ))) := by rfl

/-- Evaluation formula for `quantizedTrace`. -/
theorem quantizedTrace_apply (N : ℕ) [NeZero N]
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedTrace N f =
      ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f m) := by
  rw [quantizedTrace_def]
  change quantizedUnitizedTrace N
    (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) f) = _
  simp [quantizedUnitizedTrace_apply]

/-- `quantizedTrace N` is a faithful trace on `C₀(ℕ, M_N(ℂ))`. -/
theorem isFaithfulTrace_quantizedTrace (N : ℕ) [NeZero N] :
    IsFaithfulTrace (quantizedTrace N) := by
  have hft := isFaithfulTrace_quantizedUnitizedTrace N
  rw [quantizedTrace_def]
  refine ⟨fun f g ↦ ?_, fun f hf h0 ↦ ?_⟩
  · change quantizedUnitizedTrace N (zeroAtInftyToOnePoint ℕ _ (f * g)) =
      quantizedUnitizedTrace N (zeroAtInftyToOnePoint ℕ _ (g * f))
    rw [map_mul (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)),
      map_mul (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)), hft.1]
  · have hf' : 0 ≤ zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) f :=
      map_nonneg (zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ)) hf
    have hz : zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) f =
        zeroAtInftyToOnePoint ℕ (CStarMatrix (Fin N) (Fin N) ℂ) 0 := by
      rw [map_zero]
      exact hft.2 _ hf' h0
    exact isometry_zeroAtInftyToOnePoint.injective hz

/-- Summability of the defining series for `quantizedTrace N f`. -/
lemma summable_quantizedTrace_terms (N : ℕ) [NeZero N]
    (f : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f m)) := by
  simpa using summable_quantizedUnitizedTrace_terms N (zeroAtInftyToOnePoint ℕ _ f)

/-- The operator norm of `quantizedTrace N` is `1`. -/
@[simp]
theorem opNorm_quantizedTrace (N : ℕ) [NeZero N] :
    ‖(quantizedTrace N : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    calc ‖quantizedTrace N f‖
        = ‖quantizedUnitizedTrace N (zeroAtInftyToOnePoint ℕ _ f)‖ := by
          rw [quantizedTrace_def]; rfl
      _ ≤ ‖(quantizedUnitizedTrace N :
            C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ)‖ *
          ‖zeroAtInftyToOnePoint ℕ _ f‖ :=
          (quantizedUnitizedTrace N :
            C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ).le_opNorm _
      _ = ‖f‖ := by
          rw [opNorm_quantizedUnitizedTrace, one_mul,
            isometry_zeroAtInftyToOnePoint.norm_map_of_map_zero (map_zero _)]
  · have hlim : Tendsto (fun K : ℕ ↦
        (1 : ℝ) - (2 : ℝ)⁻¹ ^ K) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun K ↦ ?_
    let eK : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) :=
      { toFun := fun m ↦ if m < K then 1 else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          refine tendsto_nhds.mpr fun U _ h0U ↦ ?_
          filter_upwards [(Set.finite_lt_nat K).isCompact.compl_mem_cocompact] with m hm
          have hmk : ¬ m < K := by simpa using hm
          simpa [hmk] using h0U }
    have heK_norm : ‖eK‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le zero_le_one]
      intro m
      change ‖if m < K then (1 : CStarMatrix (Fin N) (Fin N) ℂ) else 0‖ ≤ 1
      split_ifs <;> simp
    have heK_val : quantizedTrace N eK =
        ((1 - (2 : ℝ)⁻¹ ^ K : ℝ) : ℂ) := by
      rw [quantizedTrace_apply]
      have hterm : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (eK m)) =
          fun m : ℕ ↦ if m < K then (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) else 0 := by
        ext m
        change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) *
            normMatrixTrace N (if m < K then (1 : CStarMatrix (Fin N) (Fin N) ℂ) else 0) = _
        rw [dyadic_complex_eq_ofReal]
        split_ifs with hmk <;> simp
      rw [hterm, tsum_eq_sum (s := Finset.range K) fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm
        exact ite_eq_right (not_lt.mpr hm)]
      have hgeo : ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (m + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
        have h0 : ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ m = 2 * (1 - (2 : ℝ)⁻¹ ^ K) := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          ring
        calc ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (m + 1)
            = (2 : ℝ)⁻¹ * ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ m := by
              simp only [pow_succ', ← Finset.mul_sum]
          _ = 1 - (2 : ℝ)⁻¹ ^ K := by rw [h0]; ring
      have hsum_range :
          ∑ m ∈ Finset.range K, (if m < K then (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) else 0) =
            ∑ m ∈ Finset.range K, (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
      rw [hsum_range, ← Complex.ofReal_sum, hgeo]
    have hnorm_le : ‖quantizedTrace N eK‖ ≤
        ‖(quantizedTrace N : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ)‖ * ‖eK‖ :=
      (quantizedTrace N : C₀(ℕ, CStarMatrix (Fin N) (Fin N) ℂ) →L[ℂ] ℂ).le_opNorm eK
    have hval_norm : ‖quantizedTrace N eK‖ = |(1 : ℝ) - (2 : ℝ)⁻¹ ^ K| := by
      rw [heK_val, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ (1 : ℝ) - (2 : ℝ)⁻¹ ^ K := by
      have hle : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    rw [hval_norm, abs_of_nonneg hnonneg] at hnorm_le
    exact hnorm_le.trans (mul_le_of_le_one_right (norm_nonneg _) heK_norm)

end Traces

section ScalarTraces

/-- Summability of the defining series for `quantizedScalarUnitizedTrace f`. -/
lemma summable_quantizedScalarUnitizedTrace_terms (f : C(OnePoint ℕ, ℂ)) :
    Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ)) := by
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖f‖) fun m ↦ ?_
  rw [norm_mul, norm_dyadic_complex]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (m : OnePoint ℕ)) (by positivity)

/-- The scalar (`N = 1`) dyadic faithful tracial state `ω` on `C(OnePoint ℕ, ℂ)`. -/
noncomputable def quantizedScalarUnitizedTrace : C(OnePoint ℕ, ℂ) →P[ℂ] ℂ :=
  PositiveContinuousLinearMap.mk₀
    (LinearMap.mkContinuous
      { toFun := fun f ↦
          ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ)
        map_add' := fun f g ↦ by
          simp only [ContinuousMap.add_apply, mul_add]
          exact (summable_quantizedScalarUnitizedTrace_terms f).tsum_add
            (summable_quantizedScalarUnitizedTrace_terms g)
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hmul : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (c * f (m : OnePoint ℕ))) =
              fun m : ℕ ↦ c * (((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ)) := by
            ext m; ring
          rw [hmul, tsum_mul_left] }
      1
      fun f ↦ by
        rw [one_mul]
        refine (norm_tsum_le_tsum_norm
          (summable_quantizedScalarUnitizedTrace_terms f).norm).trans ?_
        calc ∑' m : ℕ, ‖((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ)‖
            ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) * ‖f‖ := by
              refine Summable.tsum_le_tsum (fun m ↦ ?_)
                (summable_quantizedScalarUnitizedTrace_terms f).norm
                (summable_half_pow_succ.mul_right ‖f‖)
              rw [norm_mul, norm_dyadic_complex]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (m : OnePoint ℕ)) (by positivity)
          _ = ‖f‖ := by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])
    fun f hf ↦ by
      refine complex_tsum_nonneg (summable_quantizedScalarUnitizedTrace_terms f) fun m ↦ ?_
      exact mul_nonneg (dyadic_complex_nonneg m) (hf (m : OnePoint ℕ))

/-- Evaluation formula for `quantizedScalarUnitizedTrace`. -/
@[simp]
theorem quantizedScalarUnitizedTrace_apply (f : C(OnePoint ℕ, ℂ)) :
    quantizedScalarUnitizedTrace f =
      ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ) := by rfl

/-- `quantizedScalarUnitizedTrace` evaluates to `1` at `1`. -/
theorem quantizedScalarUnitizedTrace_one :
    quantizedScalarUnitizedTrace (1 : C(OnePoint ℕ, ℂ)) = 1 := by
  simp only [quantizedScalarUnitizedTrace_apply, ContinuousMap.one_apply, mul_one]
  exact tsum_complex_half_pow_succ

/-- `quantizedScalarUnitizedTrace` is a faithful trace on `C(OnePoint ℕ, ℂ)`. -/
theorem isFaithfulTrace_quantizedScalarUnitizedTrace :
    IsFaithfulTrace quantizedScalarUnitizedTrace := by
  refine ⟨fun f g ↦ ?_, fun f hf h0 ↦ ?_⟩
  · simp only [quantizedScalarUnitizedTrace_apply, ContinuousMap.mul_apply]
    congr 1 with m
    ring
  · have hterm_nonneg : ∀ m : ℕ,
        0 ≤ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ) := fun m ↦
      mul_nonneg (dyadic_complex_nonneg m) (hf (m : OnePoint ℕ))
    have hterm0 : ∀ m : ℕ,
        ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f (m : OnePoint ℕ) = 0 :=
      (complex_tsum_eq_zero_iff_of_nonneg (summable_quantizedScalarUnitizedTrace_terms f)
        hterm_nonneg).mp h0
    have hnat0 : ∀ m : ℕ, f (m : OnePoint ℕ) = 0 := fun m ↦
      (mul_eq_zero.mp (hterm0 m)).resolve_left (dyadic_complex_ne_zero m)
    have hlim : Tendsto (fun m : ℕ ↦ f (m : OnePoint ℕ)) atTop (𝓝 (f ∞)) :=
      (OnePoint.continuous_iff_from_nat f).mp f.continuous
    have hlim0 : Tendsto (fun m : ℕ ↦ f (m : OnePoint ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ (hnat0 m).symm
    have hinfty0 : f ∞ = 0 := tendsto_nhds_unique hlim hlim0
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using OnePoint.rec with
    | infty => exact hinfty0
    | coe m => exact hnat0 m

/-- The operator norm of `quantizedScalarUnitizedTrace` is `1`. -/
@[simp]
theorem opNorm_quantizedScalarUnitizedTrace :
    ‖(quantizedScalarUnitizedTrace : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ)‖ = 1 := by
  have h1 := PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one quantizedScalarUnitizedTrace
  rw [quantizedScalarUnitizedTrace_one] at h1
  exact Complex.ofReal_injective h1

/-- `quantizedUnitizedTrace N` expressed via the normalized sum of diagonal scalar traces. -/
theorem quantizedUnitizedTrace_eq_sum_entries (N : ℕ) [NeZero N]
    (f : C(OnePoint ℕ, CStarMatrix (Fin N) (Fin N) ℂ)) :
    quantizedUnitizedTrace N f =
      (N : ℂ)⁻¹ * ∑ i : Fin N, quantizedScalarUnitizedTrace (quantizedMatrixEntry N i i f) := by
  rw [quantizedUnitizedTrace_apply]
  have hterm : (fun m : ℕ ↦
      ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * normMatrixTrace N (f (m : OnePoint ℕ))) =
      fun m : ℕ ↦ (N : ℂ)⁻¹ * ∑ i : Fin N,
        ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * quantizedMatrixEntry N i i f (m : OnePoint ℕ) := by
    ext m
    simp only [normMatrixTrace_apply, quantizedMatrixEntry_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm, tsum_mul_left, Summable.tsum_finsetSum fun i _ ↦
    summable_quantizedScalarUnitizedTrace_terms (quantizedMatrixEntry N i i f)]
  rfl

/-- At `N = 1`, `quantizedUnitizedTrace 1` agrees with `quantizedScalarUnitizedTrace` on entry
`(0, 0)`. -/
theorem quantizedUnitizedTrace_one_eq_scalar
    (f : C(OnePoint ℕ, CStarMatrix (Fin 1) (Fin 1) ℂ)) :
    quantizedUnitizedTrace 1 f =
      quantizedScalarUnitizedTrace (quantizedMatrixEntry 1 0 0 f) := by
  rw [quantizedUnitizedTrace_eq_sum_entries]
  simp

/-- The scalar (`N = 1`) dyadic faithful trace `ω` on `C₀(ℕ, ℂ)`. -/
noncomputable def quantizedScalarTrace : C₀(ℕ, ℂ) →P[ℂ] ℂ :=
  quantizedScalarUnitizedTrace.comp
    (PositiveContinuousLinearMap.ofClass (zeroAtInftyToOnePoint ℕ ℂ))

/-- Definitional unfolding of `quantizedScalarTrace`. -/
theorem quantizedScalarTrace_def :
    quantizedScalarTrace =
      quantizedScalarUnitizedTrace.comp
        (PositiveContinuousLinearMap.ofClass (zeroAtInftyToOnePoint ℕ ℂ)) := by rfl

/-- Evaluation formula for `quantizedScalarTrace`. -/
theorem quantizedScalarTrace_apply (f : C₀(ℕ, ℂ)) :
    quantizedScalarTrace f = ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f m := by
  rw [quantizedScalarTrace_def]
  change quantizedScalarUnitizedTrace (zeroAtInftyToOnePoint ℕ ℂ f) = _
  simp [quantizedScalarUnitizedTrace_apply]

/-- `quantizedScalarTrace` is a faithful trace on `C₀(ℕ, ℂ)`. -/
theorem isFaithfulTrace_quantizedScalarTrace :
    IsFaithfulTrace quantizedScalarTrace := by
  have hft := isFaithfulTrace_quantizedScalarUnitizedTrace
  rw [quantizedScalarTrace_def]
  refine ⟨fun f g ↦ ?_, fun f hf h0 ↦ ?_⟩
  · change quantizedScalarUnitizedTrace (zeroAtInftyToOnePoint ℕ ℂ (f * g)) =
      quantizedScalarUnitizedTrace (zeroAtInftyToOnePoint ℕ ℂ (g * f))
    rw [map_mul (zeroAtInftyToOnePoint ℕ ℂ), map_mul (zeroAtInftyToOnePoint ℕ ℂ), hft.1]
  · have hf' : 0 ≤ zeroAtInftyToOnePoint ℕ ℂ f :=
      map_nonneg (zeroAtInftyToOnePoint ℕ ℂ) hf
    have hz : zeroAtInftyToOnePoint ℕ ℂ f = zeroAtInftyToOnePoint ℕ ℂ 0 := by
      rw [map_zero]
      exact hft.2 _ hf' h0
    exact isometry_zeroAtInftyToOnePoint.injective hz

/-- Summability of the defining series for `quantizedScalarTrace f`. -/
lemma summable_quantizedScalarTrace_terms (f : C₀(ℕ, ℂ)) :
    Summable (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * f m) := by
  simpa using summable_quantizedScalarUnitizedTrace_terms (zeroAtInftyToOnePoint ℕ ℂ f)

/-- The operator norm of `quantizedScalarTrace` is `1`. -/
@[simp]
theorem opNorm_quantizedScalarTrace :
    ‖(quantizedScalarTrace : C₀(ℕ, ℂ) →L[ℂ] ℂ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    calc ‖quantizedScalarTrace f‖
        = ‖quantizedScalarUnitizedTrace (zeroAtInftyToOnePoint ℕ ℂ f)‖ := by
          rw [quantizedScalarTrace_def]; rfl
      _ ≤ ‖(quantizedScalarUnitizedTrace : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ)‖ *
          ‖zeroAtInftyToOnePoint ℕ ℂ f‖ :=
          (quantizedScalarUnitizedTrace : C(OnePoint ℕ, ℂ) →L[ℂ] ℂ).le_opNorm _
      _ = ‖f‖ := by
          rw [opNorm_quantizedScalarUnitizedTrace, one_mul,
            isometry_zeroAtInftyToOnePoint.norm_map_of_map_zero (map_zero _)]
  · have hlim : Tendsto (fun K : ℕ ↦ (1 : ℝ) - (2 : ℝ)⁻¹ ^ K) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
    refine le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun K ↦ ?_
    let eK : C₀(ℕ, ℂ) :=
      { toFun := fun m ↦ if m < K then 1 else 0
        continuous_toFun := continuous_of_discreteTopology
        zero_at_infty' := by
          refine tendsto_nhds.mpr fun U _ h0U ↦ ?_
          filter_upwards [(Set.finite_lt_nat K).isCompact.compl_mem_cocompact] with m hm
          have hmk : ¬ m < K := by simpa using hm
          simpa [hmk] using h0U }
    have heK_norm : ‖eK‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le zero_le_one]
      intro m
      change ‖if m < K then (1 : ℂ) else 0‖ ≤ 1
      split_ifs <;> simp
    have heK_val : quantizedScalarTrace eK = ((1 - (2 : ℝ)⁻¹ ^ K : ℝ) : ℂ) := by
      rw [quantizedScalarTrace_apply]
      have hterm : (fun m : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * eK m) =
          fun m : ℕ ↦ if m < K then (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) else 0 := by
        ext m
        change ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (if m < K then (1 : ℂ) else 0) = _
        rw [dyadic_complex_eq_ofReal]
        split_ifs <;> simp
      rw [hterm, tsum_eq_sum (s := Finset.range K) fun m hm ↦ by
        simp only [Finset.mem_range, not_lt] at hm
        exact ite_eq_right (not_lt.mpr hm)]
      have hgeo : ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (m + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
        have h0 : ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ m = 2 * (1 - (2 : ℝ)⁻¹ ^ K) := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
          ring
        calc ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (m + 1)
            = (2 : ℝ)⁻¹ * ∑ m ∈ Finset.range K, (2 : ℝ)⁻¹ ^ m := by
              simp only [pow_succ', ← Finset.mul_sum]
          _ = 1 - (2 : ℝ)⁻¹ ^ K := by rw [h0]; ring
      have hsum_range :
          ∑ m ∈ Finset.range K, (if m < K then (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) else 0) =
            ∑ m ∈ Finset.range K, (((2 : ℝ)⁻¹ ^ (m + 1) : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm]
      rw [hsum_range, ← Complex.ofReal_sum, hgeo]
    have hnorm_le : ‖quantizedScalarTrace eK‖ ≤
        ‖(quantizedScalarTrace : C₀(ℕ, ℂ) →L[ℂ] ℂ)‖ * ‖eK‖ :=
      (quantizedScalarTrace : C₀(ℕ, ℂ) →L[ℂ] ℂ).le_opNorm eK
    have hval_norm : ‖quantizedScalarTrace eK‖ = |(1 : ℝ) - (2 : ℝ)⁻¹ ^ K| := by
      rw [heK_val, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg : 0 ≤ (1 : ℝ) - (2 : ℝ)⁻¹ ^ K := by
      have hle : (2 : ℝ)⁻¹ ^ K ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    rw [hval_norm, abs_of_nonneg hnonneg] at hnorm_le
    exact hnorm_le.trans (mul_le_of_le_one_right (norm_nonneg _) heK_norm)

end ScalarTraces

end Papers.arxiv_2604_02117
