module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Hardy.Basic

import PaperLib.Analysis.SequenceSpace.DiscreteHardy
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Diagonal Phase, Cesàro, Copson, and Difference Operators on Hardy Space

This module formalizes Section 2 and Section 3 (Lemma 3.1; Equations 1–9) of
Juan Manzur and Waleed Noor, *A Hardy-space operator acting on $\zeta$-zeros*
(`arXiv:2610.03568v1`):

* `Papers.arxiv_2610_03568.diagPhaseOp`: the unitary diagonal phase operator $D_\tau$ on
  `TauCeti.HardySpace` acting on Fourier modes by $D_\tau e_j = (j + 1)^{i\tau} e_j$, with
  $\|D_\tau\| = 1$, $D_\tau^* = D_{-\tau}$, and the one-parameter unitary group law
  $D_\tau D_\sigma = D_{\tau + \sigma}$ and $D_0 = I$.
* `Papers.arxiv_2610_03568.cesaroOp`: the bounded discrete Cesàro operator $\mathcal{C}^*$ on
  `TauCeti.HardySpace` with $\|\mathcal{C}^*\| \le 2$ via Hardy's discrete $L^2$ inequality.
* `Papers.arxiv_2610_03568.copsonOp`: the Copson operator $\mathcal{C} = (\mathcal{C}^*)^*$ on
  `TauCeti.HardySpace` with $\|\mathcal{C}\| = \|\mathcal{C}^*\| \le 2$, explicit basis action,
  and tail series formula $(\mathcal{C}a)_k = \sum_{j > k} a_j / j$.
* `Papers.arxiv_2610_03568.diagDiffOp` and
  `Papers.arxiv_2610_03568.norm_cpow_add_one_sub_cpow_le`: the diagonal difference operator
  $Q_\tau$ sending $e_0 \mapsto 0$ and $e_j \mapsto j((j + 1)^{i\tau} - j^{i\tau}) e_j$
  ($j \ge 1$), together with the logarithmic modulus estimate and operator norm bound
  $\|Q_\tau\| \le |\tau|$.
-/

public section

namespace Papers.arxiv_2610_03568

noncomputable section

open Complex ENNReal InnerProductSpace

/-! ### Diagonal operators on `TauCeti.HardySpace` -/

private def diagMulLp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have hpt : ∀ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ), ‖d n * f n‖ ≤ C * ‖f n‖ := fun f n ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd n) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ d n * f n, ((lp.memℓp f).norm.const_mul C).mono (hpt f)⟩
      map_add' := fun f g ↦ by
        ext n
        dsimp only
        rw [lp.coeFn_add, Pi.add_apply]
        exact mul_add (d n) (f n) (g n)
      map_smul' := fun c f ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
    C
    (fun f ↦ by
      dsimp only
      have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by simp
      have hsum_f : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) := by
        simpa only [hp2] using (lp.memℓp f).summable (by simp)
      have hsum_df : Summable (fun n : ℕ ↦ ‖d n * f n‖ ^ (2 : ℝ)) := by
        simpa only [hp2] using (((lp.memℓp f).norm.const_mul C).mono (hpt f)).summable (by simp)
      refine lp.norm_le_of_tsum_le (by simp) (mul_nonneg hC (norm_nonneg f)) ?_
      rw [hp2]
      calc
        ∑' n : ℕ, ‖d n * f n‖ ^ (2 : ℝ)
          ≤ ∑' n : ℕ, C ^ (2 : ℝ) * ‖f n‖ ^ (2 : ℝ) := by
            refine hsum_df.tsum_le_tsum (fun n ↦ ?_) (hsum_f.mul_left _)
            rw [← Real.mul_rpow hC (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hpt f n) (by norm_num)
        _ = C ^ (2 : ℝ) * ∑' n : ℕ, ‖f n‖ ^ (2 : ℝ) := tsum_mul_left
        _ = (C * ‖f‖) ^ (2 : ℝ) := by
            rw [← hp2, ← lp.norm_rpow_eq_tsum (by simp), hp2,
              Real.mul_rpow hC (norm_nonneg f)])

private lemma norm_diagMulLp_le (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    ‖diagMulLp d C hC hd‖ ≤ C := by
  rw [diagMulLp]
  exact LinearMap.mkContinuous_norm_le _ hC _

private def diagMulOp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagMulLp d C hC hd).comp
      TauCeti.hardyBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma hardyBasis_repr_diagMulOp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (x : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (diagMulOp d C hC hd x) n = d n * TauCeti.hardyBasis.repr x n := by
  simp [diagMulOp, diagMulLp]

private lemma diagMulOp_hardyBasis (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (n : ℕ) :
    diagMulOp d C hC hd (TauCeti.hardyBasis n) = d n • TauCeti.hardyBasis n := by
  apply TauCeti.hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_diagMulOp, map_smul, lp.coeFn_smul, Pi.smul_apply,
    TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hkn : k = n <;> simp [hkn]

private lemma norm_diagMulOp_le (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    ‖diagMulOp d C hC hd‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  calc
    ‖diagMulOp d C hC hd x‖
      = ‖diagMulLp d C hC hd (TauCeti.hardyBasis.repr x)‖ := by simp [diagMulOp]
    _ ≤ ‖diagMulLp d C hC hd‖ * ‖TauCeti.hardyBasis.repr x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖TauCeti.hardyBasis.repr x‖ :=
        mul_le_mul_of_nonneg_right (norm_diagMulLp_le d C hC hd) (norm_nonneg _)
    _ = C * ‖x‖ := by rw [TauCeti.hardyBasis.repr.norm_map]

private lemma adjoint_diagMulOp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (hd' : ∀ n, ‖star (d n)‖ ≤ C) :
    (diagMulOp d C hC hd).adjoint = diagMulOp (fun n ↦ star (d n)) C hC hd' := by
  apply HilbertBasis.ext_inner_apply TauCeti.hardyBasis TauCeti.hardyBasis
  intro i j
  rw [ContinuousLinearMap.adjoint_inner_right, diagMulOp_hardyBasis, diagMulOp_hardyBasis,
    inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal i j]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-! ### Section 2: The unitary diagonal phase operator $D_\tau$ -/

private def phaseWeight (τ : ℝ) (j : ℕ) : ℂ :=
  ((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))

private lemma norm_phaseWeight (τ : ℝ) (j : ℕ) : ‖phaseWeight τ j‖ = 1 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [phaseWeight, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hj]
  simp

private lemma star_phaseWeight (τ : ℝ) (j : ℕ) : star (phaseWeight τ j) = phaseWeight (-τ) j := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjc : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast hj.ne'
  have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [phaseWeight, phaseWeight, Complex.cpow_def_of_ne_zero hjc,
    Complex.cpow_def_of_ne_zero hjc, hcast, ← Complex.ofReal_log hj.le,
    Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

/-- The unitary diagonal phase operator $D_\tau$ on `TauCeti.HardySpace` acting on Fourier modes
by $D_\tau e_j = (j + 1)^{i\tau} e_j$. -/
def diagPhaseOp (τ : ℝ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  diagMulOp (phaseWeight τ) 1 zero_le_one fun j ↦ (norm_phaseWeight τ j).le

/-- Coordinates of `diagPhaseOp τ x` in `TauCeti.hardyBasis`. -/
@[simp]
theorem hardyBasis_repr_diagPhaseOp (τ : ℝ) (x : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr (diagPhaseOp τ x) j =
      ((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) * TauCeti.hardyBasis.repr x j :=
  hardyBasis_repr_diagMulOp (phaseWeight τ) 1 zero_le_one (fun k ↦ (norm_phaseWeight τ k).le) x j

/-- Action of `diagPhaseOp τ` on the $j$-th Hardy basis vector. -/
@[simp]
theorem diagPhaseOp_hardyBasis (τ : ℝ) (j : ℕ) :
    diagPhaseOp τ (TauCeti.hardyBasis j) =
      ((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) • TauCeti.hardyBasis j :=
  diagMulOp_hardyBasis (phaseWeight τ) 1 zero_le_one (fun k ↦ (norm_phaseWeight τ k).le) j

/-- `diagPhaseOp τ` preserves norms on `TauCeti.HardySpace`. -/
theorem norm_diagPhaseOp_apply (τ : ℝ) (x : TauCeti.HardySpace) :
    ‖diagPhaseOp τ x‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [← TauCeti.hardyBasis.repr.norm_map (diagPhaseOp τ x), ← TauCeti.hardyBasis.repr.norm_map x]
  refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
  dsimp only
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
  refine tsum_congr fun j ↦ ?_
  rw [hardyBasis_repr_diagPhaseOp, norm_mul, ← phaseWeight, norm_phaseWeight, one_mul]

/-- `diagPhaseOp τ` is an isometry on `TauCeti.HardySpace`. -/
theorem isometry_diagPhaseOp (τ : ℝ) : Isometry (diagPhaseOp τ) :=
  AddMonoidHomClass.isometry_of_norm (diagPhaseOp τ) (norm_diagPhaseOp_apply τ)

/-- The operator norm of `diagPhaseOp τ` is `1`. -/
@[simp]
theorem norm_diagPhaseOp (τ : ℝ) : ‖diagPhaseOp τ‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, norm_diagPhaseOp_apply])
    ?_
  have h0 : ‖TauCeti.hardyBasis 0‖ = 1 := TauCeti.hardyBasis.orthonormal.1 0
  have hle := ContinuousLinearMap.le_opNorm (diagPhaseOp τ) (TauCeti.hardyBasis 0)
  rw [norm_diagPhaseOp_apply, h0, mul_one] at hle
  exact hle

/-- The adjoint of `diagPhaseOp τ` is `diagPhaseOp (-τ)`. -/
@[simp]
theorem adjoint_diagPhaseOp (τ : ℝ) : (diagPhaseOp τ).adjoint = diagPhaseOp (-τ) := by
  have heq : (fun j ↦ star (phaseWeight τ j)) = phaseWeight (-τ) := funext (star_phaseWeight τ)
  refine (adjoint_diagMulOp (phaseWeight τ) 1 zero_le_one
    (fun j ↦ (norm_phaseWeight τ j).le)
    (fun j ↦ by rw [star_phaseWeight]; exact (norm_phaseWeight (-τ) j).le)).trans ?_
  simp only [diagPhaseOp, heq]

/-- Composition law $D_\tau D_\sigma = D_{\tau + \sigma}$ for the diagonal phase operators. -/
@[simp]
theorem diagPhaseOp_comp (τ σ : ℝ) :
    (diagPhaseOp τ).comp (diagPhaseOp σ) = diagPhaseOp (τ + σ) := by
  apply HilbertBasis.ext_inner_apply TauCeti.hardyBasis TauCeti.hardyBasis
  intro i j
  have hjc : ((j + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  simp only [ContinuousLinearMap.comp_apply, diagPhaseOp_hardyBasis, map_smul, inner_smul_right]
  rw [← mul_assoc, ← Complex.cpow_add _ _ hjc]
  congr 2
  push_cast
  ring

/-- Pointwise group law $D_\tau (D_\sigma x) = D_{\tau + \sigma} x$. -/
@[simp]
theorem diagPhaseOp_apply_diagPhaseOp (τ σ : ℝ) (x : TauCeti.HardySpace) :
    diagPhaseOp τ (diagPhaseOp σ x) = diagPhaseOp (τ + σ) x :=
  DFunLike.congr_fun (diagPhaseOp_comp τ σ) x

/-- At $\tau = 0$, `diagPhaseOp 0` is the identity operator. -/
@[simp]
theorem diagPhaseOp_zero : diagPhaseOp 0 = 1 := by
  apply HilbertBasis.ext_inner_apply TauCeti.hardyBasis TauCeti.hardyBasis
  intro i j
  simp [Complex.cpow_zero]

/-! ### Section 2: The Cesàro operator $\mathcal{C}^*$ and Copson operator $\mathcal{C}$ -/

private def cesaroSeq (b : TauCeti.HardySpace) : ℕ → ℂ
  | 0 => 0
  | j + 1 => (1 / (j + 1 : ℂ)) * ∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr b k

private lemma norm_cesaroSeq_tsum_le (b : TauCeti.HardySpace) :
    Summable (fun n : ℕ ↦ ‖cesaroSeq b n‖ ^ (2 : ℝ)) ∧
      ∑' n : ℕ, ‖cesaroSeq b n‖ ^ (2 : ℝ) ≤ (2 * ‖b‖) ^ (2 : ℝ) := by
  let a : ℕ → ℝ := fun k ↦ ‖TauCeti.hardyBasis.repr b k‖
  have ha : ∀ k, 0 ≤ a k := fun _ ↦ norm_nonneg _
  have hp2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by simp
  have hsum_a : Summable (fun k : ℕ ↦ (a k) ^ (2 : ℝ)) := by
    simpa only [hp2] using (lp.memℓp (TauCeti.hardyBasis.repr b)).summable (by simp)
  have htsum_a : ∑' k : ℕ, (a k) ^ (2 : ℝ) = ‖b‖ ^ (2 : ℝ) := by
    rw [← TauCeti.hardyBasis.repr.norm_map b, ← hp2, lp.norm_rpow_eq_tsum (by simp)]
  let c : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range (n + 1), a k) / ((n + 1 : ℕ) : ℝ)
  have hsum_c : Summable (fun n : ℕ ↦ (c n) ^ (2 : ℝ)) :=
    SequenceSpace.summable_div_rpow_of_summable_rpow (by norm_num : (1 : ℝ) < 2) ha hsum_a
  have hpt : ∀ n : ℕ, ‖cesaroSeq b (n + 1)‖ ^ (2 : ℝ) ≤ (c n) ^ (2 : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hnorm : ‖cesaroSeq b (n + 1)‖ ≤ c n := by
      have hcast : ((n + 1 : ℂ)) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [cesaroSeq, norm_mul, one_div, norm_inv, hcast, Complex.norm_real,
        Real.norm_of_nonneg hn_pos.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) hn_pos.le
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by norm_num)
  have hsum_succ : Summable (fun n : ℕ ↦ ‖cesaroSeq b (n + 1)‖ ^ (2 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hsum_c
  have hsum_all : Summable (fun n : ℕ ↦ ‖cesaroSeq b n‖ ^ (2 : ℝ)) :=
    (summable_nat_add_iff 1).mp hsum_succ
  refine ⟨hsum_all, ?_⟩
  rw [hsum_all.tsum_eq_zero_add]
  have hzero : ‖cesaroSeq b 0‖ ^ (2 : ℝ) = 0 := by simp [cesaroSeq]
  rw [hzero, zero_add]
  calc
    ∑' n : ℕ, ‖cesaroSeq b (n + 1)‖ ^ (2 : ℝ)
      ≤ ∑' n : ℕ, (c n) ^ (2 : ℝ) := hsum_succ.tsum_le_tsum hpt hsum_c
    _ ≤ (2 / (2 - 1 : ℝ)) ^ (2 : ℝ) * ∑' k : ℕ, (a k) ^ (2 : ℝ) :=
      SequenceSpace.tsum_div_rpow_le_hardy (by norm_num : (1 : ℝ) < 2) ha hsum_a
    _ = (2 * ‖b‖) ^ (2 : ℝ) := by
      rw [htsum_a, show (2 / (2 - 1 : ℝ)) = 2 by norm_num,
        Real.mul_rpow (by norm_num) (norm_nonneg _)]

private lemma cesaroSeq_memℓp (b : TauCeti.HardySpace) : Memℓp (cesaroSeq b) 2 := by
  refine memℓp_gen ?_
  simpa using (norm_cesaroSeq_tsum_le b).1

/-- The discrete Cesàro operator $\mathcal{C}^*$ on `TauCeti.HardySpace`, defined on Fourier
coefficients by $(\mathcal{C}^* b)_0 = 0$ and
$(\mathcal{C}^* b)_{j+1} = \frac{1}{j+1}\sum_{k=0}^{j} b_k$. -/
def cesaroOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ TauCeti.hardyBasis.repr.symm ⟨cesaroSeq b, cesaroSeq_memℓp b⟩
      map_add' := fun a b ↦ by
        apply TauCeti.hardyBasis.repr.injective
        ext n
        rw [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        cases n with
        | zero => simp [cesaroSeq]
        | succ m =>
          simp only [cesaroSeq, map_add, lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib]
          ring
      map_smul' := fun c b ↦ by
        apply TauCeti.hardyBasis.repr.injective
        ext n
        rw [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
          LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul]
        cases n with
        | zero => simp [cesaroSeq]
        | succ m =>
          simp only [cesaroSeq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring }
    2
    (fun b ↦ by
      change ‖TauCeti.hardyBasis.repr.symm ⟨cesaroSeq b, cesaroSeq_memℓp b⟩‖ ≤ 2 * ‖b‖
      rw [TauCeti.hardyBasis.repr.symm.norm_map]
      exact lp.norm_le_of_tsum_le (by simp) (by positivity)
        (by simpa using (norm_cesaroSeq_tsum_le b).2))

/-- The $0$-th Hardy coordinate of `cesaroOp b` is `0`. -/
@[simp]
theorem hardyBasis_repr_cesaroOp_zero (b : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (cesaroOp b) 0 = 0 := by
  simp [cesaroOp, cesaroSeq]

/-- The $(j + 1)$-st Hardy coordinate of `cesaroOp b` is the $(j + 1)$-term Cesàro average. -/
@[simp]
theorem hardyBasis_repr_cesaroOp_succ (b : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr (cesaroOp b) (j + 1) =
      (j + 1 : ℂ)⁻¹ * ∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr b k := by
  simp [cesaroOp, cesaroSeq]

/-- By the discrete $L^2$ Hardy inequality (`SequenceSpace.tsum_div_rpow_le_hardy`),
`‖cesaroOp‖ ≤ 2`. -/
theorem norm_cesaroOp_le : ‖cesaroOp‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The Copson operator $\mathcal{C} = (\mathcal{C}^*)^*$ on `TauCeti.HardySpace`. -/
def copsonOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  cesaroOp.adjoint

/-- Unfolding identity `copsonOp = cesaroOp.adjoint`. -/
theorem copsonOp_def : copsonOp = cesaroOp.adjoint := by
  rw [copsonOp]

/-- The adjoint of `copsonOp` is `cesaroOp`. -/
@[simp]
theorem adjoint_copsonOp : copsonOp.adjoint = cesaroOp :=
  ContinuousLinearMap.adjoint_adjoint cesaroOp

/-- The Copson operator and the discrete Cesàro operator have equal operator norms. -/
theorem norm_copsonOp_eq_norm_cesaroOp : ‖copsonOp‖ = ‖cesaroOp‖ :=
  ContinuousLinearMap.adjoint.norm_map cesaroOp

/-- The Copson operator satisfies `‖copsonOp‖ ≤ 2`. -/
theorem norm_copsonOp_le : ‖copsonOp‖ ≤ 2 := by
  rw [norm_copsonOp_eq_norm_cesaroOp]
  exact norm_cesaroOp_le

/-- The Copson operator annihilates the constant mode `hardyBasis 0`. -/
@[simp]
theorem copsonOp_hardyBasis_zero : copsonOp (TauCeti.hardyBasis 0) = 0 := by
  apply TauCeti.hardyBasis.repr.injective
  ext k
  rw [copsonOp_def, TauCeti.hardyBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply, hardyBasis_repr_cesaroOp_zero]
  simp

/-- Action of `copsonOp` on `hardyBasis (j + 1)`. -/
@[simp]
theorem copsonOp_hardyBasis_succ (j : ℕ) :
    copsonOp (TauCeti.hardyBasis (j + 1)) =
      (j + 1 : ℂ)⁻¹ • ∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis k := by
  apply TauCeti.hardyBasis.repr.injective
  ext m
  have hstar : star (j + 1 : ℂ)⁻¹ = (j + 1 : ℂ)⁻¹ := by
    have hcast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hsum_left :
      ∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr (TauCeti.hardyBasis m) k =
        if m ∈ Finset.range (j + 1) then (1 : ℂ) else 0 := by
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm]
  have hsum_right :
      ∑ k ∈ Finset.range (j + 1), TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) m =
        if m ∈ Finset.range (j + 1) then (1 : ℂ) else 0 := by
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply]
  rw [copsonOp_def, TauCeti.hardyBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply, hardyBasis_repr_cesaroOp_succ,
    starRingEnd_apply, star_mul, hstar, hsum_left, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, map_sum, lp.coeFn_sum, Finset.sum_apply, hsum_right]
  split_ifs <;> simp

/-- Tail-series formula $(\mathcal{C}a)_k = \sum_{j = 0}^\infty a_{k+1+j} / (k + 1 + j)$
for the Copson operator on `TauCeti.HardySpace`. -/
theorem hardyBasis_repr_copsonOp (a : TauCeti.HardySpace) (k : ℕ) :
    TauCeti.hardyBasis.repr (copsonOp a) k =
      ∑' j : ℕ, TauCeti.hardyBasis.repr a (k + 1 + j) / ((k + 1 + j : ℕ) : ℂ) := by
  have hsum := TauCeti.hardyBasis.hasSum_inner_mul_inner (cesaroOp (TauCeti.hardyBasis k)) a
  have hzero :
      ∀ n ∈ Finset.range (k + 1),
        ⟪cesaroOp (TauCeti.hardyBasis k), TauCeti.hardyBasis n⟫_ℂ *
          ⟪TauCeti.hardyBasis n, a⟫_ℂ = 0 := by
    intro n hn
    rw [Finset.mem_range] at hn
    cases n with
    | zero =>
      rw [← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply, hardyBasis_repr_cesaroOp_zero]
      simp
    | succ m =>
      have hk_not : k ∉ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        omega
      rw [← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply, hardyBasis_repr_cesaroOp_succ]
      simp [TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm, hk_not]
  have hshift := (hasSum_nat_add_iff' (k + 1)).mpr hsum
  rw [Finset.sum_eq_zero hzero, sub_zero] at hshift
  rw [copsonOp_def, TauCeti.hardyBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    ← hshift.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hidx : j + (k + 1) = k + 1 + j := by omega
  have hstar :
      star (((k + j : ℕ) : ℂ) + 1)⁻¹ = (((k + j : ℕ) : ℂ) + 1)⁻¹ := by
    rw [Complex.star_def, map_inv₀, map_add, Complex.conj_natCast, map_one]
  have hk_in : k ∈ Finset.range (k + j + 1) := by
    rw [Finset.mem_range]
    omega
  have hsum_k :
      ∑ x ∈ Finset.range (k + j + 1), TauCeti.hardyBasis.repr (TauCeti.hardyBasis k) x = 1 := by
    simp [TauCeti.hardyBasis.repr_self, lp.single_apply, Pi.single_apply, eq_comm, hk_in]
  rw [hidx, ← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply,
    show k + 1 + j = (k + j) + 1 by omega, hardyBasis_repr_cesaroOp_succ, starRingEnd_apply,
    star_mul, hstar, hsum_k, star_one, one_mul, ← TauCeti.hardyBasis.repr_apply_apply]
  push_cast
  ring

/-! ### Section 3 (Lemma 3.1): The diagonal difference operator $Q_\tau$ -/

/-- For every $j \ge 1$ and $\tau \in \mathbb{R}$,
$|(j + 1)^{i\tau} - j^{i\tau}| \le |\tau| \log(1 + 1/j) \le |\tau| / j$. -/
theorem norm_cpow_add_one_sub_cpow_le {j : ℕ} (hj : 1 ≤ j) (τ : ℝ) :
    ‖((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I) - (j : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ≤
        |τ| * Real.log (1 + 1 / (j : ℝ)) ∧
      |τ| * Real.log (1 + 1 / (j : ℝ)) ≤ |τ| / (j : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj_ne : ((j : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj1_ne : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast hj1_pos.ne'
  have hj_cast : ((j : ℂ)) = (((j : ℝ) : ℂ)) := (Complex.ofReal_natCast j).symm
  have hj1_cast : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  let θ : ℝ := τ * Real.log (1 + 1 / (j : ℝ))
  have hlog_sub : Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) = Real.log (1 + 1 / (j : ℝ)) := by
    rw [← Real.log_div hj1_pos.ne' hj_pos.ne', add_div, div_self hj_pos.ne']
  have hfactor :
      ((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I) - (j : ℂ) ^ ((τ : ℂ) * Complex.I)) =
        ((j : ℂ) ^ ((τ : ℂ) * Complex.I)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [mul_sub, mul_one, Complex.cpow_def_of_ne_zero hj1_ne, Complex.cpow_def_of_ne_zero hj_ne,
      ← Complex.exp_add]
    congr 2
    rw [hj1_cast, hj_cast, ← Complex.ofReal_log hj1_pos.le, ← Complex.ofReal_log hj_pos.le]
    have hlog_c :
        (Real.log ((j : ℝ) + 1) : ℂ) =
          (Real.log (j : ℝ) : ℂ) + (Real.log (1 + 1 / (j : ℝ)) : ℂ) := by
      exact_mod_cast (sub_eq_iff_eq_add'.mp hlog_sub)
    simp only [θ, Complex.ofReal_mul]
    rw [hlog_c]
    ring
  have hmod1 : ‖((j : ℂ) ^ ((τ : ℂ) * Complex.I))‖ = 1 := by
    rw [hj_cast, Complex.norm_cpow_eq_rpow_re_of_pos hj_pos]
    simp
  have hlog_nonneg : 0 ≤ Real.log (1 + 1 / (j : ℝ)) :=
    Real.log_nonneg (by linarith [div_pos zero_lt_one hj_pos])
  have hlog_le : Real.log (1 + 1 / (j : ℝ)) ≤ 1 / (j : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))
    linarith
  refine ⟨?_, ?_⟩
  · rw [hfactor, norm_mul, hmod1, one_mul]
    calc
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ ‖θ‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |τ| * Real.log (1 + 1 / (j : ℝ)) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg]
  · calc
      |τ| * Real.log (1 + 1 / (j : ℝ)) ≤ |τ| * (1 / (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (abs_nonneg τ)
      _ = |τ| / (j : ℝ) := by ring

private def diffWeight (τ : ℝ) : ℕ → ℂ
  | 0 => 0
  | j + 1 =>
    (j + 1 : ℂ) * ((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I) - (j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))

private lemma norm_diffWeight_le (τ : ℝ) (n : ℕ) : ‖diffWeight τ n‖ ≤ |τ| := by
  cases n with
  | zero => simp [diffWeight]
  | succ j =>
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    have hcast : ((j : ℂ) + 1) = (((j + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    have hcast2 : (((j + 1 : ℕ) : ℂ) + 1) = (j + 2 : ℂ) := by push_cast; ring
    have hlem := norm_cpow_add_one_sub_cpow_le (Nat.succ_pos j) τ
    have hest :
        ‖((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I) -
            (((j + 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)))‖ ≤
          |τ| / ((j + 1 : ℕ) : ℝ) := by
      have h12 := hlem.1.trans hlem.2
      rwa [hcast2] at h12
    rw [diffWeight, norm_mul, hcast, Complex.norm_real, Real.norm_of_nonneg hj_pos.le]
    calc
      ((j + 1 : ℕ) : ℝ) *
          ‖((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I) -
            (((j + 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)))‖
        ≤ ((j + 1 : ℕ) : ℝ) * (|τ| / ((j + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hest hj_pos.le
      _ = |τ| := mul_div_cancel₀ _ hj_pos.ne'

private lemma star_diffWeight (τ : ℝ) (n : ℕ) : star (diffWeight τ n) = diffWeight (-τ) n := by
  cases n with
  | zero => simp [diffWeight]
  | succ j =>
    have h1 :
        star ((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I)) =
          (j + 2 : ℂ) ^ ((-τ : ℝ) * Complex.I) := by
      simpa only [phaseWeight, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        star_phaseWeight τ (j + 1)
    have h2 :
        star ((j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I)) =
          (j + 1 : ℂ) ^ ((-τ : ℝ) * Complex.I) := by
      simpa only [phaseWeight] using star_phaseWeight τ j
    rw [diffWeight, diffWeight, star_mul, star_sub, h1, h2, star_add, Complex.star_def,
      Complex.conj_natCast, map_one, mul_comm]

/-- The diagonal difference operator $Q_\tau$ on `TauCeti.HardySpace` acting on Fourier modes by
$Q_\tau e_0 = 0$ and $Q_\tau e_{j+1} = (j + 1)((j + 2)^{i\tau} - (j + 1)^{i\tau}) e_{j+1}$. -/
def diagDiffOp (τ : ℝ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  diagMulOp (diffWeight τ) |τ| (abs_nonneg τ) (norm_diffWeight_le τ)

/-- The $0$-th Hardy coordinate of `diagDiffOp τ x` is `0`. -/
@[simp]
theorem hardyBasis_repr_diagDiffOp_zero (τ : ℝ) (x : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (diagDiffOp τ x) 0 = 0 := by
  rw [diagDiffOp, hardyBasis_repr_diagMulOp]
  simp [diffWeight]

/-- The $(j + 1)$-st Hardy coordinate of `diagDiffOp τ x`. -/
@[simp]
theorem hardyBasis_repr_diagDiffOp_succ (τ : ℝ) (x : TauCeti.HardySpace) (j : ℕ) :
    TauCeti.hardyBasis.repr (diagDiffOp τ x) (j + 1) =
      ((j + 1 : ℂ) *
        ((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I) - (j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) *
        TauCeti.hardyBasis.repr x (j + 1) := by
  rw [diagDiffOp, hardyBasis_repr_diagMulOp]
  rfl

/-- `diagDiffOp τ` annihilates `hardyBasis 0`. -/
@[simp]
theorem diagDiffOp_hardyBasis_zero (τ : ℝ) :
    diagDiffOp τ (TauCeti.hardyBasis 0) = 0 := by
  rw [diagDiffOp, diagMulOp_hardyBasis]
  simp [diffWeight]

/-- Action of `diagDiffOp τ` on `hardyBasis (j + 1)`. -/
@[simp]
theorem diagDiffOp_hardyBasis_succ (τ : ℝ) (j : ℕ) :
    diagDiffOp τ (TauCeti.hardyBasis (j + 1)) =
      ((j + 1 : ℂ) *
        ((j + 2 : ℂ) ^ ((τ : ℂ) * Complex.I) - (j + 1 : ℂ) ^ ((τ : ℂ) * Complex.I))) •
        TauCeti.hardyBasis (j + 1) := by
  rw [diagDiffOp, diagMulOp_hardyBasis]
  rfl

/-- The adjoint of `diagDiffOp τ` is `diagDiffOp (-τ)`. -/
@[simp]
theorem adjoint_diagDiffOp (τ : ℝ) : (diagDiffOp τ).adjoint = diagDiffOp (-τ) := by
  have heq : (fun n ↦ star (diffWeight τ n)) = diffWeight (-τ) := funext (star_diffWeight τ)
  refine (adjoint_diagMulOp (diffWeight τ) |τ| (abs_nonneg τ) (norm_diffWeight_le τ)
    (fun n ↦ by rw [star_diffWeight, ← abs_neg]; exact norm_diffWeight_le (-τ) n)).trans ?_
  simp only [diagDiffOp, heq, abs_neg]

/-- The operator norm of `diagDiffOp τ` satisfies `‖diagDiffOp τ‖ ≤ |τ|`. -/
theorem norm_diagDiffOp_le (τ : ℝ) : ‖diagDiffOp τ‖ ≤ |τ| :=
  norm_diagMulOp_le (diffWeight τ) |τ| (abs_nonneg τ) (norm_diffWeight_le τ)

end

end Papers.arxiv_2610_03568
