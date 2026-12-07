module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu-Gabriel Marcoci, "Structural
   Properties of the Köthe Dual of the Matricial Bloch Space", arXiv:2607.17846 (v1),
   https://arxiv.org/abs/2607.17846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17846.Necessary.BanachDual
public import Papers.arxiv_2607_17846.Necessary.BlockMajorants

import PaperLib.Analysis.Complex.DiskSpace.Bloch
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Toeplitz Tests, Necessary Conditions, and Two-Sided Sandwich for $\mathcal{B}(D, \ell_2)^K$

This module formalizes Section 5 ("Toeplitz tests and the necessary condition"), Theorem B, and
Theorem C of Liviu-Gabriel Marcoci's paper *"Structural Properties of the Köthe Dual of the
Matricial Bloch Space"*, re-exporting `Necessary.BlockMajorants` and `Necessary.BanachDual`.

## Main declarations

* `Papers.«arxiv-2607.17846».IsToeplitz`, `Papers.«arxiv-2607.17846».sigmaENorm`,
  `Papers.«arxiv-2607.17846».sigmaNorm`,
  `Papers.«arxiv-2607.17846».toeplitz_test_iff_mem_ms1`,
  `Papers.«arxiv-2607.17846».theorem_C`: Toeplitz-test characterization (`thm:toeplitzdual`,
  `thmC`) of $\mathcal{M}_{S_1}(2,1)$ via $\mathcal{B}(D, \ell_2)$ and
  $\sigma(A) \eqsim \|A\|_{\mathcal{M}_{S_1}(2,1)}$.
* `Papers.«arxiv-2607.17846».kotheDual_matricialBloch_lt_ms1`: strict necessary inclusion
  (`thm:necessary`), proving $\mathcal{B}(D, \ell_2)^K \subsetneq \mathcal{M}_{S_1}(2,1)$.
* `Papers.«arxiv-2607.17846».sandwich_cor`, `Papers.«arxiv-2607.17846».theorem_B`: two-sided
  quantitative sandwich (`cor:sandwich`, `thmB`), giving
  $\mathcal{R}(2,1) + \mathcal{C}(2,1) \subset \mathcal{B}(D, \ell_2)^K \subsetneq
  \mathcal{M}_{S_1}(2,1)$ and strictness/incomparability.
* `Papers.«arxiv-2607.17846».eq_zero_of_isToeplitz_of_mem_kotheDual`,
  `Papers.«arxiv-2607.17846».toeplitz_vs_full_kotheDual`: Toeplitz-vs-full Köthe dual comparison
  remarks (`rem:notoeplitz`, `rem:scalarcomparison`).
-/

public section

namespace Papers.arxiv_2607_17846

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Polynomial Real lp

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! ### Toeplitz matrices, $\sigma(A)$, and Theorem C (`thm:toeplitzdual`) -/

section ToeplitzTests

/-- Predicate asserting that an upper-triangular matrix `B` is Toeplitz (constant along every
superdiagonal $k \ge 0$). -/
def IsToeplitz (B : UpperTriMatrix) : Prop :=
  ∀ k : ℕ, ∀ l : ℕ+, diagEntry B k l = diagEntry B k 1

lemma isToeplitz_toeplitzMatrix (c : ℕ → ℂ) : IsToeplitz (toeplitzMatrix c) :=
  fun k l ↦ by rw [diagEntry_toeplitzMatrix, diagEntry_toeplitzMatrix]

lemma isToeplitz_toeplitzOfFun (f : ℂ → ℂ) : IsToeplitz (toeplitzOfFun f) :=
  isToeplitz_toeplitzMatrix (taylorCoeff f)

/-- An upper-triangular matrix is Toeplitz iff it equals `toeplitzMatrix c` for some `c : ℕ → ℂ`.
-/
theorem isToeplitz_iff_exists_toeplitzMatrix {B : UpperTriMatrix} :
    IsToeplitz B ↔ ∃ c : ℕ → ℂ, B = toeplitzMatrix c := by
  constructor
  · intro hB
    refine ⟨fun k ↦ diagEntry B k 1, ?_⟩
    ext j m
    change B j m = (toeplitzMatrix fun k ↦ diagEntry B k 1) j m
    by_cases hjm : (j : ℕ) ≤ (m : ℕ)
    · rw [apply_eq_diagEntry_of_le B hjm, hB ((m : ℕ) - (j : ℕ)) j,
        toeplitzMatrix_apply_of_le _ hjm]
    · rw [B.upper_tri (not_le.mp hjm), toeplitzMatrix_apply, ite_eq_right hjm]
  · rintro ⟨c, rfl⟩
    exact isToeplitz_toeplitzMatrix c

/-- An upper-triangular Toeplitz matrix `toeplitzMatrix c` belongs to $\mathcal{B}(D, \ell_2)$ iff
$c$ is the Taylor-coefficient sequence of a scalar Bloch function $f \in \mathcal{B}$. -/
theorem toeplitzMatrix_mem_matricialBloch_iff {c : ℕ → ℂ} :
    toeplitzMatrix c ∈ MatricialBloch ↔
      ∃ f : ℂ → ℂ, IsScalarBloch f ∧ taylorCoeff f = c := by
  constructor
  · intro hB
    let M : ℝ := Real.exp 1 * blochNorm (toeplitzMatrix c)
    have hc_bd : ∀ k : ℕ, ‖c k‖ ≤ M := fun k ↦ by
      simpa [diagEntry_toeplitzMatrix] using norm_diagEntry_le_exp_mul_blochNorm hB k 1
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
    have hp_rad : 1 ≤ p.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      have hr1 : (r : ℝ) < 1 := NNReal.coe_lt_coe.mp (ENNReal.coe_lt_coe.mp hr)
      have hr0 : 0 ≤ (r : ℝ) := r.coe_nonneg
      have hsum : Summable fun k : ℕ ↦ ‖p k‖ * (r : ℝ) ^ k := by
        simp only [p, FormalMultilinearSeries.ofScalars_norm]
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
          (fun k ↦ mul_le_mul_of_nonneg_right (hc_bd k) (pow_nonneg hr0 k))
          ((summable_geometric_of_lt_one hr0 hr1).mul_left M)
      exact p.le_radius_of_summable hsum
    have hp_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hp_rad
    have hfp : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hp_pos
    have hsub : ball (0 : ℂ) 1 ⊆ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
      rw [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm]
      have hz1 : ‖z‖₊ < 1 := mem_ball_zero_iff.mp hz
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hz1) hp_rad
    have hf_diff : DifferentiableOn ℂ p.sum (ball 0 1) := hfp.differentiableOn.mono hsub
    have hcoeff : taylorCoeff p.sum = c := by
      ext k
      have hfac := hfp.factorial_smul (1 : ℂ) k
      have hp1 : p k (fun _ ↦ (1 : ℂ)) = c k := by simp [p]
      have hid : iteratedFDeriv ℂ k p.sum 0 (fun _ ↦ (1 : ℂ)) = iteratedDeriv k p.sum 0 := by
        rw [← iteratedDeriv_eq_iteratedFDeriv]
      rw [hp1, hid, nsmul_eq_mul] at hfac
      rw [taylorCoeff_def, ← hfac]
      have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne]
    refine ⟨p.sum, ?_, hcoeff⟩
    rw [← toeplitzOfFun_mem_matricialBloch_iff hf_diff, toeplitzOfFun_def, hcoeff]
    exact hB
  · rintro ⟨f, hf, rfl⟩
    rw [← toeplitzOfFun_def]
    exact (toeplitzOfFun_mem_matricialBloch_iff hf.1).mpr hf

/-- Dyadic trace-norm block $S_n(A) = \bigl(\sum_{k \in I_n} \|A_k\|_{S_1}^2\bigr)^{1/2}$. -/
@[expose] noncomputable def blockTraceENorm (A : UpperTriMatrix) (n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ dyadicBlock n, diagTraceENorm A k ^ 2) ^ (1 / 2 : ℝ)

lemma ms1ENorm_eq_tsum_blockTraceENorm (A : UpperTriMatrix) :
    ms1ENorm A = ∑' n : ℕ, blockTraceENorm A n := rfl

/-- The Toeplitz test supremum
$\sigma(A) = \sup\bigl\{\sum_{k \ge 0} \|A_k\|_{S_1} |\widehat{f}(k)| :
f \in \mathcal{B},\ \|f\|_{\mathcal{B}} \le 1\bigr\}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
@[expose] noncomputable def sigmaENorm (A : UpperTriMatrix) : ℝ≥0∞ :=
  ⨆ (f : ℂ → ℂ) (_ : IsScalarBloch f ∧ scalarBlochNorm f ≤ 1),
    ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ

/-- Real-valued Toeplitz test functional $\sigma(A)$. -/
noncomputable def sigmaNorm (A : UpperTriMatrix) : ℝ := (sigmaENorm A).toReal

lemma sigmaENorm_def (A : UpperTriMatrix) :
    sigmaENorm A = ⨆ (f : ℂ → ℂ) (_ : IsScalarBloch f ∧ scalarBlochNorm f ≤ 1),
      ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ := rfl

/-- Exact diagonal-pairing identity: for any $A$ and any $f$,
$\sum_{j, m} |a_{j,m} (T(f))_{j,m}| = \sum_{k \ge 0} \|A_k\|_{S_1} |\widehat{f}(k)|$. -/
theorem mOneENorm_schurMul_toeplitzOfFun (A : UpperTriMatrix) (f : ℂ → ℂ) :
    mOneENorm (schurMul A (toeplitzOfFun f)) =
      ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ := by
  rw [mOneENorm_eq_tsum_diagTraceENorm]
  refine tsum_congr fun k ↦ ?_
  rw [diagTraceENorm_eq_tsum_enorm, diagTraceENorm_eq_tsum_enorm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun l ↦ ?_
  rw [diagEntry_def, schurMul_apply, toeplitzOfFun_def,
    toeplitzMatrix_apply_of_le _ (by rw [shiftIndex_coe]; omega),
    shiftIndex_coe, Nat.add_sub_cancel_left, eNorm_mul, diagEntry_def]

lemma mOneENorm_schurMul_toeplitzOfFun_le_ms1ENorm (A : UpperTriMatrix) {f : ℂ → ℂ}
    (hf : IsScalarBloch f) :
    mOneENorm (schurMul A (toeplitzOfFun f)) ≤
      ENNReal.ofReal 16 * ms1ENorm A * scalarBlochENorm f := by
  rw [mOneENorm_schurMul_toeplitzOfFun, ennreal_tsum_eq_tsum_dyadicBlock]
  have hB : toeplitzOfFun f ∈ MatricialBloch := (toeplitzOfFun_mem_matricialBloch_iff hf.1).mpr hf
  have hrow (k : ℕ) : ‖taylorCoeff f k‖ₑ = ‖rowSeq (toeplitzOfFun f) 1 k‖ₑ := by
    rw [rowSeq_apply, ← diagEntry_def, diagEntry_toeplitzOfFun]
  have hblk (n : ℕ) :
      (∑ k ∈ dyadicBlock n, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ) ≤
        blockTraceENorm A n * (ENNReal.ofReal 16 * scalarBlochENorm f) := by
    simp_rw [hrow]
    have hcs := (ennreal_cauchy_schwarz (dyadicBlock n) (diagTraceENorm A)
      (fun k ↦ ‖rowSeq (toeplitzOfFun f) 1 k‖ₑ)).trans
      (mul_le_mul_of_nonneg_left (ell2_dyadicBlock_rowSeq_le hB n 1) zero_le)
    rwa [blochENorm_toeplitzOfFun_eq_scalarBlochENorm hf.1] at hcs
  calc ∑' n : ℕ, ∑ k ∈ dyadicBlock n, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ
      ≤ ∑' n : ℕ, blockTraceENorm A n * (ENNReal.ofReal 16 * scalarBlochENorm f) :=
        CompleteLattice.summable.tsum_le_tsum hblk CompleteLattice.summable
    _ = ms1ENorm A * (ENNReal.ofReal 16 * scalarBlochENorm f) := by
        rw [ENNReal.tsum_mul_right, ms1ENorm_eq_tsum_blockTraceENorm]
    _ = ENNReal.ofReal 16 * ms1ENorm A * scalarBlochENorm f := by ring

/-- Quantitative upper bound $\sigma(A) \le 16 \|A\|_{\mathcal{M}_{S_1}(2,1)}$. -/
theorem sigmaENorm_le_mul_ms1ENorm (A : UpperTriMatrix) :
    sigmaENorm A ≤ ENNReal.ofReal 16 * ms1ENorm A := by
  refine iSup₂_le fun f hf ↦ ?_
  rw [← mOneENorm_schurMul_toeplitzOfFun]
  have hbd := mOneENorm_schurMul_toeplitzOfFun_le_ms1ENorm A hf.1
  have hsc : scalarBlochENorm f ≤ 1 := by
    rw [← scalarBlochENorm_ofReal_scalarBlochNorm hf.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hf.2
  calc mOneENorm (schurMul A (toeplitzOfFun f))
      ≤ ENNReal.ofReal 16 * ms1ENorm A * scalarBlochENorm f := hbd
    _ ≤ ENNReal.ofReal 16 * ms1ENorm A * 1 := mul_le_mul_of_nonneg_left hsc zero_le
    _ = ENNReal.ofReal 16 * ms1ENorm A := mul_one _

lemma sigmaENorm_mul_scalarBlochENorm (A : UpperTriMatrix) {f : ℂ → ℂ} (hf : IsScalarBloch f) :
    ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ ≤ sigmaENorm A * scalarBlochENorm f := by
  by_cases h0 : scalarBlochNorm f = 0
  · have hsc0 : scalarBlochENorm f = 0 := by
      rw [← scalarBlochENorm_ofReal_scalarBlochNorm hf, h0, ENNReal.ofReal_zero]
    obtain ⟨g, hcoeff, hnorm⟩ := scalarBloch_to_diskBloch f hf
    have hg0 : g = 0 := norm_eq_zero.mp (by
      have := hnorm.trans hsc0
      rw [← ENNReal.ofReal_zero] at this
      exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg g) le_rfl).mp this)
    have ht0 : ∀ k : ℕ, taylorCoeff f k = 0 := fun k ↦ by
      rw [← hcoeff k, hg0, map_zero]
    simp [ht0]
  · have hpos : 0 < scalarBlochNorm f :=
      lt_of_le_of_ne (scalarBlochNorm_nonneg hf) (Ne.symm h0)
    let c : ℂ := ((scalarBlochNorm f)⁻¹ : ℝ)
    let f₁ : ℂ → ℂ := fun z ↦ c * f z
    have hf₁_diff : DifferentiableOn ℂ f₁ (ball 0 1) := (differentiableOn_const c).mul hf.1
    have hc_norm : ‖c‖ = (scalarBlochNorm f)⁻¹ := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hf₁_enorm : scalarBlochENorm f₁ = ‖c‖ₑ * scalarBlochENorm f := by
      rw [scalarBlochENorm_eq hf₁_diff, scalarBlochENorm_eq hf.1, mul_add]
      congr 1
      · rw [ENNReal.mul_iSup]
        refine iSup_congr fun z ↦ ?_
        have hdz : deriv f₁ z.1 = c * deriv f z.1 := by
          have hd := hf.1.differentiableAt (isOpen_ball.mem_nhds z.2)
          exact (hd.hasDerivAt.const_mul c).deriv
        rw [hdz, eNorm_mul, mul_left_comm]
      · simp [f₁, eNorm_mul]
    have hf₁_bloch : IsScalarBloch f₁ :=
      (isScalarBloch_iff f₁).mpr (by
        rw [hf₁_enorm]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2)
    have hf₁_norm : scalarBlochNorm f₁ = 1 := by
      rw [scalarBlochNorm_eq_toReal hf₁_bloch, hf₁_enorm, ENNReal.toReal_mul, toReal_eNorm,
        hc_norm, ← scalarBlochNorm_eq_toReal hf]
      exact inv_mul_cancel₀ hpos.ne'
    have hcoeff₁ (k : ℕ) : taylorCoeff f₁ k = c * taylorCoeff f k := by
      have hd : ContDiffOn ℂ ⊤ f (ball 0 1) := hf.1.contDiffOn isOpen_ball
      have hcd : ContDiffAt ℂ k f 0 :=
        (hd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).of_le le_top
      rw [taylorCoeff_def, taylorCoeff_def]
      change iteratedDeriv k (fun z ↦ c * f z) 0 / (k.factorial : ℂ) = _
      rw [iteratedDeriv_const_mul c hcd, mul_div_assoc]
    have hscale : ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ =
        ENNReal.ofReal (scalarBlochNorm f) *
          ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f₁ k‖ₑ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [hcoeff₁, eNorm_mul, ← ofReal_norm c, hc_norm,
        ENNReal.ofReal_inv_of_pos hpos, mul_left_comm (ENNReal.ofReal (scalarBlochNorm f)),
        ← mul_assoc (ENNReal.ofReal (scalarBlochNorm f)),
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_lt_top.ne,
        one_mul]
    rw [hscale, ← scalarBlochENorm_ofReal_scalarBlochNorm hf,
      mul_comm (sigmaENorm A)]
    exact mul_le_mul_of_nonneg_left
      (le_iSup₂ (f := fun g (_ : IsScalarBloch g ∧ scalarBlochNorm g ≤ 1) ↦
        ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff g k‖ₑ) f₁ ⟨hf₁_bloch, hf₁_norm.le⟩)
      zero_le

/-- Closed-graph finiteness of $\sigma(A)$: if `A` passes all Toeplitz tests against
$\mathcal{B}(D, \ell_2)$, then $\sigma(A) < \infty$. -/
theorem sigmaENorm_lt_top_of_toeplitzTest (A : UpperTriMatrix)
    (hA : ∀ B : UpperTriMatrix, IsToeplitz B → B ∈ MatricialBloch → schurMul A B ∈ MOne) :
    sigmaENorm A < ⊤ := by
  have hdiag_lt : ∀ k₀ : ℕ, diagTraceENorm A k₀ < ⊤ := fun k₀ ↦ by
    let p₀ : ℂ[X] := Polynomial.X ^ k₀
    let f₀ : ℂ → ℂ := fun z ↦ p₀.eval z
    have hf₀_diff : DifferentiableOn ℂ f₀ (ball 0 1) := p₀.differentiable.differentiableOn
    have hf₀_bloch : IsScalarBloch f₀ :=
      (isScalarBloch_iff f₀).mpr (by
        rw [scalarBlochENorm_eq hf₀_diff]
        have hsup : (⨆ z : ball (0 : ℂ) 1,
            ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f₀ z‖ₑ) ≤ 2 := by
          refine iSup_le fun z ↦ ?_
          have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
            have := mem_ball_zero_iff.mp z.2
            nlinarith [norm_nonneg (z : ℂ)]
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hz1]
          rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
          · simp [f₀, p₀]
          · have hder : deriv f₀ z.1 = (k₀ : ℂ) * z.1 ^ (k₀ - 1) := by
              simp [f₀, p₀]
            rw [hder, norm_mul, Complex.norm_natCast, norm_pow, ← mul_assoc]
            have hle := one_sub_sq_mul_nat_mul_pow_le_two (norm_nonneg z.1)
              (mem_ball_zero_iff.mp z.2) hk₀
            exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by norm_num)
        exact ENNReal.add_lt_top.mpr ⟨hsup.trans_lt (by norm_num), eNorm_lt_top⟩)
    have hB : toeplitzOfFun f₀ ∈ MatricialBloch :=
      (toeplitzOfFun_mem_matricialBloch_iff hf₀_diff).mpr hf₀_bloch
    have hm1 := mem_MOne_iff.mp (hA (toeplitzOfFun f₀) (isToeplitz_toeplitzOfFun f₀) hB)
    rw [mOneENorm_schurMul_toeplitzOfFun] at hm1
    have hf₀_eq : f₀ = fun z ↦ p₀.eval z := rfl
    have hcoeff (k : ℕ) : taylorCoeff f₀ k = if k = k₀ then 1 else 0 := by
      rw [hf₀_eq, taylorCoeff_poly_eval]
      simp [p₀, Polynomial.coeff_X_pow]
    have hsum : (∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f₀ k‖ₑ) = diagTraceENorm A k₀ := by
      rw [tsum_eq_single k₀]
      · simp [hcoeff k₀]
      · intro k hk; simp [hcoeff k, hk]
    rwa [hsum] at hm1
  let w : ℕ → ℝ := fun k ↦ (diagTraceENorm A k).toReal
  have hmem (g : Complex.DiskBlochSpace) :
      Memℓp (fun k : ℕ ↦ (w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g) 1 := by
    have hs := diskBloch_to_scalarBloch g
    have hB : toeplitzOfFun (g : ℂ → ℂ) ∈ MatricialBloch :=
      (toeplitzOfFun_mem_matricialBloch_iff hs.1.1).mpr hs.1
    have hm1 := mem_MOne_iff.mp (hA (toeplitzOfFun (g : ℂ → ℂ))
      (isToeplitz_toeplitzOfFun _) hB)
    rw [mOneENorm_schurMul_toeplitzOfFun] at hm1
    have heq : (fun k : ℕ ↦
        ((‖(w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g‖₊ : ℝ≥0) : ℝ≥0∞)) =
        fun k : ℕ ↦ diagTraceENorm A k * ‖taylorCoeff (g : ℂ → ℂ) k‖ₑ := funext fun k ↦ by
      change ‖(w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g‖ₑ = _
      rw [← hs.2.1 k, ← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
        ENNReal.ofReal_toReal (hdiag_lt k).ne]
    have hne : (∑' k : ℕ,
        ((‖(w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g‖₊ : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
      rw [heq]; exact hm1.ne
    have hsum_nn := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have hsum_r : Summable fun k : ℕ ↦
        ‖(w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g‖ :=
      NNReal.summable_coe.mpr hsum_nn
    exact memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum_r)
  let Λ_lin : Complex.DiskBlochSpace →ₗ[ℂ] ℓ¹(ℕ, ℂ) :=
    { toFun g := ⟨fun k ↦ (w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g, hmem g⟩
      map_add' g₁ g₂ := by
        ext k; simp only [lp.coeFn_add, Pi.add_apply, map_add]; ring
      map_smul' c g := by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
        ring }
  let Λ : Complex.DiskBlochSpace →L[ℂ] ℓ¹(ℕ, ℂ) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := Λ_lin) fun u g y hu hLu ↦ by
      ext k
      have hcoord : Tendsto (fun n ↦ (Λ_lin (u n)) k) atTop (𝓝 (y k)) :=
        ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k).continuous.tendsto y).comp hLu
      have hval : Tendsto (fun n ↦ (Λ_lin (u n)) k) atTop (𝓝 ((Λ_lin g) k)) := by
        change Tendsto (fun n ↦ (w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k (u n))
          atTop (𝓝 ((w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g))
        exact tendsto_const_nhds.mul
          (((Complex.DiskBlochSpace.taylorCoeffCLM k).continuous.tendsto g).comp hu)
      exact tendsto_nhds_unique hcoord hval
  have hbd : sigmaENorm A ≤ ENNReal.ofReal ‖Λ‖ := by
    refine iSup₂_le fun f hf ↦ ?_
    obtain ⟨g, hcoeff, hnorm⟩ := scalarBloch_to_diskBloch f hf.1
    have hg_norm : ‖g‖ ≤ 1 := by
      rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, hnorm, ENNReal.ofReal_one,
        ← scalarBlochENorm_ofReal_scalarBlochNorm hf.1, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hf.2
    have hL_norm : ‖Λ g‖ ≤ ‖Λ‖ := (Λ.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _)
      hg_norm)
    have hsum_eq : ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff f k‖ₑ =
        ENNReal.ofReal ‖Λ g‖ := by
      rw [lp.norm_eq_tsum_rpow (p := 1) (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      have hs := (lp.memℓp (Λ g)).summable (p := 1) (by norm_num)
      simp only [ENNReal.toReal_one, Real.rpow_one] at hs
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
      refine tsum_congr fun k ↦ ?_
      change diagTraceENorm A k * ‖taylorCoeff f k‖ₑ =
        ENNReal.ofReal ‖(w k : ℂ) * Complex.DiskBlochSpace.taylorCoeffCLM k g‖
      rw [hcoeff k, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
        ENNReal.ofReal_toReal (hdiag_lt k).ne]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal hL_norm
  exact hbd.trans_lt ENNReal.ofReal_lt_top

/-- Unconditional quantitative lower bound:
$\|A\|_{\mathcal{M}_{S_1}(2,1)} \le 1170000 \, \sigma(A)$ for every upper-triangular matrix
`A`. -/
theorem ms1ENorm_le_mul_sigmaENorm (A : UpperTriMatrix) :
    ms1ENorm A ≤ ENNReal.ofReal 1170000 * sigmaENorm A := by
  by_cases hsig : sigmaENorm A = ⊤
  · rw [hsig, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    exact le_top
  have hsig_lt : sigmaENorm A < ⊤ := lt_top_iff_ne_top.mpr hsig
  have hdiag_lt : ∀ k : ℕ, diagTraceENorm A k < ⊤ := fun k ↦ by
    let p₀ : ℂ[X] := Polynomial.X ^ k
    let f₀ : ℂ → ℂ := fun z ↦ p₀.eval z
    have hf₀_diff : DifferentiableOn ℂ f₀ (ball 0 1) := p₀.differentiable.differentiableOn
    have hf₀_enorm : scalarBlochENorm f₀ ≤ 2 := by
      rw [scalarBlochENorm_eq hf₀_diff]
      have hsup : (⨆ z : ball (0 : ℂ) 1,
          ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f₀ z‖ₑ) ≤ 2 := by
        refine iSup_le fun z ↦ ?_
        have hz1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by
          have := mem_ball_zero_iff.mp z.2
          nlinarith [norm_nonneg (z : ℂ)]
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hz1]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [f₀, p₀]
        · have hder : deriv f₀ z.1 = (k : ℂ) * z.1 ^ (k - 1) := by simp [f₀, p₀]
          rw [hder, norm_mul, Complex.norm_natCast, norm_pow, ← mul_assoc]
          exact (ENNReal.ofReal_le_ofReal (one_sub_sq_mul_nat_mul_pow_le_two
            (norm_nonneg z.1) (mem_ball_zero_iff.mp z.2) hk)).trans_eq (by norm_num)
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have heq : (⨆ z : ball (0 : ℂ) 1,
            ENNReal.ofReal (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f₀ z‖ₑ) = 0 := by
          refine le_antisymm (iSup_le fun z ↦ by simp [f₀, p₀]) zero_le
        rw [heq, zero_add]
        simp only [f₀, p₀]
        norm_num
      · have hf₀0 : ‖f₀ 0‖ₑ = 0 := by simp [f₀, p₀, hk.ne']
        rw [hf₀0, add_zero]
        exact hsup
    have hf₀_bloch : IsScalarBloch f₀ :=
      (isScalarBloch_iff f₀).mpr (hf₀_enorm.trans_lt (by norm_num))
    have hmul := sigmaENorm_mul_scalarBlochENorm A hf₀_bloch
    have hf₀_eq : f₀ = fun z ↦ p₀.eval z := rfl
    have hcoeff : taylorCoeff f₀ k = 1 := by
      rw [hf₀_eq, taylorCoeff_poly_eval]
      simp [p₀]
    have hle : diagTraceENorm A k ≤ ∑' m : ℕ, diagTraceENorm A m * ‖taylorCoeff f₀ m‖ₑ := by
      calc diagTraceENorm A k = diagTraceENorm A k * ‖taylorCoeff f₀ k‖ₑ := by
            simp [hcoeff]
        _ ≤ ∑' m : ℕ, diagTraceENorm A m * ‖taylorCoeff f₀ m‖ₑ :=
            le_tsum (fun m ↦ diagTraceENorm A m * ‖taylorCoeff f₀ m‖ₑ) k
    exact (hle.trans (hmul.trans (mul_le_mul_of_nonneg_left hf₀_enorm zero_le))).trans_lt
      (ENNReal.mul_lt_top hsig_lt (by norm_num))
  have hS_lt : ∀ n : ℕ, blockTraceENorm A n < ⊤ := fun n ↦ by
    rw [blockTraceENorm]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
    exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.pow_lt_top (hdiag_lt k)
  let S : ℕ → ℝ := fun n ↦ (blockTraceENorm A n).toReal
  have hS_eq (n : ℕ) : S n = Real.sqrt (∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal ^ 2) := by
    have heq : blockTraceENorm A n =
        ENNReal.ofReal (Real.sqrt (∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal ^ 2)) := by
      rw [blockTraceENorm, Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hdiag_lt k).ne]
    dsimp [S]
    rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hN_le : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), blockTraceENorm A n ≤
      ENNReal.ofReal 1170000 * sigmaENorm A := by
    intro N
    have hpoly (n : ℕ) : ∃ g : ℂ[X],
        (S n ≤ ∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal * ‖g.coeff k‖) ∧
        g.circleSupNorm ≤ 3750 ∧
        (n ≤ 1 → ∀ k ∈ g.support, k ∈ dyadicBlock n ∧ k < 4) ∧
        (2 ≤ n → ∀ k ∈ g.support, 2 ^ (n - 2) ≤ k ∧ k < 2 ^ (n + 2)) := by
      by_cases hSn : S n = 0
      · refine ⟨0, ?_, by simp, fun _ _ hk ↦ by simp at hk, fun _ _ hk ↦ by simp at hk⟩
        rw [hSn]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
      · have hSn_pos : 0 < S n := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hSn)
        let t : ℕ → ℝ := fun k ↦ (diagTraceENorm A k).toReal / S n
        have ht_nn : ∀ k ∈ dyadicBlock n, 0 ≤ t k := fun _ _ ↦
          div_nonneg ENNReal.toReal_nonneg hSn_pos.le
        obtain ⟨g, hmaj, hcirc, hlow, hhigh⟩ := exists_analyticMajorant_dyadic n ht_nn
        have hsum_t2 : ∑ k ∈ dyadicBlock n, t k ^ 2 = 1 := by
          have hsq : S n ^ 2 = ∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal ^ 2 := by
            rw [hS_eq n, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          calc ∑ k ∈ dyadicBlock n, t k ^ 2
              = (∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal ^ 2) / S n ^ 2 := by
                simp_rw [t, div_pow, ← Finset.sum_div]
            _ = S n ^ 2 / S n ^ 2 := by rw [hsq]
            _ = 1 := div_self (pow_ne_zero 2 hSn_pos.ne')
        have hcirc' : g.circleSupNorm ≤ 3750 := by
          rw [← hInftyNorm_poly_eval]
          simpa [hsum_t2] using hcirc
        have hS_bd : S n ≤ ∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal * ‖g.coeff k‖ := by
          have h1 : S n = ∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal * t k := by
            calc S n = S n ^ 2 / S n := by field_simp [hSn_pos.ne']
              _ = (∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal ^ 2) / S n := by
                  rw [hS_eq n, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              _ = ∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal * t k := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  dsimp [t]; ring
          rw [h1]
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simpa [taylorCoeff_poly_eval] using hmaj k hk
        exact ⟨g, hS_bd, hcirc', hlow, hhigh⟩
    choose g hg_sum hg_circ hg_low hg_high using hpoly
    have hclass (i : Fin 4) :
        ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n % 4 = i.1), blockTraceENorm A n ≤
          ENNReal.ofReal 292500 * sigmaENorm A := by
      let E : Finset ℕ := (Finset.range (N + 1)).filter (fun n ↦ n % 4 = i.1)
      let h : ℕ → ℂ[X] := fun n ↦ if n ∈ E then g n else 0
      let f_i : ℂ[X] := ∑ n ∈ Finset.range (N + 1), h n
      have hblock := scalarBlochNorm_sum_block_poly_le (N := N) (h := h) (M := 3750)
        (fun n _ ↦ by
          rw [hInftyNorm_poly_eval]
          dsimp [h]; split_ifs
          · exact hg_circ n
          · simp)
        (fun n hn1 _ k hk ↦ by
          dsimp [h] at hk; split_ifs at hk with hnE
          · exact (hg_low n hn1 k hk).2
          · simp at hk)
        (fun n hn2 _ k hk ↦ by
          dsimp [h] at hk; split_ifs at hk with hnE
          · exact hg_high n hn2 k hk
          · simp at hk)
      have hnorm_fi : scalarBlochENorm (fun z ↦ f_i.eval z) ≤ ENNReal.ofReal 292500 := by
        rw [← scalarBlochENorm_ofReal_scalarBlochNorm hblock.1]
        exact ENNReal.ofReal_le_ofReal (hblock.2.trans_eq (by norm_num : (78 : ℝ) * 3750 = 292500))
      have hdisj_coeff : ∀ n ∈ E, ∀ k ∈ dyadicBlock n, f_i.coeff k = (g n).coeff k := by
        intro n hn k hk
        have hzero : ∀ m ∈ Finset.range (N + 1), m ≠ n → (h m).coeff k = 0 := by
          intro m _ hmn
          dsimp [h]; split_ifs with hmE
          · by_contra hne
            have hmem := Polynomial.mem_support_iff.mpr hne
            have hmod : m % 4 = n % 4 :=
              (Finset.mem_filter.mp hmE).2.trans (Finset.mem_filter.mp hn).2.symm
            have hm_dm := (Nat.div_add_mod m 4).symm
            have hn_dm := (Nat.div_add_mod n 4).symm
            rcases lt_or_gt_of_ne hmn with hlt | hgt
            · have hle : m + 4 ≤ n := by
                have hdiv : m / 4 < n / 4 := by
                  rw [hm_dm, hn_dm, hmod] at hlt
                  omega
                omega
              have hn2 : 2 ≤ n := by omega
              have hk_ge : 2 ^ n ≤ k :=
                ((dyadicBlock_of_pos (Nat.lt_of_lt_of_le (by norm_num) hn2) ▸
                  Finset.mem_Ico).mp hk).1
              by_cases hm1 : m ≤ 1
              · have hk4 := (hg_low m hm1 k hmem).2
                have h4le : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn2
                omega
              · have hm2 : 2 ≤ m := by omega
                have hkl := (hg_high m hm2 k hmem).2
                have h2le : 2 ^ (m + 2) ≤ 2 ^ n :=
                  Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
                omega
            · have hle : n + 4 ≤ m := by
                have hdiv : n / 4 < m / 4 := by
                  rw [hm_dm, hn_dm, hmod] at hgt
                  omega
                omega
              have hm2 : 2 ≤ m := by omega
              have hk_ge : 2 ^ (m - 2) ≤ k := (hg_high m hm2 k hmem).1
              by_cases hn0 : n = 0
              · subst hn0
                have hmem0 : k = 0 ∨ k = 1 := by simpa [dyadicBlock_zero] using hk
                have h4le : 4 ≤ 2 ^ (m - 2) :=
                  (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
                    (show 2 ≤ m - 2 by omega)).trans_eq' (by norm_num)
                omega
              · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
                have hk_lt : k < 2 ^ (n + 1) :=
                  ((dyadicBlock_of_pos hn_pos ▸ Finset.mem_Ico).mp hk).2
                have h2le : 2 ^ (n + 1) ≤ 2 ^ (m - 2) :=
                  Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
                omega
          · simp
        change (Polynomial.lcoeff ℂ k) f_i = (g n).coeff k
        dsimp only [f_i]
        rw [map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single n hzero (fun hnot ↦ absurd (Finset.mem_filter.mp hn).1 hnot)]
        dsimp [h]; rw [ite_eq_left hn]
      have hsum_real : ∑ n ∈ E, blockTraceENorm A n ≤
          ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ := by
        have hsub : ∀ n ∈ E, blockTraceENorm A n ≤
            ∑ k ∈ dyadicBlock n, diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ := by
          intro n hn
          rw [← ENNReal.ofReal_toReal (hS_lt n).ne]
          change ENNReal.ofReal (S n) ≤ _
          calc ENNReal.ofReal (S n)
              ≤ ENNReal.ofReal (∑ k ∈ dyadicBlock n, (diagTraceENorm A k).toReal *
                  ‖(g n).coeff k‖) := ENNReal.ofReal_le_ofReal (hg_sum n)
            _ = ∑ k ∈ dyadicBlock n, ENNReal.ofReal ((diagTraceENorm A k).toReal *
                  ‖(g n).coeff k‖) :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                  mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
            _ = ∑ k ∈ dyadicBlock n,
                  diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ := by
                refine Finset.sum_congr rfl fun k hk ↦ ?_
                rw [taylorCoeff_poly_eval, hdisj_coeff n hn k hk,
                  ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal (hdiag_lt k).ne, ofReal_norm]
        calc ∑ n ∈ E, blockTraceENorm A n
            ≤ ∑ n ∈ E, ∑ k ∈ dyadicBlock n,
                diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ :=
              Finset.sum_le_sum hsub
          _ = ∑ k ∈ E.biUnion dyadicBlock,
                diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ := by
              rw [Finset.sum_biUnion]
              intro a _ b _ hab
              exact pairwise_disjoint_dyadicBlock hab
          _ ≤ ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ :=
              CompleteLattice.summable.sum_le_tsum _ (fun _ _ ↦ zero_le)
      calc ∑ n ∈ E, blockTraceENorm A n
          ≤ ∑' k : ℕ, diagTraceENorm A k * ‖taylorCoeff (fun z ↦ f_i.eval z) k‖ₑ := hsum_real
        _ ≤ sigmaENorm A * scalarBlochENorm (fun z ↦ f_i.eval z) :=
            sigmaENorm_mul_scalarBlochENorm A hblock.1
        _ ≤ sigmaENorm A * ENNReal.ofReal 292500 :=
            mul_le_mul_of_nonneg_left hnorm_fi zero_le
        _ = ENNReal.ofReal 292500 * sigmaENorm A := mul_comm _ _
    have hsplit : Finset.range (N + 1) = (Finset.univ : Finset (Fin 4)).biUnion
        fun i ↦ (Finset.range (N + 1)).filter (fun n ↦ n % 4 = i.1) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hn ↦ ⟨⟨n % 4, Nat.mod_lt n (by norm_num)⟩, hn, rfl⟩, fun ⟨_, hn, _⟩ ↦ hn⟩
    have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
        fun i ↦ (Finset.range (N + 1)).filter (fun n ↦ n % 4 = i.1) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hni hnj
      apply hij
      exact Fin.ext ((Finset.mem_filter.mp hni).2.symm.trans (Finset.mem_filter.mp hnj).2)
    calc ∑ n ∈ Finset.range (N + 1), blockTraceENorm A n
        = ∑ i ∈ (Finset.univ : Finset (Fin 4)),
            ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n % 4 = i.1), blockTraceENorm A n := by
          conv_lhs => rw [hsplit]
          exact Finset.sum_biUnion hdisj
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin 4)), ENNReal.ofReal 292500 * sigmaENorm A :=
          Finset.sum_le_sum fun i _ ↦ hclass i
      _ = ENNReal.ofReal 1170000 * sigmaENorm A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            show ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  rw [ms1ENorm_eq_tsum_blockTraceENorm]
  exact ENNReal.tsum_le_of_sum_range_le fun N ↦ by
    cases N with
    | zero => simp
    | succ M => exact hN_le M

/-- Characterization of $\mathcal{M}_{S_1}(2,1)$ by Toeplitz tests: an upper-triangular matrix
`A` tests finite against every Toeplitz matrix in $\mathcal{B}(D, \ell_2)$ iff
$A \in \mathcal{M}_{S_1}(2,1)$, with two-sided equivalence
$\sigma(A) \le 16 \|A\|_{\mathcal{M}_{S_1}(2,1)}$ and
$\|A\|_{\mathcal{M}_{S_1}(2,1)} \le 1170000\,\sigma(A)$. -/
theorem toeplitz_test_iff_mem_ms1 (A : UpperTriMatrix) :
    ((∀ B : UpperTriMatrix, IsToeplitz B → B ∈ MatricialBloch → schurMul A B ∈ MOne) ↔
      A ∈ MS1) ∧
    sigmaENorm A ≤ ENNReal.ofReal 16 * ms1ENorm A ∧
    ms1ENorm A ≤ ENNReal.ofReal 1170000 * sigmaENorm A := by
  refine ⟨⟨fun hA ↦ ?_, fun hA B hT hB ↦ ?_⟩,
    sigmaENorm_le_mul_ms1ENorm A, ms1ENorm_le_mul_sigmaENorm A⟩
  · rw [mem_MS1_iff]
    exact (ms1ENorm_le_mul_sigmaENorm A).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sigmaENorm_lt_top_of_toeplitzTest A hA))
  · obtain ⟨c, rfl⟩ := isToeplitz_iff_exists_toeplitzMatrix.mp hT
    obtain ⟨f, hf, hcoeff⟩ := toeplitzMatrix_mem_matricialBloch_iff.mp hB
    rw [← hcoeff, ← toeplitzOfFun_def, mem_MOne_iff]
    exact (mOneENorm_schurMul_toeplitzOfFun_le_ms1ENorm A hf).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mem_MS1_iff.mp hA)) hf.2)

/-- Real-valued equivalence between $\sigma(A)$ and $\|A\|_{\mathcal{M}_{S_1}(2,1)}$ for
$A \in \mathcal{M}_{S_1}(2,1)$. -/
theorem sigmaNorm_eqsim_ms1Norm {A : UpperTriMatrix} (hA : A ∈ MS1) :
    sigmaNorm A ≤ 16 * ms1Norm A ∧ ms1Norm A ≤ 1170000 * sigmaNorm A := by
  have hms1 : ms1ENorm A < ⊤ := mem_MS1_iff.mp hA
  have hsig : sigmaENorm A < ⊤ :=
    (sigmaENorm_le_mul_ms1ENorm A).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hms1)
  constructor
  · have h1 := sigmaENorm_le_mul_ms1ENorm A
    rw [← ENNReal.ofReal_toReal hsig.ne, ← ms1ENorm_ofReal_ms1Norm hA,
      ← ENNReal.ofReal_mul (by norm_num)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (ms1Norm_nonneg A))).mp h1
  · have h2 := ms1ENorm_le_mul_sigmaENorm A
    rw [← ms1ENorm_ofReal_ms1Norm hA, ← ENNReal.ofReal_toReal hsig.ne,
      ← ENNReal.ofReal_mul (by norm_num)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp h2

/-- Bundled Toeplitz-test characterization of $\mathcal{M}_{S_1}(2,1)$ and uniform two-sided
quantitative equivalence between $\sigma(A)$ and $\|A\|_{\mathcal{M}_{S_1}(2,1)}$. -/
theorem theorem_C :
    (∀ A : UpperTriMatrix,
      (∀ B : UpperTriMatrix, IsToeplitz B → B ∈ MatricialBloch → schurMul A B ∈ MOne) ↔
        A ∈ MS1) ∧
    (∀ A : UpperTriMatrix,
      sigmaENorm A ≤ ENNReal.ofReal 16 * ms1ENorm A ∧
        ms1ENorm A ≤ ENNReal.ofReal 1170000 * sigmaENorm A) :=
  ⟨fun A ↦ (toeplitz_test_iff_mem_ms1 A).1,
    fun A ↦ ⟨sigmaENorm_le_mul_ms1ENorm A, ms1ENorm_le_mul_sigmaENorm A⟩⟩

end ToeplitzTests

/-! ### Strict inclusion (`thm:necessary`), Theorem B, and Toeplitz remarks (`rem:notoeplitz`) -/

section NecessityAndSandwich

/-- Comparison $\sigma(A) \le \|A\|_K$. -/
theorem sigmaENorm_le_kotheDualENorm (A : UpperTriMatrix) :
    sigmaENorm A ≤ kotheDualENorm A := by
  refine iSup₂_le fun f hf ↦ ?_
  rw [← mOneENorm_schurMul_toeplitzOfFun]
  have hB : toeplitzOfFun f ∈ MatricialBloch :=
    (toeplitzOfFun_mem_matricialBloch_iff hf.1.1).mpr hf.1
  have hB_le : blochENorm (toeplitzOfFun f) ≤ 1 := by
    rw [blochENorm_toeplitzOfFun_eq_scalarBlochENorm hf.1.1,
      ← scalarBlochENorm_ofReal_scalarBlochNorm hf.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hf.2
  exact le_iSup₂ (f := fun B (_ : B ∈ MatricialBloch ∧ blochENorm B ≤ 1) ↦
    mOneENorm (schurMul A B)) (toeplitzOfFun f) ⟨hB, hB_le⟩

/-- Quantitative necessity bound $\|A\|_{\mathcal{M}_{S_1}(2,1)} \le 1170000\,\|A\|_K$. -/
theorem ms1ENorm_le_mul_kotheDualENorm (A : UpperTriMatrix) :
    ms1ENorm A ≤ ENNReal.ofReal 1170000 * kotheDualENorm A :=
  (ms1ENorm_le_mul_sigmaENorm A).trans
    (mul_le_mul_of_nonneg_left (sigmaENorm_le_kotheDualENorm A) zero_le)

/-- Quantitative sufficiency bound $\|A\|_K \le 16 \min(\|A\|_{\mathcal{R}(2,1)},
\|A\|_{\mathcal{C}(2,1)})$. -/
theorem kotheDualENorm_le_mul_min_r21_c21 (A : UpperTriMatrix) :
    kotheDualENorm A ≤ ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) := by
  refine iSup₂_le fun B hB ↦ ?_
  calc mOneENorm (schurMul A B)
      ≤ ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) * blochENorm B :=
        sufficient_kotheDual.1 A B hB.1
    _ ≤ ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) * 1 :=
        mul_le_mul_of_nonneg_left hB.2 zero_le
    _ = ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) := mul_one _

/-- Strict inclusion $\mathcal{B}(D, \ell_2)^K \subsetneq \mathcal{M}_{S_1}(2, 1)$ with
quantitative bound $\|A\|_{\mathcal{M}_{S_1}(2,1)} \le 1170000\,\sigma(A)$. -/
theorem kotheDual_matricialBloch_lt_ms1 :
    kotheDual (MatricialBloch : Set UpperTriMatrix) < MS1 ∧
      ∀ A : UpperTriMatrix, A ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) →
        ms1ENorm A ≤ ENNReal.ofReal 1170000 * sigmaENorm A := by
  have hle : kotheDual (MatricialBloch : Set UpperTriMatrix) ≤ MS1 := by
    intro A hA
    rw [← (toeplitz_test_iff_mem_ms1 A).1]
    intro B _ hB
    exact (mem_kotheDual_iff.mp hA) B hB
  have hlt : kotheDual (MatricialBloch : Set UpperTriMatrix) < MS1 :=
    lt_of_le_of_ne hle fun heq ↦
      dichotomy_part_ii.2.2.2 (heq ▸ dichotomy_part_i.2.1)
  exact ⟨hlt, fun A _ ↦ ms1ENorm_le_mul_sigmaENorm A⟩

/-- Two-sided sandwich $\mathcal{R}(2, 1) + \mathcal{C}(2, 1) \subset \mathcal{B}(D, \ell_2)^K
\subsetneq \mathcal{M}_{S_1}(2, 1)$ with proper inclusions of both $\mathcal{R}(2, 1)$ and
$\mathcal{C}(2, 1)$ in $\mathcal{B}(D, \ell_2)^K$. -/
theorem sandwich_cor :
    R21 ⊔ C21 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      kotheDual (MatricialBloch : Set UpperTriMatrix) < MS1 ∧
      R21 < kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      C21 < kotheDual (MatricialBloch : Set UpperTriMatrix) :=
  ⟨sufficient_kotheDual.2, kotheDual_matricialBloch_lt_ms1.1,
    incomparable_row_col.2.2.2, incomparable_row_col.1.2.2⟩

/-- Bundled two-sided quantitative sandwich $\mathcal{R}(2, 1) + \mathcal{C}(2, 1) \subset
\mathcal{B}(D, \ell_2)^K \subsetneq \mathcal{M}_{S_1}(2, 1)$, closed-graph finiteness of
$\|A\|_K$, and nonemptiness of $\mathcal{B}(D, \ell_2)^K \setminus \mathcal{R}(2, 1)$ and
$\mathcal{B}(D, \ell_2)^K \setminus \mathcal{C}(2, 1)$. -/
theorem theorem_B :
    (R21 ⊔ C21 ≤ kotheDual (MatricialBloch : Set UpperTriMatrix) ∧
      kotheDual (MatricialBloch : Set UpperTriMatrix) < MS1) ∧
    (∀ A B : UpperTriMatrix, B ∈ MatricialBloch →
      mOneENorm (schurMul A B) ≤
        ENNReal.ofReal 16 * min (r21ENorm A) (c21ENorm A) * blochENorm B) ∧
    (∀ A : UpperTriMatrix, ms1ENorm A ≤ ENNReal.ofReal 1170000 * kotheDualENorm A) ∧
    (∀ A : UpperTriMatrix, A ∈ kotheDual (MatricialBloch : Set UpperTriMatrix) →
      kotheDualENorm A < ⊤) ∧
    (Set.Nonempty ((kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) \
      (R21 : Set UpperTriMatrix)) ∧
      Set.Nonempty ((kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) \
        (C21 : Set UpperTriMatrix))) := by
  refine ⟨⟨sufficient_kotheDual.2, kotheDual_matricialBloch_lt_ms1.1⟩,
    sufficient_kotheDual.1, ms1ENorm_le_mul_kotheDualENorm,
    fun _ hA ↦ kotheDualENorm_lt_top_of_mem_kotheDual hA, ?_⟩
  exact ⟨⟨incompA3,
      sufficient_kotheDual.2 (Submodule.mem_sup_right incomparable_row_col.2.1),
      incomparable_row_col.2.2.1⟩,
    ⟨dichotomyA2,
      sufficient_kotheDual.2 (Submodule.mem_sup_left incomparable_row_col.1.1),
      incomparable_row_col.1.2.1⟩⟩

/-- No nonzero Toeplitz matrix belongs to $\mathcal{B}(D, \ell_2)^K$. -/
theorem eq_zero_of_isToeplitz_of_mem_kotheDual {B : UpperTriMatrix} (hT : IsToeplitz B)
    (hmem : B ∈ kotheDual (MatricialBloch : Set UpperTriMatrix)) : B = 0 := by
  have hms1 : B ∈ MS1 := kotheDual_matricialBloch_lt_ms1.1.le hmem
  have hdiag (k : ℕ) : diagTraceENorm B k = 0 := by
    have hlt : diagTraceENorm B k < ⊤ := by
      have hsq : (diagTraceENorm B k ^ 2) ^ (1 / 2 : ℝ) ≤
          blockTraceENorm B (Nat.log 2 k) := by
        rw [blockTraceENorm]
        exact ENNReal.rpow_le_rpow
          (Finset.single_le_sum (f := fun m ↦ diagTraceENorm B m ^ 2)
            (fun _ _ ↦ zero_le) (mem_dyadicBlock_iff.mpr rfl)) (by norm_num)
      have h1 : diagTraceENorm B k ≤ blockTraceENorm B (Nat.log 2 k) := by
        rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hsq
      have h2 : blockTraceENorm B (Nat.log 2 k) ≤ ms1ENorm B := by
        rw [ms1ENorm_eq_tsum_blockTraceENorm]
        exact le_tsum (blockTraceENorm B) (Nat.log 2 k)
      exact (h1.trans h2).trans_lt (mem_MS1_iff.mp hms1)
    rw [diagTraceENorm_eq_tsum_enorm] at hlt
    have heq : (∑' l : ℕ+, ‖diagEntry B k l‖ₑ) = ∑' _l : ℕ+, ‖diagEntry B k 1‖ₑ :=
      tsum_congr fun l ↦ by rw [hT k l]
    rw [heq] at hlt
    by_cases hc : ‖diagEntry B k 1‖ₑ = 0
    · rw [diagTraceENorm_eq_tsum_enorm, heq]; simp [hc]
    · have htop : (∑' _l : ℕ+, ‖diagEntry B k 1‖ₑ) = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero hc
      rw [htop] at hlt
      exact absurd hlt (lt_irrefl ⊤)
  ext j m
  change B j m = (0 : UpperTriMatrix) j m
  by_cases hjm : (j : ℕ) ≤ (m : ℕ)
  · rw [apply_eq_diagEntry_of_le B hjm]
    have hle : ‖diagEntry B ((m : ℕ) - (j : ℕ)) j‖ₑ ≤ diagTraceENorm B ((m : ℕ) - (j : ℕ)) := by
      rw [diagTraceENorm_eq_tsum_enorm]
      exact le_tsum (fun l ↦ ‖diagEntry B ((m : ℕ) - (j : ℕ)) l‖ₑ) j
    rw [hdiag, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
    exact hle
  · exact B.upper_tri (not_le.mp hjm)

/-- Toeplitz tests identify $\mathcal{M}_{S_1}(2,1)$ while passing to all of
$\mathcal{B}(D, \ell_2)$ leaves $\mathcal{B}(D, \ell_2)^K$ strictly smaller and unreachable by any
permutation-invariant diagonal functional. -/
theorem toeplitz_vs_full_kotheDual :
    {A : UpperTriMatrix | ∀ B : UpperTriMatrix, IsToeplitz B → B ∈ MatricialBloch →
      schurMul A B ∈ MOne} = (MS1 : Set UpperTriMatrix) ∧
    (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix) ≠
      (MS1 : Set UpperTriMatrix) ∧
    (∀ Φ : UpperTriMatrix → ℝ≥0∞, IsDiagPermInvariant Φ → ∀ S : Set (ℕ → ℝ≥0∞),
      {A : UpperTriMatrix | (fun k : ℕ ↦ Φ (diagMat A k)) ∈ S} ≠
        (kotheDual (MatricialBloch : Set UpperTriMatrix) : Set UpperTriMatrix)) :=
  ⟨Set.ext fun A ↦ (toeplitz_test_iff_mem_ms1 A).1,
    SetLike.coe_injective.ne kotheDual_matricialBloch_lt_ms1.1.ne,
    no_diagonal_description⟩

end NecessityAndSandwich

end Papers.arxiv_2607_17846
