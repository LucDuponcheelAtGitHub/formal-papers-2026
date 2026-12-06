module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.ScaleFunction
public import Papers.arxiv_2604_08889.BoundedVariation
public import Papers.arxiv_2604_08889.Defs
public import Papers.arxiv_2604_08889.OrbitRAP
public import Papers.arxiv_2604_08889.RationalToME
public import Papers.arxiv_2604_08889.UnboundedVariation

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2604_08889.ProcessConstruction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Non-Vacuity Witnesses (Phase-Type, Non-Phase-Type ME, and Rational LST)

This module constructs concrete, non-degenerate, joint-hypothesis non-vacuity witnesses for the
headline theorems of Angtuncio Hernández and Peralta, *Matrix Representations for Scale Functions
of Spectrally Negative Lévy Processes with Rational Jumps* (`arXiv:2604.08889v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.expRep_bv_zero_witness`,
  `Papers.arxiv_2604_08889.expRep_bv_pos_witness`: order-1 exponential bounded-variation
  witnesses (`d = 2`, `σ = 0`, `λ = 1`, `μ = 1`) at `q = 0` (`Φ_0 = 0`, closed form
  `W^(0)(x) = 1 - (1 / 2) e^{-x / 2}`) and `q = 3 / 2` (`Φ_q = 1`), proving `IsScaleFunction`
  directly and instantiating `theorem_scaleFnBV`.
* `Papers.arxiv_2604_08889.expRep_uv_zero_witness`,
  `Papers.arxiv_2604_08889.expRep_uv_pos_witness`: order-1 exponential unbounded-variation
  witnesses (`d = 2`, `σ = 1`, `λ = 1`, `μ = 1`) at `q = 0` (`Φ_0 = 0`) and `q = 2` (`Φ_q = 1`),
  proving `IsScaleFunction` via Metzler semigroup monotonicity and instantiating
  `theorem_scaleFnUV`.
* `Papers.arxiv_2604_08889.cosineSq_firstMoment_eq`,
  `Papers.arxiv_2604_08889.nonPhaseType_me_bv_uv_hypotheses_witness`: genuinely non-phase-type
  order-3 matrix-exponential witnesses (`cosineSqAlpha`, `cosineSqMatrix`) with `d = 5`, `λ = 1`,
  certifying `E[C] = 11 / 15`, `ψ'(Φ_q) > 0` for all `q ≥ 0` in both bounded and unbounded
  variation, `IsTerminatingTwoSpaceRAP`, Hurwitz stability of `G - Φ_q I`, exact Laplace
  transforms, and non-existence of any phase-type representation of any dimension.
* `Papers.arxiv_2604_08889.isRationalLST_expMeasure`,
  `Papers.arxiv_2604_08889.rationalToME_expMeasure_one_witness`: explicit rational-to-ME witness
  on `expMeasure 1`, instantiating `isStandardizedMatrixExponentialRep_of_isRationalLST` and
  `compoundPoissonPsi_eq_meLaplaceExponent_standardized`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. General Convexity and Metzler Semigroup Helpers -/

section GeneralHelpers

private lemma neg_mulVec_one_eq_witness {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    -(T *ᵥ (1 : ι → ℝ)) = -T *ᵥ (fun _ ↦ (1 : ℝ)) := by
  rw [Matrix.neg_mulVec]; rfl

private lemma isMatrixExponentialRep_of_std_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} {T : Matrix ι ι ℝ} (hME : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-(T *ᵥ (1 : ι → ℝ))) :=
  neg_mulVec_one_eq_witness T ▸ hME.isMatrixExponentialRep

private lemma deriv_meLaplaceExponent_le_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d σ lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hrep : IsMatrixExponentialRep α T t) {θ : ℝ} (hθ : 0 ≤ θ) :
    deriv (meLaplaceExponent d σ lam α T t) 0 ≤ deriv (meLaplaceExponent d σ lam α T t) θ := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · exact le_rfl
  · let ψ := meLaplaceExponent d σ lam α T t
    have hconv : ConvexOn ℝ (Ici 0) ψ :=
      IsMatrixExponentialRep.convexOn_meLaplaceExponent hrep d σ hlam
    have hd0 : HasDerivAt ψ (deriv ψ 0) 0 := by
      have hd := hasDerivAt_meLaplaceExponent d σ lam α hrep.isHurwitzStable t le_rfl
      exact hd.deriv ▸ hd
    have hdθ : HasDerivAt ψ (deriv ψ θ) θ := by
      have hd := hasDerivAt_meLaplaceExponent d σ lam α hrep.isHurwitzStable t hθ
      exact hd.deriv ▸ hd
    have hlow : deriv ψ 0 ≤ (ψ θ - ψ 0) / (θ - 0) := by
      have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp (hd0.hasDerivWithinAt (s := Ioi 0))
      rw [Set.sdiff_singleton_eq_self (by simp)] at hsl0
      refine le_of_tendsto (hsl0.congr fun s ↦ slope_def_field ψ 0 s) ?_
      filter_upwards [Ioo_mem_nhdsGT hθ_pos] with s hs
      exact hconv.secant_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hθ)
        hs.1.ne' hθ_pos.ne' hs.2.le
    have hupp : (ψ θ - ψ 0) / (θ - 0) ≤ deriv ψ θ := by
      have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp (hdθ.hasDerivWithinAt (s := Iio θ))
      rw [Set.sdiff_singleton_eq_self (by simp)] at hsl0
      refine ge_of_tendsto (hsl0.congr fun s ↦ slope_def_field ψ θ s) ?_
      filter_upwards [Ioo_mem_nhdsLT hθ_pos] with s hs
      have hsec := hconv.secant_mono (mem_Ici.mpr hθ) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1.le)
        (ne_of_lt hθ_pos) (ne_of_lt hs.2) hs.1.le
      have heq : (ψ 0 - ψ θ) / (0 - θ) = (ψ θ - ψ 0) / (θ - 0) := by
        rw [← neg_div_neg_eq]; ring_nf
      exact heq ▸ hsec
    exact hlow.trans hupp

private lemma deriv_meLaplaceExponent_laplaceRightInverse_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d σ lam q : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0) (hlam : 0 ≤ lam)
    (hq : 0 ≤ q) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (hrep : IsMatrixExponentialRep α T t)
    (hd0 : 0 < deriv (meLaplaceExponent d σ lam α T t) 0) :
    0 < deriv (meLaplaceExponent d σ lam α T t)
      (laplaceRightInverse (meLaplaceExponent d σ lam α T t) q) :=
  hd0.trans_le (deriv_meLaplaceExponent_le_of_nonneg hlam hrep
    (meLaplaceRightInverse_nonneg hdσ lam hrep hq))

private lemma laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d σ lam q θ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0) (hlam : 0 ≤ lam)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (hrep : IsMatrixExponentialRep α T t)
    (hd0 : 0 < deriv (meLaplaceExponent d σ lam α T t) 0) (hθ : 0 ≤ θ)
    (heq : meLaplaceExponent d σ lam α T t θ = q) :
    laplaceRightInverse (meLaplaceExponent d σ lam α T t) q = θ := by
  have hΦ0 : laplaceRightInverse (meLaplaceExponent d σ lam α T t) 0 = 0 :=
    (meLaplaceRightInverse_eq_zero_iff hdσ hlam hrep le_rfl
      (deriv_meLaplaceExponent_laplaceRightInverse_pos hdσ hlam le_rfl hrep hd0)).mpr ⟨rfl, hd0⟩
  rw [← heq]
  exact laplaceRightInverse_psi_eq
    (IsMatrixExponentialRep.convexOn_meLaplaceExponent hrep d σ hlam)
    (continuousOn_meLaplaceExponent d σ lam α hrep.isHurwitzStable t)
    (IsMatrixExponentialRep.meLaplaceExponent_zero hrep d σ lam)
    (tendsto_meLaplaceExponent_atTop hdσ lam α T t) (hΦ0.symm ▸ hθ)

private lemma exp_smul_mulVec_le_exp_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : Matrix κ κ ℝ} (hG : G.IsMetzler) (Φ : ℝ) (V : κ → ℝ)
    (hGV : ∀ i : κ, ((G - Φ • (1 : Matrix κ κ ℝ)) *ᵥ V) i ≤ 0) {x : ℝ} (hx : 0 ≤ x) (i : κ) :
    (NormedSpace.exp (x • G) *ᵥ V) i ≤ Real.exp (Φ * x) * V i := by
  let _ : NormedAlgebra ℚ (Matrix κ κ ℝ) := .restrictScalars ℚ ℝ _
  let A : Matrix κ κ ℝ := G - Φ • (1 : Matrix κ κ ℝ)
  have hA : A.IsMetzler := by
    have hsplit : A = G + (-Φ) • (1 : Matrix κ κ ℝ) := by
      dsimp only [A]; rw [neg_smul, sub_eq_add_neg]
    rw [hsplit, Matrix.isMetzler_add_smul_one_iff]; exact hG
  let f : ℝ → ℝ := fun s ↦ (NormedSpace.exp (s • A) *ᵥ V) i
  have hf_deriv : ∀ s : ℝ, HasDerivAt f ((NormedSpace.exp (s • A) *ᵥ (A *ᵥ V)) i) s := fun s ↦ by
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : κ, NormedSpace.exp (u • A) i j * V j)
        (∑ j : κ, (NormedSpace.exp (s • A) * A) i j * V j) s :=
      HasDerivAt.fun_sum fun j _ ↦ (Matrix.hasDerivAt_exp_smul_const_apply A s i j).mul_const (V j)
    refine hsum.congr_deriv ?_
    simpa only [Matrix.mulVec, dotProduct] using
      congr_fun (Matrix.mulVec_mulVec V (NormedSpace.exp (s • A)) A).symm i
  have hf_anti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hf_deriv s).deriv]
    have hexp_nn := (Matrix.isMetzler_iff_forall_exp_nonneg A).mp hA s (interior_subset hs)
    have hmul_nn : 0 ≤ (NormedSpace.exp (s • A) *ᵥ (-(A *ᵥ V))) i :=
      hexp_nn.mulVec_nonneg (fun j ↦ neg_nonneg.mpr (hGV j)) i
    rwa [Matrix.mulVec_neg, Pi.neg_apply, neg_nonneg] at hmul_nn
  have hle : f x ≤ f 0 := hf_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hf0 : f 0 = V i := by simp [f]
  have hfx : f x = Real.exp (-Φ * x) * (NormedSpace.exp (x • G) *ᵥ V) i := by
    have hsplit : x • A = (-Φ * x) • (1 : Matrix κ κ ℝ) + x • G := by
      ext p q; simp only [A, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hcomm : Commute ((-Φ * x) • (1 : Matrix κ κ ℝ)) (x • G) :=
      (Commute.one_left (x • G)).smul_left (-Φ * x)
    dsimp only [f]
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hf0, hfx] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (Φ * x)).le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  simpa [add_neg_cancel, Real.exp_zero, one_mul] using hmul

end GeneralHelpers

/-! ### 2. Order-1 Exponential (Phase-Type) Witnesses -/

section ExponentialWitnesses

private lemma expRep_neg_mulVec_one :
    -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ) := by
  ext i; rw [Subsingleton.elim i 0]; simp [Matrix.mulVec, dotProduct]

private lemma expRep_meLaplaceExponent_eq (d σ lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    meLaplaceExponent d σ lam expRepAlpha (expRepMatrix 1)
        (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))) θ =
      d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * (1 / (θ + 1) - 1) := by
  rw [meLaplaceExponent_apply, neg_mulVec_one_eq_witness, matrixExpLST_expRep zero_lt_one hθ]

private lemma expRep_resolvent_inv {θ : ℝ} (hθ : 0 ≤ θ) :
    (θ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - expRepMatrix 1)⁻¹ =
      (θ + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hne : θ + 1 ≠ 0 := by linarith
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, expRepMatrix_apply, smul_eq_mul, mul_one, sub_neg_eq_add]
  exact mul_inv_cancel₀ hne

private lemma expRep_deriv_meLaplaceExponent (d σ lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    deriv (meLaplaceExponent d σ lam expRepAlpha (expRepMatrix 1)
        (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) θ =
      d + σ ^ 2 * θ - lam / (θ + 1) ^ 2 := by
  have hH : (expRepMatrix 1).IsHurwitzStable :=
    (isStandardizedMatrixExponentialRep_iff.mp
      (isStandardizedMatrixExponentialRep_expRep zero_lt_one)).1
  rw [deriv_meLaplaceExponent d σ lam expRepAlpha hH _ hθ, expRep_resolvent_inv hθ,
    expRep_neg_mulVec_one]
  have hsq : ((θ + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 =
      ((θ + 1)⁻¹ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
  rw [hsq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, expRepAlpha_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul, inv_pow, div_eq_mul_inv]

/-- For the order-1 exponential BV parameters `d = 2`, `σ = 0`, `λ = 1`, `μ = 1`, `ψ'(Φ_q) > 0`
for every `q ≥ 0`; at `q = 0`, `Φ_0 = 0` and `ψ'(0) = 1`; at `q = 3 / 2`, `Φ_{3 / 2} = 1` and
`ψ'(1) = 7 / 4`. -/
theorem expRep_bv_deriv_and_roots :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1) t
    (∀ q ≥ (0 : ℝ), 0 < deriv ψ (laplaceRightInverse ψ q)) ∧
      laplaceRightInverse ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      laplaceRightInverse ψ (3 / 2) = 1 ∧ deriv ψ 1 = 7 / 4 := by
  dsimp only
  have hrep := isMatrixExponentialRep_of_std_witness
    (isStandardizedMatrixExponentialRep_expRep zero_lt_one)
  have hd0 : deriv (meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 0 = 1 := by
    rw [expRep_deriv_meLaplaceExponent 2 0 1 le_rfl]; norm_num
  have hd0_pos : 0 < deriv (meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 0 := by linarith
  have hd1 : deriv (meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 1 = 7 / 4 := by
    rw [expRep_deriv_meLaplaceExponent 2 0 1 zero_le_one]; norm_num
  have hψ1 : meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))) 1 = 3 / 2 := by
    rw [expRep_meLaplaceExponent_eq 2 0 1 zero_le_one]; norm_num
  refine ⟨fun q hq ↦ deriv_meLaplaceExponent_laplaceRightInverse_pos
      (Or.inl ⟨rfl, two_pos⟩) zero_le_one hq hrep hd0_pos,
    laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos
      (Or.inl ⟨rfl, two_pos⟩) zero_le_one hrep hd0_pos le_rfl
      (IsMatrixExponentialRep.meLaplaceExponent_zero hrep 2 0 1),
    hd0,
    laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos
      (Or.inl ⟨rfl, two_pos⟩) zero_le_one hrep hd0_pos zero_le_one hψ1,
    hd1⟩

/-- Explicit closed-form bounded-variation parameters and scale function for `d = 2`, `λ = 1`,
`μ = 1`, `q = 0`: `Ψ = ![1 / 2]`, `ν = ![1]`, `G = !![-1 / 2]`, and
`W^(0)(x) = 1 - (1 / 2) e^{-x / 2}` for all `x ≥ 0`. -/
theorem expRep_bv_zero_explicit :
    bvPsiLim 2 1 0 expRepAlpha (expRepMatrix 1) = (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∧
      bvNu 2 1 0 expRepAlpha (expRepMatrix 1) = (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      bvGenerator (expRepMatrix 1) (bvPsiLim 2 1 0 expRepAlpha (expRepMatrix 1)) =
        Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ)) ∧
      ∀ x ≥ (0 : ℝ),
        bvScaleFunction 2 1 0 expRepAlpha (expRepMatrix 1) x =
          1 - (1 / 2 : ℝ) * Real.exp (-x / 2) := by
  obtain ⟨_, hΦ0, hd0, _, _⟩ := expRep_bv_deriv_and_roots
  have hΨ : bvPsiLim 2 1 0 expRepAlpha (expRepMatrix 1) = fun _ : Fin 1 ↦ (1 / 2 : ℝ) := by
    rw [bvPsiLim_def, hΦ0, expRep_resolvent_inv le_rfl]
    ext j; rw [Subsingleton.elim j 0]; simp
  have hν : bvNu 2 1 0 expRepAlpha (expRepMatrix 1) = fun _ : Fin 1 ↦ (1 : ℝ) := by
    rw [bvNu_def, hΦ0, expRep_resolvent_inv le_rfl, expRep_neg_mulVec_one]
    ext j; rw [Subsingleton.elim j 0]; simp
  have hG : bvGenerator (expRepMatrix 1) (bvPsiLim 2 1 0 expRepAlpha (expRepMatrix 1)) =
      Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ)) := by
    rw [bvGenerator_eq, hΨ, expRep_neg_mulVec_one]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.vecMulVec_apply]; norm_num
  refine ⟨hΨ, hν, hG, fun x hx ↦ ?_⟩
  rw [bvScaleFunction_of_nonneg 2 1 0 expRepAlpha (expRepMatrix 1) hx, hΦ0, hd0, hG, hΨ, hν]
  have hmat : x • Matrix.of (fun _ _ : Fin 1 ↦ (-1 / 2 : ℝ)) =
      (-x / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; ring
  rw [hmat, Matrix.exp_smul_one]
  simp only [zero_mul, Real.exp_zero, inv_one, one_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- Direct verification of `IsScaleFunction` for the order-1 exponential BV candidate
`bvScaleFunction 2 1 q expRepAlpha (expRepMatrix 1)` at every killing rate `q ≥ 0`. -/
theorem expRep_bv_isScaleFunction {q : ℝ} (hq : 0 ≤ q) :
    IsScaleFunction
      (meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1) (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))))
      q (bvScaleFunction 2 1 q expRepAlpha (expRepMatrix 1)) := by
  have hME := isStandardizedMatrixExponentialRep_expRep zero_lt_one
  have hrep := isMatrixExponentialRep_of_std_witness hME
  have hderiv := expRep_bv_deriv_and_roots.1 q hq
  let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
  let ψ := meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1) t
  let Φq := laplaceRightInverse ψ q
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inl ⟨rfl, two_pos⟩) 1 hrep hq
  rw [isScaleFunction_iff]
  refine ⟨hq, fun x hx ↦ bvScaleFunction_of_neg 2 1 q expRepAlpha (expRepMatrix 1) hx,
    fun x hx ↦ ?_, continuousOn_bvScaleFunction 2 1 q expRepAlpha (expRepMatrix 1),
    fun w hw ↦ ⟨integrableOn_exp_neg_mul_bvScaleFunction two_pos zero_lt_one hq hME hderiv hw,
      integral_exp_neg_mul_bvScaleFunction two_pos zero_lt_one hq hME hderiv hw⟩⟩
  rw [bvScaleFunction_of_nonneg 2 1 q expRepAlpha (expRepMatrix 1) hx]
  refine mul_nonneg (inv_nonneg.mpr hderiv.le) ?_
  let Ψ := bvPsiLim 2 1 q expRepAlpha (expRepMatrix 1)
  let ν := bvNu 2 1 q expRepAlpha (expRepMatrix 1)
  let G := bvGenerator (expRepMatrix 1) Ψ
  have hG_metz : G.IsMetzler := fun i j hij ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij; exact absurd rfl hij
  have hΨ_val : Ψ 0 = (1 / 2 : ℝ) * (Φq + 1)⁻¹ := by
    change bvPsiLim 2 1 q expRepAlpha (expRepMatrix 1) 0 = _
    rw [bvPsiLim_def, expRep_resolvent_inv hΦ_nn]
    simp [Matrix.vecMul_smul, Matrix.vecMul_one]
  have hν_val : ν 0 = (Φq + 1)⁻¹ := by
    change bvNu 2 1 q expRepAlpha (expRepMatrix 1) 0 = _
    rw [bvNu_def, expRep_resolvent_inv hΦ_nn, expRep_neg_mulVec_one]
    simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdot_nu : 1 - Ψ ⬝ᵥ ν = deriv ψ Φq / 2 := bvPsiLim_dotProduct_nu two_pos hq hME
  have hGV : ∀ i : Fin 1, ((G - Φq • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ν) i ≤ 0 := fun i ↦ by
    rw [Subsingleton.elim i 0]
    have hG00 : G 0 0 = -1 + Ψ 0 := by
      dsimp only [G]; rw [bvGenerator_eq, expRep_neg_mulVec_one]; simp [Matrix.vecMulVec_apply]
    have hcalc : ((G - Φq • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ν) 0 = -(deriv ψ Φq / 2) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, hG00]
      have hΦ1_ne : Φq + 1 ≠ 0 := by linarith
      have hdot0 : Ψ ⬝ᵥ ν = Ψ 0 * ν 0 := by simp [dotProduct]
      have hrew : (-1 + Ψ 0 - Φq) * ν 0 = -(1 - Ψ 0 * ν 0) := by
        rw [hν_val]; field_simp [hΦ1_ne]; ring
      rw [hrew, ← hdot0, hdot_nu]
    rw [hcalc]; linarith [div_pos hderiv two_pos]
  have hbound : (NormedSpace.exp (x • G) *ᵥ ν) 0 ≤ Real.exp (Φq * x) * ν 0 :=
    exp_smul_mulVec_le_exp_mul hG_metz Φq ν hGV hx 0
  have hΨ_nn : 0 ≤ Ψ 0 := by rw [hΨ_val]; positivity
  have hdot_le : Ψ ⬝ᵥ (NormedSpace.exp (x • G) *ᵥ ν) ≤ Real.exp (Φq * x) * (Ψ ⬝ᵥ ν) := by
    simp only [dotProduct, Fin.sum_univ_one]
    linarith [mul_le_mul_of_nonneg_left hbound hΨ_nn]
  have hΨν_le : Ψ ⬝ᵥ ν ≤ 1 := by linarith [div_pos hderiv two_pos]
  nlinarith [Real.exp_pos (Φq * x)]

/-- **Phase-type BV witness (`q = 0`)**: instantiates `theorem_scaleFnBV` for the order-1
exponential jump distribution (`d = 2`, `σ = 0`, `λ = 1`, `μ = 1`, `q = 0`), with `Φ_0 = 0`,
`ψ'(0) = 1`, closed form `W^(0)(x) = 1 - (1 / 2) e^{-x / 2}`, Riccati equation, and iteration
convergence. -/
theorem expRep_bv_zero_witness :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1) t
    let Φ0 := laplaceRightInverse ψ 0
    let Ψ := bvPsiLim 2 1 0 expRepAlpha (expRepMatrix 1)
    let W := bvScaleFunction 2 1 0 expRepAlpha (expRepMatrix 1)
    IsPhaseTypeRep expRepAlpha (expRepMatrix 1) ∧
      IsStandardizedMatrixExponentialRep expRepAlpha (expRepMatrix 1) ∧
      Φ0 = 0 ∧ 0 < deriv ψ Φ0 ∧ IsScaleFunction ψ 0 W ∧
      (∀ x ≥ (0 : ℝ), W x = 1 - (1 / 2 : ℝ) * Real.exp (-x / 2)) ∧
      (∀ x ≥ (0 : ℝ), W x = (deriv ψ Φ0)⁻¹ * (Real.exp (Φ0 * x) -
        Ψ ⬝ᵥ (NormedSpace.exp (x • bvGenerator (expRepMatrix 1) Ψ) *ᵥ
          bvNu 2 1 0 expRepAlpha (expRepMatrix 1)))) ∧
      Ψ ᵥ* ((1 + 0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • expRepMatrix 1 -
        (2 : ℝ) • Matrix.vecMulVec t Ψ) = (1 : ℝ) • expRepAlpha ∧
      Tendsto (bvPsiIter 2 1 0 expRepAlpha (expRepMatrix 1)) atTop (𝓝 Ψ) := by
  have hPH := isPhaseTypeRep_expRep zero_lt_one
  have hME := hPH.isStandardizedMatrixExponentialRep
  have hroots := expRep_bv_deriv_and_roots
  have hderiv := hroots.1 0 le_rfl
  have hW := expRep_bv_isScaleFunction le_rfl
  obtain ⟨hscale, hric, hconv⟩ := theorem_scaleFnBV two_pos zero_lt_one le_rfl hME hderiv hW
  exact ⟨hPH, hME, hroots.2.1, hderiv, hW, expRep_bv_zero_explicit.2.2.2, hscale, hric, hconv⟩

/-- **Phase-type BV witness (`q = 3 / 2 > 0`)**: instantiates `theorem_scaleFnBV` for the order-1
exponential jump distribution (`d = 2`, `σ = 0`, `λ = 1`, `μ = 1`, `q = 3 / 2`), with exact root
`Φ_{3 / 2} = 1` and `ψ'(1) = 7 / 4`. -/
theorem expRep_bv_pos_witness :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 0 1 expRepAlpha (expRepMatrix 1) t
    let Φq := laplaceRightInverse ψ (3 / 2)
    let Ψ := bvPsiLim 2 1 (3 / 2) expRepAlpha (expRepMatrix 1)
    let W := bvScaleFunction 2 1 (3 / 2) expRepAlpha (expRepMatrix 1)
    IsPhaseTypeRep expRepAlpha (expRepMatrix 1) ∧
      IsStandardizedMatrixExponentialRep expRepAlpha (expRepMatrix 1) ∧
      Φq = 1 ∧ deriv ψ Φq = 7 / 4 ∧ IsScaleFunction ψ (3 / 2) W ∧
      (∀ x ≥ (0 : ℝ), W x = (deriv ψ Φq)⁻¹ * (Real.exp (Φq * x) -
        Ψ ⬝ᵥ (NormedSpace.exp (x • bvGenerator (expRepMatrix 1) Ψ) *ᵥ
          bvNu 2 1 (3 / 2) expRepAlpha (expRepMatrix 1)))) ∧
      Ψ ᵥ* ((1 + 3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • expRepMatrix 1 -
        (2 : ℝ) • Matrix.vecMulVec t Ψ) = (1 : ℝ) • expRepAlpha ∧
      Tendsto (bvPsiIter 2 1 (3 / 2) expRepAlpha (expRepMatrix 1)) atTop (𝓝 Ψ) := by
  have hPH := isPhaseTypeRep_expRep zero_lt_one
  have hME := hPH.isStandardizedMatrixExponentialRep
  have hq : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hroots := expRep_bv_deriv_and_roots
  have hderiv := hroots.1 (3 / 2) hq
  have hW := expRep_bv_isScaleFunction hq
  obtain ⟨hscale, hric, hconv⟩ := theorem_scaleFnBV two_pos zero_lt_one hq hME hderiv hW
  exact ⟨hPH, hME, hroots.2.2.2.1, hroots.2.2.2.1.symm ▸ hroots.2.2.2.2, hW, hscale, hric, hconv⟩

/-- For the order-1 exponential UV parameters `d = 2`, `σ = 1`, `λ = 1`, `μ = 1`, `ψ'(Φ_q) > 0`
for every `q ≥ 0`; at `q = 0`, `Φ_0 = 0` and `ψ'(0) = 1`; at `q = 2`, `Φ_2 = 1` and
`ψ'(1) = 11 / 4`. -/
theorem expRep_uv_deriv_and_roots :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1) t
    (∀ q ≥ (0 : ℝ), 0 < deriv ψ (laplaceRightInverse ψ q)) ∧
      laplaceRightInverse ψ 0 = 0 ∧ deriv ψ 0 = 1 ∧
      laplaceRightInverse ψ 2 = 1 ∧ deriv ψ 1 = 11 / 4 := by
  dsimp only
  have hrep := isMatrixExponentialRep_of_std_witness
    (isStandardizedMatrixExponentialRep_expRep zero_lt_one)
  have hd0 : deriv (meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 0 = 1 := by
    rw [expRep_deriv_meLaplaceExponent 2 1 1 le_rfl]; norm_num
  have hd0_pos : 0 < deriv (meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 0 := by linarith
  have hd1 : deriv (meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ)))) 1 = 11 / 4 := by
    rw [expRep_deriv_meLaplaceExponent 2 1 1 zero_le_one]; norm_num
  have hψ1 : meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1)
      (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))) 1 = 2 := by
    rw [expRep_meLaplaceExponent_eq 2 1 1 zero_le_one]; norm_num
  refine ⟨fun q hq ↦ deriv_meLaplaceExponent_laplaceRightInverse_pos
      (Or.inr one_ne_zero) zero_le_one hq hrep hd0_pos,
    laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos
      (Or.inr one_ne_zero) zero_le_one hrep hd0_pos le_rfl
      (IsMatrixExponentialRep.meLaplaceExponent_zero hrep 2 1 1),
    hd0,
    laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos
      (Or.inr one_ne_zero) zero_le_one hrep hd0_pos zero_le_one hψ1,
    hd1⟩

/-- Direct verification of `IsScaleFunction` for the order-1 exponential UV candidate
`uvScaleFunction 2 1 1 q expRepAlpha (expRepMatrix 1)` at every killing rate `q ≥ 0`, proved via
Metzler semigroup monotonicity on `G - Φ_q I`. -/
theorem expRep_uv_isScaleFunction {q : ℝ} (hq : 0 ≤ q) :
    IsScaleFunction
      (meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1) (-(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))))
      q (uvScaleFunction 2 1 1 q expRepAlpha (expRepMatrix 1)) := by
  have hME := isStandardizedMatrixExponentialRep_expRep zero_lt_one
  have hrep := isMatrixExponentialRep_of_std_witness hME
  have hderiv := expRep_uv_deriv_and_roots.1 q hq
  let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
  let ψ := meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1) t
  let Φq := laplaceRightInverse ψ q
  let a := uvALim 2 1 1 q expRepAlpha (expRepMatrix 1)
  let b := uvBLim 2 1 1 q expRepAlpha (expRepMatrix 1)
  let G := uvGenerator a b (expRepMatrix 1)
  let V := uvVecV 2 1 1 q expRepAlpha (expRepMatrix 1)
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg (Or.inr one_ne_zero) 1 hrep hq
  rw [isScaleFunction_iff]
  refine ⟨hq, fun x hx ↦ uvScaleFunction_of_neg 2 1 1 q expRepAlpha (expRepMatrix 1) hx,
    fun x hx ↦ ?_, continuousOn_uvScaleFunction 2 1 1 q expRepAlpha (expRepMatrix 1),
    fun w hw ↦ ⟨integrableOn_exp_neg_mul_uvScaleFunction zero_lt_one zero_lt_one hq hME hderiv hw,
      integral_exp_neg_mul_uvScaleFunction zero_lt_one zero_lt_one hq hME hderiv hw⟩⟩
  rw [uvScaleFunction_of_nonneg 2 1 1 q expRepAlpha (expRepMatrix 1) hx]
  refine mul_nonneg (inv_nonneg.mpr hderiv.le) ?_
  have hb_nn : ∀ j : Fin 1, 0 ≤ b j := fun j ↦ by
    rw [Subsingleton.elim j 0]; dsimp only [b]
    rw [uvBLim_apply, expRep_resolvent_inv hΦ_nn]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, expRepAlpha_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul]
    positivity
  have hG_metz : G.IsMetzler := fun p r hpr ↦ by
    dsimp only [G]; rw [uvGenerator_eq_fromBlocks]
    rcases p with ⟨⟩ | i <;> rcases r with ⟨⟩ | j
    · exact absurd rfl hpr
    · simpa using hb_nn j
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, expRep_neg_mulVec_one]; exact zero_le_one
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hpr; exact absurd rfl hpr
  have hGV : ∀ p : Unit ⊕ Fin 1,
      ((G - Φq • (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)) *ᵥ V) p ≤ 0 := fun p ↦ by
    rcases p with ⟨⟩ | i
    · have hval : ((G - Φq • (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)) *ᵥ V) (Sum.inl ()) =
          -uvSchur 2 1 1 q expRepAlpha (expRepMatrix 1) Φq := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, uvSchur_apply]
        dsimp only [G, V]; rw [uvGenerator_eq_fromBlocks, uvVecV_inl]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
          Finset.sum_singleton, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply, uvVecV_inl, uvVecV_inr, uvNu_def]
        dsimp only [a, b, Φq, ψ, t]; ring
      rw [hval, uvLim_schur_at_phi zero_lt_one hq hME]; linarith [hderiv]
    · have hunit : IsUnit (Φq • (1 : Matrix (Fin 1) (Fin 1) ℝ) - expRepMatrix 1).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (hrep.isHurwitzStable.isUnit_smul_one_sub hΦ_nn)
      have hν_eq : (Φq • (1 : Matrix (Fin 1) (Fin 1) ℝ) - expRepMatrix 1) *ᵥ
          uvNu 2 1 1 q expRepAlpha (expRepMatrix 1) = t := by
        rw [uvNu_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      have hval : ((G - Φq • (1 : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ)) *ᵥ V) (Sum.inr i) =
          0 := by
        have hi := congr_fun hν_eq i
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        dsimp only [G, V]; rw [uvGenerator_eq_fromBlocks, uvVecV_inr]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
          Finset.sum_singleton, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, uvVecV_inl, uvVecV_inr, mul_one]
        simp only [Matrix.mulVec, dotProduct] at hi
        dsimp only [t, Φq, ψ] at hi ⊢; linarith
      exact hval.le
  have hbound := exp_smul_mulVec_le_exp_mul hG_metz Φq V hGV hx (Sum.inl ())
  rw [uvBasisE1_dotProduct]
  have hV0 : V (Sum.inl ()) = 1 := uvVecV_inl 2 1 1 q expRepAlpha (expRepMatrix 1) ()
  rw [hV0, mul_one] at hbound; linarith

/-- **Phase-type UV witness (`q = 0`)**: instantiates `theorem_scaleFnUV` for the order-1
exponential jump distribution (`d = 2`, `σ = 1`, `λ = 1`, `μ = 1`, `q = 0`), with `Φ_0 = 0` and
`ψ'(0) = 1`. -/
theorem expRep_uv_zero_witness :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1) t
    let Φ0 := laplaceRightInverse ψ 0
    let a := uvALim 2 1 1 0 expRepAlpha (expRepMatrix 1)
    let b := uvBLim 2 1 1 0 expRepAlpha (expRepMatrix 1)
    let ω := whOmega 1 2 1 0
    let W := uvScaleFunction 2 1 1 0 expRepAlpha (expRepMatrix 1)
    IsPhaseTypeRep expRepAlpha (expRepMatrix 1) ∧
      IsStandardizedMatrixExponentialRep expRepAlpha (expRepMatrix 1) ∧
      Φ0 = 0 ∧ deriv ψ Φ0 = 1 ∧ IsScaleFunction ψ 0 W ∧
      (∀ x ≥ (0 : ℝ), W x = (deriv ψ Φ0)⁻¹ * (Real.exp (Φ0 * x) -
        uvBasisE1 (Fin 1) ⬝ᵥ (NormedSpace.exp (x • uvGenerator a b (expRepMatrix 1)) *ᵥ
          uvVecV 2 1 1 0 expRepAlpha (expRepMatrix 1)))) ∧
      uvGenerator a b (expRepMatrix 1) =
        downwardRecordGenerator (uvCMinus ω (expRepMatrix 1)) (uvDMinusPlus ω)
          (uvPsiFromAB ω a b) ∧
      ((1 : ℝ) ^ 2 * a ^ 2 - 2 * 2 * a - 2 * (1 + 0) + (1 : ℝ) ^ 2 * (b ⬝ᵥ t) = 0 ∧
        (1 : ℝ) ^ 2 • (b ᵥ* ((a - 2 * 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          expRepMatrix 1)) = (2 * (1 : ℝ)) • expRepAlpha) ∧
      (Tendsto (fun n : ℕ ↦ (uvABIter 1 2 1 0 expRepAlpha (expRepMatrix 1) n).1) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ ↦ (uvABIter 1 2 1 0 expRepAlpha (expRepMatrix 1) n).2)
          atTop (𝓝 b)) := by
  have hPH := isPhaseTypeRep_expRep zero_lt_one
  have hME := hPH.isStandardizedMatrixExponentialRep
  have hroots := expRep_uv_deriv_and_roots
  have hderiv := hroots.1 0 le_rfl
  have hW := expRep_uv_isScaleFunction le_rfl
  obtain ⟨hscale, hgen, hiv, hconv⟩ :=
    theorem_scaleFnUV zero_lt_one zero_lt_one le_rfl hME hderiv hW
  exact ⟨hPH, hME, hroots.2.1, hroots.2.1.symm ▸ hroots.2.2.1, hW, hscale, hgen, hiv, hconv⟩

/-- **Phase-type UV witness (`q = 2 > 0`)**: instantiates `theorem_scaleFnUV` for the order-1
exponential jump distribution (`d = 2`, `σ = 1`, `λ = 1`, `μ = 1`, `q = 2`), with exact root
`Φ_2 = 1` and `ψ'(1) = 11 / 4`. -/
theorem expRep_uv_pos_witness :
    let t := -(expRepMatrix 1 *ᵥ (1 : Fin 1 → ℝ))
    let ψ := meLaplaceExponent 2 1 1 expRepAlpha (expRepMatrix 1) t
    let Φ2 := laplaceRightInverse ψ 2
    let a := uvALim 2 1 1 2 expRepAlpha (expRepMatrix 1)
    let b := uvBLim 2 1 1 2 expRepAlpha (expRepMatrix 1)
    let ω := whOmega 1 2 1 2
    let W := uvScaleFunction 2 1 1 2 expRepAlpha (expRepMatrix 1)
    IsPhaseTypeRep expRepAlpha (expRepMatrix 1) ∧
      IsStandardizedMatrixExponentialRep expRepAlpha (expRepMatrix 1) ∧
      Φ2 = 1 ∧ deriv ψ Φ2 = 11 / 4 ∧ IsScaleFunction ψ 2 W ∧
      (∀ x ≥ (0 : ℝ), W x = (deriv ψ Φ2)⁻¹ * (Real.exp (Φ2 * x) -
        uvBasisE1 (Fin 1) ⬝ᵥ (NormedSpace.exp (x • uvGenerator a b (expRepMatrix 1)) *ᵥ
          uvVecV 2 1 1 2 expRepAlpha (expRepMatrix 1)))) ∧
      uvGenerator a b (expRepMatrix 1) =
        downwardRecordGenerator (uvCMinus ω (expRepMatrix 1)) (uvDMinusPlus ω)
          (uvPsiFromAB ω a b) ∧
      ((1 : ℝ) ^ 2 * a ^ 2 - 2 * 2 * a - 2 * (1 + 2) + (1 : ℝ) ^ 2 * (b ⬝ᵥ t) = 0 ∧
        (1 : ℝ) ^ 2 • (b ᵥ* ((a - 2 * 2 / (1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          expRepMatrix 1)) = (2 * (1 : ℝ)) • expRepAlpha) ∧
      (Tendsto (fun n : ℕ ↦ (uvABIter 1 2 1 2 expRepAlpha (expRepMatrix 1) n).1) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ ↦ (uvABIter 1 2 1 2 expRepAlpha (expRepMatrix 1) n).2)
          atTop (𝓝 b)) := by
  have hPH := isPhaseTypeRep_expRep zero_lt_one
  have hME := hPH.isStandardizedMatrixExponentialRep
  have hq : (0 : ℝ) ≤ 2 := by norm_num
  have hroots := expRep_uv_deriv_and_roots
  have hderiv := hroots.1 2 hq
  have hW := expRep_uv_isScaleFunction hq
  obtain ⟨hscale, hgen, hiv, hconv⟩ := theorem_scaleFnUV zero_lt_one zero_lt_one hq hME hderiv hW
  exact ⟨hPH, hME, hroots.2.2.2.1, hroots.2.2.2.1.symm ▸ hroots.2.2.2.2, hW, hscale, hgen, hiv,
    hconv⟩

end ExponentialWitnesses

/-! ### 3. Genuinely Non-Phase-Type Order-3 Matrix-Exponential Witnesses -/

section CosineSqWitnesses

/-- Exact first moment `E[C] = α (-T)⁻¹ 1 = 11 / 15` of the order-3 non-phase-type standardized
matrix-exponential distribution `(cosineSqAlpha, cosineSqMatrix)`. -/
theorem cosineSq_firstMoment_eq :
    cosineSqAlpha ⬝ᵥ
        (((((0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - cosineSqMatrix)⁻¹) ^ 2) *ᵥ
          (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)))) =
      11 / 15 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - cosineSqMatrix
  let v : Fin 3 → ℝ := ![1, 3 / 5, -1 / 5]
  have hdetA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isHurwitzStable_cosineSqMatrix.isUnit_smul_one_sub le_rfl)
  have hA1 : A *ᵥ (1 : Fin 3 → ℝ) = -(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)) := by
    simp [A, Matrix.neg_mulVec]
  have hAv : A *ᵥ v = (1 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;>
      simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hinv_t : (A⁻¹ ^ 2) *ᵥ (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ))) = v := by
    calc (A⁻¹ ^ 2) *ᵥ (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)))
        = (A⁻¹ * (A⁻¹ * A)) *ᵥ (1 : Fin 3 → ℝ) := by
            rw [sq, ← hA1, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = A⁻¹ *ᵥ (A *ᵥ v) := by
            rw [Matrix.nonsing_inv_mul A hdetA, Matrix.mul_one, hAv]
      _ = v := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
  change cosineSqAlpha ⬝ᵥ ((A⁻¹ ^ 2) *ᵥ (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)))) = 11 / 15
  rw [hinv_t]
  simp only [dotProduct, Fin.sum_univ_three, cosineSqAlpha_apply, v, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- For the non-phase-type order-3 jump distribution `(cosineSqAlpha, cosineSqMatrix)` with drift
`d = 5`, jump rate `λ = 1`, and either `σ = 0` (BV) or `σ = 1` (UV), `ψ'(0) = 64 / 15 > 0`, hence
`ψ'(Φ_q) > 0` for every `q ≥ 0`, `Φ_0 = 0`, and `0 < Φ_q` for every `q > 0`. -/
theorem cosineSq_deriv_pos_all {σ : ℝ} :
    let t := -(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ))
    let ψ := meLaplaceExponent 5 σ 1 cosineSqAlpha cosineSqMatrix t
    deriv ψ 0 = 64 / 15 ∧
      (∀ q ≥ (0 : ℝ), 0 < deriv ψ (laplaceRightInverse ψ q)) ∧
      laplaceRightInverse ψ 0 = 0 ∧
      (∀ q > (0 : ℝ), 0 < laplaceRightInverse ψ q) := by
  dsimp only
  have hrep := isMatrixExponentialRep_of_std_witness isStandardizedMatrixExponentialRep_cosineSq
  have hdσ : (σ = 0 ∧ (0 : ℝ) < 5) ∨ σ ≠ 0 := by
    by_cases hσ : σ = 0
    · exact Or.inl ⟨hσ, by norm_num⟩
    · exact Or.inr hσ
  have hd0 : deriv (meLaplaceExponent 5 σ 1 cosineSqAlpha cosineSqMatrix
      (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)))) 0 = 64 / 15 := by
    rw [deriv_meLaplaceExponent 5 σ 1 cosineSqAlpha isHurwitzStable_cosineSqMatrix _ le_rfl,
      cosineSq_firstMoment_eq]; norm_num
  have hd0_pos : 0 < deriv (meLaplaceExponent 5 σ 1 cosineSqAlpha cosineSqMatrix
      (-(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)))) 0 := by linarith
  refine ⟨hd0,
    fun q hq ↦ deriv_meLaplaceExponent_laplaceRightInverse_pos hdσ zero_le_one hq hrep hd0_pos,
    laplaceRightInverse_meLaplaceExponent_eq_of_deriv_zero_pos hdσ zero_le_one hrep hd0_pos
      le_rfl (IsMatrixExponentialRep.meLaplaceExponent_zero hrep 5 σ 1),
    fun q hq ↦ meLaplaceRightInverse_pos_of_pos hdσ 1 hrep hq⟩

/-- Two-space terminating RAP witness for the non-phase-type order-3 jump distribution in bounded
variation (`d = 5`, `λ = 1`, `q ≥ 0`). -/
theorem cosineSq_isTerminatingTwoSpaceRAP_bv {q : ℝ} (hq : 0 ≤ q) :
    IsTerminatingTwoSpaceRAP (bvCPlus 5 1 q) cosineSqMatrix (bvDPlusMinus 5 1 cosineSqAlpha)
      (bvDMinusPlus cosineSqMatrix) :=
  isTerminatingTwoSpaceRAP_bv (by norm_num) hq
    (isStandardizedMatrixExponentialRep_iff.mp isStandardizedMatrixExponentialRep_cosineSq).2.1
    cosineSqMatrix

/-- Two-space terminating RAP witness for the non-phase-type order-3 jump distribution in unbounded
variation (`d = 5`, `σ = 1`, `λ = 1`, `q ≥ 0`). -/
theorem cosineSq_isTerminatingTwoSpaceRAP_uv {q : ℝ} (hq : 0 ≤ q) :
    IsTerminatingTwoSpaceRAP (uvCPlus (whEta 1 5 1 q))
      (uvCMinus (whOmega 1 5 1 q) cosineSqMatrix)
      (uvDPlusMinus (whEta 1 5 1 q) 1 q cosineSqAlpha)
      (uvDMinusPlus (whOmega 1 5 1 q)) := by
  have hlq : (0 : ℝ) < 1 + q := by linarith
  exact isTerminatingTwoSpaceRAP_uv (whOmega_pos_and_whEta_pos one_ne_zero hlq).2.le hq hlq
    (isStandardizedMatrixExponentialRep_iff.mp isStandardizedMatrixExponentialRep_cosineSq).2.1
    (whOmega 1 5 1 q) cosineSqMatrix

/-- **Genuinely non-phase-type order-3 ME joint-hypothesis witness**: certifies simultaneously for
`(cosineSqAlpha, cosineSqMatrix)` with `d = 5`, `λ = 1` that:
1. `(cosineSqAlpha, cosineSqMatrix)` is a standardized matrix-exponential representation whose
   distribution admits no phase-type representation of any dimension;
2. for every `q ≥ 0` (in particular `q = 0` with `Φ_0 = 0` and `q = 1` with `0 < Φ_1`), all
   standing hypotheses of `theorem_scaleFnBV` (`σ = 0`) and `theorem_scaleFnUV` (`σ = 1`) hold,
   together with `IsTerminatingTwoSpaceRAP`, Hurwitz stability of `G - Φ_q I`, recursive Sylvester
   convergence, and exact Laplace transform `(ψ(θ) - q)⁻¹`. -/
theorem nonPhaseType_me_bv_uv_hypotheses_witness.{u} :
    let t := -(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ))
    let ψBV := meLaplaceExponent 5 0 1 cosineSqAlpha cosineSqMatrix t
    let ψUV := meLaplaceExponent 5 1 1 cosineSqAlpha cosineSqMatrix t
    IsStandardizedMatrixExponentialRep cosineSqAlpha cosineSqMatrix ∧
      (∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
        ¬ ∃ (β : κ → ℝ) (S : Matrix κ κ ℝ),
          IsPhaseTypeRep β S ∧
            matrixExpMeasure β S (-S *ᵥ (fun _ ↦ 1)) =
              matrixExpMeasure cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1))) ∧
      laplaceRightInverse ψBV 0 = 0 ∧ 0 < laplaceRightInverse ψBV 1 ∧
      laplaceRightInverse ψUV 0 = 0 ∧ 0 < laplaceRightInverse ψUV 1 ∧
      (∀ q ≥ (0 : ℝ),
        0 < deriv ψBV (laplaceRightInverse ψBV q) ∧
          IsTerminatingTwoSpaceRAP (bvCPlus 5 1 q) cosineSqMatrix
            (bvDPlusMinus 5 1 cosineSqAlpha) (bvDMinusPlus cosineSqMatrix) ∧
          (bvGenerator cosineSqMatrix (bvPsiLim 5 1 q cosineSqAlpha cosineSqMatrix) -
            laplaceRightInverse ψBV q • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsHurwitzStable ∧
          Tendsto (bvPsiIter 5 1 q cosineSqAlpha cosineSqMatrix) atTop
            (𝓝 (bvPsiLim 5 1 q cosineSqAlpha cosineSqMatrix)) ∧
          (∀ θ > laplaceRightInverse ψBV q,
            ∫ x in Ioi (0 : ℝ),
              Real.exp (-θ * x) * bvScaleFunction 5 1 q cosineSqAlpha cosineSqMatrix x =
              (ψBV θ - q)⁻¹)) ∧
      (∀ q ≥ (0 : ℝ),
        0 < deriv ψUV (laplaceRightInverse ψUV q) ∧
          IsTerminatingTwoSpaceRAP (uvCPlus (whEta 1 5 1 q))
            (uvCMinus (whOmega 1 5 1 q) cosineSqMatrix)
            (uvDPlusMinus (whEta 1 5 1 q) 1 q cosineSqAlpha)
            (uvDMinusPlus (whOmega 1 5 1 q)) ∧
          (uvGenerator (uvALim 5 1 1 q cosineSqAlpha cosineSqMatrix)
              (uvBLim 5 1 1 q cosineSqAlpha cosineSqMatrix) cosineSqMatrix -
            laplaceRightInverse ψUV q • 1).IsHurwitzStable ∧
          (Tendsto (fun n : ℕ ↦ (uvABIter 1 5 1 q cosineSqAlpha cosineSqMatrix n).1) atTop
              (𝓝 (uvALim 5 1 1 q cosineSqAlpha cosineSqMatrix)) ∧
            Tendsto (fun n : ℕ ↦ (uvABIter 1 5 1 q cosineSqAlpha cosineSqMatrix n).2) atTop
              (𝓝 (uvBLim 5 1 1 q cosineSqAlpha cosineSqMatrix))) ∧
          (∀ θ > laplaceRightInverse ψUV q,
            ∫ x in Ioi (0 : ℝ),
              Real.exp (-θ * x) * uvScaleFunction 5 1 1 q cosineSqAlpha cosineSqMatrix x =
              (ψUV θ - q)⁻¹)) := by
  have hME := isStandardizedMatrixExponentialRep_cosineSq
  have hBV := cosineSq_deriv_pos_all (σ := 0)
  have hUV := cosineSq_deriv_pos_all (σ := 1)
  have hd5 : (0 : ℝ) < 5 := by norm_num
  refine ⟨hME, fun κ _ _ ↦ not_exists_isPhaseTypeRep_eq_measure_cosineSq κ,
    hBV.2.2.1, hBV.2.2.2 1 zero_lt_one, hUV.2.2.1, hUV.2.2.2 1 zero_lt_one,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hderiv := hBV.2.1 q hq
    exact ⟨hderiv, cosineSq_isTerminatingTwoSpaceRAP_bv hq,
      isHurwitzStable_bvGenerator_sub_phi hd5 zero_lt_one hq hME hderiv,
      tendsto_bvPsiIter hd5 zero_lt_one hq hME,
      fun θ hθ ↦ integral_exp_neg_mul_bvScaleFunction hd5 zero_lt_one hq hME hderiv hθ⟩
  · have hderiv := hUV.2.1 q hq
    exact ⟨hderiv, cosineSq_isTerminatingTwoSpaceRAP_uv hq,
      isHurwitzStable_uvGenerator_sub_phi zero_lt_one zero_lt_one hq hME hderiv,
      ⟨tendsto_uvABIter_fst zero_lt_one zero_lt_one hq hME,
        tendsto_uvABIter_snd zero_lt_one zero_lt_one hq hME⟩,
      fun θ hθ ↦ integral_exp_neg_mul_uvScaleFunction zero_lt_one zero_lt_one hq hME hderiv hθ⟩

/-- **Non-phase-type `IsScaleFunction` realization witness**: for the strictly non-phase-type
order-3 matrix-exponential distribution `(cosineSqAlpha, cosineSqMatrix)` with `d = 5`, `λ = 1`,
and any `q ≥ 0`, both the bounded-variation (`σ = 0`) and unbounded-variation (`σ = 1`)
scale-function formulas `bvScaleFunction` and `uvScaleFunction` satisfy `IsScaleFunction` via the
explicit PRM/Wiener realizations (`exists_meLevyProcess_bv`, `exists_meLevyProcess_uv`) and
Theorems 2.2–2.3 (`theorem_scaleFnBV`, `theorem_scaleFnUV`). -/
theorem cosineSq_scaleFunction_bv_uv_witness {q : ℝ} (hq : 0 ≤ q) :
    let t := -(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ))
    IsScaleFunction (meLaplaceExponent 5 0 1 cosineSqAlpha cosineSqMatrix t) q
        (bvScaleFunction 5 1 q cosineSqAlpha cosineSqMatrix) ∧
      IsScaleFunction (meLaplaceExponent 5 1 1 cosineSqAlpha cosineSqMatrix t) q
        (uvScaleFunction 5 1 1 q cosineSqAlpha cosineSqMatrix) := by
  have hME := isStandardizedMatrixExponentialRep_cosineSq
  have hd5 : (0 : ℝ) < 5 := by norm_num
  have hBV := cosineSq_deriv_pos_all (σ := 0)
  have hUV := cosineSq_deriv_pos_all (σ := 1)
  have ht_eq : (-cosineSqMatrix *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ))) =
      -(cosineSqMatrix *ᵥ (1 : Fin 3 → ℝ)) := by
    rw [Matrix.neg_mulVec]; rfl
  obtain ⟨_, _, _, _, _, _, hWbv⟩ :=
    exists_meLevyProcess_bv hd5 zero_lt_one hME.isMatrixExponentialRep
  obtain ⟨_, _, _, _, _, _, hWuv⟩ :=
    exists_meLevyProcess_uv 5 zero_lt_one zero_lt_one hME.isMatrixExponentialRep
  obtain ⟨Wbv, hWbv', _⟩ := hWbv hq
  obtain ⟨Wuv, hWuv', _⟩ := hWuv hq
  rw [ht_eq] at hWbv' hWuv'
  refine ⟨?_, ?_⟩
  · have hfn : Wbv = bvScaleFunction 5 1 q cosineSqAlpha cosineSqMatrix := by
      ext x
      by_cases hx : 0 ≤ x
      · exact eq_bvScaleFunction_of_isScaleFunction hd5 zero_lt_one hq hME (hBV.2.1 q hq) hWbv' hx
      · rw [hWbv'.eq_zero_of_neg (not_le.mp hx), bvScaleFunction_of_neg _ _ _ _ _ (not_le.mp hx)]
    exact hfn ▸ hWbv'
  · have hfn : Wuv = uvScaleFunction 5 1 1 q cosineSqAlpha cosineSqMatrix := by
      ext x
      by_cases hx : 0 ≤ x
      · exact eq_uvScaleFunction_of_isScaleFunction zero_lt_one zero_lt_one hq hME (hUV.2.1 q hq)
          hWuv' x hx
      · rw [hWuv'.eq_zero_of_neg (not_le.mp hx), uvScaleFunction_of_neg _ _ _ _ _ _ (not_le.mp hx)]
    exact hfn ▸ hWuv'

end CosineSqWitnesses

/-! ### 4. Rational-to-ME Witness -/

section RationalToMEWitnesses

/-- The rate-`μ` exponential distribution (`μ > 0`) satisfies `IsRationalLST` of order `p = 1` with
denominator and numerator parameters `a = b = ![μ]`, corresponding to `L(θ) = μ / (θ + μ)`. -/
theorem isRationalLST_expMeasure {μ : ℝ} (hμ : 0 < μ) :
    IsRationalLST 1 (fun _ : Fin 1 ↦ μ) (fun _ : Fin 1 ↦ μ) (expMeasure μ) := by
  have hME := isStandardizedMatrixExponentialRep_expRep hμ
  have hmeas : matrixExpMeasure expRepAlpha (expRepMatrix μ)
      (-expRepMatrix μ *ᵥ (fun _ ↦ 1)) = expMeasure μ := matrixExpMeasure_expRep μ
  rw [isRationalLST_iff]
  refine ⟨Nat.zero_lt_one, hmeas ▸ hME.isProbabilityMeasure,
    hmeas ▸ matrixExpMeasure_Iic_zero _ _ _, ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · refine ⟨Polynomial.C μ⁻¹, 0, ?_⟩
    rw [zero_mul, add_zero, rationalNumerPoly_def]
    simp [← map_mul, inv_mul_cancel₀ hμ.ne']
  · rw [eval_rationalDenomPoly]
    simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, tsub_self, pow_zero, mul_one]; linarith
  · rw [← hmeas, hME.isMatrixExponentialRep.integral_exp_neg_mul_matrixExpMeasure hθ,
      matrixExpLST_expRep hμ hθ, rationalLST_apply, eval_rationalNumerPoly, eval_rationalDenomPoly]
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one, tsub_self]

/-- **Rational-to-ME witness** for general rate `μ > 0`: instantiates
`isStandardizedMatrixExponentialRep_of_isRationalLST` and
`compoundPoissonPsi_eq_meLaplaceExponent_standardized` on `expMeasure μ`, recovering
`standardizedAlpha = expRepAlpha` and `standardizedMatrix = expRepMatrix μ`. -/
theorem rationalToME_expMeasure_witness {μ : ℝ} (hμ : 0 < μ) (d σ lam : ℝ) :
    let a : Fin 1 → ℝ := fun _ ↦ μ
    IsRationalLST 1 a a (expMeasure μ) ∧
      (companionMatrix a).IsHurwitzStable ∧
      IsStandardizedMatrixExponentialRep (standardizedAlpha a a) (standardizedMatrix a) ∧
      standardizedAlpha a a = expRepAlpha ∧
      standardizedMatrix a = expRepMatrix μ ∧
      expMeasure μ = matrixExpMeasure (standardizedAlpha a a) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ 1)) ∧
      (∀ θ ≥ (0 : ℝ),
        matrixExpLST (standardizedAlpha a a) (standardizedMatrix a)
          (-standardizedMatrix a *ᵥ (fun _ ↦ 1)) θ = μ / (θ + μ)) ∧
      (∀ θ ≥ (0 : ℝ),
        compoundPoissonPsi d σ lam (expMeasure μ) θ =
          meLaplaceExponent d σ lam (standardizedAlpha a a) (standardizedMatrix a)
            (-standardizedMatrix a *ᵥ (fun _ ↦ 1)) θ) := by
  let a : Fin 1 → ℝ := fun _ ↦ μ
  have hF : IsRationalLST 1 a a (expMeasure μ) := isRationalLST_expMeasure hμ
  have hcomp : companionMatrix a = expRepMatrix μ := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [companionMatrix_apply_last a rfl, expRepMatrix_apply]
  have hH : (companionMatrix a).IsHurwitzStable := hF.isHurwitzStable_companionMatrix
  obtain ⟨hstd, hmeas, hlst⟩ := isStandardizedMatrixExponentialRep_of_isRationalLST hF
  have hM : standardizeMatrix a = (1 / μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [standardizeMatrix_apply, a]
  have hα_eq : standardizedAlpha a a = expRepAlpha := by
    rw [standardizedAlpha_def, hM]
    ext j; rw [Subsingleton.elim j 0]
    simp [a, Matrix.vecMul, dotProduct, mul_inv_cancel₀ hμ.ne']
  have hT_eq : standardizedMatrix a = expRepMatrix μ := by
    have hMinv : (standardizeMatrix a)⁻¹ = μ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        one_div_mul_cancel hμ.ne', one_smul]
    rw [standardizedMatrix_def, hMinv, hM, hcomp]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq,
      expRepMatrix_apply, smul_eq_mul, mul_one]
    field_simp [hμ.ne']
  refine ⟨hF, hH, hstd, hα_eq, hT_eq, hmeas, fun θ hθ ↦ ?_,
    fun θ hθ ↦ compoundPoissonPsi_eq_meLaplaceExponent_standardized hF d σ lam hθ⟩
  rw [hlst θ hθ, rationalLST_apply, eval_rationalNumerPoly, eval_rationalDenomPoly]
  simp only [a, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, pow_one, tsub_self]

/-- Concrete unit-rate (`μ = 1`) specialization of `rationalToME_expMeasure_witness` with
`a = b = ![1]`. -/
theorem rationalToME_expMeasure_one_witness :
    let a : Fin 1 → ℝ := ![1]
    IsRationalLST 1 a a (expMeasure 1) ∧
      IsStandardizedMatrixExponentialRep (standardizedAlpha a a) (standardizedMatrix a) ∧
      standardizedAlpha a a = expRepAlpha ∧
      standardizedMatrix a = expRepMatrix 1 ∧
      expMeasure 1 = matrixExpMeasure (standardizedAlpha a a) (standardizedMatrix a)
        (-standardizedMatrix a *ᵥ (fun _ ↦ 1)) ∧
      ∀ θ ≥ (0 : ℝ),
        matrixExpLST (standardizedAlpha a a) (standardizedMatrix a)
          (-standardizedMatrix a *ᵥ (fun _ ↦ 1)) θ = 1 / (θ + 1) := by
  dsimp only
  have ha : (![1] : Fin 1 → ℝ) = fun _ : Fin 1 ↦ (1 : ℝ) := by
    ext i; rw [Subsingleton.elim i 0]; simp
  obtain ⟨hF, _, hstd, hα, hT, hmeas, hlst, _⟩ := rationalToME_expMeasure_witness zero_lt_one 2 0 1
  rw [ha]
  exact ⟨hF, hstd, hα, hT, hmeas, hlst⟩

end RationalToMEWitnesses

end Papers.arxiv_2604_08889
