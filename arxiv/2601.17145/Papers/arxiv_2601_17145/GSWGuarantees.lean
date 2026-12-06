module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vydhourie Thiyageswaran, Alex Kokot,
   Jennifer Brennan, Marina Meilă, Christina Lee Yu, Maryam Fazel, "Optimal Design under
   Interference, Homophily, and Robustness Trade-offs", arXiv:2601.17145 (v3),
   https://arxiv.org/abs/2601.17145. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2601_17145.GaussianRounding
public import Papers.arxiv_2601_17145.GramSchmidtWalk
public import Papers.arxiv_2601_17145.MSEBounds
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-! # End-to-End GSW Guarantees, Rounding Extensions, and Adversarial Priors
Formalizes Theorem 9 (Section 6.2) and the general-`p` GSW bound (Appendix K), zero-callback
Theorem 8 (Section 6.1 and Appendix K), quantile rounding (Appendix L.4), caste one-hot GSW
(Appendix L / `content/real_data_simulations.tex`), adversarial attainability (Appendix L.2), and
uniform sphere priors (Appendix L.3) of `arXiv:2601.17145v3`.

## Formalization notes

Theorem 9 (Section 6.2) and the general-`p` GSW bound (Appendix K) omit the mean-interference
term (`+ δ` / `+ β₁² δ`) in `Δ`, and Algorithm 2 (Appendix D.2) prints an extraneous `η` factor
in `λ`; we formalize the repaired versions (see `README.md#formalization-notes`). -/

public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_17145

local instance instNonUnitalCFCGSWGuarantees {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma norm_sq_toLp_mulVec {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℝ)
    (v : ι → ℝ) : ‖WithLp.toLp 2 (A *ᵥ v)‖ ^ 2 = dotProduct v ((Aᵀ * A) *ᵥ v) := by
  have hrect (x : ι → ℝ) (y : m → ℝ) : dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [EuclideanSpace.norm_sq_eq, show ∑ k : m, ‖(WithLp.toLp 2 (A *ᵥ v)) k‖ ^ 2 = dotProduct
    (A *ᵥ v) (A *ᵥ v) from Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq], hrect,
    Matrix.mulVec_mulVec]

private lemma eq_zero_of_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (h : dotProduct v v = 0) : v = 0 := funext fun i ↦ sq_eq_zero_iff.mp <|
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    (by simpa [dotProduct, sq] using h) i (Finset.mem_univ i)

private lemma integrable_quadForm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (M : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ dotProduct (x ω) (M *ᵥ x ω)) P := by
  rw [show (fun ω ↦ dotProduct (x ω) (M *ᵥ x ω)) = fun ω ↦ ∑ i, ∑ j, M i j * (x ω i * x ω j)
    from funext fun ω ↦ by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hx i).integrable_mul (hx j)).const_mul _

private lemma memLp_toLp_of_ae_rademacher {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {r : Ω → ι → ℝ}
    (hm : Measurable fun ω ↦ WithLp.toLp 2 (r ω)) (hr : ∀ᵐ ω ∂P, IsRademacherVec (r ω)) :
    MemLp (fun ω ↦ WithLp.toLp 2 (r ω)) 2 P :=
  MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt (Fintype.card ι : ℝ)) (hr.mono fun ω hω ↦ by
    have habs : ∀ i, |r ω i| = 1 := fun i ↦ by rcases hω i with h | h <;> simp [h]
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, habs])

/-! ### 1. End-to-End GSW Bounds (Theorem 9 / Appendix K), Stacked Matrix, and SDP Rounding -/

section EndToEndGSW

private lemma finite_setOf_isRademacherVec (ι : Type*) [Finite ι] :
    Set.Finite {x : ι → ℝ | IsRademacherVec x} := by
  refine (Set.finite_range fun b : ι → Bool ↦ fun i ↦ if b i then (1 : ℝ) else -1).subset ?_
  intro x hx; refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases hx i with h | h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma ae_isRademacherVec_gsw {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m ι ℝ) (ξ lam : ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1) :
    ∀ᵐ x ∂(gswDesignMeasure A ξ lam z₀ hz₀), IsRademacherVec x :=
  ae_iff.mpr <| (PMF.toMeasure_apply_eq_zero_iff (gswPMF (gswAugmentedMatrix A ξ lam) z₀ hz₀)
    (finite_setOf_isRademacherVec ι).measurableSet.compl).mpr
    (Set.disjoint_compl_right_iff_subset.mpr fun _ hx ↦ gswPMF_mem_rademacher _ z₀ hz₀ hx)

private def cleanRadToBin {ι : Type*} (x : ι → ℝ) (j : ι) : ℝ :=
  @ite ℝ (IsRademacherVec x) (Classical.propDecidable _) ((x j + 1) / 2) 0

private lemma memLp_comp_clean_rademacher {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m ι ℝ) (ξ lam : ℝ) (z₀ : ι → ℝ) (hz₀ : ∀ i, |z₀ i| ≤ 1)
    (s : (ι → ℝ) → ι → ℝ) (i : ι) :
    MemLp (fun x ↦ s (cleanRadToBin x) i) 2 (gswDesignMeasure A ξ lam z₀ hz₀) := by
  classical
  let S := (finite_setOf_isRademacherVec ι).toFinset
  let g (x : ι → ℝ) := s 0 i + ∑ r ∈ S, if x = r then s (fun j ↦ (r j + 1) / 2) i - s 0 i else 0
  rw [show (fun x ↦ s (cleanRadToBin x) i) = g from funext fun x ↦ by
    by_cases hx : IsRademacherVec x
    · rw [show cleanRadToBin x = fun j ↦ (x j + 1) / 2 from
        funext fun _ ↦ ite_eq_left_iff.mpr (absurd hx ·)]; simp [g, S, hx]
    · rw [show cleanRadToBin x = 0 from funext fun _ ↦ ite_eq_right_iff.mpr (absurd · hx)]
      simp [g, S, hx]]
  refine MemLp.of_bound ((measurable_const.add <| Finset.measurable_sum S fun _ _ ↦
    measurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const).aestronglyMeasurable) (|s 0 i| + ∑ r ∈ S,
    |s (fun j ↦ (r j + 1) / 2) i - s 0 i|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp

private lemma nonneg_params_of_model {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) {η γ δ : ℝ} {hα : ι → ℝ} (hhα : IsHomophilous L η hα)
    {s : (ι → ℝ) → ι → ℝ} (hs0 : s 0 = 0) (hs_int : IsInterferent L γ s) (hs_mean : ∀ z',
      IsBinaryVec z' → (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ) :
    0 ≤ η ∧ 0 ≤ γ ∧ 0 ≤ δ :=
  ⟨(by simpa [star_trivial] using hL.1.dotProduct_mulVec_nonneg hα :
      0 ≤ dotProduct hα (L *ᵥ hα)).trans hhα,
    by have h0 := hs_int 0 fun _ ↦ Or.inl rfl; rwa [hs0, Matrix.mulVec_zero, dotProduct_zero] at h0,
    (sq_nonneg _).trans (hs_mean 0 fun _ ↦ Or.inl rfl)⟩

/-- Stacked rectangular covariate matrix `[(ηtilde)^{1/2} L†^{1/2}; (γtilde)^{1/2} L^{1/2};
(Δ / n)^{1/2} 1 1ᵀ]`. -/
@[expose] def gswStackedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ηtilde γtilde Δ : ℝ)
    (L : Matrix ι ι ℝ) : Matrix (ι ⊕ ι ⊕ ι) ι ℝ := Matrix.of fun r j ↦ match r with
  | Sum.inl i => (Real.sqrt ηtilde • CFC.sqrt L.covariancePseudoInverse) i j
  | Sum.inr (Sum.inl i) => (Real.sqrt γtilde • CFC.sqrt L) i j
  | Sum.inr (Sum.inr i) => ((Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ)) • onesMatrix ι) i j
/-- Definitional equation for `gswStackedMatrix`. -/
theorem gswStackedMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ηtilde γtilde Δ : ℝ)
    (L : Matrix ι ι ℝ) : gswStackedMatrix ηtilde γtilde Δ L = Matrix.of fun r j ↦ match r with
  | Sum.inl i => (Real.sqrt ηtilde • CFC.sqrt L.covariancePseudoInverse) i j
  | Sum.inr (Sum.inl i) => (Real.sqrt γtilde • CFC.sqrt L) i j
  | Sum.inr (Sum.inr i) => ((Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ)) • onesMatrix ι) i j :=
  rfl
@[simp] theorem gswStackedMatrix_inl {ι : Type*} [Fintype ι] [DecidableEq ι] (ηtilde γtilde Δ : ℝ)
    (L : Matrix ι ι ℝ) (i j : ι) : gswStackedMatrix ηtilde γtilde Δ L (Sum.inl i) j =
      Real.sqrt ηtilde * CFC.sqrt L.covariancePseudoInverse i j := rfl
@[simp] theorem gswStackedMatrix_inr_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ηtilde γtilde Δ : ℝ) (L : Matrix ι ι ℝ) (i j : ι) : gswStackedMatrix ηtilde γtilde Δ L
      (Sum.inr (Sum.inl i)) j = Real.sqrt γtilde * CFC.sqrt L i j := rfl
@[simp] theorem gswStackedMatrix_inr_inr {ι : Type*} [Fintype ι] [DecidableEq ι] (ηtilde γtilde
    Δ : ℝ) (L : Matrix ι ι ℝ) (i j : ι) : gswStackedMatrix ηtilde γtilde Δ L (Sum.inr (Sum.inr i))
      j = Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ) := by simp [gswStackedMatrix_def]

private lemma sum_sqrt_block_mul {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (i j : ι) :
    ∑ k : ι, Real.sqrt c * CFC.sqrt M k i * (Real.sqrt c * CFC.sqrt M k j) = c * M i j := by
  have ht (k : ι) : Real.sqrt c * CFC.sqrt M k i * (Real.sqrt c * CFC.sqrt M k j) =
      c * (CFC.sqrt M i k * CFC.sqrt M k j) := by
    have hs := congrFun (congrFun (transpose_sqrt M) i) k
    rw [Matrix.transpose_apply] at hs; rw [← hs, mul_mul_mul_comm, Real.mul_self_sqrt hc]
  simp_rw [ht, ← Finset.mul_sum, ← Matrix.mul_apply, sqrt_mul_sqrt_of_posSemidef hM]

/-- Gram identity `Aᵀ A = ηtilde L† + γtilde L + Δ 1 1ᵀ` for `gswStackedMatrix`. -/
theorem gswStackedMatrix_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {ηtilde γtilde Δ : ℝ} (hη : 0 ≤ ηtilde)
    (hγ : 0 ≤ γtilde) (hΔ : 0 ≤ Δ) :
    (gswStackedMatrix ηtilde γtilde Δ L)ᵀ * gswStackedMatrix ηtilde γtilde Δ L =
      ηtilde • L.covariancePseudoInverse + γtilde • L + Δ • onesMatrix ι := by
  rcases isEmpty_or_nonempty ι with _ | _; · exact Subsingleton.elim _ _
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    gswStackedMatrix_inl, gswStackedMatrix_inr_inl, gswStackedMatrix_inr_inr, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, onesMatrix_apply, mul_one]
  rw [sum_sqrt_block_mul (Matrix.posSemidef_covariancePseudoInverse L) hη i j, sum_sqrt_block_mul
    hL hγ i j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_mul_div_comm,
    Real.mul_self_sqrt hΔ, Real.mul_self_sqrt hn.le, mul_div_cancel₀ _ hn.ne', add_assoc]

section GSWModelParams
variable {Ω_ε ι : Type*} [MeasurableSpace Ω_ε] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P_ε : Measure Ω_ε} [IsProbabilityMeasure P_ε] {L : Matrix ι ι ℝ}
  (hL : IsConnectedLaplacian L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q qStar : ℝ≥0∞}
  [Fact (1 ≤ q)] [Fact (1 ≤ qStar)] (hconj : q⁻¹ + qStar⁻¹ = 1) (a b : ℝ)
  {η γ κ δ : ℝ} {hα hφ : ι → ℝ} (hhα : IsHomophilous L η hα) (hhφ : IsHomophilous L η hφ)
  (hhα0 : dotProduct hα (onesVec ι) = 0) (hhφ0 : dotProduct hφ (onesVec ι) = 0) {εα εφ :
    Ω_ε → ι → ℝ} (hεα_lp : ∀ i, MemLp (fun ω ↦ εα ω i) 2 P_ε) (hεφ_lp : ∀ i, MemLp
    (fun ω ↦ εφ ω i) 2 P_ε) (hεα_bd : matrixSchattenNorm qStar (secondMomentMatrix P_ε εα) ≤ κ)
  (hεφ_bd : matrixSchattenNorm qStar (secondMomentMatrix P_ε εφ) ≤ κ) {s : (ι → ℝ) → ι → ℝ}
  (hs0 : s 0 = 0) (hs1 : s (onesVec ι) = 0) (hs_int : IsInterferent L γ s) (hs_mean : ∀ z',
    IsBinaryVec z' → (dotProduct (s z') ((1 / (Fintype.card ι : ℝ)) • onesVec ι)) ^ 2 ≤ δ)
include hL hp0 hp1 hconj hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean

private lemma mse_bound_gsw_of_gram :
    let n : ℝ := (Fintype.card ι : ℝ); let β₁ := 1 / (2 * n * p * (1 - p))
    let β₂ := 1 / (2 * n * p); let κtilde := κ * (β₁ ^ 2 + β₂ ^ 2)
    ∀ {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m ι ℝ) {ξ lam : ℝ}, 0 < ξ →
      (0 < lam ∧ lam < 1) → (∀ i, ‖gswCol A i‖ ≤ ξ) → ∀ hz₀ : ∀ i, |(fun _ : ι ↦ 2 * p - 1) i| ≤
      1, Aᵀ * A = (η * (β₁ ^ 2 + β₂ ^ 2)) • L.covariancePseudoInverse + (γ * β₁ ^ 2) • L +
        ((a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ) • onesMatrix ι →
      let z₀ : ι → ℝ := fun _ ↦ 2 * p - 1; let P_gsw := gswDesignMeasure A ξ lam z₀ hz₀
      let z_bin : (ι → ℝ) → ι → ℝ := fun x i ↦ (x i + 1) / 2
      (∀ x ∈ (gswPMF (gswAugmentedMatrix A ξ lam) z₀ hz₀).support, IsBinaryVec (z_bin x)) ∧
      (∀ᵐ x ∂P_gsw, IsBinaryVec (z_bin x)) ∧ (∀ x, binaryToRademacher (z_bin x) = x) ∧
      (∀ i, ∫ x, x i ∂P_gsw = 2 * p - 1) ∧ (∀ (p' : ℝ≥0∞) [Fact (1 ≤ p')], matrixSchattenNorm p'
        (designCovMatrix P_gsw (fun x ↦ A *ᵥ x)) ≤ (ξ ^ 2 / (1 - lam)) * matrixSchattenNorm p'
        (1 : Matrix m m ℝ)) ∧ (matrixSchattenNorm q (designCovMatrix P_gsw id) ≤ n ^ (1 / q.toReal)
        / lam) ∧ (∫ ω : (ι → ℝ) × Ω_ε, (horvitzThompsonEst p (z_bin ω.1) (potentialOutcome
        (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s (z_bin ω.1)) - gate
        (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s) ^ 2 ∂(P_gsw.prod P_ε) ≤ 7 *
        (∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw + κtilde * matrixSchattenNorm q
        (designCovMatrix P_gsw id))) ∧ (7 * (∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw +
        κtilde * matrixSchattenNorm q (designCovMatrix P_gsw id)) ≤ 7 * (ξ ^ 2 * n / (1 - lam) +
        κtilde * (n ^ (1 / q.toReal) / lam))) := by
  classical
  intro n β₁ β₂ κtilde m _ _ A ξ lam hξ hlam hA_cols hz₀ hATA z₀ P_gsw z_bin
  have hrb (x : ι → ℝ) (hx : IsRademacherVec x) : IsBinaryVec (z_bin x) :=
    fun i ↦ by rcases hx i with h | h <;> simp [z_bin, h]
  have h3 (x : ι → ℝ) : binaryToRademacher (z_bin x) = x :=
    funext fun i ↦ show 2 * ((x i + 1) / 2) - 1 = x i by ring
  have h4 := gswDesignMeasure_mean A ξ lam z₀ hz₀
  have hX : matrixSchattenNorm q (designCovMatrix P_gsw id) ≤ n ^ (1 / q.toReal) / lam := by
    by_cases hqtop : q = ⊤
    · subst hqtop
      simpa [P_gsw, n, matrixSchattenNorm_top_one_matrix, one_div_mul_eq_div] using
        gsw_schatten_cov_x_le ⊤ hξ hA_cols hlam z₀ hz₀
    · exact gsw_schatten_cov_x_le_of_ne_top hqtop hξ hA_cols hlam z₀ hz₀
  have hae := ae_isRademacherVec_gsw A ξ lam z₀ hz₀
  let P := P_gsw.prod P_ε; let z : (ι → ℝ) × Ω_ε → ι → ℝ := fun ω ↦ cleanRadToBin ω.1
  have hz_ae : z =ᵐ[P] fun ω ↦ z_bin ω.1 := (Measure.quasiMeasurePreserving_fst.ae hae).mono
    fun ω hω ↦ funext fun i ↦ by simp [z, cleanRadToBin, z_bin, hω]
  have hx_ae : (fun ω : (ι → ℝ) × Ω_ε ↦ binaryToRademacher (z ω)) =ᵐ[P] fun ω ↦ ω.1 :=
    hz_ae.mono fun ω hω ↦ (congrArg binaryToRademacher hω).trans (h3 ω.1)
  have hfst_lp := memLp_toLp_of_ae_rademacher
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable hae
  have hbin_lp : MemLp (fun ω : (ι → ℝ) × Ω_ε ↦ WithLp.toLp 2 (binaryToRademacher (z ω))) 2 P :=
    (hfst_lp.comp_measurePreserving measurePreserving_fst).ae_eq
      (hx_ae.symm.mono fun _ hω ↦ congrArg (WithLp.toLp 2) hω)
  have hz_meas : Measurable (cleanRadToBin (ι := ι)) := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).add measurable_const |>.div_const 2).ite
      (finite_setOf_isRademacherVec ι).measurableSet measurable_const
  have hcov_eq : designCovMatrix P (fun ω ↦ binaryToRademacher (z ω)) =
      designCovMatrix P_gsw id := Matrix.ext fun i j ↦ by
    have hm (k : ι) : ∫ ω : (ι → ℝ) × Ω_ε, ω.1 k ∂P = ∫ x, x k ∂P_gsw := by
      rw [integral_fun_fst (fun x : ι → ℝ ↦ x k), probReal_univ, one_smul]
    rw [designCovMatrix_apply hbin_lp.aestronglyMeasurable.aemeasurable, designCovMatrix_apply
      (P := P_gsw) (x := id) hfst_lp.aestronglyMeasurable.aemeasurable,
      TauCeti.covariance_congr_ae (hx_ae.mono fun _ h ↦ congrFun h i)
        (hx_ae.mono fun _ h ↦ congrFun h j)]; simp only [covariance, id_eq, hm]
    rw [integral_fun_fst (fun x : ι → ℝ ↦ (x i - ∫ y, y i ∂P_gsw) * (x j - ∫ y, y j ∂P_gsw)),
      probReal_univ, one_smul]
  have hsec_eq (f : Ω_ε → ι → ℝ) : secondMomentMatrix P (fun ω : (ι → ℝ) × Ω_ε ↦ f ω.2) =
      secondMomentMatrix P_ε f := Matrix.ext fun i j ↦ by
    change ∫ ω : (ι → ℝ) × Ω_ε, f ω.2 i * f ω.2 j ∂(P_gsw.prod P_ε) = _
    rw [integral_fun_snd (fun u ↦ f u i * f u j), probReal_univ, one_smul]; rfl
  have hind (f : Ω_ε → ι → ℝ) (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 P_ε) :
      IndepFun z (fun ω ↦ f ω.2) P := indepFun_prod₀ hz_meas.aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aestronglyMeasurable.aemeasurable)
  have hmse := mse_bound_general_HT (P := P) (κ := κ) (z := z) hL hp0 hp1 hconj a b
    (fun ω i ↦ by dsimp only [z, cleanRadToBin]; split_ifs with h; exacts
      [(by rcases h i with h' | h' <;> simp [h']), Or.inl rfl]) hbin_lp
    (fun i ↦ by rw [integral_congr_ae (hx_ae.mono fun _ hω ↦ congrFun hω i),
      integral_fun_fst (fun x : ι → ℝ ↦ x i), probReal_univ, one_smul]; exact h4 i)
    hhα hhφ hhα0 hhφ0 (εα := fun ω ↦ εα ω.2) (εφ := fun ω ↦ εφ ω.2)
    (fun i ↦ (hεα_lp i).comp_measurePreserving measurePreserving_snd)
    (fun i ↦ (hεφ_lp i).comp_measurePreserving measurePreserving_snd) (hind εα hεα_lp)
    (hind εφ hεφ_lp) (by simpa only [hsec_eq] using hεα_bd) (by simpa only [hsec_eq] using hεφ_bd)
    hs0 hs1 hs_int hs_mean fun i ↦
      (memLp_comp_clean_rademacher A ξ lam z₀ hz₀ s i).comp_measurePreserving measurePreserving_fst
  dsimp only at hmse; rw [hcov_eq] at hmse
  have hnorm_eq : ∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw =
      ((Aᵀ * A) * designCovMatrix P_gsw id).trace := by
    have htr := integral_quadForm_centered_eq_trace_designCovMatrix (x := id) hfst_lp (Aᵀ * A)
    simpa only [id_eq, funext h4, norm_sq_toLp_mulVec] using htr
  have hκ_nn : 0 ≤ κtilde :=
    mul_nonneg ((matrixSchattenNorm_nonneg qStar _).trans hεα_bd) (by positivity)
  refine ⟨fun x hx ↦ hrb x (gswPMF_mem_rademacher _ z₀ hz₀ hx), hae.mono hrb, h3, h4,
    fun p' _ ↦ gsw_schatten_cov_A_le p' hξ hA_cols hlam z₀ hz₀, hX, ?_, by
      linarith [gsw_expected_norm_sq_le hξ hA_cols hlam z₀ hz₀,
        mul_le_mul_of_nonneg_left hX hκ_nn]⟩
  rw [← integral_congr_ae (hz_ae.mono fun ω hω ↦ congrArg (fun v ↦ (horvitzThompsonEst p v
    (potentialOutcome (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s v) -
    gate (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s) ^ 2) hω)]
  refine hmse.trans_eq ?_; rw [hnorm_eq, hATA]; simp only [Matrix.add_mul, Matrix.trace_add,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, κtilde, β₁, β₂, n]; ring

/-- **Theorem 9 / Appendix K general-`p` GSW bound (square-root form)**: end-to-end worst-case
Horvitz--Thompson MSE bound for `A = (ηtilde L† + γtilde L + Δ 11ᵀ)^{1/2}` with repaired `Δ`. -/
theorem mse_bound_gsw_sqrt :
    let n : ℝ := (Fintype.card ι : ℝ); let β₁ := 1 / (2 * n * p * (1 - p))
    let β₂ := 1 / (2 * n * p); let Δ := (a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ
    let ηtilde := η * (β₁ ^ 2 + β₂ ^ 2); let γtilde := γ * β₁ ^ 2
    let κtilde := κ * (β₁ ^ 2 + β₂ ^ 2)
    let A := CFC.sqrt (ηtilde • L.covariancePseudoInverse + γtilde • L + Δ • onesMatrix ι)
    let z₀ : ι → ℝ := fun _ ↦ 2 * p - 1; let z_bin : (ι → ℝ) → ι → ℝ := fun x i ↦ (x i + 1) / 2
    let hz₀ : ∀ i, |z₀ i| ≤ 1 := fun _ ↦ abs_le.mpr ⟨by linarith, by linarith⟩
    ∀ {ξ lam : ℝ}, 0 < ξ → (0 < lam ∧ lam < 1) → (∀ i, ‖gswCol A i‖ ≤ ξ) →
      let P_gsw := gswDesignMeasure A ξ lam z₀ hz₀
      let α : Ω_ε → ι → ℝ := fun ω ↦ a • onesVec ι + hα + εα ω
      let φ : Ω_ε → ι → ℝ := fun ω ↦ b • onesVec ι + hφ + εφ ω
      (∀ x ∈ (gswPMF (gswAugmentedMatrix A ξ lam) z₀ hz₀).support, IsBinaryVec (z_bin x)) ∧
      (∀ᵐ x ∂P_gsw, IsBinaryVec (z_bin x)) ∧ (∀ x, binaryToRademacher (z_bin x) = x) ∧
      (∀ i, ∫ x, x i ∂P_gsw = 2 * p - 1) ∧ (∀ (p' : ℝ≥0∞) [Fact (1 ≤ p')], matrixSchattenNorm p'
        (designCovMatrix P_gsw (fun x ↦ A *ᵥ x)) ≤ (ξ ^ 2 / (1 - lam)) * matrixSchattenNorm p'
        (1 : Matrix ι ι ℝ)) ∧ (matrixSchattenNorm q (designCovMatrix P_gsw id) ≤
        n ^ (1 / q.toReal) / lam) ∧ (∫ ω : (ι → ℝ) × Ω_ε, (horvitzThompsonEst p (z_bin ω.1)
        (potentialOutcome (α ω.2) (φ ω.2) s (z_bin ω.1)) - gate (α ω.2) (φ ω.2) s) ^ 2
        ∂(P_gsw.prod P_ε) ≤ 7 * (∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw + κtilde *
        matrixSchattenNorm q (designCovMatrix P_gsw id))) ∧ (7 * (∫ x, ‖WithLp.toLp 2
        (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw + κtilde * matrixSchattenNorm q (designCovMatrix P_gsw id)) ≤
        7 * (ξ ^ 2 * n / (1 - lam) + κtilde * (n ^ (1 / q.toReal) / lam))) := by
  intro n β₁ β₂ Δ ηtilde γtilde κtilde A z₀ z_bin hz₀ ξ lam hξ hlam hA_cols
  obtain ⟨hη, hγ, hδ⟩ := nonneg_params_of_model hL hhα hs0 hs_int hs_mean
  exact mse_bound_gsw_of_gram hL hp0 hp1 hconj a b hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp
    hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean A hξ hlam hA_cols hz₀
    (by rw [show Aᵀ = A from transpose_sqrt _, sqrt_mul_sqrt_of_posSemidef <|
      ((Matrix.posSemidef_covariancePseudoInverse L).smul (mul_nonneg hη (by positivity))).add
        (hL.1.smul (mul_nonneg hγ (sq_nonneg _))) |>.add (posSemidef_onesMatrix.smul
          (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hδ)))])

/-- Optimal `λ* = gswOptimalLambda (ξ² n) (κtilde n^{1/q})` specialization of Theorem 9 / App. K,
attaining `7 (√(ξ² n) + √(κtilde n^{1/q}))²` and globally minimizing the MSE bound on `(0, 1)`. -/
theorem mse_bound_gsw_sqrt_optimal (hκ : 0 < κ) :
    let n : ℝ := (Fintype.card ι : ℝ); let β₁ := 1 / (2 * n * p * (1 - p))
    let β₂ := 1 / (2 * n * p); let Δ := (a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ
    let ηtilde := η * (β₁ ^ 2 + β₂ ^ 2); let γtilde := γ * β₁ ^ 2
    let κtilde := κ * (β₁ ^ 2 + β₂ ^ 2); let A := CFC.sqrt (ηtilde • L.covariancePseudoInverse +
      γtilde • L + Δ • onesMatrix ι); let z₀ : ι → ℝ := fun _ ↦ 2 * p - 1
    let hz₀ : ∀ i, |z₀ i| ≤ 1 := fun _ ↦ abs_le.mpr ⟨by linarith, by linarith⟩
    ∀ {ξ : ℝ}, 0 < ξ → (∀ i, ‖gswCol A i‖ ≤ ξ) →
      let lam_star := gswOptimalLambda (ξ ^ 2 * n) (κtilde * n ^ (1 / q.toReal))
      let P_gsw := gswDesignMeasure A ξ lam_star z₀ hz₀
      let z_bin : (ι → ℝ) → ι → ℝ := fun x i ↦ (x i + 1) / 2
      (0 < lam_star ∧ lam_star < 1) ∧ (∫ ω : (ι → ℝ) × Ω_ε, (horvitzThompsonEst p (z_bin ω.1)
        (potentialOutcome (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s
          (z_bin ω.1)) - gate (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s)
        ^ 2 ∂(P_gsw.prod P_ε) ≤ 7 * (Real.sqrt (ξ ^ 2 * n) + Real.sqrt (κtilde *
        n ^ (1 / q.toReal))) ^ 2) ∧ (∀ lam ∈ Set.Ioo (0 : ℝ) 1, 7 * (Real.sqrt (ξ ^ 2 * n) +
        Real.sqrt (κtilde * n ^ (1 / q.toReal))) ^ 2 ≤ 7 * (ξ ^ 2 * n / (1 - lam) + κtilde *
        (n ^ (1 / q.toReal) / lam))) := by
  intro n β₁ β₂ Δ ηtilde γtilde κtilde A z₀ hz₀ ξ hξ hA_cols lam_star P_gsw z_bin
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < ξ ^ 2 * n := mul_pos (sq_pos_of_pos hξ) hn
  have hb : 0 < κtilde * n ^ (1 / q.toReal) := mul_pos (mul_pos hκ (add_pos_of_nonneg_of_pos
    (sq_nonneg β₁) (sq_pos_of_pos (by dsimp only [β₂]; positivity)))) (Real.rpow_pos_of_pos hn _)
  have hlam := gsw_optimal_lambda_mem ha hb; have hval := gsw_optimal_lambda_val ha hb
  have hbase := mse_bound_gsw_sqrt hL hp0 hp1 hconj a b hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp
    hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean hξ hlam hA_cols
  refine ⟨hlam, (hbase.2.2.2.2.2.2.1.trans hbase.2.2.2.2.2.2.2).trans_eq
    (by rw [← mul_div_assoc, ← hval]), fun lam hlam' ↦ ?_⟩
  have hmin := gsw_optimal_lambda_min ha hb hlam'; rw [hval] at hmin
  exact mul_le_mul_of_nonneg_left (by simpa [mul_div_assoc] using hmin) (by norm_num)

/-- **Theorem 9 / Appendix K GSW bound (stacked rectangular form)**: end-to-end
worst-case Horvitz--Thompson MSE bound using `gswStackedMatrix`. -/
theorem mse_bound_gsw_stacked :
    let n : ℝ := (Fintype.card ι : ℝ); let β₁ := 1 / (2 * n * p * (1 - p))
    let β₂ := 1 / (2 * n * p); let Δ := (a * β₁ + b * β₂) ^ 2 + β₁ ^ 2 * δ
    let ηtilde := η * (β₁ ^ 2 + β₂ ^ 2); let γtilde := γ * β₁ ^ 2
    let κtilde := κ * (β₁ ^ 2 + β₂ ^ 2); let A := gswStackedMatrix ηtilde γtilde Δ L
    ∀ {ξ lam : ℝ}, 0 < ξ → (0 < lam ∧ lam < 1) → (∀ i, ‖gswCol A i‖ ≤ ξ) →
      let z₀ : ι → ℝ := fun _ ↦ 2 * p - 1; let z_bin : (ι → ℝ) → ι → ℝ := fun x i ↦ (x i + 1) / 2
      let P_gsw := gswDesignMeasure A ξ lam z₀ fun _ ↦ abs_le.mpr ⟨by linarith, by linarith⟩
      (∀ x ∈ (gswPMF (gswAugmentedMatrix A ξ lam) z₀ fun _ ↦ abs_le.mpr ⟨by linarith,
        by linarith⟩).support, IsBinaryVec (z_bin x)) ∧ (∀ᵐ x ∂P_gsw, IsBinaryVec (z_bin x)) ∧
      (∀ x, binaryToRademacher (z_bin x) = x) ∧ (∀ i, ∫ x, x i ∂P_gsw = 2 * p - 1) ∧
      (∀ (p' : ℝ≥0∞) [Fact (1 ≤ p')], matrixSchattenNorm p'
        (designCovMatrix P_gsw (fun x ↦ A *ᵥ x)) ≤ (ξ ^ 2 / (1 - lam)) * matrixSchattenNorm p'
        (1 : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ)) ∧ (matrixSchattenNorm q (designCovMatrix P_gsw id)
        ≤ n ^ (1 / q.toReal) / lam) ∧ (∫ ω : (ι → ℝ) × Ω_ε, (horvitzThompsonEst p (z_bin ω.1)
        (potentialOutcome (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s
        (z_bin ω.1)) - gate (a • onesVec ι + hα + εα ω.2) (b • onesVec ι + hφ + εφ ω.2) s) ^ 2
        ∂(P_gsw.prod P_ε) ≤ 7 * (∫ x, ‖WithLp.toLp 2 (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw + κtilde *
        matrixSchattenNorm q (designCovMatrix P_gsw id))) ∧ (7 * (∫ x, ‖WithLp.toLp 2
        (A *ᵥ (x - z₀))‖ ^ 2 ∂P_gsw + κtilde * matrixSchattenNorm q (designCovMatrix P_gsw id)) ≤
        7 * (ξ ^ 2 * n / (1 - lam) + κtilde * (n ^ (1 / q.toReal) / lam))) := by
  intro n β₁ β₂ Δ ηtilde γtilde κtilde A ξ lam hξ hlam hA_cols z₀ z_bin P_gsw
  obtain ⟨hη, hγ, hδ⟩ := nonneg_params_of_model hL hhα hs0 hs_int hs_mean
  exact mse_bound_gsw_of_gram hL hp0 hp1 hconj a b hhα hhφ hhα0 hhφ0 hεα_lp hεφ_lp
    hεα_bd hεφ_bd hs0 hs1 hs_int hs_mean A hξ hlam hA_cols (fun _ ↦ abs_le.mpr ⟨by linarith, by
      linarith⟩) (gswStackedMatrix_transpose_mul_self hL.1 (mul_nonneg hη (by positivity))
    (mul_nonneg hγ (sq_nonneg _)) (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hδ)))

end GSWModelParams

/-- Non-uniform marginal probabilities for the Gram--Schmidt Walk: initializing at
`z₀ i = 2 p_i - 1` (`0 ≤ p_i ≤ 1`) yields `ℙ(x_i = 1) = p_i`. -/
theorem gsw_nonuniform_marginals {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A : Matrix m ι ℝ) (ξ lam : ℝ) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    let z₀ : ι → ℝ := fun i ↦ 2 * p i - 1
    let hz₀ : ∀ i, |z₀ i| ≤ 1 := fun i ↦ abs_le.mpr ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
    ∀ i : ι, (gswDesignMeasure A ξ lam z₀ hz₀).real {x : ι → ℝ | x i = 1} = p i := by
  intro z₀ hz₀ i; set P := gswDesignMeasure A ξ lam z₀ hz₀
  have hr := ae_isRademacherVec_gsw A ξ lam z₀ hz₀
  have hae : ({x : ι → ℝ | x i = 1}.indicator (1 : (ι → ℝ) → ℝ)) =ᵐ[P] fun x ↦ (x i + 1) / 2 :=
    hr.mono fun x hx ↦ by rcases hx i with h | h <;> simp [Set.indicator, h]; norm_num
  have hint_x : Integrable (fun x : ι → ℝ ↦ x i) P := Integrable.of_bound (continuous_apply
    i).aestronglyMeasurable 1 (hr.mono fun x hx ↦ by rcases hx i with h | h <;> simp [h])
  rw [← integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply i) measurable_const),
    integral_congr_ae hae, integral_div, integral_add hint_x (integrable_const 1),
    gswDesignMeasure_mean A ξ lam z₀ hz₀ i, integral_const, probReal_univ, smul_eq_mul, one_mul]
  dsimp only [z₀]; ring

/-- Weighted Theorem 8 (Section 6.1) without an explicit `hopt` callback: derived from
SDP optimality of `X_SDP` and unit-diagonal feasibility of `(1 / (4p(1-p))) • Cov(r)`. -/
theorem approximation_bound_weighted_of_sdpMin {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {L X_SDP : Matrix ι ι ℝ} (hL : L.PosSemidef) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {w₁ w₂ w₃ w₄ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) {p δ α : ℝ}
    (hp : 0 < p ∧ p ≤ 1 / 2) (hX_SDP : X_SDP.PosSemidef) (hdiag : ∀ i, X_SDP i i = 1)
    (hδ : 0 < δ) (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X_SDP) (hα : 0 ≤ α) (hoff : ∀ i j, i ≠ j →
      |X_SDP i j| ≤ α) (hSDP_min : ∀ X' : Matrix ι ι ℝ, X'.PosSemidef → (∀ i, X' i i = 1) →
      w₁ * (L * X_SDP).trace + w₂ * (L.covariancePseudoInverse * X_SDP).trace + w₃ *
        matrixSchattenNorm q X_SDP + w₄ * (onesMatrix ι * X_SDP).trace ≤ w₁ * (L * X').trace +
        w₂ * (L.covariancePseudoInverse * X').trace + w₃ * matrixSchattenNorm q X' + w₄ *
        (onesMatrix ι * X').trace) {P' : Measure Ω'} [IsProbabilityMeasure P'] {r : Ω' → ι → ℝ}
    (hr : ∀ ω, IsRademacherVec (r ω)) (hmeas : ∀ i, Measurable (fun ω ↦ r ω i)) (hmean : ∀ i,
      ∫ ω, r ω i ∂P' = 2 * p - 1) :
    let hp' : 0 ≤ p ∧ p ≤ 1 / 2 := ⟨hp.1.le, hp.2⟩
    let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp') (gaussianRoundedVec X_SDP)
    let X_star := designCovMatrix P' r
    w₁ * (L * Ξ).trace + w₂ * (L.covariancePseudoInverse * Ξ).trace + w₃ * matrixSchattenNorm q Ξ
      + w₄ * (onesMatrix ι * Ξ).trace ≤ (roundingApproxConst (Fintype.card ι) p δ α /
      (4 * p * (1 - p))) * (w₁ * (L * X_star).trace + w₂ * (L.covariancePseudoInverse *
      X_star).trace + w₃ * matrixSchattenNorm q X_star + w₄ * (onesMatrix ι * X_star).trace) :=
  approximation_bound_weighted hL q hw₁ hw₂ hw₃ hw₄ hp hX_SDP hdiag hδ hX_nd hα hoff hSDP_min
    hr hmeas hmean

/-- **Theorem 8** (Section 6.1) without an explicit `hopt` callback: unit-weight
approximation bound for Gaussian rounding of `X_SDP`. -/
theorem approximation_bound_of_sdpMin {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {L X_SDP : Matrix ι ι ℝ} (hL : L.PosSemidef) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {p δ α : ℝ} (hp : 0 < p ∧ p ≤ 1 / 2) (hX_SDP : X_SDP.PosSemidef) (hdiag : ∀ i, X_SDP i i = 1)
    (hδ : 0 < δ) (hX_nd : δ • (1 : Matrix ι ι ℝ) ≤ X_SDP) (hα : 0 ≤ α) (hoff : ∀ i j, i ≠ j →
      |X_SDP i j| ≤ α) (hSDP_min : ∀ X' : Matrix ι ι ℝ, X'.PosSemidef → (∀ i, X' i i = 1) →
      (L * X_SDP).trace + (L.covariancePseudoInverse * X_SDP).trace + matrixSchattenNorm q X_SDP +
        (onesMatrix ι * X_SDP).trace ≤ (L * X').trace + (L.covariancePseudoInverse * X').trace +
        matrixSchattenNorm q X' + (onesMatrix ι * X').trace) {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {r : Ω' → ι → ℝ} (hr : ∀ ω, IsRademacherVec (r ω))
    (hmeas : ∀ i, Measurable (fun ω ↦ r ω i)) (hmean : ∀ i, ∫ ω, r ω i ∂P' = 2 * p - 1) :
    let hp' : 0 ≤ p ∧ p ≤ 1 / 2 := ⟨hp.1.le, hp.2⟩
    let Ξ := designCovMatrix (gaussianRoundingMeasure ι p hp') (gaussianRoundedVec X_SDP)
    let X_star := designCovMatrix P' r
    (L * Ξ).trace + (L.covariancePseudoInverse * Ξ).trace + matrixSchattenNorm q Ξ +
      (onesMatrix ι * Ξ).trace ≤ (roundingApproxConst (Fintype.card ι) p δ α / (4 * p * (1 - p))) *
        ((L * X_star).trace + (L.covariancePseudoInverse * X_star).trace +
          matrixSchattenNorm q X_star + (onesMatrix ι * X_star).trace) :=
  approximation_bound hL q hp hX_SDP hdiag hδ hX_nd hα hoff hSDP_min hr hmeas hmean

end EndToEndGSW

/-! ### 2. Quantile Rounding (`sec-quantile_rounding`) -/

section QuantileRounding

variable {ι : Type*}

/-- Quantile rounding threshold `t_q(i) = √(X_{ii}) Φ⁻¹(1 - p)` (`sec-quantile_rounding`). -/
@[expose] def quantileThreshold (X : Matrix ι ι ℝ) (p : ℝ) (i : ι) : ℝ :=
  Real.sqrt (X i i) * (gaussianReal 0 1).quantile (1 - p)
/-- Definitional equation for `quantileThreshold`. -/
theorem quantileThreshold_def (X : Matrix ι ι ℝ) (p : ℝ) (i : ι) : quantileThreshold X p i =
    Real.sqrt (X i i) * (gaussianReal 0 1).quantile (1 - p) := rfl

/-- Quantile-rounded Rademacher assignment `ζ_i = 1` if `t_q(i) ≤ ξ_i` and `-1` otherwise. -/
@[expose] def quantileRoundedVec (X : Matrix ι ι ℝ) (p : ℝ) (ξ : EuclideanSpace ℝ ι) (i : ι) :
    ℝ := @ite ℝ (quantileThreshold X p i ≤ ξ i) (Classical.propDecidable _) 1 (-1)
/-- Definitional equation for `quantileRoundedVec`. -/
theorem quantileRoundedVec_def (X : Matrix ι ι ℝ) (p : ℝ) (ξ : EuclideanSpace ℝ ι) (i : ι) :
    quantileRoundedVec X p ξ i =
      @ite ℝ (quantileThreshold X p i ≤ ξ i) (Classical.propDecidable _) 1 (-1) := rfl

/-- Every realization of `quantileRoundedVec X p` is a Rademacher vector in `{-1, 1}ⁿ`. -/
theorem isRademacherVec_quantileRoundedVec (X : Matrix ι ι ℝ) (p : ℝ) (ξ : EuclideanSpace ℝ ι) :
    IsRademacherVec (quantileRoundedVec X p ξ) :=
  fun i ↦ by rw [quantileRoundedVec_def]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]

/-- At `p = 1 / 2`, the quantile rounding threshold vanishes: `t_q(i) = 0`. -/
theorem quantileThreshold_half_eq_zero (X : Matrix ι ι ℝ) (i : ι) :
    quantileThreshold X (1 / 2) i = 0 := by
  rw [quantileThreshold_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    MeasureTheory.Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero) ⟨by norm_num, by norm_num⟩,
    mul_zero]

private lemma multivariateGaussian_eval_mp [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {i : ι} (hXii : 0 < X i i) : (X i i).toNNReal ≠ 0 ∧ MeasurePreserving
      (fun ξ : EuclideanSpace ℝ ι ↦ ξ i) (multivariateGaussian 0 X)
      (gaussianReal 0 (X i i).toNNReal) :=
  ⟨fun h0 ↦ hXii.ne' (by simpa [Real.coe_toNNReal _ hXii.le] using congrArg NNReal.toReal h0), by
    simpa using measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hX
      (i := i)⟩

/-- Marginal treatment probability of quantile rounding: for PSD `X` with `0 < X_{ii}` and
`0 < p < 1`, `(multivariateGaussian 0 X).real {ξ | ζ_i = 1} = p`. -/
theorem quantileRoundedVec_prob_one [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {i : ι} (hXii : 0 < X i i) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (multivariateGaussian 0 X).real {ξ : EuclideanSpace ℝ ι | quantileRoundedVec X p ξ i = 1} =
      p := by
  obtain ⟨hv_ne, hmp⟩ := multivariateGaussian_eval_mp hX hXii; let v := (X i i).toNNReal
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : {ξ : EuclideanSpace ℝ ι | quantileRoundedVec X p ξ i = 1} =
      (fun ξ : EuclideanSpace ℝ ι ↦ ξ i) ⁻¹' Set.Ici (quantileThreshold X p i) := Set.ext fun ξ ↦
    by simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, quantileRoundedVec_def]
       split_ifs with h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [hset, hmp.measureReal_preimage measurableSet_Ici.nullMeasurableSet, ← Set.compl_Iio,
    measureReal_compl measurableSet_Iio, probReal_univ]
  linarith [show (gaussianReal 0 v).real (Set.Iio (quantileThreshold X p i)) = 1 - p by
    rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, quantileThreshold_def,
      sub_zero, Real.coe_toNNReal _ hXii.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hXii).ne']
    exact MeasureTheory.Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) (sub_pos.mpr hp1)
      (by linarith)]

/-- At `p = 1 / 2`, quantile rounding agrees a.e. with `0 < ξ i` whenever `0 < X_{ii}`. -/
theorem quantileRoundedVec_half_ae_eq_sign [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {i : ι} (hXii : 0 < X i i) :
    (fun ξ : EuclideanSpace ℝ ι ↦ quantileRoundedVec X (1 / 2) ξ i) =ᵐ[multivariateGaussian 0 X]
      fun ξ ↦ @ite ℝ (0 < ξ i) (Classical.propDecidable _) 1 (-1) := by
  obtain ⟨hv_ne, hmp⟩ := multivariateGaussian_eval_mp hX hXii
  have : NullSingletonClass (gaussianReal 0 (X i i).toNNReal) :=
    nullSingletonClass_gaussianReal hv_ne
  have hae : ∀ᵐ ξ : EuclideanSpace ℝ ι ∂(multivariateGaussian 0 X), ξ i ≠ 0 := by
    rw [ae_iff, show {ξ : EuclideanSpace ℝ ι | ¬ξ i ≠ 0} = (fun ξ : EuclideanSpace ℝ ι ↦ ξ i)
      ⁻¹' {(0 : ℝ)} from Set.ext fun _ ↦ not_not, hmp.measure_preimage
      (measurableSet_singleton (0 : ℝ)).nullMeasurableSet, measure_singleton]
  filter_upwards [hae] with ξ hξ; simp only [quantileRoundedVec_def, quantileThreshold_half_eq_zero]
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (lt_of_le_of_ne h1 (Ne.symm hξ)) h2, absurd h2.le h1, rfl]

end QuantileRounding

/-! ### 3. Caste Random-Effects & One-Hot Covariate GSW (Appendix L) -/

section CasteCovariateGSW

/-- One-hot caste indicator matrix `C ∈ ℝ^{J × n}` with `C_{j i} = 1[caste i = j]`. -/
@[expose] def casteOneHotMatrix {ι : Type*} {J : ℕ} (caste : ι → Fin J) : Matrix (Fin J) ι ℝ :=
  Matrix.of fun j i ↦ if caste i = j then 1 else 0
/-- Definitional equation for `casteOneHotMatrix`. -/
theorem casteOneHotMatrix_def {ι : Type*} {J : ℕ} (caste : ι → Fin J) :
    casteOneHotMatrix caste = Matrix.of fun j i ↦ if caste i = j then 1 else 0 := rfl
@[simp] theorem casteOneHotMatrix_apply {ι : Type*} {J : ℕ} (caste : ι → Fin J) (j : Fin J)
    (i : ι) : casteOneHotMatrix caste j i = if caste i = j then 1 else 0 := rfl

/-- Applying `casteOneHotMatrix caste` to a vector sums coordinates within each caste. -/
theorem casteOneHotMatrix_mulVec {ι : Type*} [Fintype ι] {J : ℕ} (caste : ι → Fin J) (x : ι → ℝ)
    (j : Fin J) : (casteOneHotMatrix caste *ᵥ x) j = ∑ i with caste i = j, x i := by
  simp only [Matrix.mulVec, dotProduct, casteOneHotMatrix_apply, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]

/-- Fiberwise grouping of the caste random-effects inner product `⟨h, x⟩`. -/
theorem caste_random_effects_dotProduct {ι : Type*} [Fintype ι] {J : ℕ} (caste : ι → Fin J)
    (ν : Fin J → ℝ) (x : ι → ℝ) :
    dotProduct (fun i ↦ ν (caste i)) x = ∑ j : Fin J, (∑ i with caste i = j, x i) * ν j := by
  simp only [dotProduct]; rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ :
    Finset (Fin J))) (g := caste) fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_comm]

/-- Expected squared error of caste random effects under uncorrelated variance-`σ²` effects:
`𝔼[(hᵀ x)²] = σ² ∑_j (∑_{caste i = j} x_i)² = σ² ‖C x‖₂²`. -/
theorem caste_random_effects_expected_sq {Ω_ν ι : Type*} [MeasurableSpace Ω_ν] [Fintype ι]
    {J : ℕ} {P_ν : Measure Ω_ν} (caste : ι → Fin J) {ν : Ω_ν → Fin J → ℝ}
    (hν_lp : ∀ j, MemLp (fun ω ↦ ν ω j) 2 P_ν) {σ : ℝ}
    (hν_cov : ∀ j k, ∫ ω, ν ω j * ν ω k ∂P_ν = if j = k then σ ^ 2 else 0) (x : ι → ℝ) :
    ∫ ω, (dotProduct (fun i ↦ ν ω (caste i)) x) ^ 2 ∂P_ν =
      σ ^ 2 * ∑ j : Fin J, (∑ i with caste i = j, x i) ^ 2 ∧
    σ ^ 2 * ∑ j : Fin J, (∑ i with caste i = j, x i) ^ 2 =
      σ ^ 2 * ‖WithLp.toLp 2 (casteOneHotMatrix caste *ᵥ x)‖ ^ 2 := by
  let c : Fin J → ℝ := fun j ↦ ∑ i with caste i = j, x i
  have hint (j k : Fin J) : Integrable (fun ω ↦ c j * c k * (ν ω j * ν ω k)) P_ν :=
    ((hν_lp j).integrable_mul (hν_lp k)).const_mul _
  have hexp (ω : Ω_ν) : (dotProduct (fun i ↦ ν ω (caste i)) x) ^ 2 =
      ∑ j : Fin J, ∑ k : Fin J, c j * c k * (ν ω j * ν ω k) := by
    rw [caste_random_effects_dotProduct, sq, Finset.sum_mul]; refine Finset.sum_congr rfl
      fun j _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
  refine ⟨?_, congrArg (σ ^ 2 * ·) <| by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, casteOneHotMatrix_mulVec]⟩
  simp_rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k,
    integral_finsetSum _ fun k _ ↦ hint _ k, integral_const_mul, hν_cov]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_eq_single j (fun k _ hjk ↦ by simp [hjk.symm]) (by simp)]; simp; ring

/-- Stacked caste covariate-augmented GSW matrix
`[ηtilde^{1/2} C; γtilde^{1/2} L^{1/2}; (Δ / n)^{1/2} 1 1ᵀ]`. -/
@[expose] def casteStackedMatrix {ι : Type*} [Fintype ι] {J : ℕ} (ηtilde γtilde Δ : ℝ)
    (caste : ι → Fin J) (L : Matrix ι ι ℝ) : Matrix (Fin J ⊕ ι ⊕ ι) ι ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl g => (Real.sqrt ηtilde • casteOneHotMatrix caste) g j
    | Sum.inr (Sum.inl i) => (Real.sqrt γtilde • CFC.sqrt L) i j
    | Sum.inr (Sum.inr i) => ((Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ)) • onesMatrix ι) i j
/-- Definitional equation for `casteStackedMatrix`. -/
theorem casteStackedMatrix_def {ι : Type*} [Fintype ι] {J : ℕ} (ηtilde γtilde Δ : ℝ)
    (caste : ι → Fin J) (L : Matrix ι ι ℝ) : casteStackedMatrix ηtilde γtilde Δ caste L =
      Matrix.of fun r j ↦ match r with
  | Sum.inl g => (Real.sqrt ηtilde • casteOneHotMatrix caste) g j
  | Sum.inr (Sum.inl i) => (Real.sqrt γtilde • CFC.sqrt L) i j
  | Sum.inr (Sum.inr i) =>
    ((Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ)) • onesMatrix ι) i j := rfl
@[simp] theorem casteStackedMatrix_inl {ι : Type*} [Fintype ι] {J : ℕ} (ηtilde γtilde Δ : ℝ)
    (caste : ι → Fin J) (L : Matrix ι ι ℝ) (g : Fin J) (j : ι) : casteStackedMatrix ηtilde
      γtilde Δ caste L (Sum.inl g) j = Real.sqrt ηtilde * casteOneHotMatrix caste g j := rfl
@[simp] theorem casteStackedMatrix_inr_inl {ι : Type*} [Fintype ι] {J : ℕ} (ηtilde γtilde
    Δ : ℝ) (caste : ι → Fin J) (L : Matrix ι ι ℝ) (i j : ι) : casteStackedMatrix ηtilde γtilde
      Δ caste L (Sum.inr (Sum.inl i)) j = Real.sqrt γtilde * CFC.sqrt L i j := rfl
@[simp] theorem casteStackedMatrix_inr_inr {ι : Type*} [Fintype ι] {J : ℕ} (ηtilde γtilde
    Δ : ℝ) (caste : ι → Fin J) (L : Matrix ι ι ℝ) (i j : ι) : casteStackedMatrix ηtilde γtilde
      Δ caste L (Sum.inr (Sum.inr i)) j = Real.sqrt Δ / Real.sqrt (Fintype.card ι : ℝ) := by
  simp [casteStackedMatrix_def]

/-- Expected squared norm identity for `casteStackedMatrix`:
`𝔼[‖A x‖²] = ηtilde 𝔼[‖C x‖²] + γtilde Tr(L 𝔼[x xᵀ]) + Δ Tr(1 1ᵀ 𝔼[x xᵀ])`. -/
theorem casteStackedMatrix_expected_norm_sq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {J : ℕ} {P : Measure Ω} {L : Matrix ι ι ℝ} (hL : L.PosSemidef)
    {ηtilde γtilde Δ : ℝ} (hη : 0 ≤ ηtilde) (hγ : 0 ≤ γtilde) (hΔ : 0 ≤ Δ)
    (caste : ι → Fin J) {x : Ω → ι → ℝ} (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    let A := casteStackedMatrix ηtilde γtilde Δ caste L; let C := casteOneHotMatrix caste
    ∫ ω, ‖WithLp.toLp 2 (A *ᵥ x ω)‖ ^ 2 ∂P = ηtilde * (∫ ω, ‖WithLp.toLp 2 (C *ᵥ x ω)‖ ^ 2 ∂P)
      + γtilde * (L * secondMomentMatrix P x).trace +
      Δ * (onesMatrix ι * secondMomentMatrix P x).trace := by
  intro A C; have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hATA : Aᵀ * A = ηtilde • (Cᵀ * C) + γtilde • L + Δ • onesMatrix ι := by
    ext i j; simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      casteStackedMatrix_inl, casteStackedMatrix_inr_inl, casteStackedMatrix_inr_inr,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, onesMatrix_apply, mul_one]
    rw [show ∑ g : Fin J, Real.sqrt ηtilde * C g i * (Real.sqrt ηtilde * C g j) = ηtilde *
        ∑ g : Fin J, C g i * C g j by simp_rw [mul_mul_mul_comm (Real.sqrt ηtilde),
        Real.mul_self_sqrt hη, ← Finset.mul_sum], sum_sqrt_block_mul hL hγ i j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, div_mul_div_comm, Real.mul_self_sqrt hΔ,
      Real.mul_self_sqrt hn.le, mul_div_cancel₀ _ hn.ne', add_assoc]
  simp_rw [norm_sq_toLp_mulVec]
  rw [integral_quadForm_eq_trace_secondMomentMatrix hx (Aᵀ * A), hATA]
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    integral_quadForm_eq_trace_secondMomentMatrix hx (Cᵀ * C)]

end CasteCovariateGSW

/-! ### 4. Adversarial Worst-Case Outcome Attainability -/

section AdversarialAttainability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sqrt_pseudoInverse_mulVec_one_eq_zero {L : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) : CFC.sqrt L.covariancePseudoInverse *ᵥ onesVec ι = 0 :=
  eq_zero_of_dotProduct_self_eq_zero <| by
    rw [dotProduct_mulVec_left, transpose_sqrt _, Matrix.mulVec_mulVec, sqrt_mul_sqrt_of_posSemidef
      (Matrix.posSemidef_covariancePseudoInverse L), (covariancePseudoInverse_mulVec_eq_zero_iff
        hL.1 _).mpr ((hL.2 (onesVec ι)).mpr ⟨1, rfl⟩), dotProduct_zero]

private lemma sqrt_pinv_mul_L_mul_sqrt_pinv {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    CFC.sqrt L.covariancePseudoInverse * L * CFC.sqrt L.covariancePseudoInverse =
      1 - kernelProj L := by
  rw [show CFC.sqrt L.covariancePseudoInverse * L * CFC.sqrt L.covariancePseudoInverse =
      (CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L) * (CFC.sqrt L *
        CFC.sqrt L.covariancePseudoInverse) by nth_rw 2 [← sqrt_mul_sqrt_of_posSemidef hL]; simp
        only [Matrix.mul_assoc], ← (commute_sqrt_sqrt_pseudoInverse hL).eq,
    sqrt_mul_sqrt_pseudoInverse hL, ← Matrix.mul_assoc _ L _, Matrix.mul_covariancePseudoInverse_mul
      hL, kernelProj_def]; abel

private lemma sqrt_L_mul_pinv_mul_sqrt_L {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    CFC.sqrt L * L.covariancePseudoInverse * CFC.sqrt L = 1 - kernelProj L := by
  rw [show CFC.sqrt L * L.covariancePseudoInverse * CFC.sqrt L = (CFC.sqrt L *
      CFC.sqrt L.covariancePseudoInverse) * (CFC.sqrt L.covariancePseudoInverse * CFC.sqrt L) by
      nth_rw 1 [← sqrt_mul_sqrt_of_posSemidef (Matrix.posSemidef_covariancePseudoInverse L)]; simp
        only [Matrix.mul_assoc], ← (commute_sqrt_sqrt_pseudoInverse hL).eq,
    sqrt_mul_sqrt_pseudoInverse hL, ← Matrix.mul_assoc _ L _, Matrix.mul_covariancePseudoInverse_mul
      hL, kernelProj_def]; abel

omit [DecidableEq ι] in
private lemma dotProduct_ofLp_self_eq_one {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    dotProduct v.ofLp v.ofLp = 1 :=
  by rw [← one_pow 2, ← hv, EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma exists_top_eigenvector [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ v : EuclideanSpace ℝ ι, ‖v‖ = 1 ∧ M *ᵥ v.ofLp = matrixSchattenNorm ⊤ M • v.ofLp := by
  let i₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨0, Fintype.card_pos⟩
  refine ⟨hM.isHermitian.eigenvectorBasis i₀, hM.isHermitian.eigenvectorBasis.orthonormal.1 i₀, ?_⟩
  rw [matrixSchattenNorm_top_of_posSemidef hM, ← hM.isHermitian.eigenvalues_apply_equivOfCardEq
    ⟨0, Fintype.card_pos⟩]; exact hM.isHermitian.mulVec_eigenvectorBasis i₀

private lemma quadForm_sqrt_mulVec_le {L K₁ K₂ : Matrix ι ι ℝ} (hL : L.PosSemidef)
    (hprod : CFC.sqrt K₁ * K₂ * CFC.sqrt K₁ = 1 - kernelProj L) {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) :
    let u := Real.sqrt c • (CFC.sqrt K₁ *ᵥ v.ofLp); dotProduct u (K₂ *ᵥ u) ≤ c := by
  intro u; rw [show dotProduct u (K₂ *ᵥ u) = c * dotProduct v.ofLp ((1 - kernelProj L) *ᵥ v.ofLp)
    by simp only [u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
       rw [← mul_assoc, ← sq, Real.sq_sqrt hc, dotProduct_mulVec_left, transpose_sqrt K₁,
         Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hprod]]
  refine (mul_le_mul_of_nonneg_left ?_ hc).trans_eq (mul_one c)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_ofLp_self_eq_one hv]
  linarith [show 0 ≤ dotProduct v.ofLp (kernelProj L *ᵥ v.ofLp) by
    simpa [star_trivial] using (posSemidef_kernelProj hL).dotProduct_mulVec_nonneg v.ofLp]

/-- Adversarial worst-case homophily attainability: `h = √η L†^{1/2} v` for unit top eigenvector
`v` of `L†^{1/2} X L†^{1/2}` is mean-zero, `η`-homophilous, with `hᵀ X h = η ‖M‖_∞`. -/
theorem worst_case_homophily_attained {L X : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L)
    {η : ℝ} (hη : 0 ≤ η) (v : EuclideanSpace ℝ ι) (hv_norm : ‖v‖ = 1)
    (hv_eig : (CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse) *ᵥ
        v.ofLp = matrixSchattenNorm ⊤
      (CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse) • v.ofLp) :
    let M := CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse
    let h : ι → ℝ := Real.sqrt η • (CFC.sqrt L.covariancePseudoInverse *ᵥ v.ofLp)
    dotProduct h (onesVec ι) = 0 ∧ IsHomophilous L η h ∧
      dotProduct h (X *ᵥ h) = η * matrixSchattenNorm ⊤ M := by
  intro M h; refine ⟨by rw [show h = _ from rfl, smul_dotProduct, dotProduct_mulVec_left,
      transpose_sqrt _, sqrt_pseudoInverse_mulVec_one_eq_zero hL, dotProduct_zero, smul_zero],
    quadForm_sqrt_mulVec_le hL.1 (sqrt_pinv_mul_L_mul_sqrt_pinv hL.1) hη v hv_norm, by
    simp only [h, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← sq, Real.sq_sqrt hη, dotProduct_mulVec_left, transpose_sqrt _,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hv_eig, dotProduct_smul,
      dotProduct_ofLp_self_eq_one hv_norm, smul_eq_mul, mul_one]⟩

/-- Existential form of `worst_case_homophily_attained`. -/
theorem worst_case_homophily_attained_exists [Nonempty ι] {L X : Matrix ι ι ℝ}
    (hL : IsConnectedLaplacian L) (hX : X.PosSemidef) {η : ℝ} (hη : 0 ≤ η) :
    let M := CFC.sqrt L.covariancePseudoInverse * X * CFC.sqrt L.covariancePseudoInverse
    ∃ h : ι → ℝ, dotProduct h (onesVec ι) = 0 ∧ IsHomophilous L η h ∧
      dotProduct h (X *ᵥ h) = η * matrixSchattenNorm ⊤ M := by
  have hM : (CFC.sqrt L.covariancePseudoInverse * X *
      CFC.sqrt L.covariancePseudoInverse).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same (CFC.sqrt L.covariancePseudoInverse)
    rwa [isHermitian_sqrt L.covariancePseudoInverse] at h
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_top_eigenvector hM
  exact ⟨_, worst_case_homophily_attained hL hη v hv_norm hv_eig⟩

/-- Adversarial heterogeneous-variation attainability for `q* = 2`: `S = (κ / ‖X‖₂) X` is PSD,
has `‖S‖₂ = κ`, and attains `Tr(S X) = κ ‖X‖₂`. -/
theorem worst_case_heterog_frobenius_attained {X : Matrix ι ι ℝ} (hX : X.PosSemidef)
    (hX0 : X ≠ 0) {κ : ℝ} (hκ : 0 ≤ κ) :
    let S := (κ / matrixSchattenNorm 2 X) • X
    S.PosSemidef ∧ matrixSchattenNorm 2 S = κ ∧ (S * X).trace = κ * matrixSchattenNorm 2 X := by
  intro S; have hpos : 0 < matrixSchattenNorm 2 X := lt_of_le_of_ne (matrixSchattenNorm_nonneg 2 X)
    (Ne.symm (mt (matrixSchattenNorm_eq_zero_iff 2).mp hX0))
  have hc : 0 ≤ κ / matrixSchattenNorm 2 X := div_nonneg hκ hpos.le
  refine ⟨hX.smul hc, by rw [matrixSchattenNorm_smul, abs_of_nonneg hc, div_mul_cancel₀ _
    hpos.ne'], by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← matrixSchattenNorm_two_sq_of_isHermitian hX.isHermitian, sq]; field_simp [hpos.ne']⟩

/-- Adversarial heterogeneous-variation attainability for `q* = 1`, `q = ∞`: `S = κ v vᵀ` for
top unit eigenvector `v` of `X` is PSD, has `‖S‖₁ = κ`, and attains `Tr(S X) = κ ‖X‖_∞`. -/
theorem worst_case_heterog_spectral_attained {X : Matrix ι ι ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : EuclideanSpace ℝ ι) (hv_norm : ‖v‖ = 1)
    (hv_eig : X *ᵥ v.ofLp = matrixSchattenNorm ⊤ X • v.ofLp) :
    let S := κ • Matrix.vecMulVec v.ofLp v.ofLp
    S.PosSemidef ∧ matrixSchattenNorm 1 S = κ ∧ (S * X).trace = κ * matrixSchattenNorm ⊤ X := by
  intro S; have hv := dotProduct_ofLp_self_eq_one hv_norm
  refine ⟨by simpa only [S, star_trivial] using (Matrix.posSemidef_vecMulVec_self_star
    v.ofLp).smul hκ, by rw [matrixSchattenNorm_smul, matrixSchattenNorm_vecMulVec_self,
    abs_of_nonneg hκ, hv, mul_one], by rw [Matrix.trace_mul_comm, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec_self, hv_eig, dotProduct_smul, hv,
    smul_eq_mul, mul_one]⟩

/-- Existential form of `worst_case_heterog_spectral_attained`. -/
theorem worst_case_heterog_spectral_attained_exists [Nonempty ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧
      matrixSchattenNorm 1 S = κ ∧ (S * X).trace = κ * matrixSchattenNorm ⊤ X := by
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_top_eigenvector hX
  exact ⟨_, worst_case_heterog_spectral_attained hκ v hv_norm hv_eig⟩

/-- Adversarial worst-case interference attainability: for connected `L`, `0 ≤ γ`, and `L x ≠ 0`,
`s = (√γ / √(xᵀ L x)) L x` satisfies `⟨s, 1⟩ = 0`, `sᵀ L† s = γ`, and `⟨x, s⟩² = γ (xᵀ L x)`. -/
theorem worst_case_interference_attained {L : Matrix ι ι ℝ} (hL : IsConnectedLaplacian L)
    {γ : ℝ} (hγ : 0 ≤ γ) {x : ι → ℝ} (hx : L *ᵥ x ≠ 0) :
    let s : ι → ℝ := (Real.sqrt γ / Real.sqrt (dotProduct x (L *ᵥ x))) • (L *ᵥ x)
    dotProduct s (onesVec ι) = 0 ∧ dotProduct s (L.covariancePseudoInverse *ᵥ s) = γ ∧
      (dotProduct x s) ^ 2 = γ * dotProduct x (L *ᵥ x) := by
  intro s; have hxL_pos : 0 < dotProduct x (L *ᵥ x) := lt_of_le_of_ne
    (by simpa [star_trivial] using hL.1.dotProduct_mulVec_nonneg x) fun h0 ↦ hx <| by
      have hsq := eq_zero_of_dotProduct_self_eq_zero (v := CFC.sqrt L *ᵥ x) <| by
        rw [dotProduct_mulVec_left, transpose_sqrt L, Matrix.mulVec_mulVec,
          sqrt_mul_sqrt_of_posSemidef hL.1, ← h0]
      rw [← sqrt_mul_sqrt_of_posSemidef hL.1, ← Matrix.mulVec_mulVec, hsq, Matrix.mulVec_zero]
  have hLT : Lᵀ = L := by simpa [Matrix.IsHermitian] using hL.1.isHermitian
  refine ⟨by rw [show s = _ from rfl, smul_dotProduct, dotProduct_mulVec_left, hLT,
      (hL.2 (onesVec ι)).mpr ⟨1, rfl⟩, dotProduct_zero, smul_zero],
    by rw [show dotProduct s (L.covariancePseudoInverse *ᵥ s) = (Real.sqrt γ / Real.sqrt
        (dotProduct x (L *ᵥ x))) ^ 2 * dotProduct (L *ᵥ x) (L.covariancePseudoInverse *ᵥ
        (L *ᵥ x)) by simp only [s, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]; ring, laplacian_quad_interference hL.1 x, div_pow, Real.sq_sqrt hγ,
      Real.sq_sqrt hxL_pos.le, div_mul_cancel₀ _ hxL_pos.ne'], by
      simp only [s, dotProduct_smul, smul_eq_mul, mul_pow, div_pow, Real.sq_sqrt hγ,
        Real.sq_sqrt hxL_pos.le]
      field_simp [hxL_pos.ne']⟩

end AdversarialAttainability

/-! ### 5. Uniform Sphere Priors -/

section UniformSpherePriors

private lemma uniform_sphere_prior_integral {Ω_x ι : Type*} [MeasurableSpace Ω_x] [Fintype ι]
    [Nonempty ι] {P_x : Measure Ω_x} [IsProbabilityMeasure P_x] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) {c : ℝ} (hc : 0 ≤ c) {x : Ω_x → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P_x) :
    let u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ι → ℝ :=
      fun v ↦ Real.sqrt c • (CFC.sqrt K *ᵥ (v : EuclideanSpace ℝ ι).ofLp)
    ∫ ω : Ω_x × Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (dotProduct (x ω.1) (u ω.2)) ^ 2
        ∂(P_x.prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))) =
      (c / (Fintype.card ι : ℝ)) * (secondMomentMatrix P_x x * K).trace := by
  classical
  intro u; let S := Metric.sphere (0 : EuclideanSpace ℝ ι) 1
  let μ_S : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)
  have : Nontrivial (EuclideanSpace ℝ ι) := (WithLp.equiv 2 (ι → ℝ)).symm.injective.nontrivial
  have : IsProbabilityMeasure μ_S := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hin (ω₁ : Ω_x) (v : S) : dotProduct (x ω₁) (u v) =
      Real.sqrt c * ⟪WithLp.toLp 2 (CFC.sqrt K *ᵥ x ω₁), (v : EuclideanSpace ℝ ι)⟫ := by
    rw [show u v = _ from rfl, dotProduct_smul, dotProduct_comm (x ω₁), dotProduct_mulVec_left,
      transpose_sqrt K]; simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hnK (ω₁ : Ω_x) : ‖WithLp.toLp 2 (CFC.sqrt K *ᵥ x ω₁)‖ ^ 2 = dotProduct (x ω₁)
      (K *ᵥ x ω₁) := by rw [norm_sq_toLp_mulVec, transpose_sqrt K, sqrt_mul_sqrt_of_posSemidef hK]
  have hmeas : AEStronglyMeasurable (fun ω : Ω_x × S ↦ (dotProduct (x ω.1) (u ω.2)) ^ 2)
      (P_x.prod μ_S) := by
    rw [show (fun ω : Ω_x × S ↦ (dotProduct (x ω.1) (u ω.2)) ^ 2) = fun ω ↦ (Real.sqrt c *
        ∑ i : ι, (∑ j : ι, CFC.sqrt K i j * x ω.1 j) * (ω.2 : EuclideanSpace ℝ ι) i) ^ 2 from
      funext fun ω ↦ by rw [hin]; simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]]
    exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((hx j).aestronglyMeasurable.const_mul (CFC.sqrt K i j))).comp_measurePreserving
        measurePreserving_fst).mul (((EuclideanSpace.proj i).continuous.comp
        continuous_subtype_val).measurable.comp measurable_snd).aestronglyMeasurable).const_mul
      (Real.sqrt c)).pow 2
  have hbound (ω : Ω_x × S) : ‖(dotProduct (x ω.1) (u ω.2)) ^ 2‖ ≤
      c * dotProduct (x ω.1) (K *ᵥ x ω.1) := by
    rw [Real.norm_of_nonneg (sq_nonneg _), hin, mul_pow, Real.sq_sqrt hc]
    have hcs := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (WithLp.toLp 2 (CFC.sqrt K *ᵥ x ω.1)) (ω.2 : EuclideanSpace ℝ ι)) 2
    rw [sq_abs, mul_pow, mem_sphere_zero_iff_norm.mp ω.2.2, one_pow, mul_one, hnK] at hcs
    exact mul_le_mul_of_nonneg_left hcs hc
  rw [integral_prod _ ((((integrable_quadForm hx K).const_mul c).comp_fst μ_S).mono' hmeas
    (Filter.Eventually.of_forall hbound))]
  have hint (ω₁ : Ω_x) : ∫ v : S, (dotProduct (x ω₁) (u v)) ^ 2 ∂μ_S =
      (c / (Fintype.card ι : ℝ)) * dotProduct (x ω₁) (K *ᵥ x ω₁) := by
    let y := WithLp.toLp 2 (CFC.sqrt K *ᵥ x ω₁)
    rw [show (fun v : S ↦ (dotProduct (x ω₁) (u v)) ^ 2) = fun v : S ↦ c * (⟪y,
        (v : EuclideanSpace ℝ ι)⟫ * ⟪y, (v : EuclideanSpace ℝ ι)⟫) from funext fun v ↦ by
      rw [hin, mul_pow, Real.sq_sqrt hc, sq], integral_const_mul,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure, finrank_euclideanSpace,
      real_inner_self_eq_norm_sq, hnK]; ring
  simp_rw [hint]; rw [integral_const_mul, integral_quadForm_eq_trace_secondMomentMatrix hx K,
    Matrix.trace_mul_comm]

/-- Uniform sphere homophily prior: `h(v) = √η L†^{1/2} v` (`v ~ Unif(S^{n-1})`) is
`η`-homophilous and `𝔼[(⟨x, h(v)⟩)²] = (η / n) Tr(𝔼[x xᵀ] L†)`. -/
theorem uniform_sphere_homophily_prior {Ω_x ι : Type*} [MeasurableSpace Ω_x] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P_x : Measure Ω_x} [IsProbabilityMeasure P_x]
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) {η : ℝ} (hη : 0 ≤ η) {x : Ω_x → ι → ℝ}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P_x) :
    let h : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ι → ℝ := fun v ↦ Real.sqrt η •
      (CFC.sqrt L.covariancePseudoInverse *ᵥ (v : EuclideanSpace ℝ ι).ofLp)
    (∀ v, IsHomophilous L η (h v)) ∧ ∫ ω : Ω_x × Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (dotProduct (x ω.1) (h ω.2)) ^ 2 ∂(P_x.prod (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ ι))) = (η / (Fintype.card ι : ℝ)) *
        (secondMomentMatrix P_x x * L.covariancePseudoInverse).trace :=
  ⟨fun v ↦ quadForm_sqrt_mulVec_le hL (sqrt_pinv_mul_L_mul_sqrt_pinv hL) hη v
      (mem_sphere_zero_iff_norm.mp v.2),
    uniform_sphere_prior_integral (Matrix.posSemidef_covariancePseudoInverse L) hη hx⟩

/-- Uniform sphere interference prior: `s(v) = √γ L^{1/2} v` (`v ~ Unif(S^{n-1})`) satisfies
`s(v)ᵀ L† s(v) ≤ γ` and `𝔼[(⟨x, s(v)⟩)²] = (γ / n) Tr(𝔼[x xᵀ] L)`. -/
theorem uniform_sphere_interference_prior {Ω_x ι : Type*} [MeasurableSpace Ω_x] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P_x : Measure Ω_x} [IsProbabilityMeasure P_x] {L : Matrix ι ι ℝ}
    (hL : L.PosSemidef) {γ : ℝ} (hγ : 0 ≤ γ) {x : Ω_x → ι → ℝ} (hx : ∀ i, MemLp
      (fun ω ↦ x ω i) 2 P_x) :
    let s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ι → ℝ := fun v ↦ Real.sqrt γ •
      (CFC.sqrt L *ᵥ (v : EuclideanSpace ℝ ι).ofLp)
    (∀ v, dotProduct (s v) (L.covariancePseudoInverse *ᵥ s v) ≤ γ) ∧
      ∫ ω : Ω_x × Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (dotProduct (x ω.1) (s ω.2)) ^ 2 ∂
        (P_x.prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))) =
        (γ / (Fintype.card ι : ℝ)) * (secondMomentMatrix P_x x * L).trace :=
  ⟨fun v ↦ quadForm_sqrt_mulVec_le hL (sqrt_L_mul_pinv_mul_sqrt_L hL) hγ v
      (mem_sphere_zero_iff_norm.mp v.2), uniform_sphere_prior_integral hL hγ hx⟩

end UniformSpherePriors

end Papers.arxiv_2601_17145
