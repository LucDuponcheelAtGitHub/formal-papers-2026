module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Papers.arxiv_2601_00266.GlobalScrooge
import Papers.arxiv_2601_00266.MomentApprox
import Papers.arxiv_2601_00266.ScroogeApprox
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Scrooge Moment Properties, Helstrom Bound, and Generalized Scrooge Operators

Formalization of `arXiv:2601.00266v3` (`main_v8.tex`, Sec. II.C, App. A.5–A.6, and App. D,
lines 361–400 and 1125–1140): symmetric-subspace invariance, unit trace and trace norm of canonical
Scrooge moments, first-moment identity `scroogeMoment σ 1 = σ`, Helstrom two-outcome POVM
distinguishability under additive Scrooge designs, positive semidefiniteness and normalization of
conditional mixed blocks, `generalizedScroogeMoment` operators, and reusable matrix/measure
helpers.

## Main declarations
* `symSubspaceProj_mul_scroogeMoment`, `trace_scroogeMoment_eq_trace`, `trace_scroogeMoment`,
  `traceNorm_scroogeMoment`, `isDensityMatrix_scroogeMoment`, `scroogeMoment_one`,
  `scroogeMoment_one_submatrix`: normalization and first-moment properties of `scroogeMoment`.
* `helstrom_succ_prob_le`: Helstrom two-outcome distinguishability bound (`App. A.6 l.1136–1140`).
* `isHermitian_condMixedBlock`, `posSemidef_condMixedBlock`, `posSemidef_normalizedCondMixedBlock`,
  `isDensityMatrix_normalizedCondMixedBlock`, `generalizedScroogeMoment`,
  `posSemidef_generalizedScroogeMoment`, `trace_generalizedScroogeMoment`,
  `isDensityMatrix_generalizedScroogeMoment`, `traceNorm_generalizedScroogeMoment`:
  conditional mixed blocks and generalized Scrooge `k`-th moment operators.
* `symSubspaceProj_mul_unnormalizedProjectedMoment`, `symSubspaceProj_mul_projectedMoment`,
  `symSubspaceProj_mul_unnormalizedScroogeMoment`: symmetric-subspace projection invariance.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. II.C (`l.367`),
App. A.5–A.6 (`l.1136–1140`), and App. D (`l.1593, 1815`).

## Formalization Notes
None.
-/

public section
noncomputable section

open MeasureTheory Metric TauCeti.Probability
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2601_00266

/-! ### 1. Shared analytic, measure-theoretic, and matrix helpers -/

section SharedHelpers

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

/-- Finite-sum triangle inequality for `traceNorm`. -/
theorem traceNorm_sum_le {ι n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (g : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, g i) ≤ ∑ i ∈ s, traceNorm (g i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Submultiplicativity `traceNorm (A * B) ≤ traceNorm A * traceNorm B`. -/
theorem traceNorm_mul_le {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    traceNorm (A * B) ≤ traceNorm A * traceNorm B :=
  (traceNorm_mul_le_traceNorm_mul_opNorm A B).trans
    (mul_le_mul_of_nonneg_left (opNorm_le_traceNorm B) (traceNorm_nonneg A))

/-- Squared Hilbert–Schmidt norm as the sum of squared entry norms. -/
theorem hsNorm_sq_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    hsNorm X ^ 2 = ∑ i : n, ∑ j : n, ‖X j i‖ ^ 2 := by
  rw [hsNorm_sq]
  change (∑ i : n, (Xᴴ * X) i i).re = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Continuity of `traceNorm` on finite-dimensional complex matrices. -/
theorem continuous_traceNorm {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (traceNorm : Matrix n n ℂ → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (Fintype.card n : NNReal)) fun A B ↦ ?_).continuous
  have h1 := traceNorm_add_le (A - B) B; rw [sub_add_cancel] at h1
  have h2 := traceNorm_add_le (B - A) A; rw [sub_add_cancel, traceNorm_sub_comm] at h2
  have hd : |traceNorm A - traceNorm B| ≤ traceNorm (A - B) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact hd.trans (by simpa [traceNorm_def] using
    Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one (A - B))

/-- Entrywise `AEStronglyMeasurable` functions into matrices are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_matrix_of_entries {Ω n : Type*} [MeasurableSpace Ω] [Finite n]
    {μ : Measure Ω} {f : Ω → Matrix n n ℂ}
    (hf : ∀ i j : n, AEStronglyMeasurable (fun ω ↦ f ω i j) μ) :
    AEStronglyMeasurable f μ := by
  classical
  let _ := Fintype.ofFinite n
  rw [show f = fun ω ↦ ∑ i : n, ∑ j : n, f ω i j • Matrix.single i j (1 : ℂ) from
    funext fun ω ↦ by ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hf i j).smul_const (Matrix.single i j (1 : ℂ))

/-- Continuity of `scroogeOverlap σ` on the unit sphere. -/
theorem continuous_scroogeOverlap {d : Type*} [Fintype d] (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeOverlap σ φ.val.ofLp) =
      fun φ ↦ (∑ i : d, star (φ.val i) * ∑ j : d, σ i j * φ.val j).re from
    funext fun φ ↦ by simp [scroogeOverlap_def, dotProduct, Matrix.mulVec]]
  exact Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)).mul
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val))

/-- Continuity of `scroogeWeight σ` on the unit sphere. -/
theorem continuous_scroogeWeight {d : Type*} [Fintype d] (σ : Matrix d d ℂ) :
    Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) := by
  rw [show (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦ scroogeWeight σ φ.val.ofLp) =
      fun φ ↦ (Fintype.card d : ℝ) * scroogeOverlap σ φ.val.ofLp from
    funext fun _ ↦ scroogeWeight_def _ _]
  exact continuous_const.mul (continuous_scroogeOverlap σ)

/-- Every continuous function on the compact unit sphere is `uniformSphereMeasure`-integrable. -/
theorem integrable_of_continuous_sphere {d E : Type*} [Fintype d] [NormedAddCommGroup E]
    {f : sphere (0 : EuclideanSpace ℂ d) 1 → E} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℂ d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma trace_eq_sum_inner_orthonormalBasis {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    A.trace = ∑ i : ι, ⟪b i, A.toEuclideanLin (b i)⟫_ℂ := by
  rw [← LinearMap.trace_eq_sum_inner A.toEuclideanLin b,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

/-- Existence of a unitary `U` achieving `(U * A).trace = traceNorm A`. -/
theorem exists_unitary_trace_mul_eq_traceNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    ∃ U : Matrix.unitaryGroup n ℂ, (U.1 * A).trace = (traceNorm A : ℂ) := by
  let T := A.toEuclideanLin; let v := T.rightSingularBasis; let e := EuclideanSpace.basisFun n ℂ
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let Ulin := w.equiv v (Equiv.refl _)
  let U : Matrix.unitaryGroup n ℂ :=
    ⟨Ulin.toMatrix e.toBasis e.toBasis, Ulin.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨U, ?_⟩
  have hUA : (U.1 * A).toEuclideanLin = Ulin.toLinearEquiv.toLinearMap ∘ₗ T := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul (v₂ := e.toBasis),
      ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact congrArg (· ∘ₗ T) (Matrix.toLin_toMatrix e.toBasis e.toBasis _)
  have hterm (i) : ⟪v i, (U.1 * A).toEuclideanLin (v i)⟫_ℂ = (T.singularValues i : ℂ) := by
    rw [hUA, LinearMap.comp_apply, T.apply_rightSingularBasis i]
    rcases eq_or_ne (T.singularValues i) 0 with hσ | hσ
    · simp [hσ]
    · rw [← hw i i rfl hσ, map_smul, show Ulin.toLinearEquiv.toLinearMap (w i) = v i by
        change w.equiv v (Equiv.refl _) (w i) = v i; simp,
        inner_smul_right, inner_self_eq_norm_sq_to_K, v.orthonormal.1 i]; simp
  rw [trace_eq_sum_inner_orthonormalBasis (U.1 * A) v, traceNorm_def, Matrix.schattenNorm_one,
    Complex.ofReal_sum, Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp [T]

/-- Entrywise integral of pointwise positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_matrix_of_integral {Ω m : Type*} [MeasurableSpace Ω] [Finite m]
    {μ : Measure Ω} (F : Ω → Matrix m m ℂ) (hpsd : ∀ ω, (F ω).PosSemidef)
    (hint : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    (Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ).PosSemidef := by
  let _ := Fintype.ofFinite m
  set M : Matrix m m ℂ := Matrix.of fun i j ↦ ∫ ω, F ω i j ∂μ
  have hM_herm : M.IsHermitian := by
    ext i j; simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Complex.star_def, Matrix.conjTranspose_apply] using
        congrFun (congrFun (hpsd ω).isHermitian.eq i) j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hM_herm, fun x ↦ ?_⟩
  let qf (ω : Ω) : ℂ := star x ⬝ᵥ (F ω).mulVec x
  have hij (i j : m) : Integrable (fun ω ↦ star (x i) * (F ω i j * x j)) μ :=
    ((hint i j).mul_const (x j)).const_mul (star (x i))
  have hqf (ω : Ω) : qf ω = ∑ i, ∑ j, star (x i) * (F ω i j * x j) := by
    simp only [qf, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  have hint_qf : Integrable qf μ :=
    funext hqf ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j
  have hquad : star x ⬝ᵥ M.mulVec x = ∫ ω, qf ω ∂μ := by
    simp only [M, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    rw [funext hqf, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]
  have hpt (ω) : 0 ≤ (qf ω).re ∧ (qf ω).im = 0 := by
    have hp := Complex.nonneg_iff.mp ((hpsd ω).dotProduct_mulVec_nonneg x)
    exact ⟨hp.1, hp.2.symm⟩
  rw [hquad, Complex.nonneg_iff]
  exact ⟨(Complex.reCLM.integral_comp_comm hint_qf).symm.trans_ge
      (integral_nonneg fun ω ↦ (hpt ω).1),
    ((Complex.imCLM.integral_comp_comm hint_qf).symm.trans
      (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ (hpt ω).2))).symm⟩

/-- Helper rewriting `∫ (a - b + c)` as `(∫ a) - (∫ b) + (∫ c)`. -/
theorem integral_sub_add_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ ω, (a ω - b ω + c ω) ∂μ = (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) + ∫ ω, c ω ∂μ := by
  have hab : Integrable (fun ω ↦ a ω - b ω) μ := ha.sub hb
  rw [integral_add hab hc, integral_sub ha hb]

/-- Helper expanding `∫ (a - 2 * b + c)` over a probability measure. -/
theorem integral_quad_expand {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (c : ℝ) :
    ∫ ω, (a ω - 2 * b ω + c) ∂μ = (∫ ω, a ω ∂μ) - 2 * (∫ ω, b ω ∂μ) + c := by
  have h1 : ∫ ω, (a ω - 2 * b ω + c) ∂μ = (∫ ω, (a ω - 2 * b ω) ∂μ) + ∫ _ω, c ∂μ :=
    integral_add (ha.sub (hb.const_mul 2)) (integrable_const c)
  have h2 : ∫ ω, (a ω - 2 * b ω) ∂μ = (∫ ω, a ω ∂μ) - ∫ ω, (2 * b ω) ∂μ :=
    integral_sub ha (hb.const_mul 2)
  rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Cauchy–Schwarz bound `∫ f ≤ √(∫ f²)` over any probability measure. -/
theorem integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have h_int : Integrable f μ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hf2) hf
      (Filter.Eventually.of_forall fun ω ↦ by
        change |f ω| ≤ 1 + f ω ^ 2
        rcases le_or_gt 0 (f ω) with h | h
        · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f ω - 1)]
        · rw [abs_of_neg h]; nlinarith [sq_nonneg (f ω + 1)])
  have hquad (t : ℝ) : 0 ≤ t ^ 2 - 2 * t * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
    have h := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (t - f ω)
    have heq : (fun ω ↦ (t - f ω) ^ 2) = fun ω ↦ t ^ 2 - (2 * t) * f ω + f ω ^ 2 :=
      funext fun _ ↦ by ring
    have hlin : ∫ ω, (t ^ 2 - (2 * t) * f ω + f ω ^ 2) ∂μ =
        t ^ 2 - 2 * t * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      rw [integral_sub_add_real (integrable_const (t ^ 2)) (h_int.const_mul (2 * t)) hf2,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    rw [heq, hlin] at h; exact h
  have hsq : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
    have h := hquad (∫ ω, f ω ∂μ); linarith
  exact (le_abs_self _).trans <| by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- Second-moment Jensen inequality `(∫ g)² ≤ ∫ g²` for continuous functions on the sphere. -/
theorem sq_integral_le_integral_sq_sphere {d : Type*} [Fintype d] [Nonempty d]
    {g : sphere (0 : EuclideanSpace ℂ d) 1 → ℝ} (hg : Continuous g) :
    (∫ φ, g φ ∂uniformSphereMeasure (EuclideanSpace ℂ d)) ^ 2 ≤
      ∫ φ, g φ ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℂ d) := by
  set μS := uniformSphereMeasure (EuclideanSpace ℂ d)
  let m := ∫ φ, g φ ∂μS
  have h0 : 0 ≤ ∫ φ, (g φ - m) ^ 2 ∂μS := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : (fun φ ↦ (g φ - m) ^ 2) = fun φ ↦ g φ ^ 2 - 2 * (m * g φ) + m ^ 2 :=
    funext fun _ ↦ by ring
  have hex := integral_quad_expand (a := fun φ ↦ g φ ^ 2) (b := fun φ ↦ m * g φ)
    (integrable_of_continuous_sphere (hg.pow 2))
    ((integrable_of_continuous_sphere hg).const_mul m) (m ^ 2)
  rw [hpt, hex, integral_const_mul] at h0
  dsimp only [m] at h0; linarith

/-- Every density matrix satisfies `hsNorm σ ≤ 1`. -/
theorem hsNorm_le_one_of_isDensityMatrix {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) : hsNorm σ ≤ 1 :=
  (hsNorm_le_traceNorm σ).trans_eq <| by
    rw [traceNorm_of_posSemidef hσ.posSemidef, hσ.trace, Complex.one_re]

/-- Every density matrix satisfies `‖σ‖₄² / ‖σ‖₂² ≤ 1`. -/
theorem schattenNorm_four_div_hsNorm_le_one {d : Type*} [Fintype d] [DecidableEq d]
    {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) :
    Matrix.schattenNorm 4 σ ^ 2 / hsNorm σ ^ 2 ≤ 1 := by
  have hne : σ ≠ 0 := fun h0 ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h0] using hσ.trace)
  rw [div_le_one (pow_pos ((hsNorm_nonneg σ).lt_of_ne' (mt hsNorm_eq_zero_iff.mp hne)) 2)]
  exact pow_le_pow_left₀ (Matrix.schattenNorm_nonneg 4 σ)
    (by rw [hsNorm_def]; exact Matrix.schattenNorm_anti_left zero_lt_two (by norm_num) σ) 2

/-- Any normalized bipartite state inhabits both factor index types. -/
theorem nonempty_of_unit_bipartite {dA dB : Type*} [Fintype dA] [Fintype dB]
    {ψ : dA × dB → ℂ} (hψ : ∑ p : dA × dB, ‖ψ p‖ ^ 2 = 1) : Nonempty dA ∧ Nonempty dB := by
  have hne : Nonempty (dA × dB) := by
    by_contra hemp
    have : IsEmpty (dA × dB) := not_nonempty_iff.mp hemp
    simp at hψ
  obtain ⟨⟨a, b⟩⟩ := hne
  exact ⟨⟨a⟩, ⟨b⟩⟩

end SharedHelpers

/-! ### 2. Scrooge moment normalization, first moment, and Helstrom bound -/

section ScroogeNormalizationAndHelstrom
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Left multiplication by `Matrix.symSubspaceProj d k` fixes `scroogeMoment σ k`. -/
theorem symSubspaceProj_mul_scroogeMoment (σ : Matrix d d ℂ) (k : ℕ) :
    Matrix.symSubspaceProj d k * scroogeMoment σ k = scroogeMoment σ k := by
  rw [Matrix.symSubspaceProj_def, Matrix.smul_mul, Finset.sum_mul]
  have hperm (π : Equiv.Perm (Fin k)) :
      Matrix.replicaPerm (d := d) π * scroogeMoment σ k = scroogeMoment σ k := by
    ext I J; simp only [Matrix.mul_apply, Matrix.replicaPerm_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, scroogeMoment_apply]
    congr 1; funext φ; congr 1
    simp only [tensorPower_apply, pureStateProjector_apply, Finset.prod_mul_distrib]
    exact congrArg (· * _) (Equiv.prod_comp π (fun r ↦ scroogeState σ φ.val.ofLp (I r)))
  simp_rw [hperm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

private lemma sum_norm_sq_scroogeState_eq_one {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) {φ : d → ℂ}
    (hφ : scroogeOverlap σ φ ≠ 0) : ∑ i : d, ‖scroogeState σ φ i‖ ^ 2 = 1 := by
  have hpos : 0 < scroogeOverlap σ φ := lt_of_le_of_ne (scroogeOverlap_nonneg hσ φ) hφ.symm
  simp only [scroogeState_apply, norm_mul, mul_pow, ← Finset.mul_sum,
    ← scroogeOverlap_eq_norm_sq_scroogeDistortVec hσ φ, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hφ]

private lemma integrable_scroogeMoment_entry {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ)
    (I J : Fin k → d) :
    Integrable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J)
      (uniformSphereMeasure (EuclideanSpace ℂ d)) := by
  have hmeas_dist (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeDistortVec σ φ.val.ofLp i) := by
    have hcont : Continuous (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
        ∑ j : d, sqrtDensity σ i j * φ.val j) :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
    simpa only [scroogeDistortVec_apply, Matrix.mulVec, dotProduct] using hcont.measurable
  have hmeas_sc (i : d) : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      scroogeState σ φ.val.ofLp i) := by
    simp only [scroogeState_apply]
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (continuous_scroogeOverlap σ).measurable)).inv).mul
      (hmeas_dist i)
  have hmeas : Measurable (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
      (scroogeWeight σ φ.val.ofLp : ℂ) *
        (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I J) := by
    simp_rw [tensorPower_apply, pureStateProjector_apply]
    exact (Complex.continuous_ofReal.measurable.comp (continuous_scroogeWeight σ).measurable).mul
      (Finset.measurable_prod _ fun r _ ↦
        (hmeas_sc (I r)).mul (continuous_star.measurable.comp (hmeas_sc (J r))))
  refine (integrable_of_continuous_sphere (continuous_scroogeWeight σ)).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (scroogeWeight_nonneg hσ _)]
  by_cases hφ : scroogeOverlap σ φ.val.ofLp = 0
  · simp [scroogeWeight_def, hφ]
  · have hunit := sum_norm_sq_scroogeState_eq_one hσ hφ
    have hle1 (i : d) : ‖scroogeState σ φ.val.ofLp i‖ ≤ 1 := by
      have hsq : ‖scroogeState σ φ.val.ofLp i‖ ^ 2 ≤ ∑ j : d, ‖scroogeState σ φ.val.ofLp j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ ‖scroogeState σ φ.val.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [hunit] at hsq; nlinarith [norm_nonneg (scroogeState σ φ.val.ofLp i)]
    refine (mul_le_mul_of_nonneg_left ?_ (scroogeWeight_nonneg hσ _)).trans_eq (mul_one _)
    rw [tensorPower_apply, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_).trans_eq
      Finset.prod_const_one
    rw [pureStateProjector_apply, norm_mul, norm_star]
    nlinarith [hle1 (I r), hle1 (J r), norm_nonneg (scroogeState σ φ.val.ofLp (J r))]

/-- For positive semidefinite `σ` on a nonempty space, `(scroogeMoment σ k).trace = σ.trace`. -/
theorem trace_scroogeMoment_eq_trace [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) (k : ℕ) :
    (scroogeMoment σ k).trace = σ.trace := by
  change (∑ I : Fin k → d, scroogeMoment σ k I I) = σ.trace; simp_rw [scroogeMoment_apply]
  rw [← integral_finsetSum Finset.univ fun I _ ↦ integrable_scroogeMoment_entry hσ k I I,
    ← integral_scroogeWeight_eq_trace hσ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_); dsimp only
  rw [← Finset.mul_sum, show (∑ I : Fin k → d,
      (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))) I I) =
      (tensorPower k (pureStateProjector (scroogeState σ φ.val.ofLp))).trace from rfl,
    trace_tensorPower]
  by_cases hφ : scroogeOverlap σ φ.val.ofLp = 0
  · simp [scroogeWeight_def, hφ]
  · rw [trace_pureStateProjector]; simp_rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, sum_norm_sq_scroogeState_eq_one hσ hφ, Complex.ofReal_one, one_pow,
      mul_one]

/-- Every canonical Scrooge `k`-th moment of a density matrix has trace `1`. -/
theorem trace_scroogeMoment {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ) :
    (scroogeMoment σ k).trace = 1 := by
  have : Nonempty d := hσ.nonempty; rw [trace_scroogeMoment_eq_trace hσ.posSemidef k, hσ.trace]

/-- Every canonical Scrooge `k`-th moment of a density matrix has unit trace norm. -/
theorem traceNorm_scroogeMoment {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ) :
    traceNorm (scroogeMoment σ k) = 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_scroogeMoment hσ.posSemidef k),
    trace_scroogeMoment hσ k, Complex.one_re]

/-- Every canonical Scrooge `k`-th moment of a density matrix is a density matrix. -/
theorem isDensityMatrix_scroogeMoment {σ : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (k : ℕ) :
    (scroogeMoment σ k).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_scroogeMoment hσ.posSemidef k,
    trace_scroogeMoment hσ k⟩

/-- At `k = 1`, `scroogeMoment σ 1` coincides with `unnormalizedScroogeMoment σ 1`. -/
theorem scroogeMoment_one [Nonempty d] {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    scroogeMoment σ 1 = unnormalizedScroogeMoment σ 1 := by
  rw [scroogeMoment_eq_integral_scroogeIntegrand hσ 1, unnormalizedScroogeMoment_eq_integral]
  ext I J; simp only [Matrix.of_apply]; congr 1; funext φ
  rw [scroogeIntegrand_apply, Nat.cast_one, sub_self, zpow_zero, mul_one,
    pureStateProjector_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), pureStateProjector_scroogeDistortVec, tensorPower_smul,
    pow_one, Complex.ofReal_natCast, Matrix.smul_apply, smul_eq_mul]

/-- The first moment of `Scrooge(σ)` has average state `σ` (`arXiv:2601.00266v3`, Sec. II.C
l.367 and App. A.5). -/
theorem scroogeMoment_one_submatrix {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) :
    (scroogeMoment σ 1).submatrix
      (Equiv.funUnique (Fin 1) d).symm (Equiv.funUnique (Fin 1) d).symm = σ := by
  rcases isEmpty_or_nonempty d with hd | hd
  · ext i; exact isEmptyElim i
  · have hhaar1 : Matrix.haarStateMoment d 1 = ((Fintype.card d : ℂ)⁻¹) • 1 := by
      ext I J
      rw [Matrix.haarStateMoment_apply, Matrix.symSubspaceDim_one_right, Fintype.sum_unique]
      have hdef : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
      simp [hdef, Equiv.Perm.coe_one, Matrix.smul_apply, Matrix.one_apply]
    rw [scroogeMoment_one hσ, unnormalizedScroogeMoment_eq_mul_haarStateMoment hσ 1, pow_one,
      hhaar1, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
    ext i j; simp [tensorPower_apply]

/-- Helstrom two-outcome POVM distinguishability bound (`arXiv:2601.00266v3`, App. A.6
l.1136–1140):
if `ρE` is an additive Scrooge `k`-design with error `ε` relative to `ρS`, no collective
`k`-copy two-outcome POVM can distinguish `ρE` from `ρS` with success probability exceeding
`(1 + ε) / 2`. -/
theorem helstrom_succ_prob_le {k : ℕ} {M : Bool → Matrix (Fin k → d) (Fin k → d) ℂ}
    (hM : IsPOVM M) {ρE ρS : Matrix (Fin k → d) (Fin k → d) ℂ} {ε : ℝ}
    (hE : ρE.IsHermitian) (hS : ρS.IsHermitian)
    (htrE : ρE.trace.re = 1) (htrS : ρS.trace.re = 1)
    (hdes : IsAdditiveScroogeDesign ρE ρS ε) :
    (1 / 2 : ℝ) * povmOutcomeProb ρE (M true) +
      (1 / 2 : ℝ) * povmOutcomeProb ρS (M false) ≤ (1 + ε) / 2 := by
  have hsumS : povmOutcomeProb ρS (M true) + povmOutcomeProb ρS (M false) = 1 := by
    have h := sum_povmOutcomeProb_of_isPOVM hM ρS
    rwa [Fintype.sum_bool, htrS] at h
  set X := ρE - ρS
  have hX : X.IsHermitian := hE.sub hS
  have hXtr : X.trace.re = 0 := by
    simp only [X, Matrix.trace_sub, Complex.sub_re, htrE, htrS, sub_self]
  let b := hX.eigenvectorBasis
  let w : (Fin k → d) → ℝ := fun i ↦ (⟪b i, (M true).toEuclideanLin (b i)⟫_ℂ).re
  let w' : (Fin k → d) → ℝ := fun i ↦ (⟪b i, (M false).toEuclideanLin (b i)⟫_ℂ).re
  have hpsd_re (P : Matrix (Fin k → d) (Fin k → d) ℂ) (hP : P.PosSemidef) (i : Fin k → d) :
      0 ≤ (⟪b i, P.toEuclideanLin (b i)⟫_ℂ).re := by
    rw [show ⟪b i, P.toEuclideanLin (b i)⟫_ℂ = dotProduct (star (b i).ofLp) (P.mulVec (b i).ofLp)
      by simp [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm]]
    exact (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (b i).ofLp)).1
  have hw0 (i) : 0 ≤ w i := hpsd_re (M true) (hM.posSemidef true) i
  have hw1 (i) : w i ≤ 1 := by
    have hw'0 : 0 ≤ w' i := hpsd_re (M false) (hM.posSemidef false) i
    have hMsum : M true + M false = 1 := by simpa only [Fintype.sum_bool] using hM.sum_eq_one
    have hadd : w i + w' i = 1 := by
      dsimp only [w, w']
      rw [← Complex.add_re, ← inner_add_right, ← LinearMap.add_apply, ← map_add, hMsum,
        show (1 : Matrix (Fin k → d) (Fin k → d) ℂ).toEuclideanLin (b i) = b i by ext j; simp,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    linarith
  have hMX : (M true * X).trace.re = ∑ i : Fin k → d, hX.eigenvalues i * w i := by
    rw [trace_eq_sum_inner_orthonormalBasis (M true * X) b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXbi : X.toEuclideanLin (b i) = (hX.eigenvalues i : ℂ) • b i :=
      WithLp.ofLp_injective 2
        (by simpa [b, Matrix.toLpLin_apply, Complex.real_smul] using hX.mulVec_eigenvectorBasis i)
    rw [Matrix.toLpLin_mul_same 2 (M true) X, LinearMap.comp_apply, hXbi, map_smul,
      inner_smul_right, Complex.re_ofReal_mul]
  have heig_sum : ∑ i : Fin k → d, hX.eigenvalues i = 0 := by
    have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
    rw [hXtr, Complex.re_sum] at h; simpa using h.symm
  have htn_eq : traceNorm X = ∑ i : Fin k → d, |hX.eigenvalues i| := by
    rw [traceNorm_def, Matrix.schattenNorm_eq_re_trace_rpow 1 X,
      CFC.rpow_one _ (CFC.abs_nonneg X), div_one, Real.rpow_one,
      CFC.abs_eq_cfcₙ_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX),
      cfcₙ_eq_cfc, hX.trace_cfc]; simp
  have hpt (i : Fin k → d) :
      hX.eigenvalues i * w i ≤ (|hX.eigenvalues i| + hX.eigenvalues i) / 2 := by
    rcases le_or_gt 0 (hX.eigenvalues i) with hge | hlt
    · rw [abs_of_nonneg hge]; nlinarith [hw1 i]
    · rw [abs_of_neg hlt]; nlinarith [hw0 i]
  have hMX_le : (M true * X).trace.re ≤ ε := by
    calc (M true * X).trace.re
        = ∑ i : Fin k → d, hX.eigenvalues i * w i := hMX
      _ ≤ ∑ i : Fin k → d, (|hX.eigenvalues i| + hX.eigenvalues i) / 2 :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (1 / 2 : ℝ) * (∑ i : Fin k → d, |hX.eigenvalues i| + ∑ i : Fin k → d, hX.eigenvalues i) :=
          by rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
      _ = traceDist ρE ρS := by rw [← htn_eq, heig_sum, add_zero, traceDist_def]
      _ ≤ ε := (isAdditiveScroogeDesign_def ρE ρS ε).mp hdes
  have hprob : (1 / 2 : ℝ) * povmOutcomeProb ρE (M true) +
      (1 / 2 : ℝ) * povmOutcomeProb ρS (M false) = 1 / 2 + (1 / 2 : ℝ) * (M true * X).trace.re := by
    have hdiff : povmOutcomeProb ρE (M true) - povmOutcomeProb ρS (M true) =
        (M true * X).trace.re := by
      simp only [X, povmOutcomeProb_def, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  linarith

end ScroogeNormalizationAndHelstrom

/-! ### 3. Conditional mixed blocks, generalized Scrooge moments, and symmetric projections -/

section GeneralizedScroogeMoment
variable {dA dB : Type*}

/-- If `σ` is Hermitian, every conditional block `condMixedBlock σ z` is Hermitian. -/
theorem isHermitian_condMixedBlock {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsHermitian)
    (z : dB) : (condMixedBlock σ z).IsHermitian := by
  ext iA jA
  simpa only [Matrix.conjTranspose_apply, condMixedBlock_apply] using
    congrFun (congrFun hσ.eq (iA, z)) (jA, z)

/-- If `σ` is positive semidefinite, every conditional block `condMixedBlock σ z` is positive
semidefinite. -/
theorem posSemidef_condMixedBlock [Finite dA] [Finite dB] {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.PosSemidef) (z : dB) : (condMixedBlock σ z).PosSemidef := by
  classical
  let _ := Fintype.ofFinite dA; let _ := Fintype.ofFinite dB
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_condMixedBlock hσ.isHermitian z, fun x ↦ ?_⟩
  let y : dA × dB → ℂ := fun p ↦ if p.2 = z then x p.1 else 0
  have heq : star x ⬝ᵥ (condMixedBlock σ z).mulVec x = star y ⬝ᵥ σ.mulVec y := by
    simp only [y, dotProduct, Matrix.mulVec, condMixedBlock_apply, Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset dA)),
      Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [hz'])
        (fun h ↦ (h (Finset.mem_univ z)).elim)]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun iA _ ↦ congrArg (star (x iA) * ·) ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset dA)),
      Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [hz'])
        (fun h ↦ (h (Finset.mem_univ z)).elim)]; simp
  rw [heq]; exact hσ.dotProduct_mulVec_nonneg y

/-- For positive semidefinite `σ`, every diagonal entry `(σ.partialTraceLeft z z)` is real
nonnegative. -/
theorem partialTraceLeft_diag_nonneg [Fintype dA] [Finite dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (z : dB) :
    0 ≤ (σ.partialTraceLeft z z).re ∧ (σ.partialTraceLeft z z).im = 0 := by
  have h := Complex.nonneg_iff.mp (posSemidef_condMixedBlock hσ z).trace_nonneg
  rw [trace_condMixedBlock] at h; exact ⟨h.1, h.2.symm⟩

/-- For any bipartite density matrix `σ`, `∑ z, (σ.partialTraceLeft z z).re = 1`. -/
theorem sum_partialTraceLeft_re [Fintype dA] [Fintype dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix) :
    ∑ z : dB, (σ.partialTraceLeft z z).re = 1 := by
  have h := congrArg Complex.re (Matrix.trace_partialTraceLeft σ)
  rw [hσ.trace, Complex.one_re] at h
  simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h

/-- If `σ` is positive semidefinite, every `normalizedCondMixedBlock σ z` is positive
semidefinite. -/
theorem posSemidef_normalizedCondMixedBlock [Fintype dA] [Finite dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) (z : dB) :
    (normalizedCondMixedBlock σ z).PosSemidef := by
  have hz := partialTraceLeft_diag_nonneg hσ z
  rw [normalizedCondMixedBlock_def, show σ.partialTraceLeft z z = ((σ.partialTraceLeft z z).re : ℂ)
    from Complex.ext rfl hz.2, ← Complex.ofReal_inv]
  exact (posSemidef_condMixedBlock hσ z).smul (ofReal_nonneg_complex (inv_nonneg.mpr hz.1))

/-- When `0 < (σ.partialTraceLeft z z).re` for positive semidefinite `σ`,
`normalizedCondMixedBlock σ z` is a density matrix on `dA`. -/
theorem isDensityMatrix_normalizedCondMixedBlock [Fintype dA] [Finite dB]
    {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef) {z : dB}
    (hz : 0 < (σ.partialTraceLeft z z).re) :
    (normalizedCondMixedBlock σ z).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_normalizedCondMixedBlock hσ z, ?_⟩
  have hne : σ.partialTraceLeft z z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  rw [normalizedCondMixedBlock_def, Matrix.trace_smul, trace_condMixedBlock, smul_eq_mul,
    inv_mul_cancel₀ hne]

variable [Fintype dA] [DecidableEq dA] [Fintype dB]

/-- Generalized Scrooge `k`-th moment operator on subsystem `A`. -/
def generalizedScroogeMoment (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    Matrix (Fin k → dA) (Fin k → dA) ℂ :=
  ∑ z : dB, (σ.partialTraceLeft z z) • scroogeMoment (normalizedCondMixedBlock σ z) k

/-- Definitional expansion of `generalizedScroogeMoment`. -/
theorem generalizedScroogeMoment_def (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    generalizedScroogeMoment σ k =
      ∑ z : dB, (σ.partialTraceLeft z z) • scroogeMoment (normalizedCondMixedBlock σ z) k := by rfl

/-- Entrywise evaluation of `generalizedScroogeMoment`. -/
@[simp, grind =] theorem generalizedScroogeMoment_apply (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ)
    (I J : Fin k → dA) : generalizedScroogeMoment σ k I J =
      ∑ z : dB, σ.partialTraceLeft z z * scroogeMoment (normalizedCondMixedBlock σ z) k I J := by
  simp [generalizedScroogeMoment_def, Matrix.sum_apply]

/-- For positive semidefinite `σ`, `generalizedScroogeMoment σ k` is positive semidefinite. -/
theorem posSemidef_generalizedScroogeMoment {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) : (generalizedScroogeMoment σ k).PosSemidef := by
  rw [generalizedScroogeMoment_def]; refine Matrix.posSemidef_sum Finset.univ fun z _ ↦ ?_
  have hz := partialTraceLeft_diag_nonneg hσ z
  exact (posSemidef_scroogeMoment (posSemidef_normalizedCondMixedBlock hσ z) k).smul
    (Complex.nonneg_iff.mpr ⟨hz.1, hz.2.symm⟩)

/-- For positive semidefinite `σ`, `generalizedScroogeMoment σ k` is Hermitian. -/
theorem isHermitian_generalizedScroogeMoment {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.PosSemidef)
    (k : ℕ) : (generalizedScroogeMoment σ k).IsHermitian :=
  (posSemidef_generalizedScroogeMoment hσ k).isHermitian

/-- Left multiplication by `Matrix.symSubspaceProj dA k` fixes `generalizedScroogeMoment σ k`. -/
theorem symSubspaceProj_mul_generalizedScroogeMoment (σ : Matrix (dA × dB) (dA × dB) ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * generalizedScroogeMoment σ k = generalizedScroogeMoment σ k := by
  rw [generalizedScroogeMoment_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_smul, symSubspaceProj_mul_scroogeMoment]

/-- For any bipartite density matrix `σ`, `generalizedScroogeMoment σ k` has unit trace. -/
theorem trace_generalizedScroogeMoment {σ : Matrix (dA × dB) (dA × dB) ℂ} (hσ : σ.IsDensityMatrix)
    (k : ℕ) : (generalizedScroogeMoment σ k).trace = 1 := by
  rw [generalizedScroogeMoment_def, Matrix.trace_sum]
  have hterm (z : dB) :
      ((σ.partialTraceLeft z z) • scroogeMoment (normalizedCondMixedBlock σ z) k).trace =
        σ.partialTraceLeft z z := by
    rcases eq_or_ne (σ.partialTraceLeft z z) 0 with hz0 | hzne
    · rw [hz0, zero_smul, Matrix.trace_zero]
    · have hz := partialTraceLeft_diag_nonneg hσ.posSemidef z
      have hpos : 0 < (σ.partialTraceLeft z z).re :=
        lt_of_le_of_ne hz.1 fun hre ↦ hzne (Complex.ext hre.symm hz.2)
      rw [Matrix.trace_smul,
        trace_scroogeMoment (isDensityMatrix_normalizedCondMixedBlock hσ.posSemidef hpos) k,
        smul_eq_mul, mul_one]
  simp_rw [hterm]; change σ.partialTraceLeft.trace = 1
  rw [Matrix.trace_partialTraceLeft, hσ.trace]

/-- For any bipartite density matrix `σ`, `generalizedScroogeMoment σ k` is a density matrix. -/
theorem isDensityMatrix_generalizedScroogeMoment {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) (k : ℕ) : (generalizedScroogeMoment σ k).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_generalizedScroogeMoment hσ.posSemidef k, trace_generalizedScroogeMoment hσ k⟩

/-- For any bipartite density matrix `σ`, `traceNorm (generalizedScroogeMoment σ k) = 1`. -/
theorem traceNorm_generalizedScroogeMoment {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) (k : ℕ) : traceNorm (generalizedScroogeMoment σ k) = 1 := by
  rw [traceNorm_of_posSemidef (posSemidef_generalizedScroogeMoment hσ.posSemidef k),
    trace_generalizedScroogeMoment hσ k, Complex.one_re]

/-- Trace-norm bound `traceNorm (generalizedScroogeMoment σ k) ≤ 1` (`arXiv:2601.00266v3`, App. D
l.1815). -/
theorem traceNorm_generalizedScroogeMoment_le_one {σ : Matrix (dA × dB) (dA × dB) ℂ}
    (hσ : σ.IsDensityMatrix) (k : ℕ) : traceNorm (generalizedScroogeMoment σ k) ≤ 1 :=
  (traceNorm_generalizedScroogeMoment hσ k).le

/-- Left multiplication by `Matrix.symSubspaceProj dA k` fixes `unnormalizedProjectedMoment`. -/
theorem symSubspaceProj_mul_unnormalizedProjectedMoment (q : dB → ℝ) (ψ : dA × dB → ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * unnormalizedProjectedMoment q ψ k =
      unnormalizedProjectedMoment q ψ k := by
  rw [unnormalizedProjectedMoment_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun zB _ ↦ by
    rw [Matrix.mul_smul, condBlockProjector_def, symSubspaceProj_mul_tensorPower_pureState]

/-- Left multiplication by `Matrix.symSubspaceProj dA k` fixes `projectedMoment`. -/
theorem symSubspaceProj_mul_projectedMoment (ψ : dA × dB → ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * projectedMoment ψ k = projectedMoment ψ k := by
  rw [← unnormalizedProjectedMoment_projOutcomeProb]
  exact symSubspaceProj_mul_unnormalizedProjectedMoment (projOutcomeProb ψ) ψ k

/-- Left multiplication by `Matrix.symSubspaceProj dA k` fixes `unnormalizedScroogeMoment`. -/
theorem symSubspaceProj_mul_unnormalizedScroogeMoment (σA : Matrix dA dA ℂ) (k : ℕ) :
    Matrix.symSubspaceProj dA k * unnormalizedScroogeMoment σA k =
      unnormalizedScroogeMoment σA k := by
  rw [unnormalizedScroogeMoment_def, Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tensorPower_def,
    Matrix.commute_symSubspaceProj_piKronecker, Matrix.mul_assoc (Matrix.piKronecker _),
    Matrix.haarStateMoment_def, Matrix.mul_smul, Matrix.symSubspaceProj_mul_self]

end GeneralizedScroogeMoment

end Papers.arxiv_2601_00266
