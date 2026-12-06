module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2609_16100.Parameters
public import Papers.arxiv_2609_16100.TiltedDensity

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2609_16100.Curvature
import Papers.arxiv_2609_16100.RegularizedPoincare
import Papers.arxiv_2609_16100.ResolventIdentity
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Second and Fourth Moment Bounds via Matrix Brascamp--Lieb

Second and fourth moment bounds for the tilted matrix Gaussian measure from Section 2.3 of
Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*
(`arXiv:2609.16100`), proved without extra hypothesis parameters via
`regularized_poincare_tiltedMeasure` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.16100».second_moment_opNorm_bound`: $\|S_t\| \le 1 + 8 \eta t^2$.
- `Papers.«arxiv-2609.16100».second_moment_le_smul_one`: $S_t - I \preceq 8 \eta t^2 I$.
- `Papers.«arxiv-2609.16100».second_moment_trace_bound`:
  $\mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^2]) \le 8 \eta t^2 d$.
- `Papers.«arxiv-2609.16100».fourth_moment_trace_bound`:
  $\mathrm{Tr}(\mathbb{E}_{\mu_t}[X_t^4 R_t]) \le 128 \eta^2 t^4 d$.
- `Papers.«arxiv-2609.16100».moment_bounds`: combined second and fourth moment bounds.

## Source correspondence

- Nikhil Bansal and Yunbum Kook (`arXiv:2609.16100`), Section 2.3, Lemma `\label{lem:moments}`,
  eqs. `\eqref{eq:general-lambda}` and `\eqref{eq:general-quartic}`. Formalization notes: None.
-/

public section
noncomputable section
open Filter MeasureTheory Real Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace
namespace Papers.arxiv_2609_16100

/-! ### 1. Elementary Matrix, Trace, and Continuous Linear Map Helpers -/

private lemma isHermitian_smul_rescaled (r : ℝ) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) : (t • rescaledMatrix r A g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (isHermitian_rescaledMatrix (r := r) hA g).eq]

private lemma norm_mul_le_one {R : Type*} [NormedRing R] {a b : R} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le a b).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma norm_mul₃_le {R : Type*} [NormedRing R] (a b c : R) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private def rescaledCLM (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((t / r) • A k)

private lemma rescaledCLM_eq (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) : t • rescaledMatrix r A g = rescaledCLM r A t g := by
  rw [rescaledMatrix_def, smul_smul, mul_one_div, Finset.smul_sum, rescaledCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

private lemma rescaledCLM_single (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (k : Fin n) : rescaledCLM r A t (EuclideanSpace.single k 1) = (t / r) • A k := by
  simp [rescaledCLM, ContinuousLinearMap.smulRight_apply]

private def mulVecCLM {d : ℕ} (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
  let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := (· *ᵥ z), map_add' := fun M N ↦ Matrix.add_mulVec M N z,
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M z }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp] private lemma mulVecCLM_apply {d : ℕ} (z : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    mulVecCLM z M = M *ᵥ z := rfl

private def matrixQuadCLM {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  let lm : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x),
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add],
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp] private lemma matrixQuadCLM_apply {d : ℕ} (x : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : matrixQuadCLM x M = x ⬝ᵥ (M *ᵥ x) := rfl

private lemma continuous_matrixEntry {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma dot_herm_mulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : Fin d → ℝ) : u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  simpa [dotProduct_comm] using hM.star_dotProduct_mulVec_comm u v

private lemma mulVec_dot_mulVec {d : ℕ} {A B R : Matrix (Fin d) (Fin d) ℝ} (z : Fin d → ℝ)
    (ht : (A * B)ᵀ = B * A) :
    ((A * B) *ᵥ z) ⬝ᵥ (R *ᵥ ((A * B) *ᵥ z)) = z ⬝ᵥ ((B * A * R * A * B) *ᵥ z) := by
  nth_rw 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, ht, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2; simp only [Matrix.mul_assoc]

private lemma add_dot_mulVec_add_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (u v : Fin d → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (M *ᵥ u)) + 2 * (v ⬝ᵥ (M *ᵥ v)) := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (M *ᵥ (u - v)) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (u - v)
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct] at hnn ⊢; linarith

private lemma sum_orthonormalBasis_dot_mulVec {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (M : Matrix (Fin d) (Fin d) ℝ) :
    (∑ a : Fin d, (b a).ofLp ⬝ᵥ (M *ᵥ (b a).ofLp)) = M.trace := by
  have hdot : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪v, M.toEuclideanLin v⟫ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  simp_rw [← hdot, ← LinearMap.trace_eq_sum_inner M.toEuclideanLin b,
    LinearMap.trace_eq_sum_inner M.toEuclideanLin (EuclideanSpace.basisFun (Fin d) ℝ), hdot]
  simp [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec]

private lemma trace_le_of_le {d : ℕ} {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h : M₁ ≤ M₂) :
    M₁.trace ≤ M₂.trace := by
  have hnn := (Matrix.le_iff.mp h).trace_nonneg; rw [Matrix.trace_sub] at hnn; linarith

private lemma orthonormalBasis_ofLp_dot_self {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (a : Fin d) :
    (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by
  have hsq := EuclideanSpace.real_norm_sq_eq (b a)
  rw [b.orthonormal.1 a, one_pow] at hsq; simpa [dotProduct, sq] using hsq.symm

private lemma abs_entry_le_one_of_dot_self_eq_one {d : ℕ} {z : Fin d → ℝ}
    (hz : z ⬝ᵥ z = 1) (i : Fin d) : |z i| ≤ 1 := by
  have hsq : z i ^ 2 ≤ 1 := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j))
    (Finset.mem_univ i)).trans_eq (by simpa [dotProduct, sq] using hz)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_dotProduct_le {d : ℕ} {u v : Fin d → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hu : ∀ k : Fin d, |u k| ≤ C₁) (hv : ∀ k : Fin d, |v k| ≤ C₂) :
    |u ⬝ᵥ v| ≤ (d : ℝ) * C₁ * C₂ :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ C₁ * C₂) fun k _ ↦
    (abs_mul _ _).trans_le (mul_le_mul (hu k) (hv k) (abs_nonneg _) hC₁)).trans_eq
    (by simp [nsmul_eq_mul]; ring))

private lemma abs_mulVec_le_of_opNorm_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {c C : ℝ}
    (hc : 0 ≤ c) (hM : ‖M‖ ≤ c) {z : Fin d → ℝ} (hz : ∀ k : Fin d, |z k| ≤ C)
    (j : Fin d) : |(M *ᵥ z) j| ≤ (d : ℝ) * c * C :=
  abs_dotProduct_le hc (fun k ↦ by
    simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm M j k).trans hM) hz

private lemma mean_quad_eq_of_eigenvector {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {lam : ℝ} (hlam : lam ≠ 0) {z : Fin d → ℝ}
    (hz_dot : z ⬝ᵥ z = 1) (hSz : S *ᵥ z = lam • z) {w : Fin d → ℝ} (hw : w = (S - 1) *ᵥ z) :
    (S⁻¹ *ᵥ w) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ w)) = (lam - 1) ^ 2 / lam := by
  have hSinv_z : S⁻¹ *ᵥ z = lam⁻¹ • z := by
    rw [← Matrix.one_mulVec (lam⁻¹ • z),
      ← Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hSz, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hmean : S⁻¹ *ᵥ w = (1 - lam⁻¹) • z := by
    rw [hw, Matrix.sub_mulVec, Matrix.one_mulVec, hSz, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hSinv_z, smul_smul, mul_inv_cancel₀ hlam, one_smul, sub_smul, one_smul]
  rw [hmean, Matrix.mulVec_smul, hSz]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hz_dot, mul_one]; field_simp [hlam]

/-! ### 2. Integrability and Matrix Brascamp--Lieb Application Helpers -/

private lemma integrable_tiltedMeasure_of_dom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → E} (hcont : ContinuousOn F (barrierDomain r A t))
    {G : EuclideanSpace ℝ (Fin n) → ℝ} (hG : Integrable G (tiltedMeasure b α r A hA t))
    (hbd : ∀ g ∈ barrierDomain r A t, ‖F g‖ ≤ G g) :
    Integrable F (tiltedMeasure b α r A hA t) := by
  rw [integrable_tiltedMeasure_iff_integrableOn hα A hA t] at hG ⊢
  refine hG.norm.mono' ((((contDiffOn_tiltedDensity b α r A hA t).continuousOn).smul
    hcont).aestronglyMeasurable (μ := volume) (isOpen_barrierDomain r A t).measurableSet)
    (ae_restrict_of_forall_mem (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ ?_)
  have hρ := (tiltedDensity_pos (b := b) (r := r) hα A hA t g).le
  simpa only [norm_smul, Real.norm_of_nonneg hρ, Real.norm_of_nonneg
    ((norm_nonneg _).trans (hbd g hg))] using mul_le_mul_of_nonneg_left (hbd g hg) hρ

private lemma integrable_barrierResolvent {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Integrable (barrierResolvent r A t) (tiltedMeasure b α r A hA t) :=
  (integrable_tiltedMeasure_iff_integrableOn hα A hA t _).mpr
    (integrableOn_tiltedDensity_smul_barrierResolvent (r := r) hb hbα hα A hA t)

private lemma integrable_tiltedMeasure_of_le_resolvent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F : EuclideanSpace ℝ (Fin n) → E} (hcont : ContinuousOn F (barrierDomain r A t))
    (C : ℝ) (hbd : ∀ g ∈ barrierDomain r A t, ‖F g‖ ≤ C * ‖barrierResolvent r A t g‖) :
    Integrable F (tiltedMeasure b α r A hA t) :=
  integrable_tiltedMeasure_of_dom hα A hA t hcont
    ((integrable_barrierResolvent (r := r) hb hbα hα A hA t).norm.const_mul C) hbd

private lemma integrable_tiltedMeasure_quad_mulVec {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hM_cont : ContinuousOn M (barrierDomain r A t))
    {C : ℝ} (hC₀ : 0 ≤ C) (hMC : ∀ g ∈ barrierDomain r A t, ‖M g‖ ≤ C)
    {z : Fin d → ℝ} (hz : ∀ k : Fin d, |z k| ≤ 1) :
    Integrable (fun g ↦ (M g *ᵥ z) ⬝ᵥ (barrierResolvent r A t g *ᵥ (M g *ᵥ z)))
      (tiltedMeasure b α r A hA t) := by
  have hcont : ContinuousOn (fun g ↦ (M g *ᵥ z) ⬝ᵥ (barrierResolvent r A t g *ᵥ (M g *ᵥ z)))
      (barrierDomain r A t) := by
    simp only [dotProduct, Matrix.mulVec]
    have hMe : ∀ i j : Fin d, ContinuousOn (fun g ↦ M g i j) (barrierDomain r A t) :=
      fun i j ↦ (continuous_matrixEntry i j).comp_continuousOn hM_cont
    have hRe : ∀ i j : Fin d, ContinuousOn (fun g ↦ barrierResolvent r A t g i j)
        (barrierDomain r A t) := fun i j ↦ (continuous_matrixEntry i j).comp_continuousOn
      (contDiffOn_barrierResolvent (r := r) hA t).continuousOn
    fun_prop
  refine integrable_tiltedMeasure_of_le_resolvent hb hbα hα A hA t hcont ((d : ℝ) ^ 4 * C ^ 2)
    fun g hg ↦ ?_
  have hv := abs_mulVec_le_of_opNorm_le hC₀ (hMC g hg) hz; simp only [mul_one] at hv
  rw [Real.norm_eq_abs]
  exact (abs_dotProduct_le (mul_nonneg (Nat.cast_nonneg d) hC₀) hv
    (abs_mulVec_le_of_opNorm_le (norm_nonneg _) le_rfl hv)).trans_eq (by ring)

private lemma integral_tiltedMeasure_congr_barrierDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → E} (h : ∀ g ∈ barrierDomain r A t, F₁ g = F₂ g) :
    ∫ g, F₁ g ∂(tiltedMeasure b α r A hA t) = ∫ g, F₂ g ∂(tiltedMeasure b α r A hA t) := by
  rw [integral_tiltedMeasure_eq_setIntegral hα A hA t F₁,
    integral_tiltedMeasure_eq_setIntegral hα A hA t F₂]
  exact setIntegral_congr_fun (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ by rw [h g hg]

private lemma poincare_tiltedMeasure {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    {Cf : ℝ} (hCf : 0 ≤ Cf) (hf_bd : ∀ g, ‖f g‖ ≤ Cf * (1 + ‖g‖ ^ 2))
    {Cg : ℝ}
    (hgrad_bd : ∀ g i, ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ≤ Cg * (1 + ‖g‖)) :
    let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
    let S := resolventExpectation b α r A hA_herm s
    let μ := tiltedMeasure b α r A hA_herm s; let R := barrierResolvent r A s
    let mean := S⁻¹ *ᵥ ∫ g, R g *ᵥ f g ∂μ
    (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) - mean ⬝ᵥ (S *ᵥ mean) ≤ 2 * ∫ g, ∑ i : Fin n,
      fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
        (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) ∂μ := by
  exact regularized_poincare_tiltedMeasure hn hnd hL hA_herm hA_norm hs₀ hs₁ hf_diff hCf hf_bd
    hgrad_bd

/-! ### 3. Second Moment Bounds -/

private lemma opNorm_resolventExpectation_quadratic_le
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let S := resolventExpectation (bParam L d n) (alphaParam L d n)
      (partialRadius L d n) A hA_herm s
    ‖S‖ - 1 ≤ 2 * etaParam L d n * s ^ 2 * ‖S‖ ^ 2 := by
  set r := partialRadius L d n; set b := bParam L d n; set α := alphaParam L d n
  set η := etaParam L d n; set S := resolventExpectation b α r A hA_herm s
  set μ := tiltedMeasure b α r A hA_herm s; set R := barrierResolvent r A s
  have hb := (bParam_pos hn hnd hL).le; have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_tiltedMeasure hb hbα hα A hA_herm s
  set hS := isHermitian_resolventExpectation (r := r) hb hbα hα A hA_herm s
  obtain ⟨a, ha⟩ := exists_unit_eigenvector_opNorm_resolventExpectation
    (r := r) hb hbα hα (le_trans hn hnd) A hA_herm s
  set lam : ℝ := ‖S‖; set z : Fin d → ℝ := (hS.eigenvectorBasis a).ofLp
  have hlam_pos : 0 < lam := zero_lt_one.trans_le
    (ha ▸ one_le_eigenvalues_resolventExpectation (r := r) hb hbα hα A hA_herm s a)
  have hz_dot : z ⬝ᵥ z = 1 := orthonormalBasis_ofLp_dot_self hS.eigenvectorBasis a
  have hSz : S *ᵥ z = lam • z := by simpa [S, z, ha] using hS.mulVec_eigenvectorBasis a
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin d → ℝ) := (mulVecCLM z).comp (rescaledCLM r A s)
  let f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun g ↦ (s • rescaledMatrix r A g) *ᵥ z
  have hf_eq : f = ⇑φ := funext fun g ↦ by simp [φ, f, rescaledCLM_eq]
  have hf_diff : ContDiff ℝ 1 f := hf_eq ▸ φ.contDiff
  have hf_bd : ∀ g, ‖f g‖ ≤ ‖φ‖ * (1 + ‖g‖ ^ 2) := fun g ↦ by
    rw [hf_eq]
    exact (φ.le_opNorm g).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (1 - ‖g‖), norm_nonneg g]) (norm_nonneg φ))
  have hf_deriv : ∀ g (i : Fin n),
      fderiv ℝ f g (EuclideanSpace.single i 1) = ((s / r) • A i) *ᵥ z := fun g i ↦ by
    rw [hf_eq, φ.fderiv]; simp [φ, rescaledCLM_single, Matrix.smul_mulVec]
  have hgrad_bd : ∀ g i, ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ≤ ‖φ‖ * (1 + ‖g‖) :=
    fun g i ↦ by
      rw [hf_eq, φ.fderiv]
      refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ))
      calc ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
            rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
        _ ≤ 1 + ‖g‖ := le_add_of_nonneg_right (norm_nonneg g)
  have hX_cont : Continuous (fun g ↦ s • rescaledMatrix r A g) :=
    continuous_subtype_val.comp ((rescaledSelfAdjointCLM r A hA_herm).continuous.const_smul s)
  have hpoinc := poincare_tiltedMeasure hn hnd hL hA_herm hA_norm hs₀ hs₁
    hf_diff (norm_nonneg φ) hf_bd hgrad_bd; dsimp only at hpoinc
  have hIntR := integrable_barrierResolvent (r := r) hb hbα hα A hA_herm s
  have hIntXRX : Integrable (fun g ↦ (s • rescaledMatrix r A g) * R g *
      (s • rescaledMatrix r A g)) μ := integrable_tiltedMeasure_of_le_resolvent hb hbα hα A
    hA_herm s ((hX_cont.continuousOn.mul (contDiffOn_barrierResolvent (r := r)
      hA_herm s).continuousOn).mul hX_cont.continuousOn) 1 fun g hg ↦ (norm_mul₃_le _ _ _).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right (mem_barrierDomain_iff.mp hg).le (norm_nonneg _))
      (mem_barrierDomain_iff.mp hg).le (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm1 : (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) = lam - 1 := by
    have hpt : ∀ g, f g ⬝ᵥ (R g *ᵥ f g) =
        matrixQuadCLM z ((s • rescaledMatrix r A g) * R g * (s • rescaledMatrix r A g)) :=
      fun g ↦ by
        rw [matrixQuadCLM_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (dot_herm_mulVec (isHermitian_smul_rescaled r hA_herm s g) z _).symm
    simp_rw [hpt]; rw [(matrixQuadCLM z).integral_comp_comm hIntXRX, matrixQuadCLM_apply,
      integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA_herm s, Matrix.sub_mulVec,
      Matrix.one_mulVec, hSz, dotProduct_sub, dotProduct_smul, smul_eq_mul, hz_dot, mul_one]
  have hmean_int : (∫ g, R g *ᵥ f g ∂μ) = (S - 1) *ᵥ z := by
    have hcongr : (∫ g, R g *ᵥ f g ∂μ) = ∫ g, mulVecCLM z (R g - 1) ∂μ :=
      integral_tiltedMeasure_congr_barrierDomain hα A hA_herm s fun g hg ↦ by
        dsimp only [f]; rw [Matrix.mulVec_mulVec, barrierResolvent_mul_rescaled hA_herm hg]; rfl
    have hIntR1 : Integrable (fun g ↦ R g - 1) μ := hIntR.sub (integrable_const 1)
    rw [hcongr, (mulVecCLM z).integral_comp_comm hIntR1, mulVecCLM_apply,
      integral_sub hIntR (integrable_const 1), integral_const, probReal_univ, one_smul,
      ← resolventExpectation_def]
  have hterm2 := mean_quad_eq_of_eigenvector
    (posDef_resolventExpectation (r := r) hb hbα hα A hA_herm s) hlam_pos.ne' hz_dot hSz hmean_int
  let gradCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (s / r) ^ 2 • ∑ i : Fin n, matrixQuadCLM (A i *ᵥ z)
  have hterm3 : (∫ g, ∑ i : Fin n, fderiv ℝ f g (EuclideanSpace.single i 1) ⬝ᵥ
      (R g *ᵥ fderiv ℝ f g (EuclideanSpace.single i 1)) ∂μ) ≤ η * s ^ 2 * lam := by
    rw [show (∫ g, _ ∂μ) = ∫ g, gradCLM (R g) ∂μ from congr_arg _ (funext fun g ↦ by
      simp only [hf_deriv, gradCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        matrixQuadCLM_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]; ring), gradCLM.integral_comp_comm hIntR]
    simp only [gradCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply, matrixQuadCLM_apply,
      smul_eq_mul, ← resolventExpectation_def]
    have hS_le := resolventExpectation_le_opNorm_smul_one (r := r) hb hbα hα A hA_herm s
    have hterm_i : ∀ i : Fin n, (A i *ᵥ z) ⬝ᵥ (S *ᵥ (A i *ᵥ z)) ≤ lam := fun i ↦ by
      have h1 := (Matrix.le_iff.mp hS_le).dotProduct_mulVec_nonneg (A i *ᵥ z)
      have h2 := (Matrix.le_iff.mp (posSemidef_one_sub_sq_of_norm_le_one
        (hA_herm i) (hA_norm i))).dotProduct_mulVec_nonneg z
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1 h2
      rw [hz_dot, ← Matrix.mulVec_mulVec, dot_herm_mulVec (hA_herm i) z (A i *ᵥ z)] at h2
      nlinarith [mul_le_mul_of_nonneg_left (show (A i *ᵥ z) ⬝ᵥ (A i *ᵥ z) ≤ 1 by linarith)
        hlam_pos.le]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i)
      (sq_nonneg _)).trans_eq (by simp [nsmul_eq_mul, η, etaParam_def, r]; ring)
  rw [hterm1, hterm2] at hpoinc
  have hmul := mul_le_mul_of_nonneg_right
    (hpoinc.trans (mul_le_mul_of_nonneg_left hterm3 (by norm_num))) hlam_pos.le
  rw [show (lam - 1 - (lam - 1) ^ 2 / lam) * lam = lam - 1 by
    field_simp [hlam_pos.ne']; ring] at hmul; nlinarith

private lemma opNorm_resolventExpectation_lt_two
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖resolventExpectation (bParam L d n) (alphaParam L d n)
      (partialRadius L d n) A hA_herm t‖ < 2 := by
  set r := partialRadius L d n; set b := bParam L d n; set α := alphaParam L d n
  set η := etaParam L d n
  have hb := (bParam_pos hn hnd hL).le; have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  have hα₂ : 2 < α := by linarith [alphaParam_gt hn hnd hL]
  let φ : ℝ → ℝ := fun s ↦ ‖resolventExpectation b α r A hA_herm s‖
  have hφ0 : φ 0 = 1 := by
    have : Nonempty (Fin d) := ⟨⟨0, le_trans hn hnd⟩⟩
    dsimp only [φ]; rw [resolventExpectation_zero hb hbα hα A hA_herm, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]; simp [pi_norm_const]
  by_contra hge; rw [not_lt] at hge
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht₀
    (continuous_resolventExpectation hb hbα hα₂ A hA_herm).norm.continuousOn
    (⟨by linarith [hφ0], hge⟩ : (2 : ℝ) ∈ Set.Icc (φ 0) (φ t))
  have hquad :=
    opNorm_resolventExpectation_quadratic_le hn hnd hL hA_herm hA_norm hs.1 (hs.2.trans ht₁)
  change φ s - 1 ≤ 2 * η * s ^ 2 * (φ s) ^ 2 at hquad
  change φ s = 2 at hs_eq; rw [hs_eq] at hquad
  have hη_pos := etaParam_pos hn hnd hL; have hη_le := etaParam_le hn hnd hL
  nlinarith [show s ^ 2 ≤ 1 by nlinarith [hs.1, hs.2.trans ht₁]]

/-- Operator-norm bound `‖S_t‖ ≤ 1 + 8 * η * t ^ 2` for `t ∈ [0, 1]`, proved without extra
hypothesis parameters via `regularized_poincare_tiltedMeasure` under standard Lean axioms. -/
theorem second_moment_opNorm_bound
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖resolventExpectation (bParam L d n) (alphaParam L d n)
      (partialRadius L d n) A hA_herm t‖ ≤ 1 + 8 * etaParam L d n * t ^ 2 := by
  set S :=
    resolventExpectation (bParam L d n) (alphaParam L d n) (partialRadius L d n) A hA_herm t
  have hquad := opNorm_resolventExpectation_quadratic_le hn hnd hL hA_herm hA_norm ht₀ ht₁
  have hlt := opNorm_resolventExpectation_lt_two hn hnd hL hA_herm hA_norm ht₀ ht₁
  have hη_pos := etaParam_pos hn hnd hL
  nlinarith [show ‖S‖ ^ 2 ≤ 4 by nlinarith [norm_nonneg S],
    show 0 ≤ 2 * etaParam L d n * t ^ 2 by positivity]

/-- Loewner upper bound `S_t - 1 ≤ (8 * η * t ^ 2) • 1` for `t ∈ [0, 1]`, proved without extra
hypothesis parameters via `regularized_poincare_tiltedMeasure` under standard Lean axioms. -/
theorem second_moment_le_smul_one
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    resolventExpectation (bParam L d n) (alphaParam L d n)
      (partialRadius L d n) A hA_herm t - 1 ≤
      (8 * etaParam L d n * t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set S :=
    resolventExpectation (bParam L d n) (alphaParam L d n) (partialRadius L d n) A hA_herm t
  have hS_le := resolventExpectation_le_opNorm_smul_one (r := partialRadius L d n)
    (bParam_pos hn hnd hL).le (bParam_le_alphaParam hn hnd hL)
    (by linarith [alphaParam_gt hn hnd hL]) A hA_herm t
  have hnorm_le := second_moment_opNorm_bound hn hnd hL hA_herm hA_norm ht₀ ht₁
  rw [Matrix.le_iff, show (8 * etaParam L d n * t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (S - 1) = ((1 + 8 * etaParam L d n * t ^ 2 - ‖S‖) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (‖S‖ • (1 : Matrix (Fin d) (Fin d) ℝ) - S) by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; ring]
  exact (Matrix.PosSemidef.one.smul (by linarith)).add (Matrix.le_iff.mp hS_le)

/-- Second-moment trace bound `(∫ (t X)^2 ∂μ_t).trace ≤ 8 * η * t ^ 2 * d` for `t ∈ [0, 1]`,
proved without extra hypothesis parameters via `regularized_poincare_tiltedMeasure` under
standard Lean axioms. -/
theorem second_moment_trace_bound
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫ g, (t • rescaledMatrix (partialRadius L d n) A g) ^ 2
        ∂(tiltedMeasure (bParam L d n) (alphaParam L d n)
          (partialRadius L d n) A hA_herm t)).trace ≤
      8 * etaParam L d n * t ^ 2 * (d : ℝ) := by
  have hb := (bParam_pos hn hnd hL).le; have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < alphaParam L d n := by linarith [alphaParam_gt hn hnd hL]
  simpa [Matrix.trace_smul, smul_eq_mul] using trace_le_of_le
    (((integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled (r := partialRadius L d n)
      hb hbα hα A hA_herm t).trans_eq
      (integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA_herm t)).trans
      (second_moment_le_smul_one hn hnd hL hA_herm hA_norm ht₀ ht₁))

/-! ### 4. Fourth Moment Bound and Combined Moment Lemma -/

private lemma integrable_sum_trace_sandwich {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    {P Q : Fin n → EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    (hPc : ∀ i, ContinuousOn (P i) (barrierDomain r A t))
    (hQc : ∀ i, ContinuousOn (Q i) (barrierDomain r A t))
    (hP1 : ∀ i g, g ∈ barrierDomain r A t → ‖P i g‖ ≤ 1)
    (hQ1 : ∀ i g, g ∈ barrierDomain r A t → ‖Q i g‖ ≤ 1) :
    Integrable (fun g ↦ ∑ i : Fin n, (P i g * barrierResolvent r A t g * Q i g).trace)
      (tiltedMeasure b α r A hA t) :=
  let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := Matrix.trace, map_add' := Matrix.trace_add, map_smul' := Matrix.trace_smul,
      cont := continuous_id.matrix_trace }
  integrable_finsetSum Finset.univ fun i _ ↦ trCLM.integrable_comp
    (integrable_tiltedMeasure_of_le_resolvent hb hbα hα A hA t
      (((hPc i).mul (contDiffOn_barrierResolvent (r := r) hA t).continuousOn).mul (hQc i))
      1 fun g hg ↦ (norm_mul₃_le _ _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_right
        (hP1 i g hg) (norm_nonneg _)) (hQ1 i g hg) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)))

private lemma sum_eigenvalue_sq_sub_div_le
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let r := partialRadius L d n; let b := bParam L d n
    let α := alphaParam L d n; let η := etaParam L d n
    let S := resolventExpectation b α r A hA_herm t
    let hS := isHermitian_resolventExpectation (r := r) (bParam_pos hn hnd hL).le
      (bParam_le_alphaParam hn hnd hL) (by linarith [alphaParam_gt hn hnd hL]) A hA_herm t
    (∑ a : Fin d, (hS.eigenvalues a - 1) ^ 2 / hS.eigenvalues a) ≤
      4 * η * t ^ 2 * (S - 1).trace := by
  intro r b α η S hS
  have hb := (bParam_pos hn hnd hL).le; have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  have hS_quad := opNorm_resolventExpectation_quadratic_le hn hnd hL hA_herm hA_norm ht₀ ht₁
  have hlt := opNorm_resolventExpectation_lt_two hn hnd hL hA_herm hA_norm ht₀ ht₁
  obtain ⟨a₀, ha₀⟩ := exists_unit_eigenvector_opNorm_resolventExpectation
    (r := r) hb hbα hα (le_trans hn hnd) A hA_herm t
  have hS_pos : 0 < ‖S‖ := zero_lt_one.trans_le
    (ha₀ ▸ one_le_eigenvalues_resolventExpectation (r := r) hb hbα hα A hA_herm t a₀)
  have hη_pos := etaParam_pos hn hnd hL
  have hratio_S : (‖S‖ - 1) / ‖S‖ ≤ 4 * η * t ^ 2 := (div_le_iff₀ hS_pos).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (show ‖S‖ ^ 2 ≤ 2 * ‖S‖ by nlinarith [hS_pos.le])
      (show 0 ≤ 2 * η * t ^ 2 by positivity)])
  have hterm : ∀ a : Fin d,
      (hS.eigenvalues a - 1) ^ 2 / hS.eigenvalues a ≤ 4 * η * t ^ 2 * (hS.eigenvalues a - 1) :=
    fun a ↦ by
      have ha1 := one_le_eigenvalues_resolventExpectation (r := r) hb hbα hα A hA_herm t a
      have ha_pos : 0 < hS.eigenvalues a := zero_lt_one.trans_le ha1
      have hratio : (hS.eigenvalues a - 1) / hS.eigenvalues a ≤ 4 * η * t ^ 2 := by
        rw [sub_div, div_self ha_pos.ne', one_div]
        rw [sub_div, div_self hS_pos.ne', one_div] at hratio_S
        linarith [inv_anti₀ ha_pos (abs_le.mp (abs_eigenvalue_le_l2_opNorm hS a)).2]
      rw [show (hS.eigenvalues a - 1) ^ 2 / hS.eigenvalues a =
        ((hS.eigenvalues a - 1) / hS.eigenvalues a) * (hS.eigenvalues a - 1) by ring]
      exact mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr ha1)
  refine (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← show S.trace = ∑ a : Fin d, hS.eigenvalues a by simpa using hS.trace_eq_sum_eigenvalues,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]

/-- Fourth-moment trace bound `(∫ (t X)^4 R_t ∂μ_t).trace ≤ 128 * η ^ 2 * t ^ 4 * d` for
`t ∈ [0, 1]`, proved without extra hypothesis parameters via `regularized_poincare_tiltedMeasure`
under standard Lean axioms. -/
theorem fourth_moment_trace_bound
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫ g, (t • rescaledMatrix (partialRadius L d n) A g) ^ 4 *
        barrierResolvent (partialRadius L d n) A t g
        ∂(tiltedMeasure (bParam L d n) (alphaParam L d n)
          (partialRadius L d n) A hA_herm t)).trace ≤
      128 * (etaParam L d n) ^ 2 * t ^ 4 * (d : ℝ) := by
  set r := partialRadius L d n; set b := bParam L d n; set α := alphaParam L d n
  set η := etaParam L d n; set μ := tiltedMeasure b α r A hA_herm t
  set R := barrierResolvent r A t; set X := fun g ↦ t • rescaledMatrix r A g
  set Ω := barrierDomain r A t; set S := resolventExpectation b α r A hA_herm t
  have hr_pos := partialRadius_pos hn hnd hL; have hb := (bParam_pos hn hnd hL).le
  have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_tiltedMeasure hb hbα hα A hA_herm t
  set hS := isHermitian_resolventExpectation (r := r) hb hbα hα A hA_herm t
  let z : Fin d → Fin d → ℝ := fun a ↦ (hS.eigenvectorBasis a).ofLp
  let q : Fin d → EuclideanSpace ℝ (Fin n) → ℝ := fun a g ↦ ∑ i : Fin n,
    ((t / r) • ((A i * X g + X g * A i) *ᵥ z a)) ⬝ᵥ
      (R g *ᵥ ((t / r) • ((A i * X g + X g * A i) *ᵥ z a)))
  have hX_cont : Continuous X :=
    continuous_subtype_val.comp ((rescaledSelfAdjointCLM r A hA_herm).continuous.const_smul t)
  have hIntR := integrable_barrierResolvent (r := r) hb hbα hα A hA_herm t
  have hIntX : Integrable X μ := integrable_tiltedMeasure_of_dom hα A hA_herm t
    hX_cont.continuousOn (integrable_const 1) fun _ hg ↦ (mem_barrierDomain_iff.mp hg).le
  have hIntR1 : Integrable (fun g ↦ R g - 1) μ := hIntR.sub (integrable_const 1)
  have hIntR1X : Integrable (fun g ↦ R g - 1 - X g) μ := hIntR1.sub hIntX
  have hIntX4R : Integrable (fun g ↦ X g ^ 4 * R g) μ :=
    integrable_tiltedMeasure_of_le_resolvent hb hbα hα A hA_herm t
      ((hX_cont.pow 4).continuousOn.mul
        (contDiffOn_barrierResolvent (r := r) hA_herm t).continuousOn)
      1 fun g hg ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le' _
        (by norm_num)).trans ((pow_le_pow_left₀ (norm_nonneg _)
        (mem_barrierDomain_iff.mp hg).le 4).trans_eq (one_pow 4))) (norm_nonneg _))
  have hInt_grad_a : ∀ a : Fin d, Integrable (q a) μ := fun a ↦ by
    have htr : 0 ≤ t / r := div_nonneg ht₀ hr_pos.le
    have hz_abs := abs_entry_le_one_of_dot_self_eq_one
      (orthonormalBasis_ofLp_dot_self hS.eigenvectorBasis a)
    dsimp only [q]; refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    simpa only [Matrix.smul_mulVec] using
      integrable_tiltedMeasure_quad_mulVec (r := r) hb hbα hα A hA_herm t
        (M := fun g ↦ (t / r) • (A i * X g + X g * A i))
        ((continuous_const (y := t / r)).smul (((continuous_const (y := A i)).mul hX_cont).add
          (hX_cont.mul (continuous_const (y := A i))))).continuousOn
        (mul_nonneg zero_le_two htr) (fun g hg ↦ by
          have hg1 : ‖X g‖ ≤ 1 := (mem_barrierDomain_iff.mp hg).le
          rw [norm_smul, Real.norm_of_nonneg htr]
          exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
            (norm_mul_le_one (hA_norm i) hg1) (norm_mul_le_one hg1 (hA_norm i)))) htr).trans_eq
            (by ring)) hz_abs
  let Lc := rescaledCLM r A t; let sqM := fun g ↦ Lc g * Lc g
  have hsq_diff : ContDiff ℝ 1 sqM := ((ContinuousLinearMap.mul ℝ
    (Matrix (Fin d) (Fin d) ℝ)).isBoundedBilinearMap.contDiff (n := 1)).comp
    ((Lc.contDiff (n := 1)).prodMk (Lc.contDiff (n := 1)))
  have hmul_deriv : ∀ g (i : Fin n), Lc g * Lc (EuclideanSpace.single i 1) +
      Lc (EuclideanSpace.single i 1) * Lc g = (t / r) • (A i * X g + X g * A i) := fun g i ↦ by
    rw [show Lc g = X g from (rescaledCLM_eq r A t g).symm, rescaledCLM_single,
      Matrix.mul_smul, smul_mul_assoc (t / r), ← smul_add, add_comm]
  have hX2H : ∀ g, (X g ^ 2).IsHermitian := fun g ↦ by
    have hX := isHermitian_smul_rescaled r hA_herm t g
    dsimp only [X]; simp only [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, hX.eq]
  have hsingle : ∀ a : Fin d, z a ⬝ᵥ ((∫ g, X g ^ 4 * R g ∂μ) *ᵥ z a) -
      (hS.eigenvalues a - 1) ^ 2 / hS.eigenvalues a ≤ 2 * ∫ g, q a g ∂μ := fun a ↦ by
    set lam : ℝ := hS.eigenvalues a
    have hlam_pos : 0 < lam := zero_lt_one.trans_le
      (one_le_eigenvalues_resolventExpectation (r := r) hb hbα hα A hA_herm t a)
    have hz_dot : z a ⬝ᵥ z a = 1 := orthonormalBasis_ofLp_dot_self hS.eigenvectorBasis a
    have hSz : S *ᵥ z a = lam • z a := by simpa [S, z, lam] using hS.mulVec_eigenvectorBasis a
    let f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ := fun g ↦ X g ^ 2 *ᵥ z a
    have hf_eq : f = fun g ↦ mulVecCLM (z a) (sqM g) := funext fun g ↦ by
      dsimp only [f, sqM, X, Lc]; rw [sq, rescaledCLM_eq]; rfl
    have hf_diff : ContDiff ℝ 1 f := hf_eq ▸ ((mulVecCLM (z a)).contDiff (n := 1)).comp hsq_diff
    have hf_deriv : ∀ g (i : Fin n),
        fderiv ℝ f g (EuclideanSpace.single i 1) = (t / r) • ((A i * X g + X g * A i) *ᵥ z a) :=
      fun g i ↦ by
        rw [hf_eq]
        have hev := ((mulVecCLM (z a)).hasFDerivAt.comp g
          ((Lc.hasFDerivAt (x := g)).mul' (Lc.hasFDerivAt (x := g)))).fderiv
        change fderiv ℝ (fun g ↦ mulVecCLM (z a) (sqM g)) g = _ at hev; rw [hev]
        simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, mulVecCLM_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        change (Lc g * Lc (EuclideanSpace.single i 1) +
          Lc (EuclideanSpace.single i 1) * Lc g) *ᵥ z a = _
        rw [hmul_deriv, Matrix.smul_mulVec]
    have hf_bd : ∀ g, ‖f g‖ ≤ (‖mulVecCLM (z a)‖ * ‖Lc‖ ^ 2) * (1 + ‖g‖ ^ 2) := fun g ↦ by
      rw [hf_eq]
      calc ‖mulVecCLM (z a) (sqM g)‖
          ≤ ‖mulVecCLM (z a)‖ * ‖Lc g * Lc g‖ := (mulVecCLM (z a)).le_opNorm _
        _ ≤ ‖mulVecCLM (z a)‖ * (‖Lc g‖ * ‖Lc g‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖mulVecCLM (z a)‖ * ((‖Lc‖ * ‖g‖) * (‖Lc‖ * ‖g‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (Lc.le_opNorm g) (Lc.le_opNorm g)
              (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = (‖mulVecCLM (z a)‖ * ‖Lc‖ ^ 2) * ‖g‖ ^ 2 := by ring
        _ ≤ (‖mulVecCLM (z a)‖ * ‖Lc‖ ^ 2) * (1 + ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    have hgrad_bd : ∀ g i, ‖fderiv ℝ f g (EuclideanSpace.single i 1)‖ ≤
        (2 * |t / r| * ‖mulVecCLM (z a)‖ * ‖Lc‖) * (1 + ‖g‖) := fun g i ↦ by
      rw [hf_deriv g i, norm_smul, Real.norm_eq_abs, ← mulVecCLM_apply]
      have hXg : ‖X g‖ ≤ ‖Lc‖ * ‖g‖ := by
        simpa [X, Lc, rescaledCLM_eq] using Lc.le_opNorm g
      have hAiX : ‖A i * X g‖ ≤ ‖Lc‖ * ‖g‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul (hA_norm i) hXg (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hXAi : ‖X g * A i‖ ≤ ‖Lc‖ * ‖g‖ :=
        (norm_mul_le _ _).trans
          ((mul_le_mul hXg (hA_norm i) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      calc |t / r| * ‖mulVecCLM (z a) (A i * X g + X g * A i)‖
          ≤ |t / r| * (‖mulVecCLM (z a)‖ * ‖A i * X g + X g * A i‖) :=
            mul_le_mul_of_nonneg_left ((mulVecCLM (z a)).le_opNorm _) (abs_nonneg _)
        _ ≤ |t / r| * (‖mulVecCLM (z a)‖ * (‖A i * X g‖ + ‖X g * A i‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
              (norm_nonneg _)) (abs_nonneg _)
        _ ≤ |t / r| * (‖mulVecCLM (z a)‖ * (‖Lc‖ * ‖g‖ + ‖Lc‖ * ‖g‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hAiX hXAi)
              (norm_nonneg _)) (abs_nonneg _)
        _ = (2 * |t / r| * ‖mulVecCLM (z a)‖ * ‖Lc‖) * ‖g‖ := by ring
        _ ≤ (2 * |t / r| * ‖mulVecCLM (z a)‖ * ‖Lc‖) * (1 + ‖g‖) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    have hpoinc := poincare_tiltedMeasure hn hnd hL hA_herm hA_norm ht₀ ht₁
      hf_diff (by positivity) hf_bd hgrad_bd; dsimp only at hpoinc
    have hterm1 : (∫ g, f g ⬝ᵥ (R g *ᵥ f g) ∂μ) = z a ⬝ᵥ ((∫ g, X g ^ 4 * R g ∂μ) *ᵥ z a) := by
      rw [integral_tiltedMeasure_congr_barrierDomain hα A hA_herm t (F₂ := fun g ↦
          matrixQuadCLM (z a) (X g ^ 4 * R g)) fun g hg ↦ by
        dsimp only [f]; rw [(dot_herm_mulVec (hX2H g) (z a) _).symm, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, sq_rescaled_mul_barrierResolvent_mul_sq_rescaled hA_herm hg,
          matrixQuadCLM_apply], (matrixQuadCLM (z a)).integral_comp_comm hIntX4R,
        matrixQuadCLM_apply]
    have hmean_int : (∫ g, R g *ᵥ f g ∂μ) = (S - 1) *ᵥ z a := by
      rw [integral_tiltedMeasure_congr_barrierDomain hα A hA_herm t (F₂ := fun g ↦
          mulVecCLM (z a) (R g - 1 - X g)) fun g hg ↦ by
        dsimp only [f]
        rw [Matrix.mulVec_mulVec, barrierResolvent_mul_sq_rescaled hA_herm hg]; rfl,
        (mulVecCLM (z a)).integral_comp_comm hIntR1X, mulVecCLM_apply, integral_sub hIntR1 hIntX,
        integral_sub hIntR (integrable_const 1), integral_const, probReal_univ, one_smul,
        integral_rescaledMatrix_tiltedMeasure_eq_zero, sub_zero, ← resolventExpectation_def]
    have hterm2 := mean_quad_eq_of_eigenvector
      (posDef_resolventExpectation (r := r) hb hbα hα A hA_herm t)
      hlam_pos.ne' hz_dot hSz hmean_int
    rw [hterm1, hterm2] at hpoinc; simp_rw [hf_deriv] at hpoinc; exact hpoinc
  have hsum_poinc := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hsingle a
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_poinc
  have hlhs1 : (∑ a : Fin d, z a ⬝ᵥ ((∫ g, X g ^ 4 * R g ∂μ) *ᵥ z a)) =
      (∫ g, X g ^ 4 * R g ∂μ).trace :=
    sum_orthonormalBasis_dot_mulVec hS.eigenvectorBasis (∫ g, X g ^ 4 * R g ∂μ)
  have hmean_le := sum_eigenvalue_sq_sub_div_le hn hnd hL hA_herm hA_norm ht₀ ht₁
  dsimp only at hmean_le; have hXA1 : ∀ i g, g ∈ Ω → ‖X g * A i‖ ≤ 1 :=
    fun i g hg ↦ norm_mul_le_one (mem_barrierDomain_iff.mp hg).le (hA_norm i)
  have hAX1 : ∀ i g, g ∈ Ω → ‖A i * X g‖ ≤ 1 :=
    fun i g hg ↦ norm_mul_le_one (hA_norm i) (mem_barrierDomain_iff.mp hg).le
  have hInt_T1 : Integrable (fun g ↦ ∑ i : Fin n, (X g * A i * R g * A i * X g).trace) μ := by
    simpa only [Matrix.mul_assoc] using integrable_sum_trace_sandwich (r := r) hb hbα hα A hA_herm
      t (P := fun i g ↦ X g * A i) (Q := fun i g ↦ A i * X g) (fun _ ↦
      hX_cont.continuousOn.mul continuousOn_const) (fun _ ↦
      continuousOn_const.mul hX_cont.continuousOn) hXA1 hAX1
  have hInt_T2 : Integrable (fun g ↦ ∑ i : Fin n, (A i * X g * R g * X g * A i).trace) μ := by
    simpa only [Matrix.mul_assoc] using integrable_sum_trace_sandwich (r := r) hb hbα hα A hA_herm
      t (P := fun i g ↦ A i * X g) (Q := fun i g ↦ X g * A i) (fun _ ↦
      continuousOn_const.mul hX_cont.continuousOn) (fun _ ↦
      hX_cont.continuousOn.mul continuousOn_const) hAX1 hXA1
  have hpt_rhs : ∀ g ∈ Ω, (∑ a : Fin d, q a g) ≤ (2 * t ^ 2 / r ^ 2) *
      ((∑ i : Fin n, (X g * A i * R g * A i * X g).trace) +
        (∑ i : Fin n, (A i * X g * R g * X g * A i).trace)) := fun g hg ↦ by
    have hX_h : (X g).IsHermitian := isHermitian_smul_rescaled r hA_herm t g
    have htr_prod : ∀ B C : Matrix (Fin d) (Fin d) ℝ,
        B.IsHermitian → C.IsHermitian → (B * C)ᵀ = C * B := fun B C hB hC ↦ by
      rw [Matrix.transpose_mul]; simp only [← Matrix.conjTranspose_eq_transpose_of_trivial,
        hB.eq, hC.eq]
    let w : Fin d → Fin n → Fin d → ℝ := fun a i ↦ (t / r) • ((A i * X g + X g * A i) *ᵥ z a)
    have hcell : ∀ a i, w a i ⬝ᵥ (R g *ᵥ w a i) ≤ (2 * t ^ 2 / r ^ 2) * (z a ⬝ᵥ
        ((X g * A i * R g * A i * X g) *ᵥ z a) + z a ⬝ᵥ ((A i * X g * R g * X g * A i) *ᵥ z a)) :=
      fun a i ↦ by
        dsimp only [w]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, Matrix.add_mulVec]
        have hadd := add_dot_mulVec_add_le (posDef_barrierResolvent hA_herm hg).posSemidef
          ((A i * X g) *ᵥ z a) ((X g * A i) *ᵥ z a)
        rw [mulVec_dot_mulVec (z a) (htr_prod _ _ (hA_herm i) hX_h),
          mulVec_dot_mulVec (z a) (htr_prod _ _ hX_h (hA_herm i))] at hadd
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd
          (div_nonneg ht₀ hr_pos.le)) (div_nonneg ht₀ hr_pos.le)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ hcell a i).trans_eq ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a i ↦ z a ⬝ᵥ ((X g * A i * R g * A i * X g) *ᵥ z a)),
      Finset.sum_comm (f := fun a i ↦ z a ⬝ᵥ ((A i * X g * R g * X g * A i) *ᵥ z a)),
      Finset.sum_congr rfl fun i _ ↦ sum_orthonormalBasis_dot_mulVec hS.eigenvectorBasis _,
      Finset.sum_congr rfl fun i _ ↦ sum_orthonormalBasis_dot_mulVec hS.eigenvectorBasis _]
  have hrhs_int_le : (∑ a : Fin d, ∫ g, q a g ∂μ) ≤ 6 * η * t ^ 2 * (S - 1).trace := by
    have hmono : (∫ g, ∑ a : Fin d, q a g ∂μ) ≤ (2 * t ^ 2 / r ^ 2) * (∫ g,
        (∑ i : Fin n, (X g * A i * R g * A i * X g).trace) +
        (∑ i : Fin n, (A i * X g * R g * X g * A i).trace) ∂μ) := by
      rw [← integral_const_mul, integral_tiltedMeasure_eq_setIntegral hα A hA_herm t,
        integral_tiltedMeasure_eq_setIntegral hα A hA_herm t]
      refine setIntegral_mono_on ((integrable_tiltedMeasure_iff_integrableOn hα A hA_herm t _).mp
          (integrable_finsetSum Finset.univ fun a _ ↦ hInt_grad_a a))
        ((integrable_tiltedMeasure_iff_integrableOn hα A hA_herm t _).mp
          ((hInt_T1.add hInt_T2).const_mul (2 * t ^ 2 / r ^ 2)))
        (isOpen_barrierDomain r A t).measurableSet fun g hg ↦ by
          simp only [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hpt_rhs g hg)
            (tiltedDensity_pos (b := b) (r := r) hα A hA_herm t g).le
    rw [integral_add hInt_T1 hInt_T2] at hmono
    rw [← integral_finsetSum Finset.univ fun a _ ↦ hInt_grad_a a]
    refine hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (quartic_dirichlet_T1_le (b := b) (α := α) (r := r) hb hbα hα A hA_herm hA_norm t)
      (quartic_dirichlet_T2_le (b := b) (α := α) (r := r) hb hbα hα A hA_herm hA_norm t))
      (by positivity)).trans_eq (by simp only [η, etaParam_def, r]; ring))
  have hS_tr : (S - 1).trace ≤ 8 * η * t ^ 2 * (d : ℝ) := by
    simpa [Matrix.trace_smul, smul_eq_mul] using
      trace_le_of_le (second_moment_le_smul_one hn hnd hL hA_herm hA_norm ht₀ ht₁)
  exact (by linarith [hlhs1, hmean_le, hrhs_int_le, hsum_poinc] :
    (∫ g, X g ^ 4 * R g ∂μ).trace ≤ 16 * η * t ^ 2 * (S - 1).trace).trans
    ((mul_le_mul_of_nonneg_left hS_tr
      (by have := etaParam_pos hn hnd hL; positivity)).trans_eq (by ring))

/-- Combined second and fourth moment bounds for `t ∈ [0, 1]`, proved without extra hypothesis
parameters via `regularized_poincare_tiltedMeasure` under standard Lean axioms. -/
theorem moment_bounds
    {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((∫ g, (t • rescaledMatrix (partialRadius L d n) A g) ^ 2
        ∂(tiltedMeasure (bParam L d n) (alphaParam L d n)
          (partialRadius L d n) A hA_herm t)) ≤
      resolventExpectation (bParam L d n) (alphaParam L d n)
        (partialRadius L d n) A hA_herm t - 1) ∧
    (resolventExpectation (bParam L d n) (alphaParam L d n)
        (partialRadius L d n) A hA_herm t - 1 ≤
      (8 * etaParam L d n * t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
    ((∫ g, (t • rescaledMatrix (partialRadius L d n) A g) ^ 2
        ∂(tiltedMeasure (bParam L d n) (alphaParam L d n)
          (partialRadius L d n) A hA_herm t)).trace ≤
      8 * etaParam L d n * t ^ 2 * (d : ℝ)) ∧
    ((∫ g, (t • rescaledMatrix (partialRadius L d n) A g) ^ 4 *
        barrierResolvent (partialRadius L d n) A t g
        ∂(tiltedMeasure (bParam L d n) (alphaParam L d n)
          (partialRadius L d n) A hA_herm t)).trace ≤
      128 * (etaParam L d n) ^ 2 * t ^ 4 * (d : ℝ)) := by
  have hb := (bParam_pos hn hnd hL).le; have hbα := bParam_le_alphaParam hn hnd hL
  have hα : 1 < alphaParam L d n := by linarith [alphaParam_gt hn hnd hL]
  exact ⟨(integral_sq_le_integral_rescaled_mul_resolvent_mul_rescaled (r := partialRadius L d n)
      hb hbα hα A hA_herm t).trans_eq
    (integral_rescaled_mul_resolvent_mul_rescaled_eq hb hbα hα A hA_herm t),
    second_moment_le_smul_one hn hnd hL hA_herm hA_norm ht₀ ht₁,
    second_moment_trace_bound hn hnd hL hA_herm hA_norm ht₀ ht₁,
    fourth_moment_trace_bound hn hnd hL hA_herm hA_norm ht₀ ht₁⟩

end Papers.arxiv_2609_16100
