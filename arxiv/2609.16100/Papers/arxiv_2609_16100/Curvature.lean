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

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_16100.Parameters
public import Papers.arxiv_2609_16100.TiltedDensity
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bakry--Émery Curvature Lower Bound of the Modified Barrier

Appendix B of Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*
(`arXiv:2609.16100`), proving under standard Lean axioms that $M(g) = \rho_t(g)\,R_t(g)$ has
$\mathcal{K}_M(g) \succeq \frac{1}{2}\,(I_n \otimes M(g))$ on $\Omega_t$ ($1 \le n \le d$,
$L \ge 36$, $|t| \le 1$).

## Main declarations

- `Papers.«arxiv-2609.16100».lin_block_partialTrace_posSemidef`: block partial-trace bound.
- `Papers.«arxiv-2609.16100».barrierResolvent_matrixCurvatureBlock`: resolvent curvature block.
- `Papers.«arxiv-2609.16100».barrier_matrixCurvature_split`: scalar-density curvature split.
- `Papers.«arxiv-2609.16100».barrier_normalized_block_le`: normalized block Loewner bound.
- `Papers.«arxiv-2609.16100».barrier_matrixCurvature_ge`: main Bakry--Émery curvature lower bound.

## Source correspondence & formalization notes

Bansal--Kook (`arXiv:2609.16100`), Appendix B (`\label{app:curvature}`): Lin (2016) Prop. 2.1
and `\eqref{eq:ordinary-split}`--`\eqref{eq:modified-hessian-direction}`. Formalization notes: None.
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder
namespace Papers.arxiv_2609_16100

/-- **Block partial-trace positive-semidefiniteness**: if $[B_{i,j}]_{i,j} \succeq 0$, then
$[\mathrm{Tr}(B_{j,i})\,I_d - B_{j,i}]_{i,j} \succeq 0$. -/
theorem lin_block_partialTrace_posSemidef {n d : ℕ} {B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hPSD : (ProbabilityTheory.matrixOfBlocks B).PosSemidef) : (ProbabilityTheory.matrixOfBlocks
      (fun i j ↦ (B j i).trace • (1 : Matrix (Fin d) (Fin d) ℝ) - B j i)).PosSemidef := by
  have hB_sym (i j : Fin n) : (B i j)ᴴ = B j i := by
    ext a c; simpa [Matrix.conjTranspose_apply] using congr_fun₂ hPSD.isHermitian.eq (j, a) (i, c)
  refine matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg (isHermitian_matrixOfBlocks
    fun i j ↦ by
      have htr : (B j i).trace = (B i j).trace := by
        simpa [Matrix.trace_conjTranspose] using congr_arg Matrix.trace (hB_sym j i)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hB_sym j i, htr]) fun z ↦ ?_
  let w a c k (b : Fin d) := (if b = c then z k a else 0) - if b = a then z k c else 0
  have hw_nn : 0 ≤ ∑ p : Fin d × Fin d, ∑ q : Fin n × Fin n,
      w p.1 p.2 q.1 ⬝ᵥ (B q.1 q.2 *ᵥ w p.1 p.2 q.2) := Finset.sum_nonneg fun p _ ↦ by
    rw [Fintype.sum_prod_type]; simpa [star_trivial, dotProduct_matrixOfBlocks_mulVec] using
      hPSD.dotProduct_mulVec_nonneg (Function.uncurry (w p.1 p.2))
  have hcell (k l : Fin n) : (∑ a, ∑ c, w a c k ⬝ᵥ (B k l *ᵥ w a c l)) =
      2 * ((B k l).trace * (z k ⬝ᵥ z l) - z l ⬝ᵥ (B k l *ᵥ z k)) := by
    have hp (a c : Fin d) : w a c k ⬝ᵥ (B k l *ᵥ w a c l) = z k a * B k l c c * z l a -
        z k a * B k l c a * z l c - z k c * B k l a c * z l a + z k c * B k l a a * z l c := by
      let p (idx : Fin d) (val : ℝ) (b : Fin d) : ℝ := if b = idx then val else 0
      have hd (i₁ i₂ : Fin d) (x y : ℝ) : p i₁ x ⬝ᵥ (B k l *ᵥ p i₂ y) = x * B k l i₁ i₂ * y := by
        simp [p, dotProduct, Matrix.mulVec, mul_assoc]
      change (p c (z k a) - p a (z k c)) ⬝ᵥ (B k l *ᵥ (p c (z l a) - p a (z l c))) = _
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hd, hd, hd, hd]; ring
    simp_rw [hp]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h4 : (∑ a, ∑ c, z k c * B k l a a * z l c) = (B k l).trace * (z k ⬝ᵥ z l) := by
      rw [Matrix.trace, dotProduct, Finset.sum_mul]; simp_rw [Matrix.diag_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ a, ∑ c, z k c * B k l a c * z l a) = z l ⬝ᵥ (B k l *ᵥ z k) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (∑ a, ∑ c, z k a * B k l c c * z l a) = _ from Finset.sum_comm.trans h4,
      show (∑ a, ∑ c, z k a * B k l c a * z l c) = _ from Finset.sum_comm.trans h3, h3, h4]; ring
  have hsum : (∑ p : Fin d × Fin d, ∑ q : Fin n × Fin n,
      w p.1 p.2 q.1 ⬝ᵥ (B q.1 q.2 *ᵥ w p.1 p.2 q.2)) = 2 * ∑ i, ∑ j,
        z i ⬝ᵥ (((B j i).trace • (1 : Matrix (Fin d) (Fin d) ℝ) - B j i) *ᵥ z j) := by
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [Fintype.sum_prod_type, hcell k l],
      Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_comm (z j) (z i), Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private lemma diffAt_cd {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → E}
    (hf : ContDiffOn ℝ ⊤ f Ω) {y : X} (hy : y ∈ Ω) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by decide)
private lemma diffAt_fd {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → E}
    (hf : ContDiffOn ℝ ⊤ f Ω) {g : X} (hg : g ∈ Ω) (v : X) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) g :=
  (ContinuousLinearMap.apply ℝ E v).differentiableAt.comp g (((hf.contDiffAt
    (hΩ.mem_nhds hg)).fderiv_right (m := (1 : ℕ)) (by simp)).differentiableAt (by decide))
private lemma snd_fderiv_apply {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → E}
    (hf : ContDiffOn ℝ ⊤ f Ω) {g : X} (hg : g ∈ Ω) (u v : X) :
    fderiv ℝ (fderiv ℝ f) g u v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) g u := by
  have hd := ((hf.contDiffAt (hΩ.mem_nhds hg)).fderiv_right (m := (1 : ℕ))
    (by simp)).differentiableAt (by decide)
  exact congr_arg (· u)
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp g hd.hasFDerivAt).fderiv.symm
private lemma hasFDerivAt_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}
    {f₁ f₂ : X → Mat d} {f₁' f₂' : X →L[ℝ] Mat d} {x : X}
    (h₁ : HasFDerivAt f₁ f₁' x) (h₂ : HasFDerivAt f₂ f₂' x) : HasFDerivAt (fun y ↦ f₁ y * f₂ y)
      (((ContinuousLinearMap.mul ℝ (Mat d) (f₁ x)).comp f₂') +
        (((ContinuousLinearMap.mul ℝ (Mat d)).flip (f₂ x)).comp f₁')) x := by
  have h := ((ContinuousLinearMap.mul ℝ (Mat d)).isBoundedBilinearMap.hasFDerivAt
    (f₁ x, f₂ x)).comp x (h₁.prodMk h₂)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
private lemma hasFDerivAt_mulC {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {f : X → Mat d} {f' : X →L[ℝ] Mat d} {x : X} (hf : HasFDerivAt f f' x) (B : Mat d) :
    HasFDerivAt (fun y ↦ f y * B) (((ContinuousLinearMap.mul ℝ (Mat d)).flip B).comp f') x :=
  ((ContinuousLinearMap.mul ℝ (Mat d)).flip B).hasFDerivAt.comp x hf
private abbrev rescaledCLM (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (t : ℝ) : Euc n →L[ℝ] Mat d :=
  ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((t / r) • A k)
private lemma rescaledCLM_eq (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (t : ℝ) (y) :
    t • rescaledMatrix r A y = rescaledCLM r A t y := by
  rw [rescaledMatrix_def, smul_smul, mul_one_div, Finset.smul_sum, rescaledCLM]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (t / r) • ((y k : ℝ) • A k) = (y k : ℝ) • ((t / r) • A k)
  rw [smul_smul, mul_comm (t / r) (y k), ← smul_smul]
private lemma rescaledCLM_single (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (t : ℝ) (k : Fin n) :
    rescaledCLM r A t (EuclideanSpace.single k 1) = (t / r) • A k := by
  simp [rescaledCLM, sum_apply, ContinuousLinearMap.smulRight_apply]
private lemma herm_smul_rescaled {r : ℝ} {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) (t : ℝ) (y) : (t • rescaledMatrix r A y).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    (isHermitian_rescaledMatrix (r := r) hA_herm y).eq]
private lemma fderiv_res {r : ℝ} {n d : ℕ} {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian)
    (t : ℝ) {y} (hy : y ∈ barrierDomain r A t) (k : Fin n) :
    fderiv ℝ (barrierResolvent r A t) y (EuclideanSpace.single k 1) =
      barrierResolvent r A t y * ((t / r) • A k) * barrierResolvent r A t y := by
  have hdiff := diffAt_cd (isOpen_barrierDomain r A t)
    (contDiffOn_barrierResolvent (r := r) hA_herm t) hy
  let L := rescaledCLM r A t; let ek := EuclideanSpace.single k (1 : ℝ)
  have hunit {z} (hz : z ∈ barrierDomain r A t) : IsUnit (1 - t • rescaledMatrix r A z).det :=
    isUnit_iff_ne_zero.mpr (posDef_one_sub_of_norm_lt_one (herm_smul_rescaled hA_herm t z)
      (mem_barrierDomain_iff.mp hz)).1.det_pos.ne'
  have h1mL := (hasFDerivAt_const (1 : Mat d) y).sub L.hasFDerivAt
  have hev : (fun _ ↦ (1 : Mat d)) =ᶠ[𝓝 y]
      fun z ↦ ((fun _ : Euc n ↦ (1 : Mat d)) - ⇑L) z * barrierResolvent r A t z := by
    filter_upwards [(isOpen_barrierDomain r A t).mem_nhds hy] with z hz; dsimp only [Pi.sub_apply]
    rw [← rescaledCLM_eq, barrierResolvent_apply, Matrix.mul_nonsing_inv _ (hunit hz)]
  have h0k := congr_arg (fun φ : Euc n →L[ℝ] _ ↦ φ ek)
    (((hasFDerivAt_mul h1mL hdiff.hasFDerivAt).congr_of_eventuallyEq hev).unique
      (hasFDerivAt_const (1 : Mat d) y))
  simp only [Pi.sub_apply, zero_sub, add_apply, neg_apply, zero_apply, Matrix.neg_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply] at h0k
  have heq : (1 - L y) * fderiv ℝ (barrierResolvent r A t) y ek =
      ((t / r) • A k) * barrierResolvent r A t y := by
    rw [← rescaledCLM_single r A t k]; exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have hRy : barrierResolvent r A t y * (1 - L y) = 1 := by
    rw [← rescaledCLM_eq, barrierResolvent_apply, Matrix.nonsing_inv_mul _ (hunit hy)]
  rw [← Matrix.one_mul (fderiv ℝ _ y ek), ← hRy, Matrix.mul_assoc, heq, ← Matrix.mul_assoc]

/-- **Resolvent Bakry--Émery curvature block formula**: at `g ∈ barrierDomain r A t`,
`matrixCurvatureBlock (barrierResolvent r A t) g i j = -(R * D j * R * D i * R)`. -/
theorem barrierResolvent_matrixCurvatureBlock {r : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) (i j : Fin n) :
    let R := barrierResolvent r A t g; let D := fun k ↦ (t / r) • A k
    ProbabilityTheory.matrixCurvatureBlock (barrierResolvent r A t) g i j =
      -(R * D j * R * D i * R) := by
  intro R D; let Rf := barrierResolvent r A t; have hd := diffAt_cd (isOpen_barrierDomain r A t)
    (contDiffOn_barrierResolvent (r := r) hA_herm t) hg
  have hp2 : secondPartialDerivMatrix Rf i j g =
      R * D j * (R * D i * R) + (R * D i * R) * D j * R := by
    rw [secondPartialDerivMatrix_def, snd_fderiv_apply (isOpen_barrierDomain r A t)
      (contDiffOn_barrierResolvent (r := r) hA_herm t) hg]
    have hdf := (hasFDerivAt_mul (hasFDerivAt_mulC hd.hasFDerivAt (D j))
      hd.hasFDerivAt).congr_of_eventuallyEq (Eventually.mono
        ((isOpen_barrierDomain r A t).mem_nhds hg) fun y hy ↦ fderiv_res hA_herm t hy j)
    rw [hdf.fderiv]; simp [ContinuousLinearMap.mul_apply', fderiv_res hA_herm t hg i, R, D]
  have hR_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R
    (isUnit_iff_ne_zero.mpr (posDef_barrierResolvent hA_herm hg).det_pos.ne')
  rw [matrixCurvatureBlock_def, partialDerivMatrix_def, fderiv_res hA_herm t hg i,
    partialDerivMatrix_def, fderiv_res hA_herm t hg j, hp2]
  have hc : (R * D i * R) * R⁻¹ * (R * D j * R) = R * D i * R * D j * R := by
    rw [Matrix.mul_assoc (R * D i) R R⁻¹, hR_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  dsimp only [R, D] at *; rw [hc]; simp only [Matrix.mul_assoc]; abel
private def traceCLM (d : ℕ) : Mat d →L[ℝ] ℝ :=
  { toLinearMap := Matrix.traceLinearMap (Fin d) ℝ ℝ,
    cont := LinearMap.continuous_of_finiteDimensional _ }
@[simp] private lemma traceCLM_apply {d : ℕ} (M) : traceCLM d M = M.trace := rfl
private lemma fderiv_pot (b α r : ℝ) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ} {y} (hy : y ∈ barrierDomain r A t) (k : Fin n) :
    fderiv ℝ (fun z ↦ barrierPotential b α (t • rescaledMatrix r A z)) y
      (EuclideanSpace.single k 1) =
        (b - α) * (2 * ((t • rescaledMatrix r A y) * ((t / r) • A k)).trace) +
          α * (barrierResolvent r A t y * ((t / r) • A k)).trace -
          α * (barrierResolvent r A (-t) y * ((t / r) • A k)).trace := by
  let Vg z := barrierPotential b α (t • rescaledMatrix r A z)
  have hdf := diffAt_cd (isOpen_barrierDomain r A t)
    (contDiffOn_barrierPotential_rescaled b α r A hA_herm t) hy; let Y := t • rescaledMatrix r A y
  let ek := EuclideanSpace.single k (1 : ℝ); let Dk := (t / r) • A k
  obtain ⟨hm, hp, _, _⟩ := posDef_one_sub_of_norm_lt_one
    (herm_smul_rescaled hA_herm t y) (mem_barrierDomain_iff.mp hy)
  have hpath : HasDerivAt (fun s : ℝ ↦ y + s • ek) ek 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ek |>.const_add y
  have hd1 : HasDerivAt (fun s : ℝ ↦ Vg (y + s • ek)) (fderiv ℝ Vg y ek) 0 := by
    have hvg : HasFDerivAt Vg (fderiv ℝ Vg y) (y + (0 : ℝ) • ek) := by simpa using hdf.hasFDerivAt
    exact (hvg.comp_hasDerivAt 0 hpath).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hL_ray (s : ℝ) : t • rescaledMatrix r A (y + s • ek) = Y + s • Dk := by
    rw [rescaledCLM_eq, map_add, map_smul, ← rescaledCLM_eq, rescaledCLM_single]
  have hsq : HasDerivAt (fun s : ℝ ↦ ((Y + s • Dk) * (Y + s • Dk)).trace)
      (2 * (Y * Dk).trace) 0 := by
    rw [show (fun s : ℝ ↦ ((Y + s • Dk) * (Y + s • Dk)).trace) = fun s ↦
        (Y * Y).trace + s * (2 * (Y * Dk).trace) + s ^ 2 * (Dk * Dk).trace from funext fun s ↦ by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_mul_comm Dk Y, smul_eq_mul]; ring]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _)).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun s : ℝ ↦ Vg (y + s • ek)) _ 0 :=
    (((hsq.const_mul (b - α)).sub ((Matrix.hasDerivAt_log_det_add_smul hm (-Dk)).const_mul α)).sub
      ((Matrix.hasDerivAt_log_det_add_smul hp Dk).const_mul α)).congr_of_eventuallyEq (by
        filter_upwards [((isOpen_barrierDomain r A t).preimage (by fun_prop : Continuous
          fun s : ℝ ↦ y + s • ek)).mem_nhds (by simpa using hy)] with s hs
        let Z := t • rescaledMatrix r A (y + s • ek)
        obtain ⟨hZ1m, hZ1p, _, _⟩ := posDef_one_sub_of_norm_lt_one
          (herm_smul_rescaled hA_herm t (y + s • ek)) (mem_barrierDomain_iff.mp hs)
        dsimp only [Vg, Pi.sub_apply]; rw [barrierPotential_def, show t • rescaledMatrix r A
          (y + s • ek) = Z from rfl, show 1 - Z * Z = (1 - Z) * (1 + Z) by noncomm_ring,
          Matrix.det_mul, Real.log_mul hZ1m.det_pos.ne' hZ1p.det_pos.ne']
        dsimp only [Z]; rw [hL_ray s, show 1 - (Y + s • Dk) = (1 - Y) + s • (-Dk) by module,
          show 1 + (Y + s • Dk) = (1 + Y) + s • Dk by module]; ring)
  have hP : barrierResolvent r A (-t) y = (1 + Y)⁻¹ := by
    simp [barrierResolvent_apply, Y, neg_smul, sub_neg_eq_add]
  rw [hd1.unique hd2, Matrix.mul_neg, Matrix.trace_neg, ← barrierResolvent_apply, ← hP]; ring
private lemma pot_partials (b α r : ℝ) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ} {g} (hg : g ∈ barrierDomain r A t) (i j : Fin n) :
    let D m := (t / r) • A m; let R := barrierResolvent r A t g
    let P := (1 + t • rescaledMatrix r A g)⁻¹
    fderiv ℝ (fderiv ℝ (fun y ↦ barrierPotential b α (t • rescaledMatrix r A y))) g
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 2 * b * (D i * D j).trace +
        α * ((R * D i * R * D j).trace + (P * D i * P * D j).trace - 2 * (D i * D j).trace) := by
  intro D R P; let L := rescaledCLM r A t
  have hL_g : HasFDerivAt (fun z ↦ t • rescaledMatrix r A z) L g := by
    simp_rw [rescaledCLM_eq]; exact L.hasFDerivAt
  have hdR := diffAt_cd (isOpen_barrierDomain r A t)
    (contDiffOn_barrierResolvent (r := r) hA_herm t) hg
  have hg_neg : g ∈ barrierDomain r A (-t) := by
    simpa [mem_barrierDomain_iff, neg_smul, norm_neg] using mem_barrierDomain_iff.mp hg
  have hdP := diffAt_cd (isOpen_barrierDomain r A (-t))
    (contDiffOn_barrierResolvent (r := r) hA_herm (-t)) hg_neg
  have hdf := (((((traceCLM d).hasFDerivAt.comp g (hasFDerivAt_mulC hL_g (D j))).const_mul 2
    |>.const_mul (b - α)).add (((traceCLM d).hasFDerivAt.comp g
      (hasFDerivAt_mulC hdR.hasFDerivAt (D j))).const_mul α)).sub
    (((traceCLM d).hasFDerivAt.comp g
      (hasFDerivAt_mulC hdP.hasFDerivAt (D j))).const_mul α)).congr_of_eventuallyEq
    (Eventually.mono ((isOpen_barrierDomain r A t).mem_nhds hg) fun y hy ↦
      fderiv_pot b α r hA_herm hy j); rw [snd_fderiv_apply (isOpen_barrierDomain r A t)
    (contDiffOn_barrierPotential_rescaled b α r A hA_herm t) hg, hdf.fderiv]
  have hP_eq : barrierResolvent r A (-t) g = P := by
    simp [barrierResolvent_apply, P, neg_smul, sub_neg_eq_add]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', traceCLM_apply, smul_eq_mul,
    L, rescaledCLM_single, fderiv_res hA_herm t hg i, fderiv_res hA_herm (-t) hg_neg i, hP_eq,
    D, R, neg_div, neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]; ring
private lemma pot_partials_symm (b α r : ℝ) {n d : ℕ} {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ} {g} (hg : g ∈ barrierDomain r A t) (i j : Fin n) :
    let Vg y := barrierPotential b α (t • rescaledMatrix r A y)
    fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  (((contDiffOn_barrierPotential_rescaled b α r A hA_herm t).contDiffAt
    ((isOpen_barrierDomain r A t).mem_nhds hg)).isSymmSndFDerivAt (by simp)).eq _ _
private lemma tilted_curvBlock {b α r : ℝ} {n d : ℕ} (hα : 1 < α) {A : Fin n → Mat d}
    (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ} {g} (hg : g ∈ barrierDomain r A t) (i j : Fin n) :
    let ρ := tiltedDensity b α r A hA_herm t; let R := barrierResolvent r A t
    let M y := ρ y • R y; let Vg y := barrierPotential b α (t • rescaledMatrix r A y)
    let hij := fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    matrixCurvatureBlock M g i j =
      ρ g • (matrixCurvatureBlock R g i j + ((if i = j then (1 : ℝ) else 0) + hij) • R g) := by
  intro ρ R M Vg hij; let Ω := barrierDomain r A t; have hΩ := isOpen_barrierDomain r A t
  let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
  have hρcd : ContDiffOn ℝ ⊤ ρ Ω := contDiffOn_tiltedDensity b α r A hA_herm t
  have hRcd : ContDiffOn ℝ ⊤ R Ω := contDiffOn_barrierResolvent (r := r) hA_herm t
  have hVcd : ContDiffOn ℝ ⊤ Vg Ω := contDiffOn_barrierPotential_rescaled b α r A hA_herm t
  have hMcd : ContDiffOn ℝ ⊤ M Ω := hρcd.smul hRcd; let φ y := (1 / 2 : ℝ) * ‖y‖ ^ 2 + Vg y
  have hφcd : ContDiffOn ℝ ⊤ φ Ω := (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn.add hVcd
  have hφ1 {y} (hy : y ∈ Ω) (v) : fderiv ℝ φ y v = inner ℝ y v + fderiv ℝ Vg y v := by
    have hn : HasFDerivAt (fun z : Euc n ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y :=
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul _).congr_fderiv (by ext w; simp)
    exact congr_arg (· v) (hn.add (diffAt_cd hΩ hVcd hy).hasFDerivAt).fderiv
  have hφ2 : fderiv ℝ (fderiv ℝ φ) g ei ej = (if i = j then (1 : ℝ) else 0) + hij := by
    have hinn : HasFDerivAt (fun y : Euc n ↦ inner ℝ y ej)
        (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ) g := by
      simpa [ej, EuclideanSpace.inner_single_right] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := g)
    have hdf := (hinn.add (diffAt_fd hΩ hVcd hg ej).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.mono (hΩ.mem_nhds hg) fun y hy ↦ hφ1 hy ej)
    rw [snd_fderiv_apply hΩ hφcd hg, hdf.fderiv, add_apply, ← snd_fderiv_apply hΩ hVcd hg]
    congr 1; simp [ei, eq_comm]
  let c₀ : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA_herm t
  have hρ_eq (y) : ρ y = c₀ * Real.exp (-φ y) := by
    dsimp only [ρ, c₀, φ, Vg]; rw [tiltedDensity_apply]; congr 2; ring
  have hρ1 {y} (hy : y ∈ Ω) (v) : fderiv ℝ ρ y v = -ρ y * fderiv ℝ φ y v := by
    have hd := ((diffAt_cd hΩ hφcd hy).hasFDerivAt.neg.exp.const_mul c₀)
      |>.congr_of_eventuallyEq (Eventually.of_forall hρ_eq); rw [hd.fderiv]; simp [hρ_eq y]; ring
  have hM {y} (h : y ∈ Ω) v : fderiv ℝ M y v = ρ y • (fderiv ℝ R y v - fderiv ℝ φ y v • R y) := by
    have hm : fderiv ℝ M y v = ρ y • fderiv ℝ R y v + fderiv ℝ ρ y v • R y :=
      congr_arg (· v) ((diffAt_cd hΩ hρcd h).hasFDerivAt.smul
        (diffAt_cd hΩ hRcd h).hasFDerivAt).fderiv
    rw [hm, hρ1 h v]; ext a c; simp [Matrix.smul_apply, smul_eq_mul]; ring
  let Ri := partialDerivMatrix R i g; let Rj := partialDerivMatrix R j g
  have hM2 : secondPartialDerivMatrix M i j g = (-ρ g * fderiv ℝ φ g ei) •
      (Rj - fderiv ℝ φ g ej • R g) + ρ g • (secondPartialDerivMatrix R i j g -
        (fderiv ℝ φ g ej • Ri + ((if i = j then (1 : ℝ) else 0) + hij) • R g)) := by
    have hdG := (diffAt_fd hΩ hRcd hg ej).hasFDerivAt.sub
      ((diffAt_fd hΩ hφcd hg ej).hasFDerivAt.smul (diffAt_cd hΩ hRcd hg).hasFDerivAt)
    have hdf := ((diffAt_cd hΩ hρcd hg).hasFDerivAt.smul hdG).congr_of_eventuallyEq
      (Eventually.mono (hΩ.mem_nhds hg) fun y hy ↦ hM hy ej)
    rw [secondPartialDerivMatrix_def, snd_fderiv_apply hΩ hMcd hg, hdf.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Pi.sub_apply, ← snd_fderiv_apply hΩ hRcd hg, ← snd_fderiv_apply hΩ hφcd hg, hρ1 hg ei, hφ2,
      secondPartialDerivMatrix_def, partialDerivMatrix_def, Ri, Rj, ei, ej]; abel
  have hρ_pos : 0 < ρ g := tiltedDensity_pos hα A hA_herm t g
  have hRg_u := isUnit_iff_ne_zero.mpr (posDef_barrierResolvent hA_herm hg).det_pos.ne'
  have hR_l := Matrix.nonsing_inv_mul (R g) hRg_u; have hR_r := Matrix.mul_nonsing_inv (R g) hRg_u
  have hMg_inv : (M g)⁻¹ = (ρ g)⁻¹ • (R g)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, hR_r])
  have hquad : partialDerivMatrix M i g * (M g)⁻¹ * partialDerivMatrix M j g = ρ g •
      (Ri * (R g)⁻¹ * Rj - fderiv ℝ φ g ej • Ri - fderiv ℝ φ g ei • Rj +
        (fderiv ℝ φ g ei * fderiv ℝ φ g ej) • R g) := by
    rw [partialDerivMatrix_def, hM hg ei, partialDerivMatrix_def, hM hg ej, hMg_inv]
    change (ρ g • (Ri - fderiv ℝ φ g ei • R g)) * ((ρ g)⁻¹ • (R g)⁻¹) *
      (ρ g • (Rj - fderiv ℝ φ g ej • R g)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hρ_pos.ne', one_smul]
    congr 1; have hcr : Ri * (R g)⁻¹ * R g = Ri := by rw [Matrix.mul_assoc, hR_l, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, hR_r,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, hcr, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    ext a c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [matrixCurvatureBlock_def, hquad, hM2, matrixCurvatureBlock_def]; ext a c
  simp only [Ri, Rj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Scalar-density decomposition of matrix Bakry--Émery curvature**: on `barrierDomain r A t`,
`matrixCurvature M g = ρ g • matrixCurvature R g + ((1 + H) ⊗ₖ M g)`. -/
theorem barrier_matrixCurvature_split {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {t : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    let ρ := tiltedDensity b α r A hA_herm t; let R := barrierResolvent r A t
    let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ ρ y • R y
    let Vg := fun y : EuclideanSpace ℝ (Fin n) ↦ barrierPotential b α (t • rescaledMatrix r A y)
    let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ProbabilityTheory.matrixCurvature M g =
      ρ g • ProbabilityTheory.matrixCurvature R g + ((1 + H) ⊗ₖ M g) := by
  ext p q; dsimp only; rw [matrixCurvature_apply, tilted_curvBlock hα hA_herm hg p.1 q.1]
  simp only [Matrix.add_apply, Matrix.smul_apply, matrixCurvature_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]; ring
private lemma spectral_coeff_ineq {xa xb : ℝ} (ha : |xa| < 1) (hb : |xb| < 1) :
    let ra := (1 - xa)⁻¹; let rb := (1 - xb)⁻¹; let pa := (1 + xa)⁻¹; let pb := (1 + xb)⁻¹
    (√ra * √rb - 1) ^ 2 ≤ ra * rb + pa * pb - 2 := by
  intro ra rb pa pb; obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha; obtain ⟨hb₁, hb₂⟩ := abs_lt.mp hb
  have h1ma := sub_pos.mpr ha₂; have h1mb := sub_pos.mpr hb₂
  have h1pa := (by linarith : 0 < 1 + xa); have h1pb := (by linarith : 0 < 1 + xb)
  have hra : 0 < ra := inv_pos.mpr h1ma; have hrb : 0 < rb := inv_pos.mpr h1mb
  have hpa : 0 < pa := inv_pos.mpr h1pa; have hpb : 0 < pb := inv_pos.mpr h1pb
  let ξ := √ra * √rb; have hξ : 0 < ξ := mul_pos (Real.sqrt_pos.mpr hra) (Real.sqrt_pos.mpr hrb)
  have hξ_sq : ξ ^ 2 = ra * rb := by rw [mul_pow, Real.sq_sqrt hra.le, Real.sq_sqrt hrb.le]
  have hprod : (1 - xa ^ 2) * (1 - xb ^ 2) * (ξ ^ 2 * (pa * pb)) = 1 := by
    rw [hξ_sq, show (1 - xa ^ 2) * (1 - xb ^ 2) * (ra * rb * (pa * pb)) = ((1 - xa) * ra) *
      ((1 + xa) * pa) * ((1 - xb) * rb) * ((1 + xb) * pb) by ring, mul_inv_cancel₀ h1ma.ne',
      mul_inv_cancel₀ h1pa.ne', mul_inv_cancel₀ h1mb.ne', mul_inv_cancel₀ h1pb.ne']; ring
  have hfac : (1 - xa ^ 2) * (1 - xb ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg xa] : 1 - xa ^ 2 ≤ 1)
      (by nlinarith)).trans (by linarith [sq_nonneg xb])
  have hπξ : 1 ≤ ξ ^ 2 * (pa * pb) := by nlinarith [show 0 ≤ ξ ^ 2 * (pa * pb) by positivity]
  have h3 : 3 - 2 * ξ ≤ pa * pb := le_of_mul_le_mul_right
    (by nlinarith [show 0 ≤ (ξ - 1) ^ 2 * (2 * ξ + 1) by positivity]) (sq_pos_of_pos hξ)
  nlinarith [hξ_sq]
private lemma sum_trace_conj_diagonal {n d : ℕ} {U : Mat d} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    {D : Fin n → Mat d} (hD_herm : ∀ i, (D i).IsHermitian) (s : Fin d → ℝ) (u : Fin n → ℝ) :
    (∑ i, ∑ j, u i * u j * ((U * Matrix.diagonal s * Uᴴ) * D i * (U * Matrix.diagonal s * Uᴴ) *
      D j).trace) = ∑ a, ∑ b, s a * s b * (Uᴴ * (∑ i, u i • D i) * U) a b ^ 2 := by
  let K := U * Matrix.diagonal s * Uᴴ; let W := ∑ i : Fin n, u i • D i
  have hbilin : (∑ i, ∑ j, u i * u j * (K * D i * K * D j).trace) = (K * W * K * W).trace := by
    dsimp only [W]; rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [Matrix.trace_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, mul_comm (u j) (u i)]
  set M := Uᴴ * W * U; have hM_sym (a b : Fin d) : M b a = M a b := by
    have hWh : Wᴴ = W := by
      simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(hD_herm i).eq]
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ (by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hWh,
        Matrix.mul_assoc] : Mᴴ = M) a b
  have hprod : K * W * K * W = U * ((Matrix.diagonal s * M) * (Matrix.diagonal s * M)) * Uᴴ := by
    have hWM : Uᴴ * W = M * Uᴴ := by simp only [M, Matrix.mul_assoc, hU₁, Matrix.mul_one]
    calc K * W * K * W = U * Matrix.diagonal s * M * Matrix.diagonal s * (Uᴴ * W) := by
          simp only [K, M, Matrix.mul_assoc]
      _ = _ := by rw [hWM]; simp only [Matrix.mul_assoc]
  rw [hbilin, hprod, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
    Matrix.mul_assoc ((Matrix.diagonal s * M) * (Matrix.diagonal s * M)), hU₂, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, show ∀ i j, (Matrix.diagonal s *
    M) i j = s i * M i j from fun i j ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply]]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hM_sym a b]; ring
private lemma spectral_trace_bounds {n d : ℕ} {Y : Mat d} (hY : Y.IsHermitian) (hY_norm : ‖Y‖ < 1)
    {D : Fin n → Mat d} (hD_herm : ∀ i, (D i).IsHermitian) (z : Fin n → Fin d → ℝ) :
    let R := (1 - Y)⁻¹; let P := (1 + Y)⁻¹; let Rs := CFC.sqrt R; let Δ i := Rs * D i * Rs - D i
    let S i j := (R * D i * R * D j).trace + (P * D i * P * D j).trace - 2 * (D i * D j).trace
    0 ≤ (∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) ∧
      0 ≤ (∑ i, ∑ j, (Δ i * Δ j).trace * (z i ⬝ᵥ z j)) ∧
      (∑ i, ∑ j, (Δ i * Δ j).trace * (z i ⬝ᵥ z j)) ≤ ∑ i, ∑ j, S i j * (z i ⬝ᵥ z j) := by
  intro R P Rs Δ S; let x := hY.eigenvalues; let Uv := hY.eigenvectorUnitary
  let U : Mat d := Uv; have hx (a : Fin d) : |x a| < 1 :=
    (abs_eigenvalue_le_l2_opNorm hY a).trans_lt hY_norm
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Uv.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Uv.prop
  have hinv (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      (1 - σ • Y)⁻¹ = U * Matrix.diagonal (fun a ↦ (1 - σ * x a)⁻¹) * Uᴴ := by
    have h1sY : 1 - σ • Y = U * Matrix.diagonal (fun a ↦ 1 - σ * x a) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hY.one_sub_smul_eq_conjStarAlgAut_diagonal σ
    have hd_mul : Matrix.diagonal (fun a ↦ 1 - σ * x a) *
        Matrix.diagonal (fun a ↦ (1 - σ * x a)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2; ext a
      refine mul_inv_cancel₀ ?_; have := abs_lt.mp (hx a); rcases hσ with rfl | rfl <;> linarith
    refine Matrix.inv_eq_right_inv ?_
    calc (1 - σ • Y) * (U * Matrix.diagonal (fun a ↦ (1 - σ * x a)⁻¹) * Uᴴ)
        = U * Matrix.diagonal (fun a ↦ 1 - σ * x a) * (Uᴴ * U) *
          Matrix.diagonal (fun a ↦ (1 - σ * x a)⁻¹) * Uᴴ := by
            rw [h1sY]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU₂, Matrix.mul_one, Matrix.mul_assoc U, hd_mul, Matrix.mul_one, hU₁]
  let rd := fun a ↦ (1 - x a)⁻¹; let pd := fun a ↦ (1 + x a)⁻¹; let sd := fun a ↦ √(rd a)
  have hRd : R = U * Matrix.diagonal rd * Uᴴ := by simpa [R, rd, one_smul] using hinv 1 (.inl rfl)
  have hPd : P = U * Matrix.diagonal pd * Uᴴ := by
    simpa [P, pd, neg_smul, one_smul, sub_neg_eq_add] using hinv (-1) (.inr rfl)
  have hRsd : Rs = U * Matrix.diagonal sd * Uᴴ := by
    let B_s := U * Matrix.diagonal sd * Uᴴ; have hpsd := (Matrix.posSemidef_diagonal_iff.mpr
      fun a ↦ Real.sqrt_nonneg (rd a)).mul_mul_conjTranspose_same U
    have hsq : Matrix.diagonal sd * Matrix.diagonal sd = Matrix.diagonal rd := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext a
      exact Real.mul_self_sqrt (inv_pos.mpr (by linarith [(abs_lt.mp (hx a)).2])).le
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr hpsd)
    calc B_s * B_s = U * Matrix.diagonal sd * (Uᴴ * U) * Matrix.diagonal sd * Uᴴ := by
          simp only [B_s, Matrix.mul_assoc]
      _ = R := by rw [hU₂, Matrix.mul_one, Matrix.mul_assoc U, hsq, ← hRd]
  have hΔ_herm (i : Fin n) := (Matrix.isHermitian_sqrt_mul_mul_sqrt R (hD_herm i)).sub (hD_herm i)
  have hU1U : U * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℝ)) * Uᴴ = 1 := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU₁]
  have hscalar (u : Fin n → ℝ) : 0 ≤ (∑ i, ∑ j, u i * u j * (D i * D j).trace) ∧
      0 ≤ (∑ i, ∑ j, u i * u j * (Δ i * Δ j).trace) ∧
      (∑ i, ∑ j, u i * u j * (Δ i * Δ j).trace) ≤ ∑ i, ∑ j, u i * u j * S i j := by
    let W := ∑ i : Fin n, u i • D i; let M := Uᴴ * W * U
    have htr_D : (∑ i, ∑ j, u i * u j * (D i * D j).trace) = ∑ a, ∑ b, M a b ^ 2 := by
      simpa only [hU1U, Matrix.one_mul, Matrix.mul_one, one_mul] using
        sum_trace_conj_diagonal hU₁ hU₂ hD_herm (fun _ ↦ 1) u
    have htr_R : (∑ i, ∑ j, u i * u j * (R * D i * R * D j).trace) =
        ∑ a, ∑ b, rd a * rd b * M a b ^ 2 := hRd ▸ sum_trace_conj_diagonal hU₁ hU₂ hD_herm rd u
    have htr_P : (∑ i, ∑ j, u i * u j * (P * D i * P * D j).trace) =
        ∑ a, ∑ b, pd a * pd b * M a b ^ 2 := hPd ▸ sum_trace_conj_diagonal hU₁ hU₂ hD_herm pd u
    have htr_Δ : (∑ i, ∑ j, u i * u j * (Δ i * Δ j).trace) =
        ∑ a, ∑ b, (sd a * sd b - 1) ^ 2 * M a b ^ 2 := by
      have h := sum_trace_conj_diagonal hU₁ hU₂ hΔ_herm (fun _ ↦ 1) u
      simp only [hU1U, Matrix.mul_one, one_mul] at h
      have hΔU : Uᴴ * (∑ i, u i • Δ i) * U = Matrix.diagonal sd * M * Matrix.diagonal sd - M := by
        rw [show (∑ i, u i • Δ i) = Rs * W * Rs - W by
          simp [Δ, W, smul_sub, Finset.sum_sub_distrib, Matrix.mul_sum, Finset.sum_mul],
          hRsd, Matrix.mul_sub, Matrix.sub_mul]; congr 1
        calc Uᴴ * ((U * Matrix.diagonal sd * Uᴴ) * W * (U * Matrix.diagonal sd * Uᴴ)) * U
            = (Uᴴ * U) * Matrix.diagonal sd * M * Matrix.diagonal sd * (Uᴴ * U) := by
              simp only [M, Matrix.mul_assoc]
          _ = _ := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
      rw [h, hΔU]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show (Matrix.diagonal sd * M * Matrix.diagonal sd - M) a b =
      (sd a * sd b - 1) * M a b by simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring, mul_pow]
    have htr_S : (∑ i, ∑ j, u i * u j * S i j) =
        ∑ a, ∑ b, (rd a * rd b + pd a * pd b - 2) * M a b ^ 2 := by
      rw [show (∑ i, ∑ j, u i * u j * S i j) = (∑ i, ∑ j, u i * u j * (R * D i * R * D j).trace) +
          (∑ i, ∑ j, u i * u j * (P * D i * P * D j).trace) -
          2 * (∑ i, ∑ j, u i * u j * (D i * D j).trace) by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        dsimp only [S]; ring, htr_R, htr_P, htr_D, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ⟨htr_D ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      htr_Δ ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
    rw [htr_Δ, htr_S]; exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_right (spectral_coeff_ineq (hx a) (hx b)) (sq_nonneg _)
  have hlift (K : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, K i j * (z i ⬝ᵥ z j)) = ∑ c : Fin d, ∑ i, ∑ j, z i c * z j c * K i j :=
    (Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      Finset.sum_comm
  exact ⟨hlift _ ▸ Finset.sum_nonneg fun c _ ↦ (hscalar (fun i ↦ z i c)).1,
    hlift _ ▸ Finset.sum_nonneg fun c _ ↦ (hscalar (fun i ↦ z i c)).2.1,
    by rw [hlift, hlift]; exact Finset.sum_le_sum fun c _ ↦ (hscalar (fun i ↦ z i c)).2.2⟩
private lemma dot_herm_mulVec {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  simpa [dotProduct_comm] using hM.star_dotProduct_mulVec_comm u v
private lemma block_opNorm_bound {n d : ℕ} {D : Fin n → Mat d} (hD_herm : ∀ i, (D i).IsHermitian)
    {c : ℝ} (hD_norm : ∀ i, ‖D i‖ ≤ c) (z : Fin n → Fin d → ℝ) :
    (∑ i, ∑ j, z i ⬝ᵥ ((D j * D i) *ᵥ z j)) ≤ ((n : ℝ) * c ^ 2) * ∑ i, z i ⬝ᵥ z i := by
  have hij (i j : Fin n) : 2 * (z i ⬝ᵥ ((D j * D i) *ᵥ z j)) ≤
      (D j *ᵥ z i) ⬝ᵥ (D j *ᵥ z i) + (D i *ᵥ z j) ⬝ᵥ (D i *ᵥ z j) := by
    rw [← Matrix.mulVec_mulVec, dot_herm_mulVec (hD_herm j)]
    let u := D j *ᵥ z i; let v := D i *ᵥ z j
    have hexp : (∑ a : Fin d, (u a - v a) ^ 2) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (u a - v a)]
  have hcs : 2 * (∑ i, ∑ j, z i ⬝ᵥ ((D j * D i) *ᵥ z j)) ≤
      2 * ∑ i, ∑ j, (D j *ᵥ z i) ⬝ᵥ (D j *ᵥ z i) := by
    calc 2 * (∑ i, ∑ j, z i ⬝ᵥ ((D j * D i) *ᵥ z j))
        ≤ ∑ i, ∑ j, ((D j *ᵥ z i) ⬝ᵥ (D j *ᵥ z i) + (D i *ᵥ z j) ⬝ᵥ (D i *ᵥ z j)) := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
      _ = _ := by simp_rw [Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun i j ↦
          (D i *ᵥ z j) ⬝ᵥ (D i *ᵥ z j))]; ring
  have hcell (i j : Fin n) : (D j *ᵥ z i) ⬝ᵥ (D j *ᵥ z i) ≤ c ^ 2 * (z i ⬝ᵥ z i) := by
    let y : Euc d := WithLp.toLp 2 (z i); let w : Euc d := Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) y
    have h1 : ‖w‖ ≤ ‖D j‖ * ‖y‖ := by
      simpa [w, Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)).le_opNorm y
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (h1.trans (mul_le_mul_of_nonneg_right (hD_norm j) (norm_nonneg _))) 2
    have hy : ‖y‖ ^ 2 = z i ⬝ᵥ z i := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [y, dotProduct, sq]
    rw [show w = WithLp.toLp 2 (D j *ᵥ z i) from Matrix.toEuclideanCLM_toLp (D j) (z i),
      EuclideanSpace.real_norm_sq_eq, mul_pow, hy] at hsq; simpa [dotProduct, sq] using hsq
  have hsum : (∑ i, ∑ j : Fin n, (D j *ᵥ z i) ⬝ᵥ (D j *ᵥ z i)) ≤
      ((n : ℝ) * c ^ 2) * ∑ i, z i ⬝ᵥ z i :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mul_sum, mul_assoc])
  linarith
private lemma block_sq_le {n d : ℕ} {Δ : Fin n → Mat d} (hΔ : ∀ i, (Δ i).IsHermitian)
    (z : Fin n → Fin d → ℝ) :
    (∑ i, ∑ j, z i ⬝ᵥ ((Δ j * Δ i) *ᵥ z j)) ≤ ∑ i, ∑ j, (Δ i * Δ j).trace * (z i ⬝ᵥ z j) := by
  let BΔ := fun i j ↦ Δ i * Δ j
  have hBΔ_psd := matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg
    (isHermitian_matrixOfBlocks (B := BΔ) fun i j ↦ by
      simp only [BΔ, Matrix.conjTranspose_mul, (hΔ i).eq, (hΔ j).eq]) fun u ↦ by
    have h_eq : (∑ i, ∑ j, u i ⬝ᵥ ((Δ i * Δ j) *ᵥ u j)) =
        (∑ i, Δ i *ᵥ u i) ⬝ᵥ (∑ j, Δ j *ᵥ u j) := by
      rw [sum_dotProduct]; simp_rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Matrix.mulVec_mulVec, dot_herm_mulVec (hΔ i)]
    dsimp only [BΔ]; rw [h_eq]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hlin := (lin_block_partialTrace_posSemidef hBΔ_psd).dotProduct_mulVec_nonneg
    (Function.uncurry z)
  rw [star_trivial, dotProduct_matrixOfBlocks_mulVec] at hlin
  have hlin_eq : (∑ i, ∑ j, z i ⬝ᵥ (((BΔ j i).trace • 1 - BΔ j i) *ᵥ z j)) =
      (∑ i, ∑ j, (Δ i * Δ j).trace * (z i ⬝ᵥ z j)) - ∑ i, ∑ j, z i ⬝ᵥ ((Δ j * Δ i) *ᵥ z j) := by
    simp_rw [BΔ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.trace_mul_comm (Δ j) (Δ i)]
  linarith
private lemma sum_sq_trace {n d : ℕ} {M : Fin n → Mat d} (hM : ∀ i, (M i).IsHermitian)
    (z : Fin n → Fin d → ℝ) :
    (∑ p : Fin d × Fin d × Fin d, (∑ i : Fin n, z i p.1 * M i p.2.1 p.2.2) ^ 2) =
      ∑ i, ∑ j, (M i * M j).trace * (z i ⬝ᵥ z j) := by
  simp_rw [sq, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hMj (b c : Fin d) : M j c b = M j b c := by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hM j).eq b c
  rw [Fintype.sum_prod_type, dotProduct, Matrix.trace, Finset.mul_sum]
  simp_rw [Fintype.sum_prod_type, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by rw [hMj b c]; ring
private lemma block_young_le {n d : ℕ} {D Δ : Fin n → Mat d} (hD_herm : ∀ i, (D i).IsHermitian)
    (hΔ_herm : ∀ i, (Δ i).IsHermitian) {b : ℝ} (hb_pos : 0 < b) (z : Fin n → Fin d → ℝ) :
    (∑ i, ∑ j, z i ⬝ᵥ ((D j * Δ i + Δ j * D i) *ᵥ z j)) ≤
      b * (∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) +
        (1 / b) * (∑ i, ∑ j, (Δ i * Δ j).trace * (z i ⬝ᵥ z j)) := by
  let Pf (p : Fin d × Fin d × Fin d) := ∑ i : Fin n, z i p.1 * Δ i p.2.1 p.2.2
  let Qf (p : Fin d × Fin d × Fin d) := ∑ j : Fin n, D j p.1 p.2.1 * z j p.2.2
  have hyoung : (∑ p, 2 * Pf p * Qf p) ≤ (1 / b) * (∑ p, Pf p ^ 2) + b * (∑ p, Qf p ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ le_of_mul_le_mul_right ?_ hb_pos
    have h_eq : ((1 / b) * Pf p ^ 2 + b * Qf p ^ 2) * b = Pf p ^ 2 + b ^ 2 * Qf p ^ 2 := by
      rw [add_mul, mul_right_comm (1 / b), one_div_mul_cancel hb_pos.ne']; ring
    nlinarith [sq_nonneg (Pf p - b * Qf p)]
  have hPQ_eq : (∑ p, 2 * Pf p * Qf p) = ∑ i, ∑ j, z i ⬝ᵥ ((D j * Δ i + Δ j * D i) *ᵥ z j) := by
    have hsym :
        ∑ i, ∑ j, z i ⬝ᵥ ((Δ j * D i) *ᵥ z j) = ∑ i, ∑ j, z i ⬝ᵥ ((D j * Δ i) *ᵥ z j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.transpose_mul,
        (by simpa using (hD_herm j).eq : (D j)ᵀ = D j),
        (by simpa using (hΔ_herm i).eq : (Δ i)ᵀ = Δ i), Matrix.dotProduct_mulVec]
    simp_rw [Matrix.add_mulVec, dotProduct_add, Finset.sum_add_distrib]; rw [hsym, ← two_mul]
    have h1 : (∑ p, Pf p * Qf p) = ∑ i, ∑ j, z i ⬝ᵥ ((D j * Δ i) *ᵥ z j) := by
      simp_rw [Pf, Qf, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [← h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ2_eq : (∑ p, Qf p ^ 2) = ∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j) := by
    rw [← sum_sq_trace hD_herm z, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [Qf]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hPQ_eq, sum_sq_trace hΔ_herm z, hQ2_eq] at hyoung; linarith
private lemma norm_sub_blocks {n d : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (E : Fin n → Mat d) :
    ((H ⊗ₖ (1 : Mat d)) + (1 / 2 : ℝ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) -
      matrixOfBlocks (fun i j ↦ E j * E i) = matrixOfBlocks fun i j ↦
        (H i j + if i = j then (1 / 2 : ℝ) else 0) • 1 - E j * E i := by
  ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, matrixOfBlocks_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> ring

/-- **Normalized block Loewner inequality for the modified barrier**: on
`barrierDomain (partialRadius L d n) A t` with `1 ≤ n ≤ d`, `36 ≤ L`, `|t| ≤ 1`, and symmetric
contractions `A`, `matrixOfBlocks (fun i j ↦ E j * E i) ≤ (H ⊗ₖ 1) + (1 / 2) • 1`. -/
theorem barrier_normalized_block_le {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain (partialRadius L d n) A t) :
    let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
    let D : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i ↦ (t / r) • A i
    let Rsqrt : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (barrierResolvent r A t g)
    let E : Fin n → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Rsqrt * D i * Rsqrt
    let Vg : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ barrierPotential b α (t • rescaledMatrix r A y)
    let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    ProbabilityTheory.matrixOfBlocks (fun i j ↦ E j * E i) ≤
      (H ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (1 / 2 : ℝ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
  intro r b α D Rsqrt E Vg H; let Y := t • rescaledMatrix r A g; let R := (1 - Y)⁻¹
  let P := (1 + Y)⁻¹; have hR_eq : _ = R := barrierResolvent_apply r A t g; let Δ i := E i - D i
  let S i j := (R * D i * R * D j).trace + (P * D i * P * D j).trace - 2 * (D i * D j).trace
  have hr := partialRadius_pos hn hnd hL; have hb_pos := bParam_pos hn hnd hL
  have hD_herm (i : Fin n) : (D i).IsHermitian := by
    simp only [D, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (hA_herm i).eq]
  have hE_herm (i : Fin n) : (E i).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt (barrierResolvent r A t g) (hD_herm i)
  have hΔ_herm (i : Fin n) : (Δ i).IsHermitian := (hE_herm i).sub (hD_herm i)
  rw [Matrix.le_iff, norm_sub_blocks H E]
  let K := fun i j ↦ (H i j + if i = j then (1 / 2 : ℝ) else 0) • 1 - E j * E i
  refine matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg (isHermitian_matrixOfBlocks
    (B := K) fun i j ↦ by
      have hHji : H j i = H i j := pot_partials_symm b α r hA_herm hg i j
      simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial, eq_comm,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, (hE_herm i).eq, (hE_herm j).eq, hHji])
    fun z ↦ ?_
  have hD_norm (j : Fin n) : ‖D j‖ ≤ |t| / r := by
    rw [show ‖D j‖ = |t / r| * ‖A j‖ by rw [norm_smul, Real.norm_eq_abs], abs_div, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (hA_norm j) (by positivity)).trans_eq (mul_one _)
  have hT₁ : (∑ i, ∑ j, z i ⬝ᵥ ((D j * D i) *ᵥ z j)) ≤ (1 / 2 : ℝ) * ∑ i, z i ⬝ᵥ z i := by
    have hraw := block_opNorm_bound hD_herm hD_norm z; rw [show (n : ℝ) * (|t| / r) ^ 2 =
      etaParam L d n * t ^ 2 by rw [div_pow, sq_abs, etaParam_def]; dsimp only [r]; ring] at hraw
    obtain ⟨_, _⟩ := abs_le.mp ht; have hη := etaParam_le hn hnd hL
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [show t ^ 2 ≤ 1 by nlinarith, (etaParam_pos hn hnd hL).le])
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (z i a)))
  have hΔ_eq : Δ = fun i ↦ CFC.sqrt R * D i * CFC.sqrt R - D i := by
    ext i a c; dsimp only [Δ, E, Rsqrt]; rw [hR_eq]
  obtain ⟨hQD_nn, hQΔ_nn, hQΔ_le_QS⟩ := spectral_trace_bounds
    (herm_smul_rescaled hA_herm t g) (mem_barrierDomain_iff.mp hg) hD_herm z
  rw [← hΔ_eq] at hQΔ_nn hQΔ_le_QS
  have hT₂ := block_sq_le hΔ_herm z; have hT₃ := block_young_le hD_herm hΔ_herm hb_pos z
  have hE_split : ∑ i, ∑ j, z i ⬝ᵥ ((E j * E i) *ᵥ z j) =
      (∑ i, ∑ j, z i ⬝ᵥ ((D j * D i) *ᵥ z j)) + (∑ i, ∑ j, z i ⬝ᵥ ((Δ j * Δ i) *ᵥ z j)) +
        ∑ i, ∑ j, z i ⬝ᵥ ((D j * Δ i + Δ j * D i) *ᵥ z j) := by
    have hEjEi (i j : Fin n) : E j * E i = D j * D i + Δ j * Δ i + (D j * Δ i + Δ j * D i) := by
      rw [show E j = D j + Δ j by simp [Δ], show E i = D i + Δ i by simp [Δ]]; noncomm_ring
    simp_rw [hEjEi, Matrix.add_mulVec, dotProduct_add, Finset.sum_add_distrib]
  have hRHS_eq : (∑ i, ∑ j, z i ⬝ᵥ (K i j *ᵥ z j)) =
      2 * b * (∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) +
        α * (∑ i, ∑ j, S i j * (z i ⬝ᵥ z j)) + (1 / 2 : ℝ) * (∑ i, z i ⬝ᵥ z i) -
        ∑ i, ∑ j, z i ⬝ᵥ ((E j * E i) *ᵥ z j) := by
    have hH_sum : (∑ i, ∑ j, H i j * (z i ⬝ᵥ z j)) =
        2 * b * (∑ i, ∑ j, (D i * D j).trace * (z i ⬝ᵥ z j)) +
          α * (∑ i, ∑ j, S i j * (z i ⬝ᵥ z j)) := by
      have hH_ij (i j : Fin n) : H i j = 2 * b * (D i * D j).trace + α * S i j := by
        have hp := pot_partials b α r hA_herm hg i j; dsimp only at hp; rwa [hR_eq] at hp
      simp_rw [hH_ij, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp_rw [K, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hH_sum, show (∑ i, ∑ j, (if i = j then (1 / 2 : ℝ) else 0) * (z i ⬝ᵥ z j)) =
      (1 / 2 : ℝ) * ∑ i, z i ⬝ᵥ z i by simp [ite_mul, Finset.mul_sum]]
  have hT3_S := mul_le_mul_of_nonneg_left hQΔ_le_QS (show 0 ≤ 1 / b by positivity)
  have hα_S := mul_le_mul_of_nonneg_right (one_add_inv_bParam_le_alphaParam hn hnd hL)
    (hQΔ_nn.trans hQΔ_le_QS); rw [add_mul, one_mul] at hα_S
  rw [hRHS_eq, hE_split, two_mul b, add_mul]
  linarith [hT₁, hT₂, hQΔ_le_QS, hT₃, hT3_S, hα_S, mul_nonneg hb_pos.le hQD_nn]

/-- **Bakry--Émery curvature lower bound of the modified barrier**: for `1 ≤ n ≤ d`, `36 ≤ L`,
`|t| ≤ 1`, symmetric contractions `A`, and `g ∈ barrierDomain (partialRadius L d n) A t`,
`(1 / 2 : ℝ) • matrixBlockMetric M g ≤ matrixCurvature M g`. -/
theorem barrier_matrixCurvature_ge {L : ℝ} {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) (hL : 36 ≤ L)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) {t : ℝ} (ht : |t| ≤ 1)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain (partialRadius L d n) A t) :
    let r := partialRadius L d n; let b := bParam L d n; let α := alphaParam L d n
    let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ tiltedDensity b α r A hA_herm t y • barrierResolvent r A t y
    (1 / 2 : ℝ) • ProbabilityTheory.matrixBlockMetric M g ≤
      ProbabilityTheory.matrixCurvature M g := by
  intro r b α M; have hα1 : 1 < α := by linarith [alphaParam_gt hn hnd hL]
  let ρ := tiltedDensity b α r A hA_herm t; let R := barrierResolvent r A t g
  have hρ_pos : 0 < ρ g := tiltedDensity_pos hα1 A hA_herm t g
  let Rs := CFC.sqrt R; let D i := (t / r) • A i; let E i := Rs * D i * Rs
  let Vg y := barrierPotential b α (t • rescaledMatrix r A y)
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ Vg) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hR_sq : Rs * Rs = R := CFC.sqrt_mul_sqrt_self R
    (Matrix.nonneg_iff_posSemidef.mpr (posDef_barrierResolvent hA_herm hg).posSemidef)
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  let K := fun i j ↦ (H i j + if i = j then (1 / 2 : ℝ) else 0) • 1 - E j * E i
  have hQ_psd : (matrixOfBlocks K).PosSemidef := by
    rw [← norm_sub_blocks H E]
    exact Matrix.le_iff.mp (barrier_normalized_block_le hn hnd hL hA_herm hA_norm ht hg)
  have hpsd : (matrixOfBlocks fun i j ↦ Rs * K i j * Rs).PosSemidef :=
    matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg (isHermitian_matrixOfBlocks fun i j ↦ by
      have hKji : (K i j)ᴴ = K j i := Matrix.ext fun a c ↦ by
        simpa [Matrix.conjTranspose_apply] using congr_fun₂ hQ_psd.isHermitian.eq (j, a) (i, c)
      simp only [Matrix.conjTranspose_mul, hRs_h.eq, hKji, Matrix.mul_assoc]) fun z ↦ by
      have h_eq (i j : Fin n) : z i ⬝ᵥ ((Rs * K i j * Rs) *ᵥ z j) =
          (Rs *ᵥ z i) ⬝ᵥ (K i j *ᵥ (Rs *ᵥ z j)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_herm_mulVec hRs_h, ← Matrix.mulVec_mulVec]
      simp_rw [h_eq]; simpa [star_trivial, dotProduct_matrixOfBlocks_mulVec] using
        hQ_psd.dotProduct_mulVec_nonneg (Function.uncurry fun i ↦ Rs *ᵥ z i)
  suffices heq : ρ g • matrixOfBlocks (fun i j ↦ Rs * K i j * Rs) =
      matrixCurvature M g - (1 / 2 : ℝ) • matrixBlockMetric M g by
    rw [Matrix.le_iff, ← heq]; exact hpsd.smul hρ_pos.le
  ext p q; rw [Matrix.sub_apply, matrixCurvature_apply, tilted_curvBlock hα1 hA_herm hg p.1 q.1,
    barrierResolvent_matrixCurvatureBlock hA_herm hg p.1 q.1]
  have hE2 : Rs * (E q.1 * E p.1) * Rs = R * D q.1 * R * D p.1 * R := by
    calc Rs * (E q.1 * E p.1) * Rs = (Rs * Rs) * D q.1 * (Rs * Rs) * D p.1 * (Rs * Rs) := by
          simp only [E, Matrix.mul_assoc]
      _ = R * D q.1 * R * D p.1 * R := by rw [hR_sq]
  have hblk : Rs * K p.1 q.1 * Rs =
      (H p.1 q.1 + if p.1 = q.1 then (1 / 2 : ℝ) else 0) • R - R * D q.1 * R * D p.1 * R := by
    dsimp only [K]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hR_sq, hE2]
  simp only [Matrix.smul_apply, matrixOfBlocks_apply, hblk, matrixBlockMetric_apply, M, ρ, R, D,
    H, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h1 : p.1 = q.1 <;> simp only [h1, ↓reduceIte] <;> ring

end Papers.arxiv_2609_16100
